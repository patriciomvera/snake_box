import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s41712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 91265371340838) (lf 57349)) (node (lf 88859811084653856798556166) (lf 7527028265980833103888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 7527091336166825705524) (lf 614467) (lf 614467)) (node (lf 1892519) (lf 138004547862608) (lf 1892519) (lf 1892519))) (node (node (lf 9740205152083120300038) (lf 756683904920084496) (lf 1108019656671526992) (lf 9740205152083120300038)) (node (lf 7315234829) (lf 7084306415907579953182) (lf 7315234829) (lf 7315234829)) (node (lf 100344827885064449117683724) (lf 8265096218100487585864) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17181819112) (lf 1152999579059339272) (lf 17181819112) (lf 17181819112))) (node (node (lf 96217938927759) (lf 783720904101576748) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 7084324435803647606824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 1130534357749841932) (lf 14430134423) (lf 14430134423)) (node (lf 2056427) (lf 828739301008506892) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 963875879145439267) (lf 14429642887) (lf 14429642887)) (node (lf 1414164371881738282) (lf 9297969755648862617644) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827031) (lf 138004682096676) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 882786896194338836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3490145) (lf 9002893914660080746552) (lf 1138823)) (node (lf 1384489) (lf 6715398548333900709904) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 7822338320538517733428) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 138005219033176) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454313395251101828) (lf 900809545336029200) (lf 1153056760107286632) (lf 7379454313395251101828)) (node (lf 7449600047) (lf 9297933719155262193694) (lf 7449600047) (lf 7449600047)) (node (lf 1958111) (lf 1130480481410842632) (lf 1958111) (lf 1958111)) (node (lf 8389566517) (lf 747672310303211528) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957263) (lf 1008900885470511148) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508503) (lf 6715425583125804515368) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1062934733740933134) (lf 778333) (lf 778333)) (node (lf 210014640652350) (lf 882782498684698636) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1515669) (lf 1008916278633300040) (lf 1515669) (lf 1515669)) (node (lf 9224227824150015983770) (lf 7896107278036934131756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 1107967979624726550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 1153049060304551992) (lf 4630683653)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 7527172402059630149686) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 140754334613612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167521805) (lf 756694358199435294) (lf 5167521805) (lf 5167521805)) (node (lf 4362461225) (lf 8264952079822667284510) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 137997836812296) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9298023796645367906344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 1130531059751780372) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 1153055654421626892) (lf 3350935) (lf 3350935))) (node (node (lf 1288081174635470862) (lf 1008922871206674467) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980091061) (lf 7527082325669036064814) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1044936275599491108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9003056050843736145988) (lf 9597689991)) (node (lf 3154485291) (lf 8265042144118633463824) (lf 3154485291) (lf 3154485291)) (node (lf 127556839309448) (lf 8265042170506912530496) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891648401546) (lf 1008895937332641822) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 7896107270340352737310) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 137998104821772) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913385) (lf 8707908112678497615880) (lf 7986913385) (lf 7986913385))) (node (node (lf 14295408773) (lf 900819991971561526) (lf 14295408773) (lf 14295408773)) (node (lf 4362543145) (lf 6641611587432091074604) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 140754333909014) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 1107963581578215438) (lf 3293455) (lf 3293455))) (node (node (lf 303139) (lf 6420178585559972954128) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 7527172397661583638574) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 134148203937828) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 1044926379995103270) (lf 286727)) (node (lf 96218610196615) (lf 9297915697060171284496) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336097181701) (lf 9297978767246163886132) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257865) (lf 138005219033168) (lf 15638257865) (lf 15638257865))) (node (node (lf 11342520455) (lf 774708755769425936) (lf 1099005860212703320) (lf 11342520455)) (node (lf 103365704237196) (lf 7895963155152276619294) (lf 103365704237196) (lf 103365704237196)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103080490516530) (lf 9076473698983914684424) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 11745222795) (lf 864785690750451747) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460757) (lf 7895981175048344272936) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 140747891376140) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711436585662906428) (lf 1098955282677268492) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615985488007) (lf 1008911880586788928) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 7822239236948668891180) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517712) (lf 138005219033124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 1107966880113098772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3195235) (lf 1044936275599687736) (lf 1335435)) (node (lf 57727112241189) (lf 7822203192758487072784) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878649892996) (lf 7896161325630509187124) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040943787) (lf 1071984265065775208) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 954842291477176336) (lf 1153056760912593012) (lf 5033287691)) (node (lf 96218744414351) (lf 7379481342685233922078) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 9002758780282980319240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957257) (lf 810743601377476654) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 8264952085320225423400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 1107970730014720014) (lf 680011) (lf 680011)) (node (lf 17249050849) (lf 1062926485121794060) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302683) (lf 954875276826345539) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 7896125292435443646508) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1153055655092715542) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 107758045757508) (lf 13221568645)) (node (lf 57728185999369) (lf 7896026197850478526480) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 7822338321638029361206) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 140753461534830) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167751181) (lf 810734798842003486) (lf 5167751181) (lf 5167751181)) (node (lf 3020234769) (lf 7527091324072197799966) (lf 3020234769) (lf 3020234769)) (node (lf 1089988771796639890) (lf 1130533257969762312) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 974903) (lf 74772696924168) (lf 974903) (lf 974903))) (node (node (lf 7748434236364146507923) (lf 900818892459933748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8265042157312772997160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 1098963531162615828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567))) (node (node (lf 12819095695) (lf 1135023665269669972) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 9297969756748374245422) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1071957876786708536) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 107757508788260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 1153055658179723332) (lf 11208351879)) (node (lf 15772000427) (lf 8265060158517142978576) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 1958119) (lf 5460875831733246869512) (lf 1958119) (lf 1958119))) (node (node (lf 17043571204107) (lf 774711497837576227) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 7896125284738862252062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 1130504670935449612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986815033) (lf 1153055654153191432) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237015) (lf 1008906378532012067) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 7527055302971760164908) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 138001057775652) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 1107963581578280974) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 7379409277394614468624) (lf 1368227) (lf 1368227)) (node (lf 864796144030826654) (lf 9298059828740921819182) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986864231) (lf 1130534361507938372) (lf 7986864231) (lf 7986864231)) (node (lf 3342661) (lf 1108015258624950308) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 1153049059096592422) (lf 548875)) (node (lf 100617059360903) (lf 7084324422609508073488) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 7896071253637961613364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 138004279394392) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110510650499205) (lf 810737552788455440) (lf 1108015258624950360) (lf 110510650499205)) (node (lf 1062952877763674252) (lf 6641602572536254922782) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 8265105227498765598796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 74772696563720) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745353871) (lf 900814494413422636) (lf 11745353871) (lf 11745353871)) (node (lf 1098979476296319124) (lf 6715398561528040243240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 882790748645785614) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719069) (lf 7231952416195958210572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7896026205551422750854) (lf 1135012667535679552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 7379562415175108132908) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 1130504672680280102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 1153055654958497812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3178857) (lf 1044936275599753272) (lf 872488965)) (node (lf 31338833174537) (lf 6715425569931664982032) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892553) (lf 9298122882434240004148) (lf 1892553) (lf 1892553)) (node (lf 68726792478797) (lf 1130538761970434152) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 963859940119330832) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 8264925058224903012382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513254010118275088) (lf 1130494775062216712) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664330421) (lf 828737104132898824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731956873) (lf 864786796906020910) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 7822239234749645635624) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810635) (lf 747682760227078164) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 1044912086343942156) (lf 3162371) (lf 3162371))) (node (node (lf 156136825323532) (lf 1008918477656555596) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389107765) (lf 8265096202707324796972) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 140748629696550) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 1044926379994693668) (lf 3244337) (lf 3244337)))) (node (node (node (lf 882786900221427845) (lf 3391859) (lf 1107993268392165444) (lf 882786900221427845)) (node (lf 128105521160329) (lf 7527136352371890192400) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 8265096208204882935862) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 140754334695542) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 900809546275553310) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369119578441187344) (lf 9297978755151535980574) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327403610133) (lf 1130537656016338952) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1098953083654373384) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941829) (lf 963869287243235380) (lf 3556941829) (lf 3556941829)) (node (lf 31339772813353) (lf 8265060171711282511912) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 140754333892628) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 8560117990604973473806) (lf 3227913) (lf 3227913))) (node (node (lf 1581215) (lf 1135024762163740707) (lf 1581215) (lf 1581215)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1130538758749208632) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 127550328799268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3408255) (lf 135247849783376) (lf 1368199)) (node (lf 8633859947400709554314) (lf 9298113855443775946768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 9298113881832055013440) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 6789041405042750504968) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 810740302842593320) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 8265096195010743402526) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 137998105182220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852466233) (lf 639588118269378572) (lf 7852466233) (lf 7852466233))) (node (node (lf 10256777044238822162438) (lf 900825483422728227) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526453) (lf 9297942734051098345516) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 16844980260) (lf 6510338135) (lf 6510338135)) (node (lf 3227927) (lf 1153052356020912142) (lf 3227927) (lf 3227927))) (node (node (lf 88253503491431971867082756) (lf 8264852992934283558928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575609) (lf 7896161322331974303790) (lf 12953575609) (lf 12953575609)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 828753596807315494) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 882806687403638840) (lf 1106053)) (node (lf 8486322024707362447522) (lf 7895981161854204739600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 7822320306140008218676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449976939) (lf 138004682096728) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342585993) (lf 819734301515366416) (lf 9003074085033454960744) (lf 11342585993)) (node (lf 3154468879) (lf 7527046288075924013086) (lf 3154468879) (lf 3154468879)) (node (lf 8707854107422429315212) (lf 9298122900026426048596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1107960283042971656) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 954857684640227372) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 7822203205952626606120) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 85221681332238) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131196) (lf 9002839847275296391180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237129) (lf 954873077803057219) (lf 1237129) (lf 1237129)) (node (lf 2056371) (lf 8265006130714777223212) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 137999850012710) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 828744800177422358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1107986671322464312) (lf 1409392645)) (node (lf 2751766537) (lf 7822230214356251344912) (lf 2751766537) (lf 2751766537)) (node (lf 1892567) (lf 7822284278442500816950) (lf 1892567) (lf 1892567)) (node (lf 13429788191944845393964) (lf 1099008061853302892) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1140957195) (lf 1008885487811190800) (lf 1140957195) (lf 1140957195)) (node (lf 8781505959233624260750) (lf 7379508364282998194206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130511267736879112) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 1153022668803866632) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 7527136365566029725736) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 1130511268542185492) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 140746884317196) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 101165472284728) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 1107976775717404708) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 1071964470836396100) (lf 2617319431)) (node (lf 1044936279962468488) (lf 9298023783451228373008) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012101) (lf 9298167919530025418806) (lf 15638012101) (lf 15638012101)) (node (lf 139104127393965) (lf 7231754255613330292744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 954852741804097566) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 7896071241543333707806) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 698136016963354636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259766) (lf 1062924286098604040) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12147925139) (lf 1008905279020490804) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 9298113868637915480104) (lf 3825655849) (lf 3825655849)) (node (lf 761941) (lf 1044920335768289302) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 78071231807502) (lf 3195149) (lf 3195149))) (node (node (lf 1843393) (lf 1135030262339436640) (lf 1843393) (lf 1843393)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 138001863278660) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 135247849717796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 98966985793588) (lf 1108013059601662032) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 6346436652957855711262) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919785) (lf 8559928836122088685576) (lf 17248919785) (lf 17248919785))) (node (node (lf 96216999387275) (lf 963862690173468712) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 9298167906335885885470) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856315822162) (lf 1130531059214909452) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1693418338057388088) (lf 666609716033650700) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14429642899) (lf 918839888039215168) (lf 14429642899) (lf 14429642899)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 138004279394340) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 747678907372978196) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 6641584550441164013584) (lf 1368103) (lf 1368103)) (node (lf 17248559293) (lf 9298122879135705120814) (lf 17248559293) (lf 17248559293)) (node (lf 1958119) (lf 16845045840) (lf 1958119) (lf 1958119)) (node (lf 3375445) (lf 1153022670817132582) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 1044926379995037734) (lf 90117)) (node (lf 88859811120682653817520134) (lf 7822176171160722800656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 7822239241346715402292) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 130852286480464) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152083120300036) (lf 756694357259911184) (lf 140753863868496) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 7379454321087469649950) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 9298113886230101524552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17181802728) (lf 666607517010395144) (lf 17181802728) (lf 17181802728))) (node (node (lf 11745239183) (lf 810742501865848876) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 7379472340983537303592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577716439) (lf 1098963530625744908) (lf 16577716439) (lf 16577716439)) (node (lf 2072701) (lf 76971182948364) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 7084369473998944649260) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 134150821412900) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 81369766690836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204359) (lf 3514795) (lf 9076680890955053170744) (lf 1204359)) (node (lf 2751782949) (lf 7084333429808762830864) (lf 2751782949) (lf 2751782949)) (node (lf 125908377182341) (lf 7896125296833490157620) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726091) (lf 17181925464) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 900799095143686160) (lf 9076870070726705397868) (lf 1138699)) (node (lf 7449468943) (lf 6641611579735509680158) (lf 7449468943) (lf 7449468943)) (node (lf 1826959) (lf 698136016694919176) (lf 1826959) (lf 1826959)) (node (lf 7852433461) (lf 747672310840082440) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140957193) (lf 1008900880973979692) (lf 1140957193) (lf 1140957193)) (node (lf 65424633258007) (lf 7084360464600666636328) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 210014640521278) (lf 8560172032700990390284) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12416360585) (lf 1008916274136809539) (lf 12416360585) (lf 12416360585)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427)) (node (lf 3326247) (lf 1098960780235833366) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 9076861034940148318264) (lf 4630814725)) (node (lf 3825541129) (lf 7379517363785671557136) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874309) (lf 7896107283534492270646) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 1099009161364930670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154452497) (lf 9297969747952281223198) (lf 3154452497) (lf 3154452497)) (node (lf 16309215443) (lf 1044920334828765192) (lf 16309215443) (lf 16309215443)) (node (lf 974963) (lf 9002893888271801679880) (lf 974963) (lf 974963))) (node (node (lf 14161191059) (lf 864790088797028387) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 7527172394363048755240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1062934734143586324) (lf 1728667) (lf 1728667)) (node (lf 3416479) (lf 747675606019506190) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777367054) (lf 1008922875703066708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980091053) (lf 7822230230848925761582) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1130531062167699512) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 1062950674377408548) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 9298059812248247402512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9298059838636526469184) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 9002641686692668473352) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 918828891447050372) (lf 1008893184392585246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 8265042151815214858270) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 747682759690207244) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986913369) (lf 9003056017858387312648) (lf 7986913369) (lf 7986913369))) (node (node (lf 14295670933) (lf 954863187500105782) (lf 14295670933) (lf 14295670933)) (node (lf 106115288719541) (lf 6715398563727063498796) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 91269867290660) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 140747018469390) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 6641539514444890226704) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1062957274601717828) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 1099005860212703268) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 1071947978161979430) (lf 548871)) (node (lf 127005338443943) (lf 6420241635954756255760) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943860034904130) (lf 7379562419573154644020) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257833) (lf 17181139024) (lf 15638257833) (lf 15638257833))) (node (node (lf 13490004103) (lf 774698305241579536) (lf 1108013059601662040) (lf 13490004103)) (node (lf 129754989961386) (lf 8264898036627138740254) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306960629957) (lf 7896161338824648720460) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 828737101985251336) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 96217938911367) (lf 96217938911367)) (node (lf 846777897163571348) (lf 8264916056523206393896) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287348821) (lf 85221680906254) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585126035516) (lf 1107962482066227212) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118208171532423) (lf 1008911876090257472) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 7896026213243641315372) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 17181138980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 1098959680724205588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3228003) (lf 1062950674377605176) (lf 1335443)) (node (lf 3825541159) (lf 7895990169053459496976) (lf 3825541159) (lf 3825541159)) (node (lf 1026937276696404100) (lf 8265096207105371308084) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15772246187) (lf 1130534363923857512) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 954852740864573456) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 7527055295275178770462) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 85221278253064) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706483601589) (lf 1153012773199069192) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10035389073414974177288) (lf 819750793317302307) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104703966975552176150) (lf 9297969753449839362088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154291384394) (lf 140747891392526) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 17249050817) (lf 1098955282677628940) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269907) (lf 963882481382768716) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 8265060173910305767468) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1098969578946330662) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 828753594659684388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 1044942872669454404) (lf 10000375941)) (node (lf 101716168335497) (lf 8264961079325340647440) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 7896125297933001785398) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 140753864188020) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 819744752982736926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362444817) (lf 7822239229252087496734) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 1071941932593037320) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1044909887320621064) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 900818886352986164) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9298059825442386935848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130537656821645332) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 7231952417295469838350) (lf 3383707) (lf 3383707))) (node (node (lf 14966579343) (lf 1135023662652096579) (lf 14966579343) (lf 14966579343)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 1130534360702631992) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 107758045659172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3539325) (lf 127550328864848) (lf 1171591)) (node (lf 11745452171) (lf 9298077826646756917264) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 9298077853035035983936) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 5534662808028219293704) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603766799) (lf 774711505823563816) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 882790748511567884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986683961) (lf 1153056753664835592) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238650327059) (lf 1008906383028650038) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 7822203208151649861676) (lf 12953526455) (lf 12953526455)) (node (lf 16980353229) (lf 107762541953060) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 140747018534926) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 7526983229984559317008) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 7822338317239982850094) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1098986071620747332) (lf 7449927719) (lf 7449927719)) (node (lf 3375433) (lf 140753863868452) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 9076861025044543668262) (lf 286739)) (node (lf 127005875364007) (lf 7379472327789397770256) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638012073) (lf 129752774836312) (lf 15638012073) (lf 15638012073))) (node (node (lf 11342520453) (lf 810727102260609040) (lf 1108019656671527000) (lf 11342520453)) (node (lf 129754989961356) (lf 6715389548831227346974) (lf 129754989961356) (lf 129754989961356)) (node (lf 990904631520952460) (lf 9298122895628379537484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 1044909887320260616) (lf 16577880243) (lf 16577880243))) (node (node (lf 6420178585566483398790) (lf 900814488306475052) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675319574676) (lf 7084333443002902364200) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288983) (lf 1130511268139532302) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719037) (lf 828739302619283468) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237141) (lf 918844286085726280) (lf 1237141) (lf 1237141)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098192) (lf 882796796832153638) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260709) (lf 828744798566645782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1062950674377670712) (lf 1409359877)) (node (lf 57728185999399) (lf 7084360451406527102992) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646727) (lf 9298167918430513791028) (lf 1646727) (lf 1646727)) (node (lf 68726792429613) (lf 140754334580840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 963849490866397200) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 9297942726354516951070) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791060496) (lf 828747552714588168) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 134705544077493) (lf 8560117987306438590472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731940489) (lf 900815593925050414) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 7896026211044618059816) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 828747553519894548) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1062926485121859596) (lf 3187075) (lf 3187075))) (node (node (lf 156136825651220) (lf 1008918473160097859) (lf 156136825651220) (lf 156136825651220)) (node (lf 499757) (lf 9298113870836938735660) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 1062940778772611108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3252619) (lf 140750642348100) (lf 1105927)) (node (lf 101166412513416) (lf 7822284257551779889168) (lf 101166412513416) (lf 101166412513416)) (node (lf 57730333745161) (lf 9298113876334496874550) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590605) (lf 5239505895649074839560) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 900806791725080606) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474180055056) (lf 7379562407478526738462) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327135043605) (lf 1107970729612066824) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 1107960283043332104) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704425477) (lf 963869282075697204) (lf 5704425477) (lf 5704425477)) (node (lf 3825655861) (lf 9298077839840896450600) (lf 3825655861) (lf 3825655861)) (node (lf 794717) (lf 85222217777174) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 9076626824669780443150) (lf 3260681) (lf 3260681))) (node (node (lf 1843359) (lf 1135024764781297750) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 8264961095818015064110) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 140749837656120) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 129749620490276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3441023) (lf 17180590160) (lf 1122313)) (node (lf 1417261) (lf 8265105194513416765456) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 7231763262812585050120) (lf 16040960233) (lf 16040960233))) (node (node (lf 9961448974183116652550) (lf 819747502097350696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987412501) (lf 9298113863140357341214) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 85221547114508) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 639588118806249484) (lf 7047159865) (lf 7047159865))) (node (node (lf 10256777044239291965446) (lf 900825489529700416) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416622761) (lf 6715425585324827770924) (lf 12416622761) (lf 12416622761)) (node (lf 794719) (lf 10402594852) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 1153055654555844622) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 9297870661063897497616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 8265096203806836424750) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908967) (lf 140750642962500) (lf 1908967) (lf 1908967)) (node (lf 3178833) (lf 8560118003799113007142) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 882806687940509752) (lf 1138821)) (node (lf 8486285992611741450374) (lf 8264916043329066860560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 7896107282434980642868) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742763) (lf 134150821412952) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490069641) (lf 864770297587589136) (lf 9076861061328427384936) (lf 13490069641)) (node (lf 7449468971) (lf 7822194193255813709854) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097415308) (lf 9298167936022699835476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566579) (lf 140746615455752) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361898509) (lf 963864889196724268) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508531) (lf 7895990182247599030312) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 137998239465486) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 9076626823570268815372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1515671) (lf 963880282359513160) (lf 1515671) (lf 1515671)) (node (lf 1400987) (lf 9298023798844391161900) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 91269867700262) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 828744800714293270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 140749837107256) (lf 2483134469)) (node (lf 7046766629) (lf 7896017190651223769104) (lf 7046766629) (lf 7046766629)) (node (lf 1761415) (lf 7896071254737473241142) (lf 1761415) (lf 1761415)) (node (lf 16980484331) (lf 1130537662727225452) (lf 16980484331) (lf 16980484331))) (node (node (lf 3020005387) (lf 1134986279256350736) (lf 3020005387) (lf 3020005387)) (node (lf 3154485289) (lf 7527082316872943042590) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 85221278613512) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 882780299124572168) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3422724115) (lf 1008901980485607470) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 85222083919892) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 9003056020057410568204) (lf 3260675) (lf 3260675))) (node (node (lf 1288063580368977934) (lf 963886874261880867) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 138001057972280) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 140748628738084) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1098986069003272260) (lf 1543626759)) (node (lf 1044936279962468488) (lf 7527172381168909221904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490495625) (lf 7527172407557188288576) (lf 13490495625) (lf 13490495625)) (node (lf 9298226494919463764140) (lf 630578719991365640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774698310208405636) (lf 954849988058832926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 8265006123018195828766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 698139315498287116) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 1098953083654438920) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14295408787) (lf 1135006073083625524) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542185) (lf 8265105207707556298792) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 1044913185855504398) (lf 3244301) (lf 3244301))) (node (node (lf 15101075601) (lf 1135030259721961539) (lf 15101075601) (lf 15101075601)) (node (lf 516127) (lf 7896071250339426730030) (lf 516127) (lf 516127)) (node (lf 15906676933) (lf 107762542116932) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 17180524580) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 105564055560256) (lf 1099008059235991632) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 6420223629252828135454) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 7896125307828606435400) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753462198504) (lf 8707502788712033533960) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9731956875) (lf 1008898686447255592) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 6420241649148895789096) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1062934733606715404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693417238545760312) (lf 6789077436038792790028) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12282224791) (lf 918839882200670272) (lf 12282224791) (lf 12282224791)) (node (lf 499763) (lf 7822230229749414133804) (lf 499763) (lf 499763)) (node (lf 778271) (lf 129752774836260) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 7231952420594004721684) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 6715371526736136437776) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 9298167915131978907694) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 127553751547984) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 882796791798988838) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 1062940778772955174) (lf 155653)) (node (lf 88859811120685952352403462) (lf 7895963147455695224848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 138004682096720) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731907719) (lf 756683906732064784) (lf 140753998102608) (lf 9731907719)) (node (lf 90673421238057828838834188) (lf 7527028273677414498334) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 8265105225299742343240) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990771) (lf 9076464691784659927048) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 810742495423397932) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 7527046293573482151976) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967038103) (lf 1130537656284774412) (lf 14967038103) (lf 14967038103)) (node (lf 1711436585663037532) (lf 76971719819276) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118208171532435) (lf 963875879145463872) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7379517379178834346028) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 138005084799012) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 1062930883168305172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335431) (lf 3539297) (lf 1153029269094957112) (lf 1335431)) (node (lf 31338833174565) (lf 7379481334988652527632) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276964864197) (lf 8265060178308352278580) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906726059) (lf 1062977065811017832) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 918813493921341456) (lf 9076897092324469669996) (lf 1006739467)) (node (lf 61026049810471) (lf 6715398556030482104350) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958031) (lf 1130481580922486792) (lf 1958031) (lf 1958031)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361882121) (lf 1135001675037114412) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 7379508369780556333096) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 210014103650366) (lf 76971720179724) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1515657) (lf 1135017068199903304) (lf 1515657) (lf 1515657)) (node (lf 4362575925) (lf 9298059827641410191404) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 1130533259983028262) (lf 843843) (lf 843843)) (node (lf 3244331) (lf 1107967979624792086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9076897063737167347768) (lf 9463472261)) (node (lf 7046897705) (lf 7527091316375616405520) (lf 7046897705) (lf 7046897705)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3020005381) (lf 783715955963707422) (lf 3020005381) (lf 3020005381)) (node (lf 4362461201) (lf 7084369466302363254814) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 9076680864566774104072) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7822320299542938452008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 1071941933398343700) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 78070694576142) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777367054) (lf 1008922871206674499) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135012671898681516) (lf 7896017207143898185774) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047258149) (lf 1062950677531951160) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 1107986671322202148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 3441021) (lf 9076861041537218084932) (lf 1122439)) (node (lf 11745468587) (lf 7822338300747308433424) (lf 11745468587) (lf 11745468587)) (node (lf 12175328511995280900106) (lf 7822338327135587500096) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1958123) (lf 9076428662987640897544) (lf 1958123) (lf 1958123))) (node (node (lf 918828891648401540) (lf 1134996726899245086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308953267) (lf 9298059819944828796958) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 1130494775330652172) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 1153049057083326472) (lf 7986913337) (lf 7986913337))) (node (node (lf 117110136283269) (lf 963870386754863158) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 7084333445201925619756) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980386013) (lf 137999849668644) (lf 16980386013) (lf 16980386013)) (node (lf 3178773) (lf 1044913185855569934) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 6715326490739862650896) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 7896107279136445759534) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 1108013059601661988) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 1098969576328855590) (lf 155659)) (node (lf 100616656707719) (lf 6641602564839673528336) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926090784102505085681668) (lf 7527136372163099492404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 17181925456) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731907717) (lf 783715955024183312) (lf 140753058463832) (lf 9731907717)) (node (lf 129753983303820) (lf 9297915704756752678942) (lf 129753983303820) (lf 129753983303820)) (node (lf 121509793800333) (lf 8265096220299510841420) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 882780298319003656) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671480967) (lf 864785690951942188) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675520925874) (lf 9297933724652820332584) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106603593) (lf 137998239039502) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088509751603462204) (lf 140746883891212) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118209782210711) (lf 1135012667535654947) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 8264961094718503436332) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 17181925412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 140747421188116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 729663413244969092) (lf 3260771) (lf 1098979471933440056) (lf 729663413244969092)) (node (lf 2751782921) (lf 8264925050528321617936) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276964839556) (lf 9298113875234985246772) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 954842291477438480) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 7822203200455068467230) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 137997836386312) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461525) (lf 7231952413996934955016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724190736521) (lf 819750800632234030) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 7379517376979811090472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 85222083559444) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 1107962482066587660) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269899) (lf 963882476215304259) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 9298077842039919706156) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1130537658029604902) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 91264834125860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 1062957271447371844) (lf 13221601413)) (node (lf 128105521160359) (lf 9297978747454954586128) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 8265060179407863906358) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484301) (lf 140754334679156) (lf 16980484301) (lf 16980484301))) (node (node (lf 95117487743115) (lf 864780749256523806) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362412049) (lf 7896026205547059920926) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610181) (lf 1130534357481406472) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896983) (lf 1062924286098538504) (lf 7986896983) (lf 7986896983))) (node (node (lf 3556941843) (lf 918833285130903604) (lf 3556941843) (lf 3556941843)) (node (lf 1515577) (lf 7822338313941447966760) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1107970730417373204) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 828740402130911246) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 1008923975214694486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 7527091332868290822190) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1098979474550980664) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 1044942872669356068) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 129749620555856) (lf 11208417415)) (node (lf 15772016811) (lf 7896161305839299887120) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 7896161332227578953792) (lf 1925323) (lf 1925323)) (node (lf 1958063) (lf 639585916293333000) (lf 1958063) (lf 1958063))) (node (node (lf 25840603750411) (lf 774711499381112872) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 1130511268005314572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852597337) (lf 6789041407241773760524) (lf 7852597337) (lf 7852597337))) (node (node (lf 47830836371475) (lf 1008906378532118582) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639145) (lf 7895990184446622285868) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232471756) (lf 138001863180324) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162391) (lf 9076842997451894620174) (lf 3162391) (lf 3162391))) (node (node (lf 1466531) (lf 7822131135164449013776) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 7896125293534955274286) (lf 4362592313) (lf 4362592313)) (node (lf 7986798631) (lf 1130537660042870852) (lf 7986798631) (lf 7986798631)) (node (lf 3293515) (lf 7231952430489609371686) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 1153052357631524902) (lf 548883)) (node (lf 127005875298439) (lf 7527046280379342618640) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747322053) (lf 9298023803242437673012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 138004547862616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490004101) (lf 819734300642795536) (lf 140753863868504) (lf 13490004101)) (node (lf 1433647) (lf 7084324430306089467934) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 9298167931624653324364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16309182643) (lf 1062924286098178056) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 918828892922937388) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925844) (lf 7379481348182792060968) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5973401673) (lf 85221681266702) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653533) (lf 828739303156154380) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659209) (lf 918844280247222339) (lf 10134659209) (lf 10134659209)) (node (lf 1466539) (lf 7822284272944942678060) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 1130511269750145062) (lf 17248821471) (lf 17248821471)) (node (lf 3309861) (lf 82468741087254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 1071957873766629432) (lf 2483101701)) (node (lf 57727112241161) (lf 7379508356586416799760) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909065) (lf 7379562420672666271798) (lf 15503909065) (lf 15503909065)) (node (lf 68726792233005) (lf 1071986464089030764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7453250302387237781643) (lf 1008885487810928656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 6715425577628246376478) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791027728) (lf 1130504670667014152) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1135041812513980628) (lf 8707691939896383438856) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 79724123619464) (lf 918829992434565166) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 8264961092519480180776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1130504671472320532) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 1098955282677694476) (lf 3195139) (lf 3195139))) (node (node (lf 156136825651212) (lf 1135019264605519907) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389107757) (lf 8265105209906579554348) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 882806692436803640) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 1071947978161569828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1044942872669519940) (lf 1006706695)) (node (lf 127555698237606) (lf 7896071233846752313360) (lf 127555698237606) (lf 127555698237606)) (node (lf 12101532535098593321028) (lf 8265105215404137693238) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 139104127590573) (lf 5460866824533992112136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787525) (lf 918823944785068062) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474045837328) (lf 7527136360068471586846) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 102762974726248130400632900) (lf 140747891343368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 140746615816200) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5704687637) (lf 1008905279020367907) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558569) (lf 7896161319033439420456) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 882790749182656534) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1153022669206519822) (lf 3293449) (lf 3293449))) (node (node (lf 1581201) (lf 1135024762163740739) (lf 1581201) (lf 1581201)) (node (lf 516151) (lf 7379562416274619760686) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 140754334187576) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 130849266335780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 1062977062656868432) (lf 22541129293831)) (node (lf 3020251173) (lf 9298122862643030704144) (lf 3020251173) (lf 3020251173)) (node (lf 59928551710733) (lf 9298122889031309770816) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936173) (lf 639585919246123016) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961448981879765196810) (lf 864783498371137576) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339638464533) (lf 8265105202209998159902) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 137998105247756) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862825528) (lf 8559928838321111941132) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10671546515) (lf 900825483422752832) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 7084360466799689891884) (lf 12953526441) (lf 12953526441)) (node (lf 6510338079) (lf 16845045796) (lf 6510338079) (lf 6510338079)) (node (lf 3293463) (lf 675621313334919188) (lf 3293463) (lf 3293463))) (node (node (lf 88255274414891845003001860) (lf 6346436645261274316816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559295) (lf 9298113871936450363438) (lf 17248559295) (lf 17248559295)) (node (lf 15638257831) (lf 140754334285892) (lf 15638257831) (lf 15638257831)) (node (lf 3211601) (lf 8707691956389057855526) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8707746009480191049784) (lf 1204357)) (node (lf 8486322021408760414342) (lf 9297933711458680799248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960523) (lf 138005084799064) (lf 7449960523) (lf 7449960523))) (node (node (lf 110512261177481) (lf 864780748316999696) (lf 9076897090125446414440) (lf 110512261177481)) (node (lf 3154436111) (lf 7895981169550786134046) (lf 3154436111) (lf 3154436111)) (node (lf 1958091) (lf 9298167937122211463254) (lf 1958091) (lf 1958091)) (node (lf 8389566565) (lf 6789149491433807593480) (lf 8389566565) (lf 8389566565))) (node (node (lf 1140973577) (lf 963864884029186092) (lf 1140973577) (lf 1140973577)) (node (lf 31339772698647) (lf 8264925063722461151272) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 1044920335231418382) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 1153022669072302092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416376969) (lf 963880277192015939) (lf 12416376969) (lf 12416376969)) (node (lf 2056363) (lf 7527172396562072010796) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 137999850078246) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 882787995705966614) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 9003056044246666379320) (lf 4630618117)) (node (lf 31338833158153) (lf 8264952072126085890064) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200129670) (lf 8265006136212335362102) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906726093) (lf 1108015261108060268) (lf 15906726093) (lf 15906726093))) (node (node (lf 5167489035) (lf 1134996725959720976) (lf 5167489035) (lf 5167489035)) (node (lf 4362461229) (lf 7822230222052832739358) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 137997836746760) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 882780299661443080) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 1135002774548742190) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 7896071247040891846696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 85222083985428) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 9076842996352382992396) (lf 3318163) (lf 3318163))) (node (node (lf 1288081172555022350) (lf 963886879429279828) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 16980123837) (lf 7084360467899201519662) (lf 16980123837) (lf 16980123837)) (node (lf 1089999768121016482) (lf 101165472350264) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3424565) (lf 882806686598234148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 140750642413636) (lf 2617368583)) (node (lf 127555698237576) (lf 7822320286348798918672) (lf 127555698237576) (lf 127555698237576)) (node (lf 15638012041) (lf 7822320312737077985344) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 630578720528236552) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 963859941058854942) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 698140415009931276) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 1107960283043397640) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283283) (lf 864791188308672547) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 9298122875837170237480) (lf 4362543157) (lf 4362543157)) (node (lf 761933) (lf 1062934734277804054) (lf 761933) (lf 761933)) (node (lf 3162383) (lf 1071934784022380558) (lf 3162383) (lf 3162383))) (node (node (lf 123158188507280) (lf 6198817656675055681552) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 138001863344196) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 127550328864804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 734173610343907344) (lf 1108015258624950352) (lf 79791760605864921497911300)) (node (lf 3020201997) (lf 6641584558137745408030) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 15973843176) (lf 8781289765007005958152) (lf 15973843176) (lf 15973843176))) (node (node (lf 96216999387271) (lf 1008898681950724136) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 6641602578033813061672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672278) (lf 1130533258238197772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072827) (lf 675616915288408076) (lf 2072827) (lf 2072827))) (node (node (lf 14429708439) (lf 954868685058244672) (lf 14429708439) (lf 14429708439)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 138004547862564) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 828743700665794580) (lf 3473693) (lf 3473693))) (node (node (lf 30239724199943) (lf 7084306408210998558736) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 7084369478396991160372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2023655) (lf 138004279394384) (lf 2023655) (lf 2023655)) (node (lf 3424597) (lf 882796792335859750) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 1071947978161913894) (lf 90119)) (node (lf 100617059377319) (lf 8264898028930557345808) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 8264961099116549947444) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 138005084799056) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499207) (lf 774698303698001936) (lf 1062977062656868440) (lf 110510650499207)) (node (lf 130304812884109) (lf 7822176178857304195102) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 9298122893429356281928) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 675614716265152520) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 819749701120606252) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 7822194198753371848744) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650839) (lf 1107970729880502284) (lf 16577650839) (lf 16577650839)) (node (lf 1711436585663037500) (lf 1062926485121433612) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782145171) (lf 1008911876090232867) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 7527091331768779194412) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 135250333057060) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 1098959680724140052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204363) (lf 3162467) (lf 101160975990840) (lf 1204363)) (node (lf 22542605918217) (lf 7527055287578597376016) (lf 22542605918217) (lf 22542605918217)) (node (lf 954875284611965060) (lf 9298077846437966217268) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040943819) (lf 1130533264412213352) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 918823943845543952) (lf 1153056760375722092) (lf 2885804043)) (node (lf 61026049810447) (lf 7084333437505344225310) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783528078) (lf 698139315229851656) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104664576213) (lf 8707610875103090622472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435957261) (lf 810743593928343587) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 7822230227550390878248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1098963530759962638) (lf 778323) (lf 778323)) (node (lf 1720439936224313406) (lf 1044912086343876620) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101165137297544) (lf 1135017065582231619) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575917) (lf 7822338316140471222316) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 9076861016248450646038) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 1153055657374416952) (lf 10000343173)) (node (lf 7046766601) (lf 7822239221555506102288) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 9298059833138968330294) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484325) (lf 1108016360619688046) (lf 16980484325) (lf 16980484325))) (node (node (lf 5167489029) (lf 810737553727979550) (lf 5167489029) (lf 5167489029)) (node (lf 4362444841) (lf 7379517371482252951582) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 1062934733338279944) (lf 16309182611) (lf 16309182611)) (node (lf 974935) (lf 1153029265873731592) (lf 974935) (lf 974935))) (node (node (lf 14161436819) (lf 900818886352863267) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 7896107275837910876200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 1130534358286712852) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 747675608838094862) (lf 3514795) (lf 3514795))) (node (node (lf 10671546511) (lf 1135023662652096547) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1130533261190987832) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 140749836845092) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 1153051260133146692) (lf 10134610055)) (node (lf 11611234443) (lf 7896125277042280857616) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 7896125303430559924288) (lf 1679563) (lf 1679563)) (node (lf 16040943791) (lf 1152998479547695112) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7822338308443889827870) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 828747552983023628) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986815065) (lf 9076861008551869251592) (lf 7986815065) (lf 7986815065))) (node (node (lf 954862087049461892) (lf 963870381587324982) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 7379481350381815316524) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 101165472088100) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 1098956382189322254) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265042160611307880494) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 1071964473856475204) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 140753058463780) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 9076843010646034153510) (lf 286731)) (node (lf 127005875314855) (lf 6715389541134645952528) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 127553751547992) (lf 15638241449) (lf 15638241449))) (node (node (lf 92918464454789) (lf 783705504496336912) (lf 1099008059235991640) (lf 92918464454789)) (node (lf 1062952877763674252) (lf 6420241643651337650206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 9298113888429124780108) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 74772159692808) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 900814488306286627) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 6641611585233067819048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 747682759824424974) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 747674509326467084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145159) (lf 1135012670153392192) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 9297978762848117375020) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 828753601303609382) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 9076861015148939018260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1107986671322398776) (lf 1089541)) (node (lf 7046766631) (lf 9297942718657935556624) (lf 7046766631) (lf 7046766631)) (node (lf 1761481) (lf 8265105214304626065460) (lf 1761481) (lf 1761481)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 963849490866135056) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 7895990176750040891422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 747682759421771784) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461493) (lf 828737103596027912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 864786790262095907) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 7527091329569755938856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 137998641692692) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 140746884251660) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 156134677839884) (lf 1008918473160097827) (lf 156134677839884) (lf 156134677839884)) (node (lf 499765) (lf 7896161321232462676012) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1107976778201088038) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 91265370996772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1098986069003206724) (lf 13221666949)) (node (lf 128104447402121) (lf 7379562399781945344016) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852041) (lf 9298077847537477845046) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484269) (lf 140753998405750) (lf 16980484269) (lf 16980484269))) (node (node (lf 112709673787531) (lf 864777994370547742) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908652483279650832) (lf 8264961087021922041886) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1071931485487497224) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704425491) (lf 954862087988478004) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558581) (lf 7896125290236420390952) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 140747891441684) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 828740402667782158) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 1008923970718318659) (lf 1302673) (lf 1302673)) (node (lf 532543) (lf 7822239238048180518958) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 5906235428) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3383707) (lf 134148203937872) (lf 1237127)) (node (lf 15771984011) (lf 8265096187314162008080) (lf 15771984011) (lf 15771984011)) (node (lf 1663115) (lf 8265096213702441074752) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 6124958618387998687240) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603750407) (lf 783718705078321192) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579221) (lf 7896161313535881281566) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 85221547048972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 7231763265011608305676) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447049751) (lf 1135007172595253302) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 8264925065921484406828) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 10402529316) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 9076861011850404134926) (lf 3211543) (lf 3211543))) (node (node (lf 29140078370853) (lf 7895918111459421437968) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 8265060175009817395246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 1107993270875504708) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 828753596270444582) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1153055656166457382) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 7822194185559232315408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 7527172400960118521908) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925227) (lf 130852286480472) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111941) (lf 819744752043212816) (lf 140753998102616) (lf 110512261111941)) (node (lf 3154468903) (lf 7379472335485979164702) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097464460) (lf 8265105231896812109908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 1098953083654012936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7527055300772736909352) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 137998239399950) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513900345131228) (lf 8707691942095406694412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416376981) (lf 954873083104755784) (lf 12416376981) (lf 12416376981)) (node (lf 1466523) (lf 7896071249239915102252) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 91269867634726) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 7231952421693516349462) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 1098979471933505592) (lf 4630585349)) (node (lf 3825541157) (lf 7527082309176361648144) (lf 3825541157) (lf 3825541157)) (node (lf 14430052487) (lf 7527136373262611120182) (lf 14430052487) (lf 14430052487)) (node (lf 13429720636300764741676) (lf 1130534364192292972) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 7084360459103108497438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396644407632368042000) (lf 882790748243132424) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1135041812513980596) (lf 9076626821371245559816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 1008901980485435427) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9297978760649094119464) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 882790749048438804) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 1107962482066653196) (lf 3219847) (lf 3219847))) (node (node (lf 1279072875734794252) (lf 1135019267223158860) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1024061) (lf 9298122878036193493036) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 1130511270958104632) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 1098969576328445988) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1062957271447437380) (lf 1543577607)) (node (lf 127554691580040) (lf 8265006115321614434320) (lf 127554691580040) (lf 127554691580040)) (node (lf 12101460473106039078920) (lf 9298122883533751631926) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130307497500845) (lf 6789032397843495747592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552868493) (lf 918821190502998046) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 7822284265248361283614) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 140754333794312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 1044909887320686600) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182981059645083369476) (lf 1008905283517022260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543159) (lf 8265096200508301541416) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 85222218137622) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 882783597659455502) (lf 3326217) (lf 3326217))) (node (node (lf 1843345) (lf 1135030259721961507) (lf 1843345) (lf 1843345)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 107762542051396) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 134148203872292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 1099005860212703312) (lf 40134926016521)) (node (lf 3020251149) (lf 9298167898639304491024) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 9298167925027583557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936169) (lf 639585919782993928) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961448981879765196806) (lf 918826693899681832) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864357) (lf 9298122870339612098590) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1044920335097200652) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338862694456) (lf 1152999579327774732) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12282159251) (lf 918839882200645667) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992488) (lf 7379508371979579588652) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778327) (lf 127553751547940) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 81369229459476) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044026257412) (lf 6420223621556246741008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 8265105211006091182126) (lf 12953559225) (lf 12953559225)) (node (lf 16577847527) (lf 10402594896) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 9076626837863919976486) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8781532985775163473976) (lf 1335429)) (node (lf 8486322024707295297670) (lf 6641611572038928285712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 9298059832039456702516) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960491) (lf 135250333057112) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490266249) (lf 864770297789153296) (lf 1153055660595642472) (lf 13490266249)) (node (lf 7449468967) (lf 8264916051025648255006) (lf 7449468967) (lf 7449468967)) (node (lf 1663119) (lf 698134917183275016) (lf 1663119) (lf 1663119)) (node (lf 8389566549) (lf 7231871349203642138632) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898505) (lf 1008900880973791267) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508519) (lf 9297942731852075089960) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691792317210438565960) (lf 1130531059349127182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9335178535360133824700) (lf 882782498147827724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220745) (lf 1008916274136809507) (lf 1220745) (lf 1220745)) (node (lf 2056347) (lf 7822320301741961707564) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 82469278318614) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 9076843020541638803512) (lf 2483200005)) (node (lf 57728185999397) (lf 9297969740255699828752) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 9298023804341949300790) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 1130538762238869612) (lf 15906726061) (lf 15906726061))) (node (node (lf 3020038157) (lf 1134986279256612880) (lf 3020038157) (lf 3020038157)) (node (lf 3154485265) (lf 7896017198347805163550) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 85221278679048) (lf 16309199059) (lf 16309199059)) (node (lf 1135041811574325428) (lf 8560172030501967134728) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5570224147) (lf 1135002771931029550) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 8265006128515753967656) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1044920335634071572) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 9076861010750892507148) (lf 3326211) (lf 3326211))) (node (node (lf 1288081174635470870) (lf 963886874261880899) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12685058221) (lf 7379508373079091216430) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 138001058037816) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 101160438923300) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 1400875) (lf 7896107262643771342864) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 7896107289032050409536) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 8559919828922833928200) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046280383705464964) (lf 963857187447791646) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 7527172388865490616350) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 85221546688524) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805122822326) (lf 140746615881736) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12147925125) (lf 864791194952532022) (lf 12147925125) (lf 12147925125)) (node (lf 3825639465) (lf 9298167911833444024360) (lf 3825639465) (lf 3825639465)) (node (lf 1024093) (lf 1107970730551590934) (lf 1024093) (lf 1024093)) (node (lf 3244303) (lf 1098956382189256718) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 6346391609265000529936) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 9298023799943902789678) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611204) (lf 1044942876092203076) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178821) (lf 129749620555812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 711647910458277904) (lf 140753326932048) (lf 9740205152082650513412)) (node (lf 7315234853) (lf 6715371534432717832222) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 9298077857433082495048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17181819116) (lf 9076437670186895654920) (lf 17181819116) (lf 17181819116))) (node (node (lf 9731956871) (lf 1134999476013858856) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 6715389554328785485864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650899) (lf 1071941932861472780) (lf 16577650899) (lf 16577650899)) (node (lf 2056435) (lf 747674506507878412) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 954868679756505152) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 130852286480420) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 828743701202665492) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 7379454313390888255504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 129752774836304) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 8560172046994641551398) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p41712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc8a1824d1f2a087402b8317066e02047ec874d09ea216c3b68171027206847bb413f83d204fc19e911689c709b41d0433d9f9e17cc6b886eb0de23f647eb85d50d1643a42de826d08da18b219dd17b0fc10c2601b91dc854300dc20891dd09963f5c2ea86de827f0c5c7e781e90be61bac3788fdb1fb23f5c19f833b067a17543458f950b7a015c040874f0eae1d3442e87d110b620a43f0884d0eda04fc2d282a102e213cc8f9843d006e47c2150c68b1ae235bc09c8f7709c605cc27f85030a9218ac1d083090e261ada0b9c68b0dad04fe30b8fd91fae1a2c2ea8fdb0be635c46b786d709e613fc281817302e2004c09c813f027a3ddc27185490c4e3f5400a85a70d12214443188710cc60a842bd872289c7138c8fac7110d6947ce2f984f30a1e10f420891f188b23f228f7c1e30bda0c9410151ed8bea450a8f5cfd50cee3f6a8f4c29d0401479e09c8f76a3cb14e424851e3909a198a8f0c29f0401477e2db86b4a3bb0ffc2e684cd0821476e22d916aa3b312f428451d78d1617742de51d5899e10428e9c04b2321474601a80311e05473e40b8754a39b17f41a4c06508790d1e1a3838d0691472e022812d01bd47262ea8614a38f016c0528016a2b707848ad51c58d6a0b8435c51c38f3a4706429875ea37f08048ded18300fd46ee0f18139063a080c0b8879f062b21243b94311862a0e1418851b98ae60f6c8dbc723236b42e40df510780e2441a433c17d0b06142235fc6bf182a0ed45ba46bf87560e941d38b808d731afc2d686b88f57219c42787aaa3671a843518c70a363052401651af89ba15228d6c0ab01b546ae34586b6a3531a2c2ee86b6843f0f941f3821ea34f0f8c1a051a38b7600b2814d1a32052469c8355029a34640a28d3c6f120ed46963e8883683e7078401d828303e5468e8d1906f0dde409a8d1c6f30dda40b28d0c68b21d1467e055811281bf02ac06f519d8dfa1cba36fc68b0d751b6e36d85b30dbd466e0f485ff043d46661ef911ca32f21dc3e7c3810fba1f3a194c329232b21cc3e2c8570f89464e145829304ce03728c8c0ab01b9463e0d680dca31b12fc34b518b83d6099c0165093863e080a822c0250b7940e682286ef0dda40e2822d0450de6424a8c4c2dd0741461e37286e3206146160f485fb0b79460e3ed874ca30301848ac4e65824e04a4732517fa2fe28fc34f8a38a2ff1a843518a70a2fb01f43c7c78f22f721743a747b190a61ec28bcc607040245de3ed8830a2eb216c3d6517390b61d32436c86d10de1fe28b8c265055d352e6e782f51a9545be0aa869f1a9545b626a88650ffb215c3fe516b809210aa348c5bd0dfe1a442a45169802e1e3442d873090c3078487f81f68e0b157c382874390c21d0c8b3c81b0b191c162af870490ab0ea41f747458e8a21528b2c5510e09458e1ff840ea2c314d42a38492965b0c7c596515f83c207ca346c6ff0d1945761ff85c30886103a346c68d0a91456e17a85c5007e07d28acc2650162044a8abc6b10e3503960be858303990386070801b01c945562b384150925454e35686a70b7914961da86350e15121641088230fb11206240852509091e1e27d91010f0d45462c684d103651c762b5871ca29f1bf438d871d0d1617642de514d809e109a39bc0170e6e1cd28a5c58f22931c948a3d0b7103145162eb8424a28707a419a824d04391dae2e281f28e7b1cf43b5514189b6137c2a4513f8b0e077289ec0b10552044a7b6c2e507413d9616e83429ea73d4c81390290dce40ba7a9cf5320d61bac83c4f538de61ba48384f519ea23db47b486f31ea53d467a88f650dd23d3a7a8c6eb0dce3d4289dc4bd0a9144e62ed848b084944de2ed848b085944d6214842b2267159c2a4513190ba1d9a421c85b108534961dc81dc9a47349469185488fcf205c3f3479790ba1e3a36ec68b0db91d063a08796816b06b405a512f8ac644b62338492a243157c2a98bb88f0744843c1512b8cba0ad23a5c7830e9644a640c858ea24f17fc10e512583d2087a891c111056944864378818a23f056c0b0802ca23b099415a511b8ace13a288cd1030b1d445e0f48601043d44562b18492a2271f8c3adc8530eb51da64248768907b214c41e51118d161ad2887c64d0ca22ee2886c5650782442e37e871ca21321743f051078c020872400c86f100144163bc881a8f53218c3d45103a17e206a403c823100d44063a28804a1ff1f9c40b8794a1fb0eec87050fb8f7a215c3bd50f98fc2217441950f7879e0f645ea50f58d420ec438450f38f7a215c43250f184ca0ac2877c5a90db143b63a38868a1d702dc31790e0a1d317dc36c50e782ca108427850e5a16e217a86ec3af21b9438e0f581ed07414386132828ea1bf1bf41e186590e3d43762af86a10e11436e86383eea1b31f543bcc8630ef1435e1df8288a1ab0eac1d38ba4a1a7143c25d84d6a1a312ec27d50cf82961a6427550cd85ba432e13283bf074143262af81b2a18f42fc3ea50c58abe1c22413c5dd08551f6e42d87988e931d243ed47338e66209c2d350c3828200b2860c4bd09d542fe4318860a17b1f4c85dc86f0f0542e643a878990461e2285bc86f10d942d605b828ea1670efc14550b190da21bc3e947478e8e1dfa857c553075206ca856c575079a06fa2c9c469092116462c985210b2142ae316839b0a91) (q (ReplayFast.packedGroup 6 0x3f547e985e90c32198c422884710ba214c414877123d521362b384ea867b0a7c8fc431f801a03ca150cfbf1f9e45d47e78fbf22f63f442ea8fdb05423eb47e885f300ea10fc90b8065087a141c7ca805f0c2a08847df831f067a19dc8f1884ca43f013c215842909c2486290bce8f242e01d47e8921d8bae3f242248fcea42f0a847e885f300ea10fc1298614a29715cc8a544f1a42e3c0a150c075087e3f442f98fbf09e23efc7478fcf22f63f3c7e8807508923f2421f8d6f1ae217cc038843d0b0213fc8ba85d703d20a848eb86230c7a152426f9144a4370f741a251e38cee19e48f1483b90ba20ea90cc4670a914856079921390b61d72905c2810b9211f438952098b460b4289ac5d71f9216fc89a804108251f2643787c9070147ae2d38013802605c23a9c77310921d4a03acfd100ea01ac7a280651d1e01c47d68053045a04740418755102e1e848df85eb23d548160f1811d053a020c8c181fea3f704e4267804102ad47a61df8312a3c73f5430c8fd2a37f078c11691e8a37715fc2cc51358bae17549058fc880eb3f4403a8e8f034a06642f9845d1f9e44d430a85d5237d44d67ca8fcf0be6117421e8093033e093c7d6805f1f7e0c7c110858109e611746b88d6f1eee46fc8f191bb0baa3f642cd85a50bd613fc09f8fd51f92127489a51e38442093c7d6805f0bda46ea8dfcfbf22eb1bc47eb485183d2441a426c7a31faa1f442f5829f23c513c612786150baa3f5c3788fce89db13b429784f08fbf0eec144476d833a3e522d1d1750f3116862fa824f08be481209fc041099e04e420881710fbe020642d876c80eb3f44040813f00ea168c11085a08b47185c2d1859b0ece3eb402c91fb00fd1d9e12685a1a40e214209fcfbf048646fc03a8d711ade04fc02c80551f5a3d140f480ab0946127c90b8850827f01d409f8f950c2e166c2ce811500fe1d5c3e8884d023a3d140e3919f094a0a543318fd4827f01d47e7861700ae01fc3a7875510ba205c3f087670f4216847d6813f22f71bac7ec45a18b46166c206c31d040504fe08e8f450c2e17cc03a85bf0b4204546b88d6f03d204fc7e485c90b9a3f4c7eb868b0b7a45ec7bb84cf027210340ab847305d6038432186b6a2f704747a28115009645ec32291aca407013490951fd88ce129a849c1e32125185e90c91d0863f0c7c18e86171fb101d603a91bf82463c0a389c6190c6d01d6389807523f946f634986d8881f04e40b840758bea07a43898221043a0c5c03a8243023a3efc7a29143066e02ac7ca8fd91f9e103c27a87df10b61db40b881370272482401647138e263f642f991bd00b2015c7d68f9522863efc3758fcea187012c86151bd8e263f649018fad237e474490d8f95237a17b40f18203063e066c7df51bfa42a48643898fd924063eb42f681e3022a48747ca81c7233e0a548df521da432486e2f681e3064a46f4101520382463c0c90192198be635c46b7802f006e00cc7e48f770bae1164214842b091a122421e84dd2419480e90a81231e0607a46b88d6f0156127c25192171f9201fc3a7885d24063f3a90bc5d7009a1164214842b091a00b42608548a42b04747a2440f815617cc7e7840f1f92013422c802d087a128c2628508a427123c214413f827e481a908c1231e0600dc0198fc91eee123c8bd520f891a12242a447138be235c46b7811d02463d147818713006e00cc7e48f7708b245ec21e848d0912128c900c4ff0a911c4e9008fad00b21c4c03f520d8b021522905c4d31fad48260258f76a40317c40f48fcf24020874903833f1f923e5401b805700fe1d3c42e92038fc2103a900cfcf022a35c46b7811d02463d14781813f1f9200dc20787e110ba1d3c03f80571f2a0cfc28386da881f00dc1ff81231e06103c2088473099e45ec7bb413f8bae116409f517b8096045408e91911e89072e02580dc827f02ac0f4804d085210ac016848d091213042a485810396467c10386da81033f4409f808123fa020411085bf0bea185422c88519f9217248bd8fd2810345ec2df85a30b363f4c2e385c91fae3f249038fcf24023f64040805924063eb2040c0810eaa205c3d0920310a23eb2901c24d0dd63efa900c5f308b210f42c08d711ade1a2c28384ff1f2a015c0408755102e1e841508fad040647d618b86d885431a2c0f491d708da19942a4867f09be47d209fcfd1027e45ec150433b83d20872150d1fd05423f6411092071f923f3c2f98fd303d2087412183171f7e450c7ca84f524050a8611092071f9200dc7e792011f5a01641188fbf06760a82900c5f3044207a4900821ca40f17cc22c92058bae1852901c05707fe00dc03d874f0e9a217442d87e10eda4774207841102e23f5c23e84cb099e04dc7818f7700960c1c0b35201866e480219dc33b00f548061218fbea3ff000c07951fd845a3eb28fdc755102e1e8442851f99faa12947a250938bda424a041c0810002020a8fbc337043947ce1ff8037082104fe7e8917b027d47c6345870f0d6945ee33c8fda827f3f4409f8fad00b20204389c755102e1e843894851840218ae315829f1fa91c4e02c81e31fb619dc7ea85eb23c10a861ff82a08d13080c0ff85eb0c563f52150c0370822477426782a11fae0c1c7bb462b894a0a747a246178a0e3e5219ec1e3040617ac33b8fd4827f3f3c2f981e9027e) (ReplayFast.packedGroup 6 0x8027e4c5c30c0d3ec62fc843c9ae309dc17787b490df11e48ae48638bb610a242ec3e30685216e237802c90af03cc8e1820090a709141158fb0909f17ec10d48498ed2005a422c601087920be2f9843c905b154c8a8482b88b63f22411c22d240920862f38d70902f1c04855475580aa1d5240ac059237d204e37091868ed707843b548118dfa455a406c56721cd07de0f081f683e307840f841f583c207d2205c3ff0815104e1ff8412840b078c10241ff83c607fa100c1e304011f7622388448f171f743c547818fba1e023dcc8230f711f4641188208e771f4439d473f8fa21cfa3abc7d10ead119640b84648eeb205c3ba4761902e1d823f8c84f0fe11d8e42787628f7b215c3de47b790c61eda3dac8630f691fbe43187ee8f9721bc3e547c190de1f023d2c8490f49098e42982628fef214c3fb47a790ba1e9a3acc85d0eb11cc642d87308b4f20bc2d3480b905a169a3f6c82b0b4d14ae40a852a8f9b204429547cb901614aa3dcc8130a551ede406852a88cb1fb423243818f9a0e023dac7cb07010b6e3dc82da8f4f1ed416d47a58f6e0b6a131c7a504c51cee3d38262802f1cec00b47398e72005a398c731002d1cfe39f8016843f07a410f50cd8dfe46320f9c5cb03e503960d480e48e3b1bf438e50c5847e456a7edc069227905260d581488d2f1bfc34b427183d609c210dc1e9043508660f48218842f07a410b462d8e0218b238dc6fd0e351c6637e87188e2f1bf438b42e983da0ba20e6c1a903991c7e37e871e867f0edc862406d80da0cfa3b3c5fd0ecd3f6603691ec9faf01c488b4fd58ad6437a7e9c395071e0d0a7e8c6c913f516762ce86628673092c19e429386721b72146c28d070e0a4a7e7c531094d3f2602485dd23b610a426f84db24313efe336867c9f5b19b43404845808221126b8c22f1ae13e562ed92029eef0f8c866477f8efe0e0441187cc9e8b018c1258616881b08cc206432f865e0e82781c467092d3a3e2fb86d69ae3078c14f91789adf45dc303482990520694002433f83d20cfc893461783d2185a3fdc8630ff5211e2ee91f10e1e132c8d482eb02ad21161ff85c323a905163468549028a132241bc02702cd1e8e27091ae88230ffc208420383c6080a206c1e30bce10323afc11700f900262ec91f0800b3a3c7e78829001220a47e780050c06095c00288450ebe180400286ed1fae1e6634586d88ebf35bc002475d80ae211c3a9840e867b07a43ae40098ebe001422982471ae23eb42f3833d0f461e643e8885b106e002219ec0050bce078c12382010eaa0cf26b8c00503d2441c6b7c3371089211e019807e908b1b9c7ec4829800a3f3c3798fbe901f0424016480583d219b410d47e183c647823afc0590ebe07a47d6476d89f214ac4028857101d1d7e02c80571f5a3e543aec335220d1d562f391be8e6b02bc2a4462b8b86178c30346178bfe47da198c5ff0dad0a868b9875c80eb46943ab40098e9a01fc04192111fa61704303400585420014747876d00ea10fc15080051d1e3f441288fcf0be647247eb80090dc63f62004c075087e0a840028e8f00ca3f4412881a31eee04e4004805f0be618542d6843d09e60cc48fa817089e30bac8fd43319fa217cc03a843f000a3a3c032843d09fe0a8412881a31eee04e4004805f02d2481c7e480410c2a174c7e983ff0b5e16b40f18d6f0ede21743f08735226a005c23e80a30db23c0c198804523610016004822d001201640f18fd10be601d421f80051f2a01bc3b3843d0c2e3f642c085011f9e17b42248fc90c561d7c3b98200800b001418b800900b23f4403a843f1ae235bc1928fd91f9e11247e485d709e20064035842b08523d142b3811d053a1d5436d85038a0648023aac489090e3c0c8e88fd300f20a043aa82d1102e1eca278cfd100ea001400483251fb23f3c2248fc90bae0c5c02c81e30be610fc6b88d6f087a185c2c084ff243e3ddc09c862b0ebe01e43a7875510ba205c39a87a1040216942f580171faa028c252849d1e8a1b648e385bb09e11d7e7e885d700ea10fc6b88d6f0ebd18ae31580088ee71e6442d821d8e9a01e2002c0751fa24874004805903c63f442f98075087e35c46b7821d1fb217b4101879910b61d347e784491f9200147ca806f087a185c2c0850100f21d7e08e81231e8a3c0c24f804d0a921a262468428800b01d42248fc90012078c02c85ed04061e7c42487730f32216c3a6843f1ae235bc27a8171000a04e403c8f77023a048c0278f451e0610ac214848909c213742d0c4a30a91087603a843f1fa217cc004805903c61d9c7ca8fcf08923f2410e806b1e8a0a740ff87990f3a1e7c42d885310921d343af87730b41087603a843f1fa217cc3b38f950012078c10e877310921e7c344476780de141c21e45a180ea11247e4800900b208740358f45023a0a748ff8078843b3f442f98075087e35c46b7843d09e6160427f8171243e479a009c11d00f100267d68fdb1d1e0a847e885f300ea10fc12691c91fae01c40f4821d066e3f64343831704360a5421e84f322863e542d086150ece3f2433685d307fe3f547e985e90c32198c422884710ba214c41487710b4e00240094fdb80e23f442f982a122863e5402b8075087e09348e48fd703d2087419b8fd90d0e0c5c10d8295087a13cc90386150ece3f2433685d307fe))) (q (ReplayFast.packedGroup 6 0x49263d882d0a48309c41d050c383260d12848c5c50bc61e7c91b475f806201543af4fe980b20bb23e6c12301050006000867c89bf181c10ec835239e020a0a0c5d10329000609b8ee7000204a483e400d809e450a001c7f10f990006001923b026e3b9c83e800d0002015c02c8fa72026424422780830e9e050488490651fd241f409b8ee72122113c0f4806b249e137c79f8f8f0156430a006d07d026e3b9c10e800ca14b09f4168400da47604dc773800d1f1e00cc03c874f2212000c0a090651fd2137e09b8ee7006617440ca909082831d443fb874f0f2e41f40358e3f1c7a175c22c882f093e12c42399145247e20ac7f4804d09be3cfc85285cf246d003683e81371dce428c0068140a14704dc773821d889e42420a0d0a3000641f4035923b026e3b9c03e874f0e9a1d4488487db0f621fdc176901303d2490479f80ab0096087401681411f4d4906920804f1fd2493c8325241896211cc23c90650fc3175c91f421d82d2428c91d82ed202607a4001907d00d617cc055804b043a449410d802d05c609341a28383071e0a2c25885a188e6038a2cfc49f0b410bb62f587e0843b012c001923b052a0b4413980a7825e46b2001d23b214604dc7738f6f00aa0a8c08e800320860bb410e87db2426029c80985f5049a03cc05180a51e7e01c4428821b06660ad4132859f0096038c239907d249201f490ac4b10f531fdc3a8459f9ede000c82181371dce428c10e87db014e404c1268055023a214418b80711fb23e9c04082ed24763e3c09c80790e9e44240b884f3105e10fc22c9065212206542e88fe8843b0bb409b8ee7023a015491d821c85db04dc773800d806a3fa2001c1371dce047491d90a3001a000c84882ed0e9a020c227907c85db04dc773811d0546015490a40a78bd62052007c2f724a50036851923b054604dc773811d2482015492b874f0e9a1d443d8921301ea03cc007800d014e1e5c16882d3074e0fb42bd872310e221d43d487b50f120a1417681bf03ea0c642cf87a6a48304dc773811d21460a8c02a923b006202949209257826e01e477352558ba2458a929c5cf03e9494617a8b24a49f174488b524d82c60c3a234c4690c59492e16e8344a49304dc7738445240e4192923c5f308b24722922c07d2307460c100524388f212c2920d2150e9948fe22c8428a47b180410d523b826e3b9c11c8fe8a47311e424a8b04a1f3458c87c8606a46f00ec13e915ea467010417a81f4a4630b741f18344a45714b42845229877e4382913c5f30c2948760b190c0a2d305e40a44137826e3fa2476d23921211e7e3cb88330c0d04de09b81310f3e48aa415c4bd24191e7e09b81331ede016c0f081371e7e0a3401d827d014a067c7c7813901320694821823705ea23b48b447938ace3c0a206c7e90e8207d20cac4cf082104de0cc8fa70f263cfc02281371ede016c0329229213611748bd882f0142404c279822104a20a74821831d03fe1e7c18a840f246104de3c98f3f008a018409b80a1081a404c21f845b08ba419484d822f0329103603087931e7e011409b80ab03d21804428802d04360f8c17181a5068904de04f90910f263cfc9138061008a08840558fa71c7e38f41a686f30de2426c852824f20260d1c02f831d081a1e7c18a882f09e6128c0b8882b026e4194016923b12c110360ff829f08191e4e7d3909124663dbc90e9237247a088405b8fe9051a00ec13e8a13247641949138049033e0d347f48f8f02720bd450681f106221e4c2ee87690856132c0ab523d80c202dc050804920ca3fa4146827d24762c0c11b9226a477110483e521da4663dbc03080b7013e48dc22d845d20ca426c83e849508f2280433e822f243a404a91cc6ed214948de093907ca46748c40d28fa702720464052805b208648cc7f4523580ca0282919c039016e078411b827d05ea0a344459169a2d207c28fdc04107fe04e442491faa463067c7c7522f8092117c0504b33869a0d1c18e8b32a45b010c2e28607106644243cb916322be11cc13991caa45706647d3440d894a428a0cac5e71f9220cc41891090fb642443ee8f8f03460654821840d1f4d48a684881a50de6410a873c5e721cd489e0d290428937179c11a8200892b1254298849aa44b1804081821aa447194433e5221855a487e2fd9124a43b0ab44275107a20e21ba90cc3e50689485e2638693029147b631291eca4230f741fe52058b1a1edc40d520385ba0c2a900c5ff043547fe4388724a3f309b42de421f8a6e14fc25340f7843e47c207ac0f7000e03d28fbc149005947d6272842ca3e316140e646298c5247b60568270a2271724052803d0502032c8899162a3d71f8c25851e788ce1242206c05f0819478e3e58776a3c3158427450e7a1ce42aa747c68b1d1d4756336867ea3a305740a4486f807a21ba8e3c5cd0821470e2c283e5039946fe14e8200a2eb45d407951b1809246be2eb842890af0a7442b51a58be218528c6c4a7230f119c05780dca2f7093c03180a082e717c40b9517983d200b28bbc2e30291214e4298fc1045e3eaa8bad1c10e7145ce274853f0925456e2fd88048fc71fdc3f15157814a1cda8a8c5db1e05450e2728826a27b0194417513588d602d2893c3950695445e23c9162a20f43e47e450e7a2ee3f2286fcfc90b8601044199109082142ae02e829d0bce) (q (ReplayFast.packedGroup 6 0x11f4582823b04464cf29a0ccff005e08e40f987910f2a1d6c8e78cff02464d0467f533f8b9633fc017822103e61e443ca875b239e1f9c99f80491996048c9a0ce0308f6032c0038078a67f33fc0178de708fa458c99f809319954cfe2228e02a67b369c71493398bea086a99ac21b0bea19f2996c29f045a2bea2d1c29f0bd6016416885a304014cae2288dd6a64f01f4992c0751f9145e6992838907360a3c0d58391035a4cb4993917905614c9e99081ab035a4c8c993932b1c6a0a7c8bc8da2a6574c8c99a81ab035a11ec701829f22f2365a993d323035606b467f829f22f2338a990d327264233ea993c27d050235ea691cd2305460a746d34d238a8e14f429a85431a1e0a7c691532587220e241cd828f264e12941579325035606b499c932b00594cee6c9829d1a214ce66718cd919be0a7413f9322a6574c94140838907360a3c9929327267223ac2d785470a6a125c99a932b26654ce699385470a6a4cec24b9338a677338c1118cdea6730a0499a847b1b2e088c4145337879a0fba99ac1ab035a24540165333a66611ec23b8ceaa66733bc23e8dd6a6634cc41118239195d4cc66b1822d19554cbe997823b045e358a997cd770446367a992c38907360a3c99381ab035a33ec6d1802d0b5e35ec13e822311d64c949958de2a65b151c29a8496a657151c29a9329092e10a2994c45b08b2095a992c38907360a3c6bd8cfb04fa151c29a840509324c9448a5327835606b48bc532588f237fa3cfc23b0f3e1daa991c1ab035a2404016532184fe337a98fc20d04b520462b483c110214c7606481b4a637081c1b6825aa633058c1b981a6a62f18f432485bca62b176c2ec84e6a627154486d870aa6231c043138548a61f07ac0f482ae88331064230530d830a062c016530b8c9a15ac25e8415086a139c2c99152a61315cc2a987b6a60f12f4274530584d60ad2981c6470c7616f2980c6a90d5e16f297fc573227a451c2c652fd8b6616a435d52fb8c9a126297cc207234e096c1ca867705614bde2a992e6a27b0f5489e52f58aa64b9c979d1050b194bc62a992e725df44142c752ed8a7e14e428452eb83824ba63c1858ca5cf0ecc05f81b4a5cb081c15952e38b5216c432d867ca5c3471418552df8412094a15bc36d041a094a159c2b7071e0aca96ec10325b719b415a4bff86ba0d5c5ff52d9840e3f4e7e982b0a5af1d2429544fb8d8e13ea96ac6a10d46320a969c65d03f20f7c15852d18aa243d2967c4c502914b3602380a0a2170ef488552cb8a5e1422964c069042d4b1e3b3884506854b161ed857b0e490c0e1d681ef06be0c0a961c46f01694a160a59284a5830c1c35b52bf8d920b648cb8722a257039c89552bd840e0ac295dc2d906a60bfa89ec573227914962ad8524a573082401652b78cda040c25344fb8976143c27d52b588de03ec05a52b38422469a958c6b921294abe325863f0b794a2e2bb928aa55b0f3c39152ab90d6499a954c3b10d4a1c22953c2df061521b625d850f0d8e135c4368722a13715e41ed86c72136499a946c3c325194a9606980cd00594a8e29c8496a543176c215529f8d8205a41a3529d841a0d0294dc57b22854a6629f8496a52f07e419350f3876243cc384528d8aca4a3294ac5dd085108662fd8218a52742dc3925291898205223ffc7810ffd4a3e3a48858a51b1ca493e528b8d8e1c8a944c3b70abe18bc38551958d920b640fd8723232a0c9a943c4390b794a1634c830ea50707ec193528180d200b293fc08904b949f6327910aa4f7450c34f8871217e459293cc5130b2149de1ed872324eb42e40e05273816e18bc14750f3a1e60c02938c871217e43d2937c31324db0e54145526b871e0a2a934c5570d3e1c22933c69f067d49968728708a4c71bdc3a28872a4bb1ee443a523b897613e28e3c6d10e45450e1ea913d8d921c8a832d06508fd428e1d68555019206de0aa81b6a1374394391507d8bea0862832c7f10ef9201e4038874a0c713ac273804f10c507161ed81c50e46410e0b486c10689404e10382ae9e0f032431a8e611e0e08f478b4fa78ba248da7c7c45d22793dbe2ea85d720c5004e02a80129e7f48cc3c780829dcf010c00790ff23b916862d091629c7f04a4041482380d2488209bc035024645f492d4001826e129400048058bce171430344e189a6471a09bcf8f0342410c27081371dce3dbc02a8805202638fc7d3831d104538fe0c98f8e89c3138483281371dce111483e44e1a4761382476c74d0fb61d523abc757010513867b781371dce41f408f90a324ba201480981371dce3dbc3a687db09c21d5484d44e189c23cfc7c7804f000238fc71e85d708b248fc215848909421e8a270cf8f009e138484d9263228623b2931c805202604dc77384e12136179c7b78235087e1d7c3a687db00aa080c93292632085499640290131f1e0c740c98fa6a4c706847c744e18bae3e3c027923f08ce3e3c2eb804f08b210ac270923f016e125a344c04d0d11498601984490329429e17a81f09f1f3e3c853909b100a404c09b8ee7046a00cc7b78055023a1dcc85550a7a14e000292fc3a10d1e0ba292cd1cf00f1495e0268426900b201492c9256a4bb04dc0418ee6a4b7171491b52598c06000409b825d0cda0db47eb52578002426c853c677214d201600085fb00e22012929c7d507dd) (ReplayFast.packedGroup 6 0x20ee2ec80090d161c3c96084e8832f001c3798cdd032e4424419862b1c7e20ea66ec0370dce1bb42e1874f239e442441a84110c56132c66e93250bce19d47278f451c9533767238e490012390a41dccef1c061d7c41d4197848e00dc3ee819719ce21bc6dc41978f9a336c0cb807f00ae33727a2c5d90d1600247248db11c7318848c24e358262044a342c1ab035a468a2d8c5b10cb5169e3a085a68933049c23c8a148673284c0608b9c800f001c8bc8685198e35ec1c4839b051e12646f18cfb06724c846ff809324710ce629e8543044608dc11d8da31b8a389419c8f451aab14247c74685800e45e424c8de319f635ec11c8fa70f2a473c3e684451bfd126667d802f0092013c9908d7b198e350c11c84990d0a384a69ec05700f11a163e6844f1bfd126667d82390e9e1d343cb87db22be496c853859b0b9e38946e28e39248e09346d18059237e0bb469084a51c6907de21f8082800f45e41c4839b051e151c29a81f7000e1a141408d550092126469e8091012e3fa46eb9333024e28527f4c28108fa285458282c30cda2da269ec5430a6a012402384e90a8e126434282811fd211f45ce8ba7222634f42208d3aa2270e241cb815516f206941854fe980920a046eb9333024e4cfa6aac38907360a3c8bc81f7000e355434240cb814a04640654d5585020e241cd828f0a8e14d424b8cbb08f6049c6aa46858a8e14d464f8049008e1264990933319b633ac29a854319e613a42678ba6800f001c0fb9179005e337c2e582391fd21e548e784a50d093fa6990915f19bd37260948cee802749643ca4007800e07dc8bc802f1b9211ec6fd82471052496c3ca91cf094a004c68a4dc98a8e14d424b8123050201cc0fb838907360a3c6aaca151a67129409a4905a4b61e548e787cc8cc315d41ed92ea800f07dc8bc86610472172c91b8795239e1e443ad8123050200bc03c800700aa032c23d883b894a3452330c1f70cee362a31cc47d222507de33081f70472337c29a854722f214f42a1881707360e4431c82b10cc208840fb8239048e090c41d8499056a0e24147812326660a040818a14907f20fc3f391629077007c1cb85431aee24146b341f78cc208841cd83910c720ac429a853d0a8e150c40b9179003e0e5c0fb883b080a3fa411d8237198632cc482c5f50bae185c2de92470d2d20ee0fb8c9f05020e241cd828f072218e415a85470a6a126465b847d02064d1450a41f787360e4431c82b5026245e499085350a8e012424c838907360a3c1c886390562198441d853d0a8607dc7f48ceb047608dc6ef8db51e8a3f646f78d551bb6142427a8ba9018228620fbc39b072218e48bc93210a6a151c0248499008e19841588295005e0e2414781f719be11f450a8127105107de11082372666172430c8637107220fc42088430fce1d04331841303ee17842f48155067634cc19b8d4c9077332c6bf8237034a3722330c39b0c720a548bc802f07120a3c330883b120a3fa413f85cb22be1e4441e933d199601246f3533d9fd2172c13f86190c6e4d140249332920b0e241cd828f052a20ec2a38535080a1264482933d268b327c9a0c12719754cf629a8547080a1264990933d19bd24162e4802f04fe457c3c8883d120a33fc665933d88fa024c58249058b92101430c9346907700bc482883b193e0124675932119be1724168915f265b1e5c3d7483b85020b443d7883b0f2e482c0f98fe99ad6012465549058a8e14d467f8ccb0502012424c8de708fa2c140478a148cc318e414a9179005e4c8433085cb22be1e443d882d10eb304a40918cee8cc300bc9908cdf02460b443d787b30eb2473c03c8007019611ec4144639a2f20e241cd828f26424cf49a08661120a32ac0918fe90c72168c6b14639a68224147f486611956048c1c4839b051e45e499e86192642151c29a81a90c024494996874f0ea220ec3d887f7268a0b5416883cb092e20a423d84b109662a6431c844f0aa24d0e2ba92eaa65b1f34091802f087e01e402b8d53030621127f4ccab04424cc4123821b0bea35da482d341120a088499882390476086c2fa8cc2920b172c330934107120e6c1479179267a186499081f30f2220f431b847b197619841c4839b051e45e499e86192642172c0f98791107a18dc23d87b10f2a048c168829f1b2e4ccc0919179005e3f5c482843f08b242446fd4905a39e21140c1807900ae355a330d34107120e6c1479179267a4c8429a853d0a8e150c40b802f19be327c2e5823922be1e343ed932d0cc23fa467146618c32337c2e5802f0472457c3c8883d0c6e1e5c419878d268633dc2fa824d0cc24cca342c01319b119866738cdf03c2007c1c48397009e175c66d830b0b7a0bd4342890516c2198439953438bc6181c2298cf2a66b015c207532d87120e6c147932d266a338a9a0c38907360a3c8bc933d26424d0466f9343044208ec1118cf72672338a9a1c5cb00921864017934922bd4d0629a854722f2012424c838907360a3c99e861926424d049a185cb03e64d263c8883d268f4ccc31b5345854604641685343809206b40d48d6b08fa2da458282a3011e044c6855341809208849a08d6b08fa2da414f93351ac54d0611080490476088c9a0847d1bbe4ce46c9534196d20b0c99fc08d14294cf699085470a6a33fc6bf933f2682332c02484991bce)))) (q (q (ReplayFast.packedGroup 6 0x35ac0f88d53265a20ea0e1ccf719d6110c0e141f19bbe08ec6b540cb835606b4016409d819607a4693809d03e2110c68c8cf683e307a4693809d035606b4016802f008e070c093827d08f235dc8f5915c8387337c67b8cff19b608ec2f190df099e33ca048c07b0076001c2e9824f0bea0242065ccef04fa20a204ec7cd19d5024622e8614807701ec1cd8391035a06a401d8091056238d2048c03b035a06a40f8803b026201ea01dc38907360a240e1807b000e33640488d230ce64cbc3b0803b04fa347441d87910f2a1d6c3f3809d10de4cea04ec1270bb601246938889067a02742148473019619d46954d1d9a3a0a746cf47619ac60a74685409183863364093839107360abc1c48289000e151c29e8091120209f405d8d631a16017425380f30ec21e843398d63265e42ac6bb409183863364093839107360abc1c4828900f6001c0d581ad1a4e02440168d29265e355c13e8d6b088635da6abca0b011e2bea694c5470a7a338a693c1ab035a0124016409183863364093839107360abc1c4828900f6001c2a381ab0a7a14d40d68493005a02449978ce38ce6129a048c09119aa023c58a4cd9838601ec0038547035614f40d68ce319b2337c11184a71a5200b40248ceb1a4e19cc8738cf69a5301ec0e1839107360abc66f8ce304463364090829d11de02644464d2799d619cc2218cf699ab296c0648a128123025c0488ca9940203244fa49058cda0ac23e6c27d1ad5070e0e18d9719de01ec1cd838907220a24414827d044604c41578d15053a2bec0479322838733bc3ae8d150232070a3aec39b072206b40d481130c2f1294158433d835606b4475802c83e319b408941c39b2e33bc1cd838907220abc68a829d051220a413e8a0a826f0dcc129407b826e06ac0d681f103d200b4017807b19ee330c6fd87590386013c6bb8d3f047209f419e8e0f0f9a1d3c3a887970f62429c1688dc1052a3f5c18b8335066e356471784f50eb90cf62278e0e838704dc03d8cc303e2377c0d681ab03d200b40178cf71bf635dc2228d27120901ee0038673000e06b40d581f103d200b40178547073614f41c885350a86070c2498cd5049a0cf491e8617056a1424417922519521d6403d8d078cf2382a03dc07b19bb19e46f9407b8a7a150c284843f19ba341c6af847900ae12c43d4807a99bb337423c86791a1133763638a66995314f42a185090a8e14d42498c9f197632dc6549345197e334c23c84f514cd335600386790386337466a8df3088a382a681cd031bb611146fb4d038892113c6eb4cdd8386001c66e86791a12374c12187cd1a06362a66ec59d000d333e36087ad8af649da0e1c0070ba606b40d581f103d200b42a3839b071214f422c804f05122114253859d0eb21eb46ab81c30ece069a0e1ccdd1b620e241cb830b108a14f42a1850902d234a40d480e70206081c4f48a13146a290c1d782d907b615ec66781c29b6348f408189fe9aaf14f42a1824d067a46942844ccf8f0a1ed413a827719bd1eb600381f107120e6c144859d0eb21eb4677844f19e51eb629e854708b2129c42281ad035607a4016804f005e0e241cb87ad105234ec13e8ccf1fb20c2c6dc82f5141a040c694c1831fad333e11c8d571a7a1d3c3cb90a7240e09346dc47ad88b221140d681ab03d200b4027844f0f5a3f5c91e824d108f060c0d347ad820606b40d581e9005a013c3d6827d108719e46c547ad8cf21eb44fa82391ae51eb61c48391072e0934103830b07fa283c5068a11069e374a2cec67919a907c60f88c9f197632bc0939331108e332c14f85eb195600ec13e82d10f5e1eb43cb88430b3a457a0f8d33103e2338c3ac8847199e1dcc67f41f183e234a46cb844f1b3534a60f888471b62380c2278e16908f34a44234db180621d643b94d53a14a35aa3b9c0590ee60bb2694c673000d07c63ac8847000e07c433980311a52016403e874d0ea21f6c3fb82ed1c06490c6f34d299b2e364c23c92150105349e87f924e83e31d64423800707360e2422c82890ce607c402c8d2683e307c4693c6791b6107c6018807d0ea21fdc3a687db0e9e1e5c0d681ab03c60bb46bf827d03e2244c488802d009e35140a68737017a12c47014847826e0e6c1c48cf71986367c091822d1a4e38a41448d7704ae09f469989f4902b20544234d2780b208b4091829f05da1e743d882d11a3309f46bb4d038e9e1e5c4828df299bb08e41218d66999f00d40188cde920b08e47d34847894a3472149c29308964caa149ccbb088632da09bc137052632ec2268cbe8527114c2288df6832f385c3158dda826f0a4c0cb8cf31ae6091c09b909100aa385c2528d18907708ec92d4293993e20ec0034197800e065c1498c9f107732ac11d9091199619d466a4293848e001c37986ed0dce20ec42382931a0637346c181372122016402a8e431b56349c19b9220908f091c6838d87026e424402a8e47094a34a2149c247052600246848d8b026e424402c8f448527091c1498d09120a362a149c4e50d16176c1238389072e1c3c35b830b0cea333c14987cd81061f346e442938bc61d3c8e79131106a181c2e28cdf1a5a00c442381390bfa354c2838292999f091c67f89051afd20ee29a85431b6a37ac6f9883b1bdd065e00384050de61bb43738ccf048e065a667c5350a8632cc6678cd519a6) (q (ReplayFast.packedGroup 6 0x17b410e849b00a601ac26f8d96893708740cb849b0eab365c02c85ed094a137e68a811d11d9126e10e85c3080a065c2f684df1a461d5402a849b023a01f224dc74d239e1f6c41a849b19dd1d566878e030dbf016441044df80e61d7470181150bc6365c02c8c9e843b065c3e6821d0dbe04542f6800709be20cc884879719e60384139876b10511b7e252811d1a2908763e68ceb0096065c69d85ed043a07a420280830e9e442467b44df8c56380a0cbc7cd0bda337c3aa804d0096201409486df094a137c10e862b1a8a1d5c3ee819689bf35ac2e28de70bc6137a36fc04d0252012c2f680070dbe35ac69b8d110b8a015403e874f239e1e5c41a81f50c0e0bec2f285e31bd637bc6848de68dbf0134094804b003e17b436f87578eae1fa236fc5ed19fe17b410e87970b86104426585ed000e3f242f28cf71a5a35340fa82eb0d4635242ec86de99ef17b47e485e50c561e5c2e184110996180400384e10fba342c0fa82eb0bda001c1c485351c36065c67b8e1e9a1735fc6c38d831a13188434585d9230933de31086b90012453a402c1290bda020c3e687550096013400f8cdf0bda473c41a8cf7100a473c41a874f221217b40038d9319de34c431085f909c23f246d585e50bb236bc34585bc900b17b48e78835100933de6b58d630b86179c303475599be1f342f6800719d61d54239848f025233dc684807d0e9e44248ae8d6a9a1301646b14cf78f9a337c3aa812919d601cc2f682571a1201f402a8cf700f93426003848f08e617b43a791cf221220d48ae88051b2533de0d581ad00a601640168d0f025e220a3aacceb19be1f342f681ad01c6463c13981150eaa1dac3ca91cf00fa016402a812f1a1d1d568c78115035a038c1398ceb0bda358c02c81c300fa35fc3a687db0eaa33da66fc7cd000e00bc01b8035006635ac2ed848f085a35cc66f8d2c99ef12946854cf388e633cc67b4cff8e9e020a67dc21d0c5533de2478dd691db23b403e4cf38b86458a3e6c03b00e617b4003807100d6095c09a87cd109133be6cf8da70c56364a673d1190e1517b60038ce70bda091c11c8d768bdb339c2f68cc3047632aa673c5ed0b3a08e4421431f863e05c266fc4e50dda360a2f6c5ed04421d4422e9235198f04cc042803a8bdb17b43a8c019008a00ea2f6c751034a37042f6822b1b3d1d460d285ed048a08bc6c745ed835606b40f48063005901ee0d581ad00f5001e0038dfe85a728340648a3683ff0e6c1c4828b01c1001e0ff800719f60e6c1c4828b026609220ffccc719be06b40038cfb19ce01341cd83890516038c2398d7b047217b46908055023e00d403e874f0e9a1d443cb87db0f621fdc25b8ceb1b4646fc14e859b03fe0b4c16881f505b20e9c1e482750f92154c3bb81b499d706ac0d681e900e200b2673cd7b1bc6174402185350a8e12442f68d21000e33ec0d68ce7022a33bc663844500aa33ac03e875f0e9e09cc88480e30096350c9308e1299df0e6c1c481ad008a0a2c0714ceb847235ea673c00719f60e6c1c48cdb851609223afc5d1008645f48af45ed800e33ec1cd8389051604bc124c5470a6a06b407080db009a1242078c2490105001e0788d21016e01ac00345a5844e01f2078c0f1198e02dc032800681e302dc0788071007503c66d1822d016e03c42a38535092e11442228e251bc6175c91f8019000d03c6052811b00aa368c2d28d5d00621d7c3a6829d01e116966d1803100aa169466f875f0e9e1d3488485ed0fb6080c18b8cda8bdb166c2f385ed1c4a38f43b38459222e378a66fc44f1c25336e02a81ab035201bc0c885070002424c0cd8dc48b4b08b46d140f183c6484c3ed820103fe03c42d2816b0e6133662bd81c08fc71f8c8b14c9f85264c9c6eb48858abe0edc3854881a17a0fba437c0712479215e0d481dc8933021424c47cd8f9a027433a803b00a60e241c881a903ba0fac1fe8371034206944fc80cb1a122214440803100f21d3c3a887b110ae280432889f501761cdc0a68d4e90af032416a48498a8e14f425347cd8a6a14f433a85988ec30dc41fe475b90761d6699682d0893303fc09a41f1853a2bea0e1c29f24120bb2065c03b019601ac65140cb807601c41c880e707360abc657829d0386327c1c480cb051207c219ec84902ad07c69988afa838700ec0388caf053a0e44073839b055e327c04e838903860a3c6638281026a282a0e1c1c301ce34a20e1c221007601c46578c9f014a02740298cc30bce215a065c27d1955027604b809d0eb2327a04ec09702464d0204bc0650075024602185d1012e3e9a03dc5af005900ee03d803b03d206ac0d68091012600b204bd0ff22c5024601d915b00f600ec0f48d270356024404e82210496032c04b8cdf19ee33fc6758ce700861714221862b106644243cb841103ea431426582eb19b6011c0b3409780f600ec0f48d270122027411080cb07120e6c14485470a6a124c09381e91a4e151c0d5853d035a06a4016808f012e33542538113052a07c424c84431a31032e6778dd71c0637ec4149091088e37da04ec0910a8e14d403d803b03d2349c249839b071202740658cef1bf648f414a8289105208ec41d8b050f22030492440cb80f600ec048809d0a8e14d40f48d2709260e6c1c483910512032c023923d052a0ad40e1812703e2040c24c41f19bbe) (ReplayFast.packedGroup 6 0x374a6e4c6131b91424e20a8494a12342f40e05039877e404e1ca82889fd3041c0164fd986ae2b3a71ac395070e0e6c71a4fa7872a0e1c1864f6f820a00b27a2c2e10d2d3cfe236862c9cdb0b7c0164d8f8ace10546c784e69c9f2e6415f8bdc9c8f391c3bb4755876a157c3aa8d869c972e641b98e429c93066c6714e47a1760702721c2c9167d38fe1588e250569092629a85470492125a71ec04d08c138d687191f9074138be1e683c9159d38a616282cb16dd37fe1e58dfe9c4b01a419d4e1f859a0b2c5854e1b97ba0b0c59f4e17885a1182709c1a10625382e8ac919f21ad380e1b98dd69bff0f245e94df385c20e826f7c0eb038137ae36f8c8c9bcf0b841894de39afe0c4a6efc3a121c609a42de4ddb809a10b26ebc2cd058a2c726e9c415092109c605882709b9b10542764dc9840e027c12d4dc5897e139a6e0c26908d136f605b912c9b730f2486d4db18e920fba6d7c6130cf936ae1e681c09b4f0f941d04da390420c2a6cfc2690c59366e3098d6e9b2f05bc2bc81be9b2710546c54d8f8a7e12426c5c16309d9361e2af92e69b070b740bd83449aff0e541484d7b8cca35de33485bc9ae70b7490c4d6f813e09726b5c581094d359e1df8d6384ca0a2a6afc6670cd616f2653c57f194d1dce11687729abb0eac9894d598ae649ea69ec443220d33762338cdc91db15c4476440d99d6103215bc089056d00ce0198d3c9aaf046431c4d538ad64bea6a7c3bf0619353601f90a69a9308ec8484d458096461a0cac04103290b6e0f382da8f4b079c3d247a783ce1e9a39dc1e50e75098e0f2826288cb10042324d1d87663472684c57b1a1133de1ea8cf69a8715fc8fe4d3f8afe32ca3cec3b70f3934ee2b18f029a6f010c92a4d318ba63dba696c55725510c2622483089a5708bc8554d29a0721b8437486e7206d338e2c28ce28a7b177429e4d2388be46c2422c071108934861ed90bb216e15ec68481bf0d8205a42844d1d8aba4c7268cc55d07de436498e4d159f2a0a22688c57b10be42ec85b8d0f8382342e15192c49a130f6c3914d07876e157c3bc90bf03664a1419f4d038782058c358830e99ff081c8d34cf78aee471a679c55925cd33be2bd90bb216e06fc19087228dbf157436f4ce387ce04440e64cdf8ae6163266ed1510925332e66585bd0dfe0b848654cd385be2012665c20b0cd643c2663c5710aa6163265bc18d238532ce2b185988f0f1e1c0df4caf871e32ae1c1828a994f129c2988598867b029401c833c9947163464fd1470e4523b628590d090870f8c809483582f60f941a04821872a20561c2828a900b0ac415a80ab25011f761df926d06191f361d592688f3b157c0da475d8182316a3abc1b50eab1e04435870a8b43168425347518cb21c723a7c74b03811b7e06081b48bdb47f42d0c06b233d122e243848b0a9116762ec8e38865b04bc8e9432b865a0df4195453d809e47d2206c5d708b248fc038842b105e0b462b384671055080673782231cd9050617d8b26819735bc100409780ce0642002c005000e05046944005800a025c65f8cbb198611340a08ca30242032c2f68007035a10346758caf053a439c8558cb70f3a123c3d880e304e60b42206ccbf1976330c22680cb003201340258cb708c2329c873840d099e32bc86f85e50bc6334c665866d066e466a24dc5c3088e20820a0c06b0a7a1d7429e8141012e00146658cbf019617b40038cbb19d600bc026804b196e329c6558441099e17442089109106618ac24d453d800a025c09780ca843b0dd41294097998e087404b44e1834a095210ec7510439137e0cc8508855b174402182ac89371674661421d843a001a206ccb301960e241cb804b194e0c2c655825d24a10ab627082fb08190a4e02185d122bd08760d680db00a7194406e4005800a001c2a3853d00a600ec0358ce2810701ac3ae405380a633ac10e806b010508760038d29000905060d681a9055a01a40894053803200ec00280070a8e14f402981f90ce6129c041c12f0eb9014e002800700a604a46834053800a006401d8053043a013401785ed0526126c2d080830e9e44243cb84df1b6a05046b344df803200ec0268007108617b400384df19b916866ed8d731b7a174479f44df8ba248ca24dc5430a6a006401d804d009613a42f6800707360e44126867310a221bc15a9225140605541b389f88527014c00c803b009634b40268d370ba200bc00285ed000e151c29e80830e9e44243cb925522be11cc1398673032e038210ec053003200ec025804d005e17b46c98d311ac617446cb812901061d3c88481951b35065e09784a680a7006401d804d1a05001603980070f9a001421f8f95052600143e68007087e3e546ef84451bf500160028d770f9a137c0028d9f0bda01640298ddf006e065c03e874f2212174410e804b093634fa26fc0050f9a014c6ef85ed19d6012c69f8d770ba2065c0418e0f0e9e4424930449b832a383a10ec0531bbe174401b85ed035a065c03e875f0e9e09cc88485a0832f04a46fd40538bda001c0d6804d091e038c8c782731aee014c6758d9e80a700d408a805900fa1d3c3a687970fb6457c176859b102a38a2002c073032e014c01a800480a7065c3e68053043a126c3aa421d8f9a065c029821d093733ac0268dd6843b065c4148e031b2e171436f4053832e))) (q (ReplayFast.packedGroup 6 0xa2c3ee830b04d21aa4357819f04a609742fa904522494e361b8938ca72f0f7c39583fca72b0efc9995393877e1abc32a8718a72315ec1ed82dd06864dec8dbc6c102d246da9c6d38d21854e3e06081b0a71b0efc9c5c72b0c9e49ae93583fca71317cc2de5387876e1b7a9c2c65d25894e0e33682b2a7031b1c3d6537f876e43229bcc6510cfd4dde95787399e7e16f2131c2630e71430e9bb811503ba430c7249378a36b46d4962537d833e097262ac6c718a93ade5458acf06b21b2475b8247207d4cbe1ed932ea6f70b741a05379a6624ddc5ee82c326624ddc8618373167d4dde1b890c2a3a702dc8e95375a2b20e823abc3b70ead4dce87f879ca6e321ac386405380a60a229b7c85f26db42dc67b536b8332094a8d8c73b23e1430e8d890c2a6d332d41228cc4a6cf0efc9ac53658d6a0c328d8c3bf076e46c46a7830b0d32052c19f90ed219146c62af83b7072a208486b862f23614d8e30585bca6c345648cf828ea6bf2a2c9aec6c90f594d6e3bc879c9dcb3b9475553598baa0c322f8c5f10db14aae1db90c90f024aaa9abc0610142006c089535585a206429a9c4c90a914d46268833ca69b15e41ed8cf702de46d29a3c3d925154d160a581a68e0f0edc3835333808a0a22861d33118ee0dc48618b5f13b24cc463b934707ba4ccc9a2821104264d3437f8701264e16f29a6c1151eee453c0d68005013a00b431780d903fd4cce9988c77268e0f7416e933315f20d0c9a8934d17f54d463608265055e4d3e07387aca69b4d1c16e933118ee0f741a186c126662be49a5c0eb0f594d260339158a65f099415790f101ce19749978cd8a68f4cc463b90c326662be49a383df04ca316436487ad25b7039c96d534796be4d161618bfaa6830ad415785fb267b018c19d50c3877e4cf416e830b266231dc1ee933315f24c8c5fd80eb0f5a1b04861533f833e0c2a99ed33315f24cc463b8c590d921eb407380eb17f64cee1ef866d22394cce99881d118ed466e12e825500c6466a90fc063243d4cc61f5850ca65f42e4962529da316062494e532d89a21c22995c26522454c9e3258d66a2470f9c89153258ab611ec3854ee59d3608a4772532387c609941df8365040e0a2c878867304a94b060a592c0a4ff159c8605259872a0c4a924c3ab0e11443e54f8def16dd333e132861b87824c4a286d2490c3649fc1658e291c3e0dcc1d483cf199e2eac36f87770ef220043ea83ef06ae2e3416e83e31b9233fc1038d03174605a40c1834317622ed436085770a19333e1b98921078215ac887871f0d621aa43578d5f24b20b741f18cff040e4b940bd834301ce333c54f525987520f3c5c6835707de1f4c3ea90b70ef24962990c6df25ce2eaa891c66d2245496692c86c91a12482499051eb97562ec45d180c123d54c8654f8cf315e149fe92483c124fe0dcc6eb931d84ca4c4e327828aa4ff492408a92430c9e0f047ea931325520a34145830b01b203440f5826902b24c04016860b24fd4c4e32783c11ac6375a701c65d1c054bee0c98ce2a58302dc0d752a98c9e2082152c2a50e414a162c08844a503058c188527b8d8219743935277877e35fc18552498c36492408a872f0c36215c1d482c517f649dc62c82dd06ce3ddc6ea836103ba493c5af5277879e0d5c36483ef0fa642dc9458d09193a471c57c521985ba0d9c90c52738ca20a32930c71f2602496e1368f3ea4b32e346798c50a4ab0e3c1485251a40e1252927c207106949261658bb8a4870f04327923fa326208491ec15f06151c76326871ca4731944145523387521b7a8d1c6030de9380e07391fc8c37186c1a683ab079e0fbc3ea83731c060eac8d18e1ea44b013427452218322069a90ad1c703b947d66d88876a2bb45745c651eb8956101c2404cd3871a0e54669461ba3d6186c1e791f505ba0f8c1658e1f040e33fc1a1883502d21b0454f857b236d410e6849043037d47d608a81dd23d6186c1658b8d07ce48543bb90b719ee47d45da52158c3647ac16583ab0dbe2eac904c5850cda04448fe51f983da39b28fac11101c947ae8f5861aa2a30f3c8a8512ba58a44ac66c51eb84ca0efc1d590d7051602dc31787578abe1d5a8e9c7470f39471e0be8ce2a38742940ee51bf88fa40628d8c0b70ead468e85f87790abe1e7438580b7230f18bc914517d8a5a4a8a7b7c38d06151c1e85f8779077e157c683879d0e160e54939461b9c52186c16e83ab058a157c3838d4f02961a647b751798e0209a41d0461b8c3638a28b1c58123f9457694d8a9e9bdf15ec6f7515190be21ac873ccef1b61186e6ff82c50c362f4a383c3bf0e0e0c2c43488210e8e194487350d180c20282383c3bf0e0d3fa6170830a8c37157c1d5835707de1f5430d91508a1b143486848419b0e2dba0bac17525211cee0868fe88e0f0c2c18888210d3218bc383469d822a077231bc55f0e15186e3ea90bf0ef20efc139833f0f3a1b7c8ae869d0172186c39d88410c6d45763ea87d31a0e0b5c3e442a586fe0a94193515b87ae07028a8d0bf0e15203e087880ea29f06ac16f90caa2330c2c88bc6990296444e2af83b71edf43fc0d9410b82163dba883c15f062143fe876833e9b3f14e46cf50ab86c242aa873c6df17dd437e20a9306a18b341c3c250bda17a06ea855c3571669429e1ca82b0a14b05ec6714dd38ace) (q (ReplayFast.packedGroup 6 0x42fc86482f9067d4fc62ea86b6a7df03049b853ed87be0ff29f5d0fb06014dc62af83b726e21e7275bc029003e0372725c8531c963ace11d82391d65392e11b885298ab1b2462a4e1b8fde1f4a669cf131d5e045c7a647618d92498a240cd5f19a507163b08481022a077472581c50a1b0dcc75b41c59c961d8408a850d1c362e640ee81c50782120461e93ed108231a49f58d1ca7db071437e84810d521abc1f391232706082c71a4e4b9c361d8472553eb8eee42dc67b91c718e533be1ea8cef0eed4fa62bd83db037d4f9e1e086b10ad21c7a9f2c3db19dd33661ed8cd88ec312041ef81c50e560f043b053e38eee4f7e85b929aa7bb19b48fe53db9be616f29ecc5d506214e0e08893829c97387c9ed41c5a7b2071470d850d1c954f6e7218b98a7b30dc40e253d783f24f4e32e93af81ce0aca9d2c85105654e1625e935f882a446a990c6350ea94be68fa8724a57309ac961527583d607a415850c5901e4312927c46d10551eae96283db0af649d2142c7ab05094686305867ca2bb082c1595121a7621c92271c70109c53a3e85b938507a642ec85b8cd91e16039c3e4825f0569071608a81c51d1e077275bc2dd249d3a3e70d850d173231dc6c3878110d61204292920918d1071675b82dd077212041ef81c5059244845af820727222be4747830ca2430ee424083df22420ff2862c2b3260a08440164e8f8d324f6c1038cff218a0d0c0c68e8ea2430b7424083df077243fc34c830f0326067c0b192f92641431667f81c725c9071616e8e1b17720ee4683878510e212041ef81d1218a2a7c187857b038a1a6408c93d69e170f542bd8d09064606fa75bc481224202fc3369121059246842408eb703a2457495c80e7275e3c2c3aa827f0dca3c02785c2c903a2039c9af8fa7013a0ee424083df1be60ac410586d90eaa09fc78552b987720f7c98782b505664c141ca830f02be05640b193a525722d7a9d2d2b926431a7c5ab515d89020f7c9ec80e71f4e0ad2890ce1b274a2ee434f8bb1076e448475b915d0eee217c99093c10e15457685b81d122b946861dc848107be0ff475b8699274a4f749e986752342000413f82811e154f4e34c93a503a24f64073811927a54f6687f93afa75e31629e9c3b909020f7c34c93a527ba3adc15a83950616067c0b193cd1cca3cb29d2c4811c364f5c08c93d327b248249d24df38dfe37ca7f4c04b06213ade1dc84811c36045475b93e327be3fa29f1c39504d6036c9f0c04b06153fa607083b907be0ff412e82530cf2182c307867703d20ad423491ad00963fa42de53df87be01148d680db0cda4c129eed0ff0d9231629ebd37317713ade1dc848107be386c08a93d70032012c022830b072a074475b53dba1fe2d7a75bc48107be386c9ea80e70cda0ac471f85f50bfe3adc9ec82c926bf4d7c59a53d9a6ba2e329ead3d505694f5e8d680db004209ac98293d5855e17ec19d513b8ace44ea9e9c0bf01822eaa9e8c6130d014f3e3bc92e6a79b1a2c87786b48903120470d83711c514f2e363928b09764f2640384f8a78f13142a453c58d1a1ad29e1c1ed06194eee253846d250d4ee64d8802ca74713242cf50438af60f6c85d90b720854e36961802c8a5314a426a533188ce129c33293a29b4f0b746d34381870237ba714ce291c9d486e23393a087031e241c051eb84f61ed2887c3b524d137ae12a825d00c64492420c56b108112066f58481277537ae24093b89083193438f47efa16e3422240c481057e120490d884107821cac38d854b0e32191c31d862f0e3a204470d83d90fde1e140e8910e8fdf386c5d589210ef21fbc9c791eb02960c3c17084310b79120642083c10e561c744088e1b16de02fc6f587770efa42ec3f881d1243621041e0872b0e3a2fbc38c862f10222fcc70d8ab10af60f6c0e0938d02420ff4240838d080a101c1878be7033e184c2304841a66221029e0c62f0f250a961e890b70f820a943e453bf8bea44929decf0309224eb602691ac9083386c4208e4ea18b052c0b192ab176121061dc884103a20f6415f8e1b218a0b749d648418772486c70d8bfb10821ddc3c090b710d6499c5f98163061e0b745e9929b03a22ac29dcc50d17b9486e90d8e1b27724eee15f8e1b0a1a2e629dcce2917b94ede863833ea76b159c24853b38b0a47f29d4c5fd0db1486e0e893a927660afc90d4deb876633cc6f5521ba7661ac45f98cf30eee42dc85d8ab10af60f6c0df81691a121b043648bd305ba486a9d9ce1b07721cac5b78a9f07ae0ff41ee93aca75307449d453b18e8e21d29d5c76502ad4ea61dc93a907b24ec416e93aaa1ff43fc6c353b1a752386c1ec82bf27594ebe9ae8af8a75b443c85c915ca7570afc862ce1b1772431488753a98d32386c9d453718f024dc29d4cbfb21fe2102920c545016611b492053a78bb2175433d53a5817e2a7a9d1c4a70cd216f498b93a18bba1242092c1251ce14e663bb83d9217637ba9c6d38d057e0b0c585538d963a0b245b752a9a1b20fba94ec3730fb9490e36590c389761e1e2bc87869c37430c1df92430cb2358c8619243022a4e340ee8e1b0cb20dcc1df92a9051a0c2c145939901b205641c7929ca48704548618e1b06e6490a9cfd19f003246429cec6090cf94e6e0bf92b29c37386c132861b2185386e9c68dd79bae386a9ccc3bf1042) (ReplayFast.packedGroup 6 0x1dcea7894d50ee555262ed84249bb7176c6ed5547871a0e0c18955458be620bc2cf8615098a16bca9f802caa870d341f754d5a9aa0d841ab8a7eaa8353c4a76d4b729d954fe0af8050a9734d0ca5c553d85960b34a63553b857a2872a9cc1dd022227da8fbc1a3033a47daa9bc783037d1c164ee8a030e0a2822974c57525d206faa9ac0bf2a6542461e69090aa6703244f5553197064bd4520552f838e069aa94c15f2a5154b625784a9140154aea95952d04520904751552d9d2208d47d7552b9fba3b5c1139008aa53056439d55278bba1ad26f1c3bf009a013c6f15035a9ce40d2a92c395070e0c4a709c3bf0baa0a2c3ee83951c25548e33c860f08561252a90c8eb11de0af447a551f8a261464636551d8b7a49d4a3e5259a3260a34145804b24b1546e27f859e80cf019c034937a8e0b15d434f8704aa330b2c53c5517944e545615e8a14aa2715442a78aecaa231544924550f9b2e2902a86c51316d9542e15f8bdaaa1315442a78c6aaa0f12bc63f4e6da1c639b41d0550586e60952a81c7d10b1d54062898b5ca9ff537ca7ec42f29f7146428e8a5ca9bf144c28c8a6ca9b7537c2ba858ea99b14645328a170a4a29c2a56c11d02423b2281aca9529b62a9a4fbc9f7299a52b481a500b85460a7480554b5a7c23fa48e285d90baa19f24fbd4b513ed53e62d985a90d6953be0f694eea9ef019c03081a6a9eb146457946058c0a1beaa78d4f1268553ce1608a08a9e352bc1eb83d317952a06a788a81058a0b3453d54f193c2279c16089dc95032a9c1618a80a9df16ec2d79364a97352e4a76ca81154e0aec54a54eb8f9a0eac86d54e993be12b454c54d1858a5342a73d4e7151e0b144ef54e7857a0b2c4f054e58aea0f343a754e38596538628c89eca9bb537454054dfa976534c29294c2a9bb2a5416489e6a9b70afc4f354d991020702a6bc3d72685535654083591589534e54b851b1535532e1ab8a92a06b532c58047739fe240d480d8f151d6200f40918772a9a312bc2568be0a99f147428c8c5c968712b45a154cd94462c4c1648b64a5070f4494154cb85760afc4fe54c98a32285aa63cb030a362c1aa62c5510a9e153464754c38a3a2b92a60c5750ae22b8428d8aeea97f144c61d54bd8a262b62a5dc51915cd52e6a5794b7a96e29ec15e8a78a96f0b041638a8ea95f15d41e692ea838708b40e149f7a95e282c16389f6a96b0b2c16282cd15f552ce1d383ab143952c67a78eb1022e3c52a57c2bd058227d2a56c2c305762842895d0b7217609941f1912aa32b0d448ca54ab8ad2454c38d4637876e1de485f879d0c6e52a605b9476a94f1a8ca3f54a5840e040c157549785b25222a3cd49728f230caa4bc6a1292d1e3e03f878f22bd51f6a3e85bc812f528c04b5447a88e30caa51c0270046044aa50c36b07f9527e1b9948f8126094a349c69305d106de1d78559036d4feea4793faa83f05dca0f432982de0ca2a4ec19b23b1526e1d79296906f20dc0e5549987b237baa0cc3e32831525e34f8c2aa92b0b64a3f54938b023482a48c3ab0e15523e1d882a4a91b130c2a446918bfa1a42a45c20727054f5e3938cd927ae0c9aa44c261075a1ed2a43c55b21e91c361d8870ca36f0f8c10383db0af633fc8db83428ea30f0c3a854858cba5182a41c20706da20d2a40c5dd0d754d8e3079362a8ff0ebc9f59404a8fb00a40128112a85b0eeca16547ba35213aaa3cc6a3193551de317828c8d1f1a3c35b547587a20b643bf5473a1d61f52a38c695098a0ba2a37c34f280151b61e186590515505e1ef83bb282d51ae60383a9280251a63648e1aa8cf519c6098357180d519e1ae8353187951961728342a8c7081c1f1932e9f9f14b47e75461840e517e1f190f0a5f30f3c97c545d898e1a5aa2cd459024e04a4733545b9ec6047476a54599e5e048c76a5457804e007406e5455a17642dc8955453874a50d2a28c727053e0c9aa27c11919b10a9616c82a4a89b19749bc544b8dfa15a425e859ea8931de4a025447869e3162a22d40521da34b2a21c17b23e150f61db943ca883024c12e543fa1da4e1aa1ec87110ee4fcc6d8543b83d209529f5c15527d550e606c828ca86f011406e50c985c60d12101c5e704050bce42f8777075e4324179833e854b1b241525435879e50ce1ae83eea863193438b542f8fa642dc94552978d920f541a982d90af634243d692bf10e6039c12f87c5252e0abaa16c37507f950ae309841508c14ef62b5864d1e054bf62b5864d08ce4ef2345c68b25fa1b6296dccd925b60e1ca144fd387c6081c1b4942b0f1221d468492c50d8219747e9542b86d20f6c2bd8cd9037e039c0b49427a84e210aa14c37527d9509e1ca8cfea84b19b497254238b0606348ec54218d82219a9f9c3b727e54f0605b93c0a83f0b8c67f432987aa1b441948cf68e7f05340a8873ea83b0844157541b85c60e82a0cd0bb216e410c1ca912aa82f099487588710f0a44aaa0ad0dd21ca4a2aa09d35f0a7e4552a08c78110d64372a07c183281b16048ec540b8bae13b2a04c5f51c49501e2c291d8a80b0ebc2ac81550365500e3ea940187920fba875c3b70abe1de485f90eaa2570f6c8954d9787a6365a9ffc6a121fd4ff62d486b6a7f7217c87a50eb8f3a43ac38553f98abe4fde938929aa7eb1de40d942fd8ef61ef417e53f38ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x494430782532b5e3f5a928d2230be619441df92510c2a52d48fc93669c1707241fd81bd077e1cac705810904ca557414454c1ab225304a6f95b52b2d56e60359360ab2f1d2c66c4e0bab2e06f40358e0aab6740c4ad5cb432051565e0e881c8aabb52d406e55558ae6163a0e4c587039207726d1c3bf1b45548e1d481b48393161c8ce81bd077e06a40e490e30e5e193c058867d1c26565c1b99226aa3307ac14554e98a9e153463254dda5fe30d28e2d4dd238a0b34aae51c5aa322772382c25b0cfa16c489241bd8162161c38281bd25fa1cbc1dc81d125fa0dcc1fa95ab238a548ca74867d2a5b18bc00251c586e648f4883953f0bba4712a74d54f2a4619f412d8fdb1be656ea8b4c4c522d106f60de86fd07821cac2c3870503ba06a41b99586a9b728542548a12a9a70b145b44a5d81824bdc330c51d173906f638283730b0e1cbc1dc94e903a202c407381bd298a533452e93650cc2277a9b2cd1d0ef21e0440d886b0b221494254955494bb19844f541bd8b0e1cbc0e894c506e62974ada8a7925ee534c2ba81bd0b1e05a440d81a7217e052c9c7952c94f35314a6d4a5d8b0e1cbc0e894c506e656c452e859110361de485f92f72a5a03049c38f1f174a101c5d94a5d895e12b43308ade8e0b161c0588a5d25fa1cbc1b883b907ea07442a995ab24a218bc33c870529fe56e453c94c70eaa14745a54a79ab664d9472547058b0e02c452e92fd0e5e0dc41dc95ab24a218bc33c81d101ce40c438295b70b22206440d90bb0ef24bdc66c8a78ab77180498b55b9824e56dc0948e5f048a395aadbc4af16961d5458154db8ef21e0440d886b29b556ce1648e4b29a63f6c2ba957b8b1e515440c54cda99a532428c886914ca54e63a38d1caa5b2eb49338ba6a643531c97582bf163e4c8458b5391a72227729b2c06926c94bae28c8a0294bb297439585872a71389613f88289ab3060c9bd4a5d8162161c39783710772039ca7481d125d619f431785b123be0c3416e82e11c4a1b6452e8e4b1ab256d47a94a5da0622974ad48d58a5d7161c39780b106e207441dc94e901ce19e4975957b029656cc5a1952d299214645328f0714e156ce41495b3298e3ca613f827d1e5155ee9ec957aab6b12bc256851918f156ce11b82391d5d54b625784ad2aaa4aac63c4b43aa5a2d0c4ff5365843616cc9b255b1884a45342ee8310a06340c412182451dad40c6758824720614d96034821b259216a416e9364ab5f0b741a29111061956b6aa4867cab5752d48d655a3ab4656a676481231e49569e25492ff148956963059124a3bf17648ef865aa5d719f4ad282dd25d553a6a5a80dea5d72974813906d1d923c941218281024627d252ed4c52b4653a452e857525d612a41e98a44ab4b4d6430a830d0b661ad2ad1c129024e397252eca4314ba296c2aa92feab43153497f4d59940627ec6ac8a08ab3f19e4248959d8bae10aaacdc5510a9a31c2accc04f0621565ea94952eab2b440c384559387820c32058c0b10c26564c1b7825cab27161c05886130cfa127c251842f0c5e001439783c10e2a1c3c9a983732a9e0c3ca9481dcab23144c28c8aeeab1f395c0938eaeab1b23ac16588f4ab17007cac0c3c126021c7aabecaff16124d3453c53c5a5fe27ea89bd3530615328e2b98ca291f323e4460934d11e533ae00e8ea2816310bc21884a3093e161c9e2958107721cac1b894ef19d602c433c84610bb644dc21693532af902c6675872b085e01ac251849f0cfa183490380b099d733ac04140b186e20ee41fa81d1016214cc2b68495015646b48cf91f9219502c6a7793530616056401680b1061a37cc35a5581a78a161c39795810cfa191c3268e16ab03161c39783c1233a10c4035849f0cf218349039585232200ecac0958783ba0724a9790e32a515606035849f2b0a464401d83c10b0e07740cd81a10392044408390e323f200b40a484c71bbe27da9e2c42f086201ac251849f0b0e057cac383b90e560dc4a5a803b278a19f4ac0830aab1339940938e5f0dd2395a9e2c6790c1a4f12ac3c15f085e128c24f85870e5e0f04ac3867d0c5e1c54387800526a60c4aac3c5870e5e10c433c815f0b0e0774088958313ed56162b58490ab07007c859826924df4c04937535385be4d4aac0c01f003a0b849a993170ad955fe323864d085955f698b868d06194f1600e94b524a215b49e2935387320b849a94ea3a4060642748d57d1d46088c748557d847208b47d7557b8616471418854e9a9d227b44f289eb13e618d46ac557987524cdaabad57513bd55de33c860b0c1e496ca8e55759a3a27aa0dec5750e9606f2ab9c429003e16f2ab8d571111a0af4444557185960b14480556fa7c2038aab6c51d18bd321e28e8c86aad72304a5788f4aad32b54ab3cd1d1529559654e8af70c6a2ba2ab1c0d50059474616f91d0a97352e4a7694af07ae2c4a2dcc5af0b72196a8b4c2df22d116c62d485b0aac352dca5e555f9442365c515555d93be0b1ca6e441b88c2105420d865aaab7006c00c8112aab30a344fb5557895a316aaaaca63095a31faaa9c70b14121b7c5a94ddf877e377a928d2510cf9554647782bd11d54f169e2830ca37f46fc81549978a3a14644cb554f83d2094aaa6c7791a39552e29e830ca4df0efc93754f18b5e1764a9f802d05be05640a4819b0621) (q (ReplayFast.packedGroup 6 0x56442ba83db236940c6070856d007644dc9a9954a87db052c070903107da44b416e825d27894e36a9b858ea25b03841f685911036341c3bc8a1d14d603240d84739a0620fb439c4f079c96096c5a28ceb87da4e422b7c56f0c72359c07b80970b0e3c1c31781dd07721cac1fa855319d60384a5a846701b635ac98288451c96096c5a2953d2b6e561a675cfcf271a119c8968d6b254200640278ceb034d4e3610f95b123be4e346b5843b08da11bca78865aa71b2114725825b168a56ca91dc6010b793c1e31c867c8adf18e46b380f7012e161c2188461085e07741dc872b07ea53bc33e8ddb1e0e47f498b856f05c24e3491d94df2b123d4a91dc5532b46163491d881b1a0e1b1c53a538d8aa61b0436d923b29be564482187ad10324e3291dc5532b46163440c881b1002341c53a923b14e13c1e2ed842d23be566231ccd6701ee025c2c386770cf23f3c31c81dd07721cac1fa8f0708ce3c0ca5a959e9e0f154ca778fcf2b62038478394c126ce53fcada8a7914ba1e7497381b11e3e133c5d954c18b020b740c1834526b21b4c9dd4f07908a20bc037937b26ce537ca6095b50232047472d46398cee025c7e786791ace03dc2c3843f085e116430981dd0e56479c7838638ab9b049c09081291ca53c1e07085190a2632645aa8baf1e0e322aae0c5750eee1de485d881b03824e36090858e8c730384ad186390e73280c50489dd21362812312c1ed0e71106e20d85b90c4a4e32ad5c04d085154f64379391a7224f121f6c3ed1cee048c779547d9ad610f26edc48f1bb54d9e78195a3298a55749b3906d05023c926d7c46f1ad51ce61ca82e10e71359e1fd862d81ee44fa137c4312a790626137862c81ef03dc2c395c128fa19dc6d780970cda19a407b825d0312392c6b383bf0cea54640e895aaa95b52b4ac381291ced56ae33286690cee19d42c3872f24364c04ad54daf9ace51f407b83bf0cea546433286690b0e0fec39781c924364c046d74d67a8fa19dc2c380f70cea19a433284611ace07441df95190e5e572e98087dc9acf0fec6b3872e968b572c5a2850b168d572e28b851116a9378e6f18426a6ef16f41349376a8fb025c07b858703a21614a3e55a7877e48faac3d4ad1eb151f6a3e872eab07193c33e557f8c9e0efc2f984a72a3214c42369580aa3b44f4624547d894e11b4327853129ee193c1df867d2a3217cc9804f458b5210f21f6c119023a397207bc0f7012e161c1f64d578a7e14c427543ed83a2161439793e70d6215a433a84a70a7e058c27540f783a2161c04b8d572a3a19d42c284a70a7e1cbc38783ed03d2180403880f726061d9c7a243eda8fa025c6ab951d0b0a19d48fe867904b6392c5a183ecaa3b19d42c284a708da47f433c843108c2176c32d870f2a3954f6230951d878255fc00f804f1bce4c0aa7bc3c10e3d52c6a818874993f327c2c754438ae64ab292cc3e528853d3e1c683830619062610c821b07ca06248f843ed812e154c07089f7214a0f9c07283ed299e54f4a6f43ed8b2240c440c93c5216e52c41f6857325ea2c021f6c3ed05964a2c5844d57a8fa355c7a790338cee09727a7d47d1aae553c2c280970b0e129c33e853108da17ccac095a69aaf07446ab866d13ed355e2c28097094e19f4298846d03a2496231cc63904863b6475e8e5d1aae39da31ccf4f20363c5431c9032a4b317cc2c3872f0782496290dc3c10cca19a4233856b1082561490d958b085551f61fd83731c9227da92cc71f260207ac89189f69b5f0efc92c4d67877e359c42095192601359e1df9193009e560a04bc4a5012d29fe44482bb1119071e1e7914a81634bfc53f40978162071c2c3809703921cbc6d783df02c6099415883bf1ace19e412e830b05ba21426d7c0970162071c6d786512b0e4e7c0b183bf034e4d241444daf812e02c4ac381c7077e4d840b194f68e0b15442a78b52812f561c0e380b10b0e36bc04b81dd07721cac1fa8163021e19f43178005034e51f4324863d2406547416f8704aa3b0c3c355951d087255deae28190a8fb16c4185825d2b95025e2c380b11b5e561c0e381dd07721cac1fa8163294619f43178005034e53dc04b935586161c161cc82dd26a9025e0b194f7034e19f43178005012e16c43b3843d03061c149648e4b16863d4a04bc163034e106c21787010c4a462404b4daf816219e46d784670ace3c0c9da842123593f6e25782bf162936be2c380b10cf24f9c39783f50772561c0e3947d021e496c6d780e1007657340b195cf1fb637ccabb55cf85620e5418786ab2aed57360b193d9244d36be304860d1b5e572c18686ab2a39572e1ca82dd1c7d51f60e380b12b0e161c0b193d90cf24f9c39783b906160e541708f3f0be651f2ae4c3b71735571e7eb825aab8b0b7c0ae830aab8707ac144558982525622ae0c1c92b4d561e0e881c70352161c397919d0782561aad3c1d10e5d071e2c381c72b4d56fe97f8a92ab7b4bfc4f255af88a235228e8c4c123a1569e1fd81dcaabb569c97f8a42a6d3112c8245367a5fe283a736c4610836107438086251cd9369e0d48da69a330ecc68c41c78162161c1fd81c71c171cbc0e4c64f27cd071e1fd811106e627da0ded3690486091c6e140b1837a02c40e48e0b0ca21cac1df83f507f6071c6b192518ca256e20e3d223077e0444083810d038e) (ReplayFast.packedGroup 6 0x18a42c3872f0782467432e83e9074237cc16b90e9081a064c28485732afa02c4a8f9591074e0f3c20d92c504c2465a058c705016110362a980b7034e10340c8842f299e531c2b983a7079e44840da4711878255bc071838d0a69151e1c183448a6b0f0400f804d2b164c0429a85df27b510362b9858d103242dc96294ec860b0eccae4427199ee2b120a2c0210032038a0a1d2ff170503de95481b481ab161c53c872f0782467404b81cf1aae03542a9814505ba0d9c07b80e701fe03ec097803b0286060c312842f034e56c40af802d03d2265c9e1954f2ad60c14725426f8c9e0a320a1c0970b0e29e43978d5701aa051416e836701ee03fc097803b06ce161c39783c105ba467418686a90e22127c0a140f7826a09bc07b958284df0f049f08fcf01c600a4056826f0cf217cc79f958084df0f0433e870f06190356233864d2b0a15ac78180d50cfa175c22c842a828b29e404b81cf0b0e1cbc6ab840d07d20f048ce814503360dcc13785810876189421c827101f604bc24f803b21c600b42a3867d240e54fa2a3c715291a4c0a138c4390b0210ec1e08fcf043e04d46b585090a8e11b436c90e32b0237cc95291ec84df05141b9834d14f2025c0e785870e5e355c206826f01ce03fc097803b04e219e4146855310a909c61f485870e5e0f048ce867d0e2a18ec32782711be60e8416f93a284df05141b9834d1aae025c2a9858714f21cbc20681cf1fae09bc07b877310ab5504a8f959107b6336485d87d310a91dce3b9951f2b22212415e82c12af92126a8f841b058e14645b54773a0163a443b9426f812e161c53c872f1aae10347eb814506e6073c33e870f0c9e09bc6758849168a533c16082c72a192126a958d9e8ee7106ca764145812e161c53c872f1aae103425181448c4b05648b444a39fae04da0a2cdef0cf2025c2c38a79028a03dc097828c828b37bc33c8a79012e161c3978145085e10ec1e08e5301f617cc30a93d926b2057c8fc43058e2255120a2cdef0cf2355c04b855314f2073c2c3872f081a0fa41e0919d0ee61824306884901fe04bc01d81450c4a0c320a2c3c10d521c440a282df060a48820a2d2410287128c2cf81450992050c0d34849826a1894424956f015a0e823b9d5b11ca6039c09792c90ee6533c5a295911ace5392729cfcf0be64724a7b4def94f2025c0e785870e5e355c20695c70b0e1cbc1e0867d0e1e4f0c323863b0aa60c3417092870cfa1c3c327826f1fae392c5a294b91b3f53b4805841a881b0f0408182b31f9e04d49d281e90c020dcc93086790c9a1c3c327826f220e211407180270819355e04b81cf0b0e29e439783c102c64f9c35881c90ad213b432684eb1aae14dc25e821f256e039c07f80fb06220c4c1b9836723f21074675c5532a8255842b98ceb29ca359cabe82bd0835359e16082c716d212a45b34ceba97e0f4c0e0878910ea44f253dd0b7227929e60ea809690b702c42ba87058e0a163239cc0eb29ad1c1640c90b725891a1687685248c731c2c43487d119bd18b61ca8d068a7b341c3ce839521691286aaf89e0891b03ac8ad441b96364d345884419aa9e185220bc11d0232048472d440d9ad610ec42d40f7877e19e4a8c80f70e5d0fb629d8545094d03de33b8fcf0be619e4abf8d9f2b01025e206862d07f60fd420d841707da0efc33a95190cda097407b809710de392c2a98f072b4e368c0af816302b22d1421d918b005a0344147441787da0efc20d86752a321994334866d0cba103431683fb04ba0fd407b809708c210bc21984a1093a21bc72585532b4e105420c84170b7a1bfc17086850742462c2638159029215240b4848d225a33aa20dc40d07da18b41fd825d07ea1cac07b80970cfa488c8cc886f0c5e392c0028705083614f45a18f070ae6163c40c881b21761de485f955306f20edc50494c31bde2c7a29ec3bf0862118495782e11be60c2c29e8fa688370efc01481ed2b86072c185440d87da0efc04b85870cee19e47e795190be6106c1fd86391c264ddc31286150dfe48f409b95a7081a479a31cc58707da025c33b8fcf0be6106c1fd867908b2479cad345b78252049c729441b877e19e4a8c86771c264ddc2db95810e5d0fb61f68587012e03dc6b3841b0cea4f9c334866d0cee058c0d3872f077218e42b791690302060c8928e4b04b61d9c7a98b4304924d5231cc163034e10bc21995c51d45106e0b181a71f9e087c03784eb09d21ac435986ab0e5e0ee41fa841b0c7216046b5843923fa11b4ab946398ece01bc4228f652aed106e20a8459083a038433e841b0076009c736456f80de10f21f6c56f0cd219b433a865d0c72359c07b80970b0e07741dc872b07ea154c39c83ed14f210ec12e821b1c9629ec783ce4b295a4e4253dd2eb298e0afc7ed914b07b629ea53cc675049219a43368d6701ee025c78386291be61b5c52e825d0436392c7b28b45278a55f47ed958694bb008400c80da87db154c8189137034e052c1f694cd2b6a29e452e81b0a26f161c2b680e10302060c9b391251c96096c990503181c2154c783c8451e0d0fb62c3856d01c2154c9b383ed05ba15cc07095a30b1a536c40d93651a0e29aa39cc5531ace53bc33686750cba03dc04b858708c210bc21984a1093a40c412484171af637cc314873929be56441ed95cd22951ce612e8738a25b))) (q (ReplayFast.packedGroup 6 0x13d4417825511f1572e2d486d6965b0e4c1cc86c106862cb2ae4c3cd0752154cae081b4a83b12f4273406787c6099416e8f77229e06b453c93e1005a019ca0e55c5872a0e1c185475b847609f43ad5563819e558aae1cc69184a50bc6484f339e66570c79284771e41570e23d847d20913cce8368f3308f2415a1bdc37b07dd19061d28640ab770d9c91855b7869a5062ad9c513194556c666f95a7903242dcac9c5732b25568e85b9442ab3f0ea48cb559987ca05ec1b3924aab271b1c95648ed8d8223b2242c55319be1214ac4558ba95e0a8c382558987524e3aac1c23919990d8e1ee8362aaff146497f54b18ae652c21b1c363249555f6772822704824042abbc3fb04b9214e4298ff3846e08ec1118ff2aae7144c97a438187b60e02ab5c103056555862b992f4865f0aa4197555f9aea35b42668d84aaa70e7414550e5a1ca1492752c239044608ec7524fab9f5608b4745521187724842aa5c27f1e1955167f3822f1f7555062e18043047643e23d5c0e70f5554f6097803aaa6f02dc09a552b87660a040da545d899a5172a90c39d07160a2aa86c48507dd4dae9b583408f073fac11190168b171e0c2c54f6f9ede0ff26c1c3e51b05434e2ac86a321a51c661e1864f0e3149f61e1927c89af50143ff84d6a1e70d7435083ab21ea43cc435837d1b6153c62b494df8e56193c88554c38e562042863d0c7266d1bee94786faa85f0f3ca17521186c64842a1ac3b9298550be1d2942f2869536e16c83530651535e364835903f63fda74bcfb7045a3a5aa66c56909d1531e86c81b2a9870b741b1830ea9830f741a054bfa20a1642a5cc3d90e0952d61e78ca2a96312b42c7545d899e3e42a19d0e50f99402611d8223201145c61ef9170a83f0f7c87851f98b9647e29edc565278b15f42cc53c384fa3cca430c04310c14e362ba83d327194d969b2937ea7530b741df830a8d0b1a1468e4d5986ce35629d1c1e503ce1ed2832c0c120c94e4640d8cdea71f0f3c1f7538986c203da9b3c3b70ef242fc992879ca6cb43b44424e3d816e1d5a3c7c0451c790cce2e5878e865f0ccc1974079822e01e291bd54f11e91d663588480812311e404845cf8b9e09f43ac9236a52b13a494a84eaa6ab010c20851d78bfa475a9a9c1c5140d4ce66ea86f31c654c8670a86f31b8d436e1db90db1109070e02c8129038501d611a85e7025201d2975c601255d4916116812300b24912964ce070dda37e2963c19f1a814afe37f85ff066e1b6295cc19d19ad4a1e14f8b14a4df37f4935c4411c2138867108dcf0dda36fa91dc7010dfe48ea930c6ff2751496e65e844d1981493666886ed198149066f686ed1bb9345e69582ed107f38142528d1680eb181c03a883e97ff2ffc61a83531815488638086ff2711388637986ef1c3917c637f85f09ba337446ee84431bf13746223844d1bb11f8e3f186f30dce37423f1cdbf0dd2388225bc4770b921f8c25b521b80c6092c05051f984fe457a065c05d045e0a740654f0584fe3c122fdc5dd1fb517be2f785fb04ad032e2f380ca9daf0f3c2a88ed6a3eb14642a68cde90b715d442d51ed8faa1f648dac779217e1f44416833ea32f0d5ca00513388ce44ca430c5d110c11e3e13f82390f1d45a618e8940a2b7013c8a4c049034d44de17a82f71f213d8e79781191ec5169601a85a4907f0164116807c807b11f401e883f241544b613f8292a05b20a481682fb1ef944862858cc6a1d347d495650c18ae652c49564ff5a1ca4ab27d9c2251d413ad629f853109cd3a9e29b8598846308c474a8eb5044a3a9a118cff5047a08c47d94ff59f86089c7fa50b5a16a090c11c8fc2a16b3a5411b8eb4a06715cc64f50318ace139a430c8610825086e031821aa0170eec9355003877a1c627edc56121813c1e1df8d7e9daf0eac66f8ca31036209485f87491d7b492437283ee89030b741b3924c85c30b842404ea3877a1cac38e46418b221214a1a44698c8211a2736c6530d5a1c7a729c3db251537be1d294329b9315c4289858c9b3f0ebc0d94d6780d24ce26abc3d9194534462ae938e99d70db46e4430587520c12673c36d283d05d60ad8174968b042495c4b3385ce5172337c66f24b529e61cd80050c5e0e241474805a4ea2012436c57710d9265e1ea92be91f305a4599413f87fe04fa42dc55119cd215603792c690930f545e540f7875203da3b9c23b0446400a38ac5d50fb91c461e58d108e0b15cc8a4858c8c5307a4add45359d7a110c76b441b861a00341854219876a1c2206ac3b3036902c606a86750cd2199405882190b0e0dc439783c12a320684937421981aa129406a86750b0e02c41b8872f27ce19b41b98367043219943348677012e04d40e7819b0a6a486c2b5842f2b02106c47c45358b0e0dc4397862906ce0fa429a93e707820dcc10c834d0cba154c0718029035a56046f9852f0a5a43a428485730836216cabe95912a3e0f6c39283a723e9106ea95956110920b04a8f40b181aa129406a90330161103623395848163025c06a81d50cca19a433a85870e5e02c41e095192b9502c606a8677012e19b433486650b0e0754397886f1c960f0405888412a424c02058c09701aa04d43368629039e19dc33a86690cca161c0ea872f10de392c9f387110042009c01481ad26025604297852d01620b74ac940b18aa6) (q (ReplayFast.packedGroup 6 0x65c24982890cb6176433a82ad006e091c04885e30c5634f44198ce100fe3412048cd8101223402156c2ad1999065e00781410612110c0cb82ad0cea3332156ccad0476010c2e187010dfa178c3159541106611cc884879726aa0a4c0fa82730cb617643518cd0832f003c01e81410612065c0f484430b86091c15686751b0218ac4199109247647cc2ec955e855b003c01e81970252091c221867519f607a42a286ff0a7648ec31484a70bb23914156832d1a8d112e95b886e832f110c2a2853b04ae112c6b28cb1047604a44ff8675032d112e22185c3073a0e4c117867505622c5414f8d81199a010c03a43099ada17141848d95034a32e4199c451006a01d2184c1e924761764920424b83d24baa0cec045073215040f481a300c6486c0ce81492549050601e839d0a8a0e2c29986fd051612440a08dd91ada37846f281e10b9609fc11d8333174a2e744898b030c6211ec676824b04ae32e495f80351be21dac2f286c30b4d092e1258308866737446f04309a39636540658d12828314cc2a28491007a050418485df0666112c964844b0e021bfc23b84430406264c33e8d850b7a17dc3708d8888970e741c5828b0e021bfc6bc8dfd04fe11dc48a8d770cf90cce299854509220e741c5828b0e021bfc2f085bd066635e46fe827f08ee2452199c1e90bce37446cc847713250c2601e81410a661514248839d07160a2c19983090bca179c6e8840b08ee2e7413f8d89257e3592205ce09257e3662199c39d07160a2c01e8d791bfa09fc23b926b17390c26299854509220e741c5828b1ba21724101882908ee2e741408ce10612091c1648cad0266296a184c6fd0c0e43e44198041221234bc205830709961ae2101c5c9008609fc3cf41418dfa38046be8e270086174411d84430282080c7e4883322121e5c9aa81f509960bac35c42038bca179c00092bf1b49050671387010dfe177c71d81410bc2179c2de81e91b4905066be85d100863f24419807fa2121e5c9aa86a303e900f60078701073a151437f838b0a6600f40f485f5049a4afc2de86792392175c33b828b092201fc6b3814104060c2471d80010dc63852184c3091b0a36243718d74861309fc5818b9d047211dc23e8cbd239633c2101cdf11bda1b8c6ee41418a66151424882031bb235b46f2827f0482472c0a0847b19d909066b68dd90a8a14ec65c823902524adc4fa42038a66151424886ff0e0207a42de85bf257e080c7008e071c121a1c702882903c20ffc30c85e90e6620e43c6920b225a33c411c91cb1979080e22284411c2a11dc66081418a6615040d191cb09de050413f81c3850233820a0c39907160c4c37e8ba7175a45bc5bc407f801e19dc1f6403d801e19dc2f981410cf247241ce8393056217cc30a85bf07160a2c2998545240e12442a084e7027e0194a3e80e72396070c01e8829107e080c6cc403d807a36046d48e3700fe37a41118477160900f62a0853309ce00f414f82032abe35f46b6847717d500f66d28d9519ca110401e420384460a7c58a851b1631070e70c8df91aea367470e8cf504460a7c09385ce827f0e741c982b107160a2c0e18203027e09046fc8445198109062248441197904fe120830904fe04fc9438da48613150429984e71aca557c14f8be28483150429984e716062e7c09f955e84070e741c5828b1b02560c6668e191c0a01fc2278b0282830e741c5839304a219e4158828b0282333470c8e0500fe113c488820282830c241208d751b3a33040a08e14861320a46cc83091c0109061208cb1195a3324184c29f04fe240410142418442113c09482411b4a35f414f85eb00b2460c2d2424184062444499827f053e3592101c60f2441070e6ec8d951bca32e46b68de9028309fc0e1413f844608e4658407f9b0209fc71b400f9c4601fc728853b07260e642a081411bea003c6b0850909ea21146d9834b064a310c22384491c663e3c66b400f828237d4007813f08924ae209fc06f00fe39443738e33105e17cc38086ff040604fc2de42038baa1b8c726414180fe05042f982031ca1050603f8e510282080e3738e32828301fc728800f0e021bfc29d85410bae41142de843d0a1204fc9038251040504fe364818312c101fe00786ff0bfa1d9c6b0807f1c664afc2f886d71b6613cc02f8141027e0db4903413f862e388c0078d8d1bea174409f81a11aa1050600792bf1b6636341118e230282080e66b844f1c190506007807f1c66388c2fe8d8d071614cc1cc854104a2481c8e481a31bea139c7268d51062651740a0407f801e01fc0d28cd680ff1d9c6b0800f1c46363401a824100ae114c03f874d0fb64afc9308db3062e080a007c00f1baa0c242f88e510dd6388a184d3391c45003e47c8cd7001e38ccae681e9247636346ea80350dde39342ee8df50896176472088450306358402b8332801f57340f4923b1baa363447c8cd7047a00d42ea85d71c9a37d400787950fce0c2471155cd87260e641a18767068123e603288f896432c841ab8b2291f323e471195cd1ba923e647c8db303d248ecae7824f0ba6475490055cf91f236ccae78e231c66113470655cf83d248ec71193391b1a375411b838b0dfa0e6412785d526b22d2c72686a1164957363758e5091f306641c9839903f20d049308d6103f2388c6c68dd5046e14ec2a08e510a12) (ReplayFast.packedGroup 6 0x36fc6ee823f2476018c3fa88330c5638642528df91a3604842588e2108ee176470a40639aea010c6df823f0b8a1e5c14981f500c6176413f8e14801f00dc01e800f0de635a2007c05900ea00dc01e800f019608ec1018db70496372c1208d4919d1092e6db839d0a8a0e2c29986751b76371c145849104fe11dc5ce42418476372c1f685e32459080e30185450a7632d412e886f1b7604a495b89fe81971bcc01b4075807a00dc02c80750d32388203ac1e900ea36fc6e78447247617746db40758de638746e881e90e021bfc2ee85bd0bfe1f8a02cc0370482032c01b803d04821bf4007838b07321f8c7108059001a0c2c8d4405980b21bcc6608d751b3a171401a80751bf101666df8d69196a36446db85e700b2126c1018dcb0cea4c82120c03d006e06641c98399068249843f141f18dfe14cc37e85410d6e1ae42ee84e8832b1ae48d484e880c736fc17b8e1c806f018c0ca8036838736dc17b8dec833b553c9b1413faaa248da01bc00f007a067430786fd0dfe070c9f8819d0bae174c2d486770a661514248839d07160a2c2a084e7027e21bc038947d0212040c156803703e2092c0d382370396068c5838b05080e090201bc5330a8a12446b48cad1aea20a46b68d7d048604a42278b43006e12da156c13f108a060c428424b9b7e36dc2248cb483e30e741c5828b0a8214cc27381f1216a38546e38de51dce38ea0f8c6fd04fe2ddc58192d5046e373a0e1c38b07324d640ced2210b6a10620cac063007a14ec1c983990a8206640cf8195008a04cc8bd83410be235520cac399007a0e2c185800f073a15142998541051219e40d18497032a348c274819d0baa065c5bb8b7b080e37746f684d11a7106762a0853309d21bf41cc838b06161bfc35e819d032f065c6b48d8505f234ba0cec9032441065e6a582f705f634d20cac5330a8215141ce838b05120e6401e830b0dfa068c24b8d23175a2de42749445174d05062fa824f2679018e01e838b073206540a0943b04aa018c0cb819d061635e41ce838b073215040cc80990126356c0a4802d038633e4144827d141a049c6fe41c3814638446a08d7903c202ac68f805b23f637840488f951c4e09fc6fe8121141906760cf8194832f06546bc819d1b8505060ca8d791b8608dc0a08197033a2c920cbc197032905060ca8d791b86065c0a0819d85ea4b1a0cbc38b07324cfa0a0cd791b8608dc0a0926f1bc105066bc809115fa09fc13e8140832b09746628d791b8608dc6fe8129033a27fc0cb8da1032a2cb471841978a8a14ec22541958dfe0e4c1cc87670bfa0d0436c414199f23e5471340df847608bc6b240cba4b611442298df880ff157c07b407d8476088c6d0403d834a01fc01e800f028201f406f80cb1af209fc71340df995a09fc66440cb801e00f403f814100fa065422880cb1afa171401a807501be3692065c19508a2170413f81971aca032c33e84a51a19065e0f4923b0bba361437092bf1b1106567128e0080fb01f40cb8829197a08ec01a876b0f1a1f6c0ca8d9903d248ec2ee92c8832f05040cb84a50cf9065e03e80910282065c656823b0386037e422860100e2037a0e1cca5073a0e4c12b82af03e232c206fcfbf224a14ec2a080de832f14ec2a08451048e2c0c12b867d00e22114300866d224a037e19b83350a1101f60cb81411af237f47138cc50b9604a411c803522be1e443ca87b10fee473c16a83eb00fa11cc2598587233901f6026809100fa347c09780de80fb35e401a82390252015403e819d889e38420cbc1410122151429984970346065c6fe8e27198a33e423d8129142a34cc33e41978282068c2998545092e02440cb81c3047606746648ca108f6092c58289150bba48ec12b419d88a204a40ce424b8346049c0ce84512499070e6be8cad19c211ec2288b9c8347068c0e18d7c834709fc13e8cfc833b19f46998a12832f20a465e8cf1047620ec3c687db032a36640f4923b0bba102c3708e06832b016468b414181221c0437f86fd0bb63e5432d86750c52095c0a08195105232f46788e051b32048c14f875a832b0e741c982b1032e08bc0ca4197996235946d495af19c906562f38195032e32b46c08ce108a20a7c0189244832f171413e8333194106565818afb08a20a7c66641419af237f46628cf91c563684752812904fa168a048c39d07160a247ca955280ff00f437f814100fe35e46fe8de1012209cc0ca8cc5088a04a411c875f00b2092c6d04195873a0e2c14482731af21744021819d1b42088c8af87950fce068c7088d4108820652048c03d00fe37846fe926b007a01fc0a0800f032e35e411c8cc5044636840d18d4100c607a46f0839d072614cc2a08e1109d2133c5cf827d057633e45f1867501220ad20cbc03d00fe37846bc85d10086050438086ff0a661bf42a08e11032e196c2398d370fd21d040fa82eb0d6e38b427384cd05d61bfc37e86bd19061a847164197807a38446bc85d1008614cc37e85410bb24c5471691dd0fd21d0496a81f480ff050400787010dfa01fc4148dd90086174411d86751c0a178c0cb8dd10c565504419847322121e5c32d935503ea176426592d51c0d065e414823b1bb2010c139876b0f2e20cc6e8862a80ff069403f4091808a0e642a080ab23ed01fe00781410612110c2e18701073a15141c585330dfa)))) (q (q (ReplayFast.packedGroup 6 0x4bda1f8c23103aa15ec1ee83c70b6a16ec32b86d907e207643c1883911f2526413a888891f30b643c28789291221d489e89209073241c15f88968f07240c15f88908caf08c41ef890112520f741ef892d0b6a16ec36c86c906a6195c0f788ef06ea09d232bc3f11f89087604c821c8c730a8c14f8f4884eb1b241d68353132e09d47e245b984c20eb44cb45458d42231a1fbc51d25fd08c611883f70c72075432b800f0b5e16ec37e86b70a8a007c01480db034602fc2dc8d0522aa16da32bc5af0b761bf435b87f7112236140078e4d03de0fec32b88828c730fdc2d785bb04621bf435b86311c9a1cb41fb85af0b7608c437e86b70c6236140f48dad044623ac492800f120624842a885730c2643d4a1d885f06d242dc8a1890687ef08c41c586fd03da0dc406fc30b02c653ba03ec1e901be01f46bc423183d607b411883bd107108c6118863903d600940f683f711f10fe60f48782846318e44998231077224942d785bb0d6e18c41dc890307f2444c8238feb029644da118c639046224ce0f5802503da23e61d088d5007508c61fc863904622354140954a90bb0a0442e48d5803e00a409980da90bb09fc7844639846221741dc83f72a9e23e446a81d90c7123561dc83f72a9e23e400f802911a923e62d785bb0d6e07a447586310fcd235614088d503aa036a46ac1e904fe3eac1158efe8c7307a40f588ff11f607542af888325ce1ddc85d81d1118215d4246863891033a6c1168fba90bb07ac0f688398742075441c45b78b6e256c35189c890b707a474845b78d421a7c4a74231800a438c2db82308fcf1f9c74b410182020aba41fcfaf045e3f72402c1e9100920ee0f49544900b3f8c1178fb68e9b3f0c13e8f1684630ee440283f707f220ec11881d5111206640f7874d112e0d447e34231900a0fdc0f4885303d608c433982b103aa29fa41dc1d5112120164028619077216bc2dd83f90d6e20ec04c88890fee4dc413e8fea9077026445e480583d2201430cc1d5110516de00290e30b6e1862402c3f704a5186610e8619100908760f4821c900b07a40f588eb057e18e648288ee8b6f0ee431c83f7022a007c01480db033e06640ec81d10e9a18642db88ff11e623ec460883b0f3a0f4c2ba81211c8d18e631c83f7287518e61dc83a30c72049c414827d03b2074441f4639803e00a408a80db04a207a40f6809f26d607640cc819f107618e44ec880526e118e625789a50c724dc241dc1e910523c3c7898efd10763be241fc9251242216c461483b85ea45a241cc01f004a00a406d803a906707ac0f683bb2a3254b41d0480592ae1a844ec47f7917a1a8444847f587c20ef487147e78472088c75447e382aa23c2029c3bb003e07ac01480532a311ec60f481ed10b91e7e04c954e8f2b0d3c31b94028ed7074c43e475f8ef242fc10b475b83a623523a6c1e903da53023a0c00f22651cce2bb92ad0c6e21c2377c56519661934951468783a6231a32bc613287518e64a486a1134918c648186a1124918a647886a111fd186616481e903d60b34161890b12020f7c48245b7817e23aa299c34f2929105e358921c8677081c7b24247882e16dc73a81231de1025e3648a4a807b00f41dc8397048e0c2a01ec265216614cc19d83df007a09941dc8df3048e453c1fe83110bb218640978675100a4e5404b4619856a38e41574533867602dc1ef8265077237cc01e90e3229e0ff4395872d264e357c0e29199100a04bc7f490b314ee1a643179370867709941dc8288865b2144a0f42e1838a2982123c265007a0ee41ef8247207229e41d0424784ca42cc01e862f000a3ddc1ef826505c216a432b832d055e091c19d81d50be1091e17085d326f909162998247048a090c74942478a663f041238e8a8a6708dc75942e187be00f4317800521960ee4871804b05c100f61dc83990dfa1bfc186803d2aa6176435a83b907320c2c1ef839d007a0a249f083fd02ba186201ec1d507720e64185830d0e020e742a286ff0a660f7c314803d01c20ad415791850b3a4e82315c2b524ea042a314c3b907320c2c0a5830d001e1bfc37e819f02c61ad49ac85d91ade06f40d18b0d25562c1a30cc39d2aa60a2433a88048bef0b7403386ff2aa6167418645f18042006406e45e98a1e490a2f2c881037d178e2b08415222a14fc27445e182c63f6a2e7c2dd06ce0c3a2e5c55d018203da2e4c3a910e221d43bc8789289e06d22e1c39528a911a6136846889b3146c203855509b1120e2aa8407090516fe2ea91108b4f13140c285088b4b4a2c2d1d0b12b11135e2a98cde899b15d424644b784ca0a22259c3a9298e562224dc169089742ec8564419869a5622205c779217e4dfc867870887db0f0438d433d8ab2055426b408b812a022c016433584ca32ac87843338b3a1884353865a80f318846bb403180aa00c403c4309827a0c643d3876f02e10bee2a6858c855b217c43490bb0e8e0704125d37f067a1e72101c57b040509063bb885f042f1e7444280b70c5e34ea101c3db217642dc66c872503eb039c32e8d4282ff05dc0bf956281970ee47b740a78092019422d843d23b60b4421440758aa215cc651858d06f2565202cc5510c7100f602580a6806f0124213400f806e00f4380805903d2003c3f191d71c41018e9008345042d003e03a805903d200dc01e800f1aea) (q (ReplayFast.packedGroup 6 0x16ec48a86b704ea0f3c4b1896b0c520cfc889886902961d1c7ed879d016e18c4a2287f706c21be43f1879f11211fde0f582890706074c41c89290e22231a318c35d129d18a613a891512c616bc2dd86b70afa007c01485b70ac212f4a0e8fdb02964dfc3c0886b110a18bc3148631051a54641c4838b241e075c06e4629858e0b2c314879f0fed25ae2af83a907de0fc486d80f70faa0a0431b863092cb0d741ab894092c7256c1ae83cf0afa0ea41f787d30faa1de4a0289c9097a074c69088e4922b245406f49498c6e1e12496c8f111d6240e1df8902923707b48f4433b86ca0cea48ac383077e075c41c9570920707b4399d11906191b5e0eb88bc8b4b1fbc3bb427584ea0f3c2dd85b50dae07a40f685a5069a0d741a3834302d20e0c1f280df118e254494590b927d1037e0f680de8b4b0f3c39985a513a51cce1e783a90abe23741f884b30d321a840a5873312a123761e785a48e670d9c1884275875207b41e782752b121f4c3ea90b70ef242fc94589d321b60fc49bf879d21ba18bc34c814b016e25441898d3b077e26ac064891a84eb0d341ab836112de259447986c70e6609d2455c8bd24ce22aa46cc7d311ab42ec85b88b0916f0eac6dc8708914321ac3a491968df706847ed46ef8aa21b761d5835d218e43d235dd1031b910fc69db83ee87c30f8413a85af0b760fc41b986b687e309d41b686bb11421bec37783e104ea16d436e837307e117a60b785e887e30ea40158025032224841a681e9034a075c12b8603116e238446588dd0a261b2c1f848b791a2273445b896a91a30ea449948b78d9605bca6d8fa50a26255a35dc6ef07c21aec13a48b199b24f4c96246bb8dfa16bc0f4801f004a16ec1b981a1034a1aec12b8569097a13a43f088b10cee1604168953d23f922c637e801f116122863778275043a07a41b681a503ae095c4c48553114122c63f082d107121c72450c98912be184c1fb89728f071ddc68e46fb839e1bbe13a83730bc6087444e83e10d3209d41a685af03d2007c2dd802901b60db40d288970d6e095c301861311421bbc45b851d0df6567a377c3c90e521bbc3c188a687c3178c46883e1039e074c45b43e184ea0dcc46a88d10bc609d41a683e1039e068444485531122225c1e482d92b3e3464a5387d9114e22ac3e8884d1b9212f445848d191aa178c13a834d06da0dcc0d081a51242240c48a892111a208740ee88d9118e255c4a0857507de17943ec816f0fa224b44b0894e91b3248446c88cb12d6154c1f787d50fb21de43e894051b9224b44b148d985b2252447094a70aa623641f7856909d61f6425e87d11b9223724a4c2d929b625224b0c51905f52526a53892d138624ce2ba855307de03dc3e980b7217623e40e0492d8ad213ac25e89cd123615d42a983ef1a321f644d587d11b9a163428e899a922b075c448889710fa0b64a6d94a711623f6c45549039206075c48a4921879a0f24465490391a20fbc3ea90bf1242240c86e892492430fbc3ec87d10faa1de449089d912b6154c6e48d19280a274c4db927f139124861f787d50ef2157ca9590da922b007c0148889112e036c45e87f70792217486d49118aa21632482c14b1fb523e6073813491ab178c13a821d113a073c466834d03d2007c1b6809906e606844af8257128a0b64a6d94a7130625f425e84ed109a1f82080c1e903d60f9c08048d1874a0e9c48148598ae61c922f1c27506e6178a3bfc5650caf1ca48dd45e387c209d41a6821d0336178c485894512be0b64a53897d0cae26243add2f714f61dda32bc95f128a16d42dd81d3119a536c4c1857d0db247622f1c1e904ea0f840d282570342066c1a686570c06178c3ad959f0faa1f5c3bc87450df21dfc25e82cb124215f47ed85090d321b0437a477f8596245a37cd40519e6240a2f1c115003e00a406d875b2b3e178c3e987d50fae42ec3bc87450df2246c67989bc8df31b2c6cb86f90a1e270c3b5c1d311b11d6e16589068bc70f24acf85cb0fa61f5c85d87450bc60b2c48d45e38d96365c37a86f90d3214542f189b11b9a26822f1c1d30eb6178c468465787c20b2c483959f0c3329ec3e943e186da09d60f6943b2a9e1e7c0cc809f04ea0f8467f957087c3066430181e90cae225c44488a107920d5c1d38619116e14747f88f9b064a0f8230cc89706ae0f2444481990ed6235430c816f11621e0c3bf88a68f073464444477f8afa16d42dd8563196619e424b86d925d9195e1658911120e0f241ab8657124223542e589151a7e19e469d46578a3a12bc8134275aa9e027c2da879f033e08742dd81ed121625cc44e865712be1dfc3c188cd10720e0c18586d9128a15ec13a483983d207ac4824783843a242c0e988d5131202fc28e84af1e491dfe44e82bf1261195e3cf889d2a9e06640f481ed106a0d1c67f88cd0d824d2c49843e187c20fba30ccf9304fa3bea1f8c6f910b21d248cb933711950f8694786f88463386cac4421d843a0dc411885bb07ba16d436c83e107be07a41f886570c32535c475465783d223bc36483591fee088c7e2461985760afc30c43f1aa9e0874118838303da4cfa1f0c21d04620f741c181ed120e0f84479836f0616067caa743e187ba0f7c15d892c843b08c41f083f107be231446188c704c20eb41ee88cb057623041e382d9043a21f40ec88e10efe) (ReplayFast.packedGroup 6 0x232c42180f1016e14ec0e18197032607343ab8a8c81e30e2c1f186ff096e02dca908701223a099415791850bb6174c2ce862f261e17dc10888e10cba232c42180f103860e940cb814b03260d1436083cd0af61c9c4388779035d070e3ab8b2a81e309cc14a80f11656505c59140f1822a070c09982cf0f5e1ecc3cb91cf052635a46bc8cad1052110c07848e1870a0b8c95284b691970f8c13282af04221bf41e188c5254a06aca0d48c5878612da2fbc3bf0bed230e1ae80de917b0554259479f87c61e7a2f4c3d30bd1070e0e18d6c914f055486948978b821c4a308c3e329490e76308839c912315849e2488d8ac246ea2d3c5830b4d21f62b0941c8eb30f043ac487b8ad639b2402c5d523550bc61c782f08c8b19146e047b1a64e332a3cfd27521891c562c093ba8ddf0f448ca45b7aa92378a2a2cd7b26ed0fe62e98e1287470f0c9c5439d86e635ba19ac5d30e290bde1b9923c85e30e7471a42ad85a206b40d5843b2ac600b42109160853712bc14cc51d0c810a5e2c093dc850f49e40fed1471ca504bea0c87d281bf54342c6405381ae49ca00fc8c300a6007a015c6391ee20a7480a401f850e230c0f5801f2a320a3485983a3078602dc156802b0052263a015c2ad016e09d406f82c507960b040fe80d710fa0d3401580b703d21e743bb878110d60cfc17882f70f920a5c14c812f1e8507f645e855f03bf0d7407b40df927a00a62af879d0f0221ac87a401f850e230c0ef802907060f1c0f58289016e18bc3278651003e07f449e89350756156c385886b0e920fbc1a6835d01be24a20fec2c5117a229c1d5855b0e1621ac3a483ef069a0d7406f8890803f007c48a8757069a24f4160802b8f3e23fa014c62f03d6193c32881fd04ea00a449e89390eae02dc14483bf055a073c37788c48053193c1e582c1005223fc3cf834d039e16da014c3cb0c9e0ea431781e9110a436c42f8869069a1d1c481937f055a0bbc17a87c9052e0a6c7dd86751f69007e13a801f004a00ac01489b7126a4ee41e582c11aba23dc1a6879e83fb07f449a82c5114d07f600285b50b5e07a42dd81ed03fa377c1568335058a0f2c16088bd21b6220c3ca834d26d6225a19ac93d111a0b56060875683fb003c1e781fd127a22341d5855b059a1c2c477886b0c261d24aa1943a83fb0b1416088bd11060eac2ad86130e1650ec435834d1b61077e46181df0c9e02dc3178757131d077e46181eb0512230c31783c3131e1d5c14383bf128a2214434874726fe19444bc80bd119616bc0a68039126207a42dd86b70d42077c1fc87e70cf206947f9880483bf227443d81e903be23d416a879f0132095c3d7836d0cf21cdc4af81fd202d0a1e46185450f620cd408088cd03d207ac14388e105110a1e472862f016e0a1c3ab931d131d239608088cd03d25464470c383265d0cd60f481eb11c20cd4a8c8383094a0aba470c89d03d618bc328897911963adc14448cb8bc6263c2ad83a3287e1c2a3d8c8c300a707540294545918607a42a287b1020223c41e785b7069a1e7c47f88c1125a2524a1e88b08b6f0ea41f787d50c6e16dc47f88e5013224ca43ec01f004a00ac01480f7122a154c9dc479587521e523d8c1e90f62194441cc66d06691ec60f58eb705120e0c41c454583d60b342a288f1117a0eac480912310f915161d48101120223c44728275079e18dc47088710faa15cc956854507de1b04465834d0f6124060f487ab11b20e0c1a6822b046e546442986791f75230e0f4821d12160f8447587e305822224480810111860ea43d588d907c60d5448348d991b24cda3d5c1e903d60ac4157865d0f55245e6858cd8922b157407b483b83d220ec111823b202124160f48fab044608e474e483390660872478c3c32639178e2f188c78786193ca8c48ab8162071243cc1a109d11fde2ac815506ba12ca3fac3af0dbd178e2f1821d0fc7563416682c912151dae1ab88f28df707a40f686c10d921b1c4af898303060f8c1a546f983521bf43fa46bd875215740d945b784ea2762156c2ad128915161db835507dd10662888cc6855b256c156896512820f244b542ad84ea255c0f481ed055a0f942a2817b06da0d2c47886c10b6e1064ad187d28b6f07a44a88513034a3a422a2c2ad03d207b441a42ad8b6e132c13a895712b60ab42a986bd04ea255c2db84cb12b60ab42a283cd12d51af637286f129690ab62a988790752077c889951110be21a443590bb0fa21d246e4919712a2250420c88c7079a15d40e090ad00b604e4156441983d207b41f2818d08320d022dbc2750b6e255c4ad894f0a323b5a2dbc02b003e059c13a85b70df227622dbc5b70b5e16ec35e86fb06ba0ea44e483cf07e11bee0aa85191f151be6a2289c28daf02dc89746878d322412318d2cb0b3118a62ac84b284eb09d42da85bb0c5218c41b386870db215f4a4e468784ea18a431883670d0e0d341d485af0b761ad436b89c90abe0fbc3ea8779217e06cc0a5891b122e0b2c37c46d78b5e16ec35a82750c5218c41b38687069a0ea42ac83ef0faa1de40d9814b12361bec49282cb0dad1bee13a86290c620d341b3868729d51be60eb88aa8d0f074c4904631869a16bc2dd86b70df616dc1d4863113920fc41e6876a8c630ea4318895b280a529c3bc837d24a518c61d483f1288a0f3434346298b5e))) (q (ReplayFast.packedGroup 6 0x109c21280191e89244e23f89a7251a244a49ac4030802156c96b8802900f1f4ca2944fd8aee4a2c40384fc88ff24d423f81d30efe239a4a7c3cf12990cf6351833c929b100c2bb86c727924a2a4a4c1d311ad227620a889d0d32363c75a862f1c7a455249ac1d3085e24d423f88df1283157c4a0494586ae53aa4a0c3cf080610042bb893f8f6e21c4945493d8d321c2c3178d8e92731de49c3493583b211fc498c1d3119d24b61ff8401246615748324907882a374c08086531b8a01e2445c593020113f620186c709f9178620184010aba075c3e58777251a3474445447f8efe1782001c00308fd233620184010a561e2c0df480387564cda2f0c5e1100615ec48388cd0abe200a494d0bb0f121f4c43a93370dd64ab2466c40308021f2c3db885f10e249243718d08900717840eb81d9117e26441e68403080215ec40181c1091a039c49f8929119a14aa494c57f0aba4f744dc48038af60f3485d87890fa621d439186eb2b1117862f08803085e2752492c403080214ac3c587810382046c0da492183b226122f0c907120a17840eb88ad123b15ec2af8403080214ac3e58781048248cc4d4491b8136069a2f0c8030af6241c2af85e0921711ac10e45e18806100429587b90e921e044349249292243d434c862f1b1e242c2f081d7129a48cc449490b935a254c2928163123a0efcacf85cf12cd241e2bd84030802075c0ec889f0abe14ac3e5878104824e1c4bd490587fe100c34f855722da1f32466c7810232548a3c3c6cb07a605bc3c348038af2100c36384f910062334463c8c7100e394a481c3ab079a3af2480c3b9231123fe307825c907f402441f48fb8d5601f247bc1c514ed23d61f18207056223641ca834d236d23cea838c9491df42ec85b891691d7203c472d1050fe923562ad94b0919b100420187b684c7079413b8262918f148c29086c709f1230695481ae913b159c889833f029621a48e99172911301ac41748839e9e4dea440c04908be175c69182d10855216e2a8927122790da61f1836925b120ee1e783ab1dae15441f786eb0de24994a2148338ca243f2407c54f29611f8e11682391f710b861708c1c855b1764311807c803f007c156408b803e022a0bfc01f02fd01e600f807880cf007c03347df803e558a3d8c01f23ad1eae00f92208a8b007c2a2476b803e560239dc01f2a511c5600f94aa8d23007c34846fb803e4cc2301c01f0e2916f600f8d7a8b77007c8d845b5803e203a2d7c01f0e75042e00f810a87e7007c3d8438b803e4aba18cc01f1abd09d600f8d26846f007c986421d803e447a0f6c01f260507ae00f930a83d3007c98b41a3803e4c0209fc01f2549040600f915280fb007c2de402d803e00b2012c05f23dd007e18c807d03aa007c0808944803f068c03e81e9004a007c429813f044216d42d785bb03da0c2c18681630d6a18543958729013625f44c4851910b5068e1c1838b106607a4012801f10a604fc0f58677056209d2080c07d03d2009400f8853044216d42d7861501360d7c482407d9106009410e8236803f007c0f5813f020219e485981a300fa0c64012823792160b2444e41a38b6a16bc00f80250442040430a809b0346075c09f867900fa08da11dc09b016108de09f83191312146439793e712f9068e42d802482030c6403e801f06ce257c2da85bb0db21b24080802503d2088c11d900e820300940f48fe5045e3ee200fc02500fa0c6400f82bb12620b2413982370202233411081a306ed01f609f8025043a0eec1f995190cf201f21f9c13f07e620ca2f1cdd30a7e4d7a09fc13f118e178c11b85b50b5e0094110883b0c2a026c30146f98ad650c2301c02503d2180c11186f584723aaa301c02503d222021f0c22d1d3508de10e8025113a0b1c4444201840208b411c8f42827f239401281e9027e0f8411582371f750f8601281e91f8e088c7fc43198632009213ac02504ea0c66163801e84eb009449882bb003d04fe1a68025044216d42d7801f10760b1c16482bb0c0618544c7889d12620ed408088cd0df634244388873217e1d1493485250dea25f44bc86991b2604fa0d1c3e30f550096012888307c104fe3508944804b009409f88830fc504fe10e83bb03d60a2c31780250df223fc71e87de804b009409f88f5118e087209fc8c103d20ea400f82bd11de23643d583e30ed5009646088e511ea23fc0f482750abe23ec0ee888311d604fc01282bd050223bca4888d510bd0096012803b079a157c44188eb0d0a23dc2ba83ab0b6a16bc0da87570eee18bc85d81a3092a070407380a7026904fe47a83cd0abe220c47583ab03d207b405b8133036a1d5c07b8777069a42ec856816904f204fc8d387c9063223ca472c21d110709cc00f47e391d623d43f182bd1106040447747df83d61f7c10e48e1844a4042465d0411ff208a47e34235aafa3b947dd82351fcd1ecea4c90bb04811ebe32e9292884742dc85d857b084606fa3cbd2651ca517de85d90b727d2108e94f8d0880f71e8c211807a821f082408782b28b3b43fc572453b8ad61c7a29cc13900b61cc225bc05b014a45d2167c2e3259d070e2d48428837b14e429b915525824d7a0cbc4bf226503c6a90870107c6447413282af0dfe46142e9838b096e03c409981bc81e30f8c987838b0dfe12dc88e8265055e54842ce862f0bee) (q (ReplayFast.packedGroup 6 0x1784001855308061004984881b1b92074446f44558bc21c5c0e884548e2f000c2b985530806100498492050f7221a43c28871258a33649f48d090cba039c0b486c1119a1c5445f44558d76000c2b9855308061004984881b0b1e1ee443482030f024814473851d076e11543ce833f264a234c0a586991b9a235a38ac6e3067d1aee2f080030ae6154c2018401261248143c28871114607443b692c519b24fa468486218cba1aea2f0c6210bc2000c2b985530806100498492050f0a21c446792c50f6e33649f48d090cba261435dc0e702d21b044664621839e000c2b9855308061004984881b0b1e481410187810bc2227c38b84af25ee25d448684670ca2374c21787ea8bc3000c2b985530806100498492050faa21c41d483cf288614ae37583ee89fb0ef438a42038006154c20184010ae614aa0dec4bd2925000e00181bd131613f42bd857711c6273c0e791c7040622e22d1c0b7277913f600181bd13160f3c27e834d0b4656243e990b7120a4ab494585590d821b244e789c5281e25b22d1c4fd069a000c0de85e1131513f600181bd131613f447e83610b4617862f087d32b11178600188e3037a262c1e78403080242dc3e592ad2516156436086c9139e2714a11896c8b47000c0de898b09fa23f41b083a9079e1794ac481690fa642dc48292ad2516156436089cf281a271227ec003037a262c27e896d0b4624ec2f088b9039e238c31085590abe15744e289db13661d6437e8959003e50bc4e74621800606f44c583cf080610043dc852b10ea1e2c68745e1800606f448e45a3800613f44b681bd13160ea41f182070bc222e40e289590b460d7447192f92906197485345e18006168c0e788e28b47081c00181bd13160ea48db88d905ba178227ec003037a262c1ab86c90b464ab20dec1d503791156201840108a906f600188b900061aec4e289230abe276c2ae89b30dfa06f444c89ce837b000c35d89c51246157c4ed84fd12da1d644ac83af0d8e15744d9854b08ce074447188c71ca61eb428a887101ce268c3bc8dd3037a47f43108431120d13f600183d509fa05bc48c4923800624642008403000625043e58777038a25641d781b5016e1fd44d992e7124614ac3c59499106624ea4a0c0030af6246235dc0030ab225043bb94050d7525060018905123124d634c85ce92630ea40b785790bc924b6233915492430b641a994a6923b0b144c5491983a2238a489c6e30e1122662b388988d771aec4ac4905880610044ab49038126339c044802c839b160c11b81cc91b7197407388cda5da35aa45fc51313a922ce35088b6915b0d5c45b48a38a2614644df47b78806100492e87b68ff310c40f447b787b61eda3f5c9850a1625fa3b6c51911b51c5e44f84ad12f51aee0e281d511711a1e360940e886b0b4423386ff001e374c21a81e88bc30d744ac447f8aa21aec87a432ba26613042d74203858a24ea0fdc0651e8a476a0fac1fb0655000e101800303b207d4498820308fe25d428a88c687ff052ca1a40038006080c49041f58006080c23f8975130a145420184010aee1b1c3b6400383b2080c0fa897b040611fc4ba81d703a6227c46784ab0af6157400141f5840611fc0ec856308061004007889912fe074c2ac88cf0af61ee429588750f164b140fa8cd880070ffc20184010182000a22ad37f0abe478a17cd0bf0ef24dfc343833e840711fc10182f9132a100c20081d703a6228c469857b08aa26642ac82cb0f9609044894455840611fc22a899d128250bc4d3894b09a31ca44084455840611fc17c8995001e158c44c420384060be422a8d3f1291115610182f91292080c22a81d308fe236c28d89050e2e239a22ac59708fe003c44c820303a6237c28a894e864315f48ec420385f215fc1018321135215842cc8729137215ec2af85e086430be4101857f0a3624144dc82178aca1342101c47f0ac61fe469f8729001e085c44c83210a360f341ff83a90ab215ec10189250b921f4c3f584551a121ba4ac44321923a272a10bcd3f0e520f3410183210eee217c10b89d49133119c41584bd035a06ac21d8893843a00b421084e88ff3075c3fc488f840609023fcc7f9115a146c44747f98996080c12087f8911f11fc38b895a8ff3158c1e681d7115a22fc10183210fa622cca29841711251c5e23385630c9a1ca49de95850e2e013441347b7919a19c627a8d088caf119c2b181a90afe338c0888d430ce215bc280800f0a91115e214887c85f30be422b85610cad13463948598864314544a642f983a611fc0eb84d1079e156c20184010ff215ec49a88cd0f721edc295834d02d221d443487850f024b14684833f19b248cc35e86c106420a8c44c82f9111e48c444945e1880610043dc887510d21f644818d0889a3269c49688be88af074c23f845709a226640eb892d115913460eb855508fe100c20083a90ff215ec3e5877710be1af491984d10bc21c2445f47f992be234a22bc7f911b615ec23f899907fe100c200855d075224b43e587b7115a1ddc3f5885f0f0a548c68e8cd9016e2464073928d139604d4039932508ad1fe62aa847f0806100448287f91226234c2bd87cb0f051fe60eb87f912bf24b443f47f98aaa0ffc20184010af61f2c3db87d30ff221c426a8d090dca5622496c4ab1259256e4568905117d255e2bd87ca92a3) (ReplayFast.packedGroup 6 0x16f246ad387220a23524b2c3af0369258e4078c9308ce19442a9858d12c2321c6e98c98927317749704903884213b23d9cad90f66526463389390f091c4e30789032635115622a8712920f0744a0b8af48b8715441ef81d10ae6163c40c881b0ef242fc48383b906e2361c68385c31539241e2a88d87120d257e9048c6692b72534577471587b215440758715099914f63bc853c92b31b245c54957895e4bc24a9c63710361644ac8894f8a3a253644e8ae08e2b1eb43c29343217e1c524a5c3b50e4925263648c4a92834e649c3493d818202fc5d4474b8aea1d2c26647ed8dfe3db222ac83d0fd9098e22a842a8007000c1314539800614e225bc003096d092e001824a8e7f000c39f493b80064d4200bc003002d1cc600187308fdb000c3f6480b8006202a39bc0030e6d24961e683cb155d248e1628bec8e1b474401646a59a764a8489745578aae1a94386462b87ce06a432883bf04ca4c9c9148df32a42036418c914f0c5524760938ef69233087c26085b49223101426a490d8cba4be21ffc3ff26fd241e87a8b7c920b12b49048c9291fb24f438448e787c630ea471d5c90232049ca7248df8596542a46dd0eb1035235ea0c8818900f2a7415f8aae85fb34740aa82d903de0d4417e4455803a1322201c40308aa27bc2b98806917f1f54acf4733877e0b74399480783a629ca201c40314e611540e989ee8e4b49a4881896083bf02dc0ef44038e4a100c3958a55117e258453685690aa6163c22a89ef100e28641e1864f1146299c2548a5f0e3e1a9c35684310a8922fe1e783a908aa27bc40c8825216e1d2489e92ad07de514c52486c1069a360c51d48a38c9e161437e81a91faa15ac9de84672b0a1a342ee914101b21514218842a900f0f3c22a89ef100e299c15e8d1914560d5c8528a48900f11544f7920911451c962018587117e1cba201c8070e4a29d420188f11455100e3928a75100e49f42b48a6d0ea2299c20184a914be233c51d940511a71de440d8960919f1c6432793930d5216f42a286090cf5100e1ec872514ea201c93e856914da193c2a9858f1032206c85b87790e46501451d86c91492100c52a88c7aa4620b605b828c8e4b201c41688bf14aa1c9453393670faa20ea416c5530b1e18dc40d4725917e29541e78807076e20b485b944d0e49201e45f8a551432154c1e7880714ce346468e87770ef242dc40d92ad0dd61632403c8bf14aa0f3c50c88c714ea1c7432683c11476201c85b87250cba19fa464c58f104a1d24a2948c788aa27bc3428a67241228ac45f82bd14a922fe22a81d113dd22e63e9881910be0fbc457c9110de25442451c2bd145521fe1b8887e913f0f6c85d90b71e161f22416c7771032217c120879d110a0cfc53980b70c5e20b43c98a6c90ff0ee416e8d070bc1115622a8a2b11de1ddc44f887f1476115451588ef0fa6228ca298a54914721fc51d8455145623bc3bb88a314ea537c2b4940514d9228e43f8a3b08aa28ac477885f21b921fe22a8a2b11de1ddc43f889f94320af452a862d14ea3a8c68e8a6690ff115451588ef103215ec43f928d039229cc4b08a6c90ff29d422a8a2b11de217c3bb879d295222123f5c2dd06ca46da3dcc3ab228642c48cb465984ca0f8c7bb932f1be65484109838a88ab15ec1ed845514aa196451d87b914320b1c5028807217642dc4588723040e1b2452447b98cb228ec3dc8a7508aa29541ed83c3251a193c8708a73016e154c0ef46598f7229d422a8a5507520f0432c8a19058e28143f58a670e3a1934420872927ce1aa43578a7314da0c642a9851911ea4bfc52447eb87b6346468e80c90ee20d343bb9419149119663dc8a750782115452a83db0cb22814946864f21c229cc05b855327111ee622a8a55075215ec1ed87eb143209943dc8a3b287a1c9432e887f21d64fcc1c1958928aa1f4a43fc3db0f0a1f5466c83ef01ce0d3c15a83e314911fae22a8a5507520f6c163862d140a42ec85b88b1040e29248a88f0b110a09e43e447b9875215ec1ed83bf0cb243ac50288710f0a1f5439193e907de1b040b4834d06aa48c4524445588aa29d43dc872b14760ebc1ef929714920ef4a5047b988aa29d43dbc3bd0f1511561ef88af076e505c50c8455147618b485d8e8f0d774fa435d8cd88c5b157c3bb885f2a56221222ac7b706e20ee4a0b8a190d0a299c1ef84551032206c31694548f6f0764539478b8e560dc49f6403d86e200f232cc3bf04ca518c86b8a491ac602dc317875714ea1964533877114aa0dbc01e47718aba0f6c48a8cef2a451c5e1c790428d77000c350805b21ba444c434813902a21d1c0b8879d22ae1dba2f0c78510e234249f486c102d20d8a22ac55f0ae625842c68a6d0a3a227452f44038e564842200c4c300f9080e3bb881910be1e74992858e81e7209400ac7492b3d004604c81348017177421240038006154c00a80110016100c20085732612080c90288710f0a206c2c785e10d76115438b92c50f6e0f6c66c93e91a1205a4360878b227a259c0b883dd06d61d641a2877112a60b5c8e083af0f9e249415380f28f17100c2008003261221c438b876d9a121b043c293e902d24b1446d8cd88e2f1aec22a85690bc2000c2a98403080215cc90282030f024c2440d871703a2105c464851d1b3e234c0a590df03aa235c407887e8e2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337c412874910361de4a5a86c12b3e1214a9189a7069a02dc1f28d7f068901de2178641299e25d42c8881f0ec6206c3bc855300ee1fd46cf815518c901de4ba94cf1816258c6068cb7031a030468880e70256052c0398077034e0db45914641a656264c4ed859110361de43209233058a2f024edc4ad095e305c4ccc35d0909264e2a995b50a3a15cc2c7881b0ef20b145f087f5177d14ae2c381dd0aa614ac4ce87d5103615cc4c989990b1914ae2178a5f0d7214ac4d58975210514ae9958a5f29a241cc2a995b50a3a0ea44e190f713b614aa52fc5870e5d2956256874a949328dc51a89e3095206f48944a3b8aa615cc95688750fa253442c749678a2e259c4758c8e945731fc3fa8c1e94333174605944518c528161628be293df0b0c59d49db8ae6154c2c387d90fa2163ca5888f3095e0edc8f68c7893b342ec85b89d599b2380c96249d38ad226cc2a449cf8092218a4d9c56908da11bc080821d09d526763bc90bf133a26cc5389405147d27362d78978939706ac9e349c987060a224e2cab911d62b7a0e5c1cb034d270e2b990f7193d26fe4f189ed288a27ca4bcc97901a200b2148d2a1052126f61b98d9a9373400418e9026936f0f346f749b3a2fe49223a7c5750e9d26c617392ce935b14645ec49aba366305434f8c0e9353146452349a7a8a628c24d2c3cf1032439c41249a394e229ac53184070a2e12a482449a193da34b44f1499d94a629646968a329337328ca5a83d51481266628c883b14a52656297922a932747d4538499193da279c3e689f292ff52d452c897f1465263ea5a898b9aae288a4bcc979005926262a8854d14e1212609081191e5d08de1e783d91091062e0c58237231602d24c2c5af098a167a4c1c4c30a1125fe350807492fb4c44322497b883e40c24bcd18b226925d625795568d2f130c34b49738d8252d24b7c1832b7525b61b9808925bd25ae1d2946e929306044a44967985a145c2178c1e92c7303cad08bfc92b7146456b49598a9a153c573495386b24a0a4a6c9e310b627924a4c179005924f628c8c708deb1bd47dd47519216042c14d83bd0ea224161ee94a08ea3042c14d94df0ad2242c3a8855308062414485810b0536193c1de837107fa0e3c8594905927a12b4482493d9896308c4908c8a920b2414aaa492583a20a6a485c10b0e560a6a482c819103642dc3bc87f51209237e79281191eb1203e9d691e68537042c3bf829a8047008c21e429b83ba0a6c2018c73058a2fdc99582cb17691ece23681008bc7119c34686fa8b8f424c6e985e314ba242a14dc4030216237c2e3880f0f6619342b5866f05960b347df8b090c26182c3b58b7d05362e823d9c4030f66203e08585c711be100c478864d0ad63c0c45180b7058a572455745c791be100c2e38553127a2494407881b0ef2548a492c2cb1751171e46f84030b8e0b145f68923a46644144074905a27a301246fc10b0806237c633856b0c9a15cc4918b9725ea24148f349238aa619342b588a323ce2b641ed8905268603ac4788bda920b547c28e841518bd237e0858403101e23ac40c881b182242dc3bc83c11a22052c89e8c3b100f0d9c9014655968a00b2321c171062b0c5400b45c38caa190c03e410b8806170c0858807176e237c2a992f703a22bdc1ed95c0900f042c0ec85c30216100c403803d186209941ef8c9d0ae6074457b8553075e51541ed95c1036a20643d74807900e237e0ec8c9c900f2fe40e88af70af6133485d881912c5042e2e1840318ea0b2c16282cd176e2fe45ae810b100e074c1f18207265e2bda403cc570d92074c57b862b9c36567a085c5c3080631d41658bb7058a2fe413282cd16ba18ac62b8ce706da210c1039463291e042c57b462b8b8631d41e78c9d0ae6100c1628bf905962edc0ee8553075224142c7881b104a1de43a486df07de324c1a7862b1861171e99581dc8b87100c2e185c703b21ecc46f88071246074c1b68207124a0eac1658a9d0fd623641ae8b7c924b2e5c56c8d8728321dda491c1d312460b2c4ac89071539248e5cb8c3b15b24f8c6c348e78d9230ea46fc2cd05922e5a403cb0905962cf23d9c8df12cd171e2e181d90b86100c3d988e7059a171c1e7840312462a244838807111e2d3a491c923079e19b4a30888f120e201c4a449238c6e1f54acf9453159a4c8c55f48e78f6609942e38ad911ce1ddc42f879d21ba221405b91871821239e2bd90b728aa450c47349078abe172468447b38806171c2af85c30f660b144928aaf0b923424403888f1245201e2af92330b961e04372886b24911ece3d98bda8b8f074c2e1c403120e170c5da81c527fe30ba2e1c4030b8e241c40381d10ae6170c4a984af25ea1d544af9565129a56424a9c95f1539201e4038bb5057e2fda403c1d112be201a483c5c70806254c4ad890717ed256e0e88af5293207143c28c2f217e43724a9c5c7080607444af8573076e23543928ae912a612bc4ad495f8aea15441ed95c10f3a049c08c95968b8f171c0ee47af824e163a2e3c4030f5e4cac4af82cb176a23549048ba888ab171c22a495f972e1a144af47af91be1ebc4b3cb6d058a2e5a3d7c967058a2fdc46a8bed0ca22fdc2b983cf07561cbc33f87af1171259e0d48c7317b60b0c1db8b3d0ae6161446a8c670ca25484397867f0d061c943078c6d032e) (q (ReplayFast.packedGroup 6 0x63c03b83f5139a0eec0e8939f013a23fc059818312fe276c12d915926c2083c50240b380ee161c1dd89cd07ea063c0e8939f013a1cac455856d0b02556c007869312924d2405989b8940b1fb41c5497f8cf2182c173828e92f3571486b469391fe528c455823d12fe150430589db22b108f62c0850908761a4c9ba418f831e027c0078a05031e08f4049808912f206ac1684a05831e08f403b8a05013e0eec0cc84bd0126067c50c852d2529286604991d90da61b541c59192940b063c11e89cd106f12f404f80930332067c7eb8867085213a427689950c8b17f43cc45df83e2497a167c049008e13a20c7c23d00ee0fd44e683bb106e177c32888ff2872063c16786d30daa0b9c03e828f0c8a034433b81a7263e08724b3c6fd1131177e03b89cd047a20dc2ef824701a22524480c1a70876087241bc23d139a20dc47f8183097a23862c0850908721b4c2a24837885e273403b85df048e55dc2f880dd0cee182c057947c8bbf0064abb95a504a50b9e1ca8269068a1b4c03e42cf868e0d14171820d12f108f64e6823d0ca250e414680d112920b3c173808914090b9e2c380770ca250e414680d112921cac47f81a71156207c35c81670da62cca167c651287203444a482cf0112067c4bc8fd7259e219c173881e847b01dc39583f5139a161c4b3883711c2011404f9437231e003c92b8267015e240435c8d6b047a19d433b85de91c3238433c9576906f259c03b872b139a161c41b8045013e50dc0078fd7015e219c11ec5811ad608f426185bc906f01dc4b383f5139a20dc50c8a2a906f3f5c0d3948f026e20da515c00f00ee1cac4e683bb0b0e05e42f88581115628ac8c7918b0a8208f2515cfd7291d286630995c692cf27341238199143210e4146867507161b4c4664637a98a56d4aaa881b0ef218dc4b38a2a94333f5c146867904a90b3e7eb8252830f061c1674a05833e0b3c4bc48e18776060c0d3804b2325232e33b825a8bdf095c2f791248e6b43d4579423f832a13aa11ec56d01ba463c39a4227905208f475782271fdd08f611e8fb28467232c4708233047e3eea470c8e11fcd276e034806104b5274e0e88076865b129419649cd87f601da4e1cfa721ad26e62a085488c7318e48a5458b9372162c5438a7d1a5a2a324dccb19163e34b4587458b8aea162c266499393263a040918ef69327047408c8e66845f3a841178eca845708ac75545418a8251c41d0498f885e003a4bfc4c328e245e403e48678c1e09522dbc453088e3aea03bc58703ba01dc4bf858703ba219c2db8a530a32154c03b899325fe29022dbc58703ba154c4338077132616dc257842f299e53722dbc5b710ce10bca67907292fb0edc4be45b78b6e161c90a497d90e246d443a45b780ee161c70580770162189443385870e5e193c4dc85530b6e294c28c898f25fe1b04520897d03060d9c43783469373193c23393bd1faa561406c80d10116209a2dbc58700ee02c443381dd034a06644c9842f1fae533c4ba85b71f3e26e44e19048882f15a420b49c3987230dc2038c34934f272c2da418f831e061c4bc497d877e0d9491f48c782c64e12433c8670b0e01dc4be88c7134e10bc360855329f652d24d3c8670b0e01dc0ee817d0c4a26543288f03087603644e648678b0e0774433897f00ed219e21788670b0e07740be88c70aa601dca7d9073079e4bfc651899b0d8248624cdca4309522912433c42f10cd16de21285dd0b6d219e2c3872f118e53ec0ee855300ee264c43386c11335219e327817d10ce265426194f708721abc2a2499d80de47624bec567097a25f40ee48c78b0e077403b88c712ff264c25e83bf02c6219c2fe86d90f32379a4bec1a90b0625f425e816310ce446c3d8884c918f161c46381dc8a4f149c4b048c7a6560ea403b897f1326231c451899c932732dc39d8992918f161c3978553079e269c32893790cba231c3bb90b710b1269e1d4899d858a154c4ce84ad0dbe4414aaa499da32e2f324bfc0770fa61f543ec90b70ef21f4491990af0296264c4bf88a300ee052c4c991f52a39264e1df880692ff1f543bc90af0296154ca9180b700ee0efc4bf86511e063c1c0be8313279a26524bfc5530fb21f44aaa842f29a1238e2b5876a8ec7154c47146898842036424a467b98ba50146054077885e161c0ee80770cf61a244c9800f03520b4425e85870e5e154c43386c112fe25d483946898cf601dc00781a905a24cac25e86412842154c4ba86888cf701dc4c9867b00ee12f42a988670ec61b044bf46898a3a270a33dc1a9001e01dc25e8581087210ec4e98077087610e425e88670b0e1cbc33d85870e5e01dc3b183cf0d1218bc28e8a6317fe3572344c439097a219c36c85ad0f32154c0d4800f0cfe1274252882b01ca0e0c1c7828f0d1213b40a5851d14c643cc51a49938c9e15a41e1871f0d5a258e353881f887215123b1c76300ed19ee65b86d3020e12942a2838b043a19ec9d3940a8ec712f443386c1001e06a4168932b1475190628e8a4e8a5712b44794077a27e10bc03b88a30aa614ac4ce94fb272114ae03b88a30d724cac2c3872f0a5626ac3208a188a5714ac4cc8ed7058a2f22320c4af210514ae28e8519140904ae1c2901280ef161c0ee852b0786193c03b842f29f605f40958a5314a228cc52784a9297e5012095d4fb0aa6) (ReplayFast.packedGroup 6 0x19b497289cc8ec31d8489e4867895212b4509485b895212b4531483787b2525a377c5bd0ddd1db635984ec84570d141a3839505c60b94107820d071608aa35fc6bf05460a7c7a34751831a061c2dd45c3827e170c14646ef8c121a0235fd007053a3d72347c3d312611a2e1df92a68c73058448141978dfe065a31bc0690ea107ee22d81fa86770f8c19d409d822a02721f8c3a907e117961e685e4866717641994067877e019a310c0e7043e348230dc3c30c9e1c7a1c8c6a70d5a0e422f6c5ed0b19180e0348a148bdb23bc40c44e98aa60ea406f447190e21db21fdd0cd03d90e462de8602865b0a747fc423d827e435a115c13f051d0626238818883ff0ebc35f40b3860a06d203bcf3f00f901a603b83bb016601a4a14890507be099421d832d27a901a603b80b300d2032e1dd8265247101a603b80b307be09941dd80cb0c6e01dc059858701961cac336919900d217b2065c00503fe29e2059c077045608f40598371019502ce274822b00ee0eec11e89051fae0dd4a1683f50166032e0b180ca816708ac1c9839105a20f1c03b83bb047a24147eb80b303a215cca7885531492186c310858f01ce206c3a790bf07f5186eaae899b0a3a216c531423d80ee08f430d837101620194023842f0141186e11e84e980ee08ac25e83bb085e13a41ee836b0306503c21d88e12402192c936834089d302cc03b81d10ae608aca788553001e226452484e9037a25344f944e99032217c2c7861b13361bbc5a1423d80ee08ac1ba84e91fae08f4a8281630cf2368a274c375097a060c21788e1001e192c47f8899123908f603b8fd7047a0fd604f86130d1d08f603b81d10456003c44c8375291e219c21484e929464e7c53c83f503a212f41dd823c89d301dc1ba88670456003c44c948f085220dc1ba8581097a232c2538fcf087611bc10e84e88c4315cc2c78639103642fc30d453da17e14f230dca2f25a2287a1fdc9e325a227ca115c07707760fec310837107fa0e3c30d807707760fec310837107fa0e3c05981d1120a1a2c50c8fd7085e10ec115939501411a2e05980770aa615cca7e858d103642fc1dd83fb0c420dc41fe838f071a26f48598d4f05ee209c31786510d3245944d1462180ee0eec1fd89050c42537c38c868b13120e3c989498987fa066c4ca4621816601dc0e8857307760fec482855329fa163440c881b216e42fc4d08d090d92276a1fdc07707f618844c486790162067c6d1498980ee0eec1fd862113120fd451d886f1ab128ee03b80b30e5607441dd83fb0c42262450c8fd710a526fe1db872493130974a82819f06160b747eb462180ee0744059872b131226fc1ed842f29f64ba43828ca30c424d0a4d0c9a113e528ae6949088808f011cae29394845708ac7fc822d1d7108ae121822a9433282450189dd076e15d439247738ee620a229ed2890a79276e4778a2093a71c04927491d87760a2c1468267286d22ae36994648167247445589d300ee02cc1dd89050659274e05988ab00ee0eec8b8891d120a214248ec077115602cc1dd9428915722ac48e80b300ee19440d2900a9157247403b83bb13a61944adc88aa923b247405989cd00ee0744059942d071e0eec4ed939f0511281676f81231e71276e03b80b3285a0e3448e88ab0332067c0448093259e36bc01649cd8d0219fc2e9842f087218524dcc47d10c1263e307807c923b129448e80b300ee263c339900a931f02cc0d28848923b01dc1dd80b3120a02cc03b891d11560eec0d283fd071e10bc21d93330141247603b83750cd237aa455c0b310911fb61ee87ec9093516c09481211d010426424891d1ec502ce03b83bb0166099491c81088d1f0dd412d410980ee02cc1ef826507760274084863786d6060c3f685df0a830e2c2f6410980ee02cc04e85870c6e17b4395867500d3192ca0f80690bda00f41ef8265077604244c783a10d1e15042b6842f043a34542764541877600f413283df0a82167a31bc077267602ca2efc2130bbd17b613283bb05150276002809d03ff18bc0ff458b8d462bca0e6c6fd0ad220aa0c5c4bd299906168f88185039a11bc0c544ef8ba60a32122c52d23c9063e1ca8149231502ce21780770e56162c2578077016613bc0c7858107760fec0e8955b0c6e091433c8677051a17b48c94637962a2d2c38a8a828b17161c03b80b309de063c45583fb03a2162c31b47e78b5a43ba277c0b309de067c03b83fb03a20eec43780650142011414682892b8a1cac328867910a62d0c31bc5730aa6163c40d90bf0c6e4b4458f874b151918de587874b14f913be2c388ab00ee1cac0598247016e13bc25684af0c6e26e433b85f322c621bc30a88f3182e175435087e693730fec4378e4a8c6f2d0c58a8b4b22c60f649ad85730cba47fa277c07707f602cc277858b90de089a277c2470b0e22ac03b872b0166154c4dc86770be6458c7e78d6b043e481c30a8d450baa13bc0e886372aaa440c2c549b980ee0fec4bf88230de6561a4bfcf4d023a3aba411cecb023a3d6a0c7c1d126ad02ce03b83bb031e02cc03081d12302467c14445df8daa0d1a059c18f00ee0fd44e683bb0b0e02cc25e81d111fe22ac21785df030623822efd4a32ab612f40078899273e10a404e823d847a064c9a485df09d902ce0c78077077602cc0e892508d27208c12d40b3885e))) (q (ReplayFast.packedGroup 6 0x229e14a88a7192231bc63486a32146055467ac77b0ffa10bc26c8c6099230e745758c8d19625012453cc9103ce31bc67a88a6992332346768c909a3f30f41ce8c4c97fb2f745fe8bee9a2f193424b4d15857a2fba677cc0515b533a616382bd163923e61ed88f8995b081c65648f9a17642dc66c93e901ce05a4972927b11f132b61e783a911b22a7c68c8aea892f1f7c24b4cab96fe50bc5da4c9f96520b6459a49cd8d460554a0290fb0605270678182b70fbd268613b87c8892710842494497892a125c210846b005925ee09c8153096d25e6356897a8c87053c321490d86ba33a2329c65311c523e61f189cc8aab193c0e78ac1156215543f8c3672166368c15b82671a19120e1ce81e7074a0454241893717a60d5c68a4483879a120c65888bf0d7a2f340a580b712f242ac656448392aa519c65643a5874a120c5f98759178d120e1e1864f19621af45e6814b016e0a3c24181c912f2270465a8b56890732c45e680c7017a02dc4aa8483196a30bc59486c7013223e43d643a58372193c08a84cb074a24dc67c82dd06ce34541b08b1d013242cc6a7826984ba09a4354819c89070e3c1ca81830aba25546558cb5069a2ca41a0809911fe083c17343a58c9e32c44168bcc83cf0bac0f39467073a120c1759467039e0e945678ab1054a1f4c67744839bfe0e941e1864f0372245467780b70fa60a3c12f889f117e32b45e941e7873a079c24187f091c3186c35688e08fe3073c393477d8d8e498c9a34727956215561608a8a890702641b681cf06ba15742418183034e052c2594483a85e2bd20f3c55d062e0e941e1864f03720f342bd835d122a33bc25985e5016e02f406387d3029a0a3c85d825f19b21f2402d81e70e6e1dbca178170873b1c9c2aa839d171a0ea468b83570af624341bd439d8aaa1c9c64f839d1342073c7ec439d81921dc40648d1f078234743bb90bb27d2336402d877b0ffa1df43f890b7079a15741d38d191a124a2c855830918aa1b9404c825f04f2105ca2a8c51071a120c17b839d1889347e3b88c06993f0baca338c9f171a345c155c3a529360dec15588d8993f0baca3389a0980b0b1c54547278aaa0ea40e783cf180a1c9c5bf8a9f06ce1fac097836116151c9e1e78c9f1a3109b6add937b25661b0410987270cba0ad4982826d1a1a068c2e74c9f869a073c1b08c9f151602641038252980b073c14a811512da247c54f835d1a2925b61ae89a0825f04bc1f7455592da2dbc2aa8bd3079e0d5c68c455596de0e9c1e78bfd178e0f043ac82dd17e6155406489a106c22c7404c82f7180a073c558857b1a3a1ddc3be877b217642dc3f887fd27d23364956805b06121b9413c848317ce0e761ce86131c2d30166028b6e97fb0f3c3458b6e92db25b415e8b8d06ae073c48f8cad153d25b65fe82bd16fe0f0416e896d123e0ea42ae8cb519622c2c0da809905ee02dc09a80e701fe03ec3d6802d0d8e18945da4d1b839e2b025fec2bd1a2e247c5fe4309a16e1f2468486c30611345e0e78a9e92db073c15e8a9e8d170d7468c415986e625b40ac868a9a2b15ec1d4855d079e562407b85e509661f4c0638139217612dc0e048bf875207940f389690f6a22fa38bc3950e2d344e1d781b70d464faa453cc730fff06dc3ff88a69a2302140164d0f858e2ca24b6c26512d934360ac815f005925b64b6823c9a170db4a134d05813604d24bcc37312f1340613392b499fb205c03e4cfb85ee00b240bc46d102d33e65588bf3178e0d74a0290d92af133d60648b9899e70d5c3474cefa66e0fbc1e58ab099db12ec287833c99d30d845944ce583ca079c3e44ce1992e5014617452986a64fea1d8c6a107621e5a241c4070a3614a42414cd7a1ca4a2a00bc7a5002d33461e794332515333643887c328a1332e44484a6998b0f8c96e44b98af612e46904cc18ac213aa65cd473100519661df865886f715ec1e686c906ae1eb495680e710e621dc15987c50e9207e41bd832688170edc2054cb586c232b24e1d0d71386445cae24cb191de1dda656c55d079e245406380bd1957562425987d3217642dc5d0d3471741329635481ec994355248a28682993f34743bb83cf2b6e346249fc4bb127d315e15187269897439494d4c438a5a14c495b4c23a8d2514a602cd1d17ff4ec49454bfd8aba0f2c1ae942f28a6245425987d3018e02f485d90b71741265e1d78996979b1574a914ba1a7d23364684813901de1b24321462b8d9218aa3d9c6fd0f6645025a1c13f02692cf61e1828a9667412c83584491d95092e09c824a965b1a841ae83f0961f05a41904b09879213a257dcbad25ce29aa570cd1d17211bbe336879e8417082c9c1463b877a15a4885871b0c8e18ec35386ef02012a0e1bc86de943309ac50c461184ca184253fcd1d142129ee68e8b6c94f333dc9a38aa4810f03fc043813494eb1a0433e864f0e5d29ce3638d5692270eac1e785731dae20ec45c87d5216e42fc48994428c3318648cb4a6d87920f3456446bba1ba217c85d86ba94cf1de42384a5f8222253225cc4b90f952926307865a86df0dbc9f64a3b8cd6457250cc3e32311276e06489de939b081c893884293470e0c87549a1879e34624cdc10328492626081894d8cda4e92498c1030cda2474159824d0d01247633689cc84070edc2a7820292070e1c96e48cb8206) (q (ReplayFast.packedGroup 6 0x2b6c2f48c7284db12648c5401f83ce06dc0e7801f04de00042bd81c918de09e463986c70a1e12ec9e48e52842b0e3c1b381830c4a356417382152315079e0db81e7039e000439382698c9e42cc04c837304d21f720f3c1e7090618ac62641e7800206dc175864f039e1fc400f83a5055106de00088f10002193c13681b7046e2cf412f81e717ba304c61e8b3f075e1b2416c87ba83cf0e9c0e781e6836f06dc0e7801e836f06dc000864f04da15a430d86ad0d320ca42318c13167e0d7c43687c30b7a21cc33e87452345118e0db826d121a120c11886872b8506de0e781e7074e304c6348c6f0d46055413780b70ffe06dc67a8c72874f09b424182a997de0b045a841e795b62bac0f38ac084db0aa411b8001073a193c416826c873b193c2b483290c361ab4180426da8ce09b448a80f70ab23232194c5690d4e186a180c5450b7a4682154c0010786193c154826e8557083409f401f803e2b6a154c09906da23fc1458caf04a6097415b820f0c2604fc422817705cd09be137800084f3189421d813e84db30f463794670602304a080c0d70ad63c0a00fc3eb00022bac0f3855480030004080801f07822104326869927ce2ec47518b99079e1564155826d176900060e7801f0782040442086990c9a4f9c751800115b631bc2bd83db0ab209e4639826d8c4a06769de843b0fbd000600f81010c9a4f9c1e78001033a2bc42ac82a91fb209b2154c36703060e7415e8ab0833b13cc00f81010c9a4f9c194819d0c5631420cec01f078204041e7864d117e0af41d988410d521abc31582a917a60b1c1f78319166a0d34234867d01320672194c01f020219349f3836703060e7419482bd17e50ca600f810106ce060c1ce83b3078215641948ce8873b0f0442086a90d5e193418c85df08d2238a194c18306ce0b7431283cf01320bdc1948777070f4d140d94329a1761c5c2118cd9041a039c3ef913500590aa62ac83b30fa61f5485d877919b24fa4a9181b300b6031405d864280030f3c1d9801f0782040442086990c9a4f9c19482a918aa1b6c684800110e221dc3bc8749232e31442ac952a8553007c1b382a886532bc457a8559055715dc13c42a9803e040432693e70552325c363823106c22d5c15e87eb17e50aa62ac857b079e0ecc00f83c10202210434c864d057a09e45fb87eb025e0d845ad42798a1e12ec945893f10e2118c3fd89112b0909b62d180f6820304045d581d5073a2e62080c1d5039e04041368c3d15b61b2463485a51a3909b60808adb18d2007c1b383b307b615ec16e8317078234743bb90bb216e06fc66c816901ce09e45ee83e304d909e685d8cd907b615ec0df805b216e007c175826102fe1f220f5c4bb0a1e13e20bfc13d07b615ec729872302e21b0c3d3876e828b21c43c2891682030e7457581010c56347a080c01f073a1d641b38c8d0ab204041b08b510fd63452080c57b079a26bc1d383ef01ee12cc11885e50fa6031405d86c102d242ec85b8ba124622fba07ec66d2ad5007e0ea80fd02022dfc5cc86fd28a632ac3ea8779280a007c5d8410197320e745d540fd83aa03f468d80fd18260404a33946a820303f41548c13028a0af45e3857b0766266c48685e511b205a4108815b02010516609839d184903f60ea80fc821f026c046886281fb073c07e94670552043c56d8c3d07a60b640a2857b0d9216e45ee89970e460ca44398c730f8a12f40f5832712f207e40bf8377167e214c0f791a51f8905fe364864d02fe09e4000417f8af60f4c364872310ea1e24a4d8cd90706039c4208a3b0f31051607e810f187a0b6456d814518d230f4a3386c90af60f4c68e8777217642dc3e093d6828b043c07e8adb28ce2f7461e82d907a615ec36488371999043e15480fd028a05fca33810f058e33bc1558b34821f193437e866d08ce22640878fbf1ba620ba0bfc2bd01fa2f4c6118ab0828b347c1ce8c2315d503f60e780fc820315a468b40fd914e0aa42b488ab17ba0f8c0a2864d277a05fc0ad849701fa084415982af0cce19ac1c38101108105164558adb117a0aa2071c14501c60874912495381f24c1245ecc691a3a1ddc85b87c291570aa42b488bd0c9a22ac602835d075a15ec97c865d23ce481c33e48bd86ba229c5fe839d195a0b1c5a848a785520f6415e8adb114e0aec59f88ab8c9a15a49de89c102fe056e171815b2521229e634857b1a3a1ddc85d90b719b2315c436c6c10d8e503c63947c39ca634243438c728553075415447bb8f6a1f0c4a9430185b2344a154c2a928ce0c046098c070d9208c468d4301839e0eb4154946710da31bc56d8c3d0d46055416c86c906021fbc3dd486d855221b4a298c230faa5124628486d959e248457842a98552304c61581cf074e2b0415e8bc710da30bc68783e301320db4103931b11ea22ac307831890db0f34363850f21861eb40b480e71a16343a154c1cf10da229c1548c6f17ba22f456d48f98a36318245ec57b139a501459f88f90eed0aa61ae8c9105522bc42ac88bc85530eb42bd958919f24be43e983e30cba515446c82a922c532461ae9589285e1f543bc8ce0914f2ff44538c6f18d21a8c85181550ef61ef43fe830309b22cfc6758c60914f0e743fb8c8c90db073c1ec88a7057a31bc56d86a30ab205544368c9118e5348e4e587de992350143bb858113b1) (ReplayFast.packedGroup 6 0x1fba240c513021510de0ea83710772154421b857313c20ed43928aad25ea43fc342851d0d322aac6c98aa8886f2a3c31b8dc90a7a206a15bc0030aa2244c03a8003056e15d424085130a3a26b430f8bd502c618944638bd70d0a080c5b290bb0c6e026c21b83670306246a21bcbcb07a60704073843716851206497807500060adc2ba85510b1a206c3bc90bf076e06d419f92670d322f6425083bf09022f2c1e992e902fe4d0a250cbd9110a18bc05b8b650d0a1e4c5eb42b78aa2244c553424b91721c9485d90ad038205fc3bc87810faa206c43588af100505fe02d824b0365000e03a800302fe0adc0ea87cf07b628bc2ba855325ea155431b8b70856f15d415b81d529863a8c28985190c6e28a45f5876116d50ade0ea94c31d46154c2ba858d10361de440c90b7056e128472986368943394c38e43318aea128497a8b6d1b2e2d8a15bc5530aea163440d8779103242ec279806907b64bfc6518cd927d21b0402d816906c62f3c495864316c505fe559817f056e2abc2b8855306e2372440c881b216e20043bc855514f20f1c1bc875903662ab40a584fb286a05a4354836306624dea15bc1d513c201a4ab08a8e800701d4001817f056e1f3e289851d17f210bc5f442b7856e187c289851917e21d643158bd0856f105c15b89ac8e4f15d485d93e5215a070407b84b302d6162215bc5530a32105c28e8be3056e026c3158bcf06ce060c0d3814b215e12cc38bc7770dd61fba15bc0690e4d05fe55985130a322abc20b8aac800701d4001817f056e2f7c5fc83cd0eb50ade2a98717079a0f042ba858d103620943bc87490aaa0ada38eca7b17d91c5e5ed871710323724890854f17b219a45eb4717a16e394a0bfcaa715662abc1e785550a9e153455586691559000e03a84f30e3a15d40bf8bdf079a154c1d484e90b1a52bc97488191036016c3bc90af2a4604e401c80a50e0a000c184417f8e2e154c2ba858d104a4bfc40d8779103242dca5783cd25d2016c382817f075242bca9187cf027200e405280028e4f28a41658b6a8e2f105c1e0857509e624bc5ec854d12c20f6c97f934325d2206440d8bcb00b61de41b387170e4e190c5b2864f117b09e414746438766035405d81b30072190a393c06914464bd45b2471d954e2acc1e08417155a153497f91f5154a206c16e83670ef242bc0a5830a8c3f144c5ed45bb8296480a15bc2b7215e567c1b9814b24062f4215bcb1b06c213a211ec36703061b5430083468007187c0014215842a0adc11e4589807212da1d2c3c10e3901d60e785bb074a01d40e88bbc80eb07442b98a2300ea2f5c256854f0e4e01a414d85130b12206440d90b70ef22a0c94547278ae6288c03a8bd7095a4bc45b2407583a2288c2a988bd17be0edc2b9872517b2058c3938b65077e18dc36385130aaa01d449a82368e4f06a487f86990b0a107c39391fc917b288c2a981a90dfa19a42b98bd90a324bd497f8b6517963f541f282dd06ce566441a86af0d5217fc6ef45bb839e16ea34ac5b327f916ee34a80690b760e940e88c11114f0f643ad46958b760e9445381d114650ba634a82e8914f074445348ab818202fc5bc48a78b760e9415f8b7491274bd45c04879903644822ddc1cf0b7521b6289956c8fff1b1c47345bb874a07442dd83d90aa61ffc2aa829a8fff0f643ff8ca325fe1b04acc8a408fff10bc32045bb87b216ec3e2c75b0c6d155628985548b770f642dd829b0eb71b1c2a995b28b770f640d4862502fa27dc1b9875b07ca49642dd873b012654ba3adc7c5095a21b43ff875b086a10bc4ba475b8eb62e52436c57309961fec4068837885e533a406c55325fd1ffe61c8435186d1fee5c187f18a324bd23e2c5730aa64bc481986c917051f0e28592f48f7715cc39247a78ef24dfc0a583108ec312b497844558ae6154c2c6881b217e1c141db80590e124e8c22a47278b0a06a444e880d001e0caa1d2c1cf07491ba628e84e88da30d5c600466b8a2629ca334c3c10cd5107e3348467032e16f40f4841f276916e61ab87608a6b425c81d86e921190e961d28535143e0b2c2dc8b608b6f118c5e44535874a14d42db83eb0aa61b442d1829a8da3154c2b983cf082e05f45148519296a13a497f86c1069a35cc510466b8d6221022dbc535074a118c5174535874a14d42db46678d8e430229ac5b90b0a06a4165853512462da22dbc3a50b6e16e631b85132b4e331a2dbc5530596244c5b843a5858a0e942a982bd141a18dc2d1c5132b610e9616283a50b6e0fac03485a31146193c14d85710aa60f041e583a901be0d3491f45b78aa60fac15e89f706e6168ca5a92ff0d82360c50745a38b461696289829a8b47105ca7e45558d8e328a29ac56b07821c749de88410162178c27cc04523590e9616283a48907206c20c43a5874a118e2a98912874b0f2ca9d86370ae2144c274834d07490e9e85f88fc874b154c31b83cb074a328c2888a63137a53ca1d2c6c10da2360c52643a18ace224a142c63501920a14292434182ee4322137c2a904dd007600e801903210b9e1e283a085530aa42db8b3285531104226844f1d7d09be29a8ec883cf0684a3d8878820351e4823406381a60a3200fc06306810006000864f0202007a0dbc38f072a0db41a0401f83aa00044788001036e07240f38c6f003e09bc61e81cf04f2)))) (q (q (ReplayFast.packedGroup 6 0x2a642b992f52976530c27d8aec847701a411d85b729c20afc47e423b84d216dc11d42699d46154c03489f315424bdc2db877929ea4e4211dc3d90ae6154c6ab94b925fe163436286c30cbe206c3bc90bf08aa0ed410c87250d320ffc56541c98f7627b2031c2bd15390186031829b049601d4030823b04da15d40e4826911de080a134c3cb0a9e0b04ac58b5d137a321a0e4c54f074a09a40e489230a3226ec65a8b54874b153c1e582bd0c56562c5c585190eb22eba136c54f053609b44898af684db0af454e826905822a2211dc0630496018403a8ad9047631d41eb85751302153c14d83b70d0a080c3928b97217631b420681c1037e21b407381690136474409a8433027d08ee1eb85750a9e0a6c11d8819103642dc3bc8d1d172e09a4437913d18760d9c211423b853625842c68c6d10da08ec408406180c60a6c030824b18ce154c1368913192509b615e8ba904d20b045a742158b02153c2388779217e0c1468e81b51736221410184750971018e03183a5049617b413686330c6e153c49185190a3a1e9410a883b1226202a41dc36705ba0efc0b1830a9017271c65a8b588f4b153c489842f0c56311a17bc62b18a508561b382dd077e189404c88ff05ee0852319c6330a9e147421782bd12262e92136c62507821e9413686368f4b105c319842f0a3a146415e8b9e8c67153c49145ed80c60e9412583d70aea018431983a90bda1e9431b81bd02c61f4c1f782c1069a202c6d1809904ba23fc940863f0c1623ea405c8b916a51e962f683a904960f5c2ba81bd057a22e45d645ed8bda092a319c4170bdb154c21789230b77146428e8c78886f29ac3928a64874b01841d284172a12018c2ba824b086e16ec0de82028b77105c21788af0aea163424cc1bd1031118e0348a590d0a284221bc4172a12132c1eb8c6b12ee103428e842f18b510361db8436874b0184125806329d220dc2ba85ec83f702c4467419d9422252c529406380c201d4125819d03f6018ca89891284f30af454c41fb80c62bb4a8982bd154207ec13c851d085e2b9213cc3cb19464bfc360940f15a107ee1df94f519be4bfc242881b15a20d343bc85bb0d79018e20b88e70c4a07ec471864f00c609e46808499005907ee47383c10c4a07ec136c64f04f2018c136828e83f715cc20b89590782163440d82bd29da1de454c8373090a1af42dd94ca833b01d40308ad5049606742c3842f0e5e2b4c28e84a920e5067656a841712b60f6420b8ad70ae60f042a78ca312c24bfc360881b158a1de40c183672496559c1c7864f117a18da09ec779217e1e749e0888480c301840ce824b027a07ec2a983a51226154c1eb83a92b1632c464381b5016e24b21d2c29b08c6274464c853d00a62eda09ec061033a092c4c083d70aea11cc2a981fb18ea0edc3928c6d11c2328c382813d0d8a1b0c32f8454827b09841eb85750b1a4ba497f8ca30e0a016440c86c50d86197c31987c9101604f43d241fb874a193433480b103f61032349c6930d0101860ce824b122201842db883b07520f5c2ba8553124e246c0e090ad01de11c465893a3217e06cc0da813912760af49248916924f154c491c3d72b15246e1d483d70aea42ec15e88b9122f14645d94911833a16dc03085810aea566c37d88370b191bee4ec881880c3119c2c086fd07820e94326856b277a561442080b11396013435486fb00c202ac01648af8a3a318a0cec0750496067414d8ad9057a014c54e419d8b6e22bc41d819d11c70af447e483b80a618da0cec19d115e15cc471858d104a0af43a4883b154123f628c8a9a915f067456e88fd113a22ba47ec3b70f762b5a473c069206906764738625033a01a4a7348e78c9a4f9c56b895b0a9a52e41d2865d0b024ef48b180b108ce04b42d048e38aa2153457948e1913a21b245fc09902d24c62457c00f113110de2ba92e92686163421b881a8b6f10d41cf88988b13159c20544378ef205fa125c43703aa000c5de85b700062ef403a8aa3079a10dc08a89270aa60ea412585131b9252bc974881b02da1de40da85890365092e0018bbd049610dc03a8aa3022a249c5e287ef178615a425e862b1776060c47047ef8aea09ec4b047cf8a3a459a125c4370006092c0ea8bbc8e3b016c321424b80062d841d9855300ea2a8c2ba8927079a1c741258bc88e3b000c03a8aa3079a154c2aa800316c201d45518927178a14f45e18967178234740de87768a7b0f342a985750a322584a5784e925d2206c02d835709431de43214437800601d45518a1f086e2d8431b855303f910de0018075154615d42a992f70eee1de485b881b1b922f1489e8d0912c22eec360940f17850ade0ea863684f7154c1e685751032206c85d8779215a0704857897b2a45000e15b81d500ea000c15b84370aa209ec198c63703fb07f46e4427b80ea000c15b84370aea0dc41dc85510e06128413d8a0b076e0cc4289851d02162d9c4638b69095a4bbc36f4331876e282c0b185750aa2163440c881b21761de485f8d070dbe1c2416e8b690d3249fc198427b886e12841b883b90e061a1413d85130a3a042c27d8a27118e289227dc37121fe0b5e34c928084f70ed42ba85510b1a4bd440d8779217e341c0da870b05ae0b7413d8a2107a61ed2250c575094226fc5b544a18aea0ed43928a2925ee43fc97a87770dc6) (q (ReplayFast.packedGroup 6 0x5ac07a85130a3a042c2178a12873305ac07a94fb072f10bc240416b829e058c07a858702d60e5c2ba859107720dc4188830b0d320e64289810b21fe2264217852b25e10e5e0b5814f02c603d4018913f06e20c4434c85130a3a042c217859c82d7053c0b180f507ee16441dc837102d60c2c1cb8513021610d4217851d0aa62e745d28b85270e0f4cae043f781ea00c4289851d021610bc54b414f81ea053c1fb8481086f299c97b43f78a26042c21781c98a320fda0cec519171105ae1b883b90f7606720a7c0f5006223f416485b881eb185c3d2803105d6154c07a84cb02c6053c2ba858d10361de40e483b906e20c2c16e84371176287452684fb0cbe0f4c05d80c525d24d0c0b58539275510de175816307720dc418582dd0aa615d42c6881b217e132c4738553141e221c1e9840c8393154c2ba858d103642fc26582eb14b2226c19f840d0d320f4c3d383671481053e0b189f313be279c34283b906e227ac1858399119e206c66388ec81eb185c2a987a500620a5407a83b906e207242ba858d10361de427d843711762874538865f018a053c0a5830b05ba29341e992e9096e4d0a21bc5750aa61de427d80b7217e0edc9bf8885029618bc2d2880b0bda125421b480ba4ce285a0e4c0310c2e27cc1db81c881eb03d42ba89e68c2f185c0b187a50062202c1dc837106160b74470857511c64bd440648ed9132042a406c80d171d239e23a821891c715d42a8858d10360dc4467d0bf119e0cfa470d5610062154c30b81630f4a202c1dc83710616234e16e95be919f1a643d3480b8aa647142ba88bd25ea15d42c6881b217e132c1758909081a0cfc1e986992a620d9c3d346178c2e15d497a87a50c2e15d440588bd033a0dc41dc933f1016154c16e8362917b4bd45cd480b8c2e15d42a9858d103642fc3d2819d101622f41b883b9267e154c1e9934301ce0c5c1ef8395268122f61ef83710aea154c2c6881b217e206497a883b05ba410a41dd2671711202e97a926717291eee16e933e8c2f067401891c507720dc41ef819f06160e5416e934110a2185a3d2c3eb0b210ade05b82b68f0f030405f8a988c670ea42f2419d833a0dc42c8452387a605bc3c3852325d1180e4ad94e311f916e628c8a868b4b24e4188419d833a16462c3803103b906762c380311a4a0672271c72f0cfd082e16e939b0416343215cd3590c29082e0d68a18833b02c49f641118596290a07ac19d14b100c60e790a501ea338c0cc91c70222088410581d103720a5401840f5a4124bec724831103a2471c72492fb02220f9c34c80f50c66571442882b881eb0a6c3dd85a50b721e942c84031853615c42c3872f0b4a138c7b58edf022e03d401844e38aa6163440d87790c0613ea105c6fd0782082c16e817b06ce4e6c6d391a704d6084c68684e28ff733dc61b420b94be0dcc1e092fb2246082c1ca84e28f770a6c2b885a50aa6163440c881b0f7642dc3bc84ad19ee4bdc5c347a590361de440c90b70ae21eec67b87a5059a1fea3ddc81b0ef2206485b95930ed51e966249233187116e614d85130b711dae53f8a508ec32c04acf8afe8e9714645ca45b98b22206c3bc8819216e16e497b913d13f516e658085b915fd1c561db86c91d1e46e43d6877702fd10860b488ec82cb44f4565910f1525023e13580f908d6033c05a40518fbe00b42108165011e0142329c7df092916ae2d485ab0ca51bee2338dd28d87160423389a68923159c8188eb5092212fc0f4463fa7ea206a1f9c265216618fc1f942a18a5e4a6207ac2a101e91abe1e0864d108215ac35786a9063211a433e860b0ed5197e1d98553036518ce35986ab0631180e40d8779103242dc2a992e70f3a33dc5c744e387ce06a427181a3061d13ee3ce80d51439124e0ae802c86df0ee41b743ff8782193442086af0d520c6423482b30cfa17d40d142b784d644d2153c56708ce03fc07d87df092600b2077d3b102fd018603082b701de01841258075054e075475184030aa615cc1ff848d14aa1e149e78ba887ff2a743b08ae8854f075408540ef80c203bc0ea82a686c7245c97f8b8e854f01d412583ff09f601a41eb85750a9e29543018a1d076e080c85d90b7038206fc6848859054e05a4360889f06c5180e2a7858114aa0f5c2ba8783217642dc0df8d0902d21b048ec85ed8d0a34744698a708bc329c4abf8a4c89f701a41ff83710e56530c23980e107ae153c52a84fb29924ba46ab92ff02d21b041b1c363141d13ee2ba80c91a3a3c743bb877927ca206c2f08961148d12869798d1c87ff07541ff80690ae611544ef88d515411156342876113e50ffe23981d50e56530c03480e107fe206c3bc95751a3a030447e8f3887ff153caaa84ad0ae653842c6423ba17e11c2077c06103aa092c11d83d700c201a41ff80ef0aa6115426584a114d62294206851d085e296a250c575091a1e143bc871515f511561ff80ef0aa615d422a8a6b076e10da077c3d70aea530c2a984550c062294532851912c24d0c97492ff103603bc25044558e961ce421795b487ff16dc751855300d20dc42c083ff08e21de485f845526fe0cfc0a584758d320c4222ac91725ee108e28c8a7087ff15d437d858c87ef14745cf43a582fe06fa11dc061049601d411d426d811a344211dc1d5047509a656883f715c908ee034823b13d6) (ReplayFast.packedGroup 6 0x19e412e44378162053c0ea8373013208640b5857502c6105c0d38169086e0f6c0df90bb0c5910de2a98575187e0f4c0df92e90f0a22bc3bc9385033b3474635416b8aea0bac0b18b83033a0f4c2a98417034e2e6c0b4840d037e4e3428e878526ce05aa210c2f107810c262a983a9079a15d41758163099610841888699086e1c24178830910bd10de6e48bb68843154c1d488191036209485d87790e9242b4210957906c22c32210c3cd0aea09ac45c43ff913a372463343f7838206fc02d813902ae1d94398895d02de26021e0c551079a15d4316830984d6112a178c1630ef21e043ea886b2af2544416bc34d08e90ad6312816305ba0d9c1f1939b030625bc2ef8311034e1b4c3598133011a04c4178807d005a0ad431380b4856f06fc135d0bb038233940bf421986e60b741038ce72736527c01680f904d6210a105cdc918e906765c180f5172d05c6acf8b8e82d72e449c28b92829f154c1b8816b0216053c6e4416b8aa602c40a7816b07320dcc2ba858f0b1a06740b8885f05ae08620cec399025e1894058837306e2058c0b88777033a1e2443a851d227a10bc623419da7d233640b480e7034e024c04f808910b600b406a82b715f505c60de80b082d70dc42a9814f02d63724085416b86e2154c2ba814f0b1a163c175839906e602c40b1812f02e2154c265851d02d610bc5c2416ba5361b2443a91b90f1205a40d3809f121e0edc0b54171943a12b42db8bac829f0dc440c90b7029e394c085414f893202c20a1cb8f01eb144c29140f395a233dc57b40b1829e02c401880f50aa623f497f820b152502c60a780f3039203d414a87b704160fdc3a5819d29920f341d4809b076a24cc3e983550ec219b405840f3829e03d42ba85530b1a20943a4881b0ef2206485d82eb0f6e050c0f283cd075252bc85690af2a4655e4079805b027200e4052855502e107960fe8b96828715d42a9858d104a1d2440d8779103242ec17587b709e6082c0a183cd075252bc85690af2a4655e4079805b027200e4052817182e21dbc39b81e50611053e018814f0aa603d41ff834300620ffc1e783c12976347468c8777216e1baca2143c1878219342d588410d520c64234867d0be6068a1a1c0310686082c1d984d710361de468e861915910d0e01883c10b562104354831908d2068c2b9842105ba0d9c1f1821312e60d0a210c7b7079e13a435794d487ff1edc4ad833b8f6e082c97f8ac484170f0437e83670416480a13bcad503aa27aa058c0b127a1053e210814f01ea10dc1d9827707821edc3b185750dfa24a48568cd902d2039c27d83ff0a5616ec19d8c488a570f3468e87171a3113ee14a83990fd613ea21bc62b029d09de1e683b30aa615d4175858d295e037c97488191036016c85b877901aa09dcac983088843053c14a851904f71d8c1e683b30aa615d42c6881b274609ea0a7c0f5029e1edc2a98421299e0f6c211c555085e31b2210c3db19464ba497f86c102d256ec61c414f81ea14641ed85530f6e15d42c68ca325d220643608169216e56ec3ff84f3227a053a1dac5530ec60f3439381e5113d0cee04d83670416069a0a7c5750aa6163440d877907664d0c974805b2746190a097c3e30b3903d60188553029e03d40978aa113be07544898a94825f04bc07a814f0aa6244c1db8575076a075419d43b58e4a285a1b7c6f10e110cee3928b94860b0edc3bc90bf265a06ca17bc3cd076e15d42c694af25d2206c3bc93a304f605fa097c0f5029e154c50e81d517360c1448b83cd0aea163406f8819134a0d34a0c8b8e81eb04bc2a980f505ee337a07ac3b301ea04bc0a78553006227cc0ea8add19be52d424283cf1032206c36082c70ef22a3406a833b04ee2b4418d87c886c71de485f836281eb04bc2a985750b1a206c85f8779076603d41b1d52b0e15005e2ba858d10362064974934327461f2402d801681eb154c09780f503aa0dbc1b18c7086df15d42c6881b0ef203541d9881921760bac1e694af09d242b413b805b216e4a2c184436383aa15d42c6881b0ef2206485b90bb131a0f6c97f93e919b24a2c38e40f58aa604bc0a78a710aea163441287491032200407a836314b23f4c2f0436386e622ec29e959f0842293217bc81b217e0ed438587792a5504be097803129ea04bc0a78553006214644f681d512262b5a0b5d3e919b2299c0bf40efa3721eb40778d08825f0ecc0a7816b0846075449e83cd0a32147417b8c8319d60d9c097836116b105ae0a785530a3205ac48988372a3d05ae17581d507be05ac45487151fa626a20b2c17f27d1053e08a836302ca04540a7843703920fdc04f80b106dd10de08a8481086e059608a803107320d8cac894f511fa4bdc3bb8781216e21ac30183df0b3a05921b1c52b06c615d497a459d840e35622c8cd0d06150d8e2a9852b0aea163440d90bf07321fac97f883b06c510362ba858d10360edc39293a3081914ae01885730aa6163440d8779217e14ac97a92671541108616e833b084233fa295caf31b0e2a6a27dca41148e22543f743f78ec61d2a1ccc16b06e30f04018878b227d05ae0b580f509f6042c1b8851d085e298a1b8c39902c61e9407a816b09f6042c2c8837106221a6401883f70a56154c10c81bd10bd16463208463270a2942295c9f30d0a14744f588c713d113ee28980f487ef))) (q (ReplayFast.packedGroup 6 0x984608889f002d082e3e98dee839b000c2a98a9119be0f3c15e820b0e0a0b1c1258ab50cba4b9453e416d8b0e216c4798a6a818b159c2a4846b074100c60e8816d018a073c01881a90536160c0be91d90bfa10ec8e3842f030201d40e68277095e12b44ba82cb173909de2a986c10ae6163c860903310360f6485f92d117bd07360b68031018a073c14d81a90b0605f48ec85fd087606042a9842f0d820734a5a89130a3a298a0e6c46314a1060625e89b3039905b606281cf006206a421a8924818b000c06282f102da06042568b79285e074413b416d85e203140b692f7095a0b2c3bb81d1216e1fec85282bf17ad05b60e88553018a05b468e82f78ef2206c6e4416d839e000c51b8a5102da2914852951685e3074417880c5039e000c18482f7285e09da184c5530cce2dd217dc8e50b1d0bc60e8857125e2154c06281cf00060bc42c7881b104a1de43a4876b056b197c15a80d485e34bc42a98a37146603249778bcc818b073c01880c506120c6c25782f103a20cec17d864d0b8e50bc5c8433b913a2e4490482c516cd0bee0d482fb17490c6e0e885530ae203142c7881b0ef2206485b830900060c6c4b280b70a2650bc9de847f11790c6eac98b74861303142b8957285f716140cb87f90b8d0bdea178a108303073c0c081d114210606001942f141903160e781d105e2031418b82f1039e154ca178180818b0314a178a4085e3482403a42b5875a0f3c6b8938e84ef000c5c988eb16e9060652085130d8e42944c540c58aa603120b8d4050ef2206c28c8527067900c60b8818103a209dc0188573056a2e5497884af056f10bc62e403184ee07440b881cf145200c450b4277a38e06060b8818104ee07445ca85732a3e4bd213bc18102e2073c0e88a52830305c40e783eb0536060413b82b585960b145b54277830205c40e78a29057a285a0c0c171000606041658b7b02da42945c4418182e2073c0018a3902da42945234171839e05c42b98181280a1de440d912105f6249421781d1299d06060c091c700e906062b981d100060a6c51987c316e905c60b887f700e905c60e790a507d606040b8420b879e0ea440c881b104a42dc3bc8749288606d4ac4831b1341060600191211032206c85b8779280a33dc51882cb16e505c68e3829a82db33dc858896a821f12bc25489ea81eb01348be40bb90361de415e956881634d3461f401787ae4ba40b6934301da005c6ab4031857a294a00bc6cd002d000e2a982eb00620184335800280a30f5c2aa4031816203d40c082b504320d9c0b8810f0aa602ec028803104161a1413b8573119e206c6e4894f0b1909de1638a8484170b1c5464181821e02ec1d48051006218642a9891315a105c608780bb0aa6014401889131541043e0188051017602c43ac8417021e0ea42a983430a26053e30c8acc821f2a74a658a930a2615c458440f58f4a02ee02880b1006202ec0ea8a950aa603d456e868515aa043c56c8dc9025f04f440d410f8ace2b742a98163097a15cc9c2840b0f9e2b4a07cc51d0b1903d60ea8553082e2b64289833a817702ec1cc837300a200c42a98371021615c407a851325ea16344f989e710360ee468382dd0aa64bd4ade40f581760dc4085855307320dcc028803115422a542898dc90772206c4698d06818b144c97f40bb816216dc05d8399025e02c420b8051006215cc22a827715924bdc9d891428177154c1cc812f0162105c25e805100622a844ef8a930ae6450c46a88710b122a62028c0f505d602c426583a9018a10840a780bb04320b741b3939b07c602c43ac80c500a203d40b183110d661aac18c895301f20b1ca8040f98aa60f34974817102d2023438640bb818a014407a83a9029e0bac05884cb0302043c21084cb05d603e405d87d3093647420c0c44b030218b485d88bf2159060604c855302c605c41058169215a1e1485d87791032548c68e80b70302504c6e48c868303313c6798c9282e3154c2ba858d295e206c0738779028754dca9140c580a203d4058814f018a1d641b382190611031602880f50752154c1e682eb016215d42658143021e0c24062834d2af218cc3e982f104d5043e07a83a9079a053c05881630d624f9c334831109da0d3408789328287014407a83a90aa60f340a781150aea02c4265829505d602642258933018a0bdc15b836e818b050c5db405181ea0ea40a782eb0162132c3128417056a05c402884210177154c1e6857501f21f4c3ea90bb0ef242b40e090af2a463474073805b027202dc06280bb02ae04d43b2808d010a1cc4016808f136903e6163959f166d014620b86250752154c1e68099041624cc0b48181215a1e1485d87790c5a548c68e80b7026a03e40288357189d05c60a780b101ea15d41e6841702e242b40b489890417026498c4171875242ec3e988b902e103d6058814f03aa03d42a982b50aea0fdc1058685086e16341ff886c886f053c16e836707c6206c4818d06841707543ac855306ce235c10543f7816203d40a781d50aa60ad40f240f581ea26240a742b790be21a485d8747056d05ae3bc826a81eb02c40a781d506e6026410c816b0aea154c21b844b08d21a141fb858d10da227461b80f518cd0fde1d981d509960bac40c881b21761de40da81b3018a02ec1ed83f688d331d407a8c3e889702641b9881127ce) (q (ReplayFast.packedGroup 6 0x1e1418f813d18e90356073800301aa07fc0bb40d581ce03520a1c0170206038c0188143041505de2a9800307b633649a1878521761de485f80b302ee50145ca8c7105e647ac3854177981e0c1460a40d58c9a154c1ed8cd926861e143c494cf0e961de443a80d5258a02dc32e849508b219f207fc6fd1132039c07f83db10da4d0a07fc0fb01fe0a9c10e84150982446a0adc031227d038e018858703ba005c071857501ce0f340e08553295e0ea42ba892881c7005c018810302b6038c01883a928a61f4c0b88619285e42dc54d8a93153a1a1ca2140e38062038c00b810302b60f3c6f787d50ef2347413c415b80060dbc54840e382b6154c0188003079e038c54881771542077c9de41778062000c5489445153616dc1a1813d153a120c54b40e382b600c41e783a9002e0dbc07f80e30b6e0a9c3ad80f9029d038e2338031133256440bb85810dfa038a0bbc2bd155a5114559415b8206005a07cc17702b5038e2b58d232779018e2ba8051895a0bea00bc0310b0e005c0ee4027965a29c200bc063002e15cc02880270102154c05d80e303ca10bc10a8b91087210ec0c084a90a3a37da071c5531a3a1ddc3bc90bb216e206c2388cd9258a1634151861e81770f6c2aa8c67085e06f462d881901f102060188573152a2a9c2a98ad50176163c2c684a915a610bca5e402780a2018c2b980170102154c07e866d043e01c43008027172609dc0f24027802e014407e866d0c0201c47e7821f0aa6020403183b3004e11c46b58779081626cc0ce40279f9e087c422809b026a02dc07181b50036009c3bb879f216e1ffc6844277842a26cc6b5408180a200c40318573002e2a542a98ad51a3a1a143bb877915ba42dc40d85690b1e12a43368ad3043e026c217813515b2038c13b827080a300c40318573002e0cec0a185530b6e079413d889d010231d40288bde84f7154c436858d1032206c85b8779027a035405b93bd1ca631d20a1caa70aa60f642aa85b715b1020620a84310ace19344458d8e80c709ec0318081013610bc14c82b50a9e050c125834f285e2db21a7c96d0495050e6588142856b0a642178553056a248c15e851317510ad6125942f17d90a66217803100060a6415e8a91285e2a7214cc24b285e2aba040c27b00c6020415a8299057a153c6589523016e00440e384a905822c0a14cc3cf04960d3c5b384a905310d3e345824a838f539415181c6856b154c15a8923057a198215bc51d182d0ad62ba83cf04960d3c5f0408184f600c403180030aa609e404082bd15222a5c2b984a9119102061258a8f155215cc254808084f300c413c8aaa84f7018c00b858704f6026c09a866d085e10c410f8fcf01c6006c01389530f3e0e344c4861327a23efc39786db0e1e0fea13dc063002e161c07e866d043e3f3c300884500e235ac23789b301c61cbc008891c8103163c40d88250e920202067ca9115761a1456140818ef20ad2031c0170676018c13d892d0df610c406781e9097e020213dc5b70752154c1e7856706e232c4ac59523016e4ef478180110c5e09ec15e8bb70e221c2a13dccb10aea144415b827b057a0d6c581427b8752132c0018c1f078209ea1b8c5b70aea0f3c125875b17ca0d3e1ae86e880c700c419d83cf002e16dc3ad8063155d0d0e018809b082a118430994b68677005c047c08f27ba03f414b85370102211218fc0b1113a14449a68c3486371cfc3f442ef88760602062c1ad01890ade1d485e509ea08c213dcb81113a2dda040d35f0866087200bc081002e09ec1778c6d056e10fca6742ef89e6547a13dc519002d0736605842f1821005e040820b0aea154c001858d10361de485f8017181e2e541d78965063602dc0088b3b03de54ac3858fdf0c9a31c200bc081002e000c10585750aa6163440d87790399005e040820b0aea154c2c6881b0ef25014040820b0aea154c2c6881b0ef220640188016841700c40018342839b0c6c19d41c9a17642dc06fc67127d102060e6808104160ea42a983cd0aea0d7406f893301360722105c553079a000c5bd820b04961464ac5420b80062dec28c83a90aa60f342ba800309d216341a68819134a50645b94081879a09ec0b882ef01020af418f81150a560f34105431f8d162faa040c2ef0aa60f342ba811508e60af4a178def0a3a02043e9420b84160a542a983cd0aea42ec85b90ad0e4613d46f7851d01031f64040950285df0ea42a983cd0aea13a42c6881910361de40d981b505de268213dc00304f60c7c1b783a9079a18ac28e8c03183233ac04d8b2706c224ca18fc3a90aa60f342ba84e925d21634163834d02d2206c593877901320e1a13dc51904f502061d490bb076a020213dc2bd04f502061e68575215a070402d84b10fe6484c040831e85e3144c61441cd80620e640e682f100620dc454d8ae7057a0f3c5568d19058e0d3c543899b15950dc60b882f18062000c1b841cd8aa60bc40e643998062000c1cc837102e22a6c1dc82bd15590ee69ee85812b210e66018899903990dc655e850b0a2e2afc2178ab886df0af41254343956e05c456b433d86362e5419dd40516e90c6e68e865f061331940aa8c0c85e305c42b98ae70b1a20943c08d1d153509de1f18952802f42dc85d8553022a000c55b8c0f16ea250c9628cd927d2197c06a83b30cba04e40a984b722c6) (ReplayFast.packedGroup 6 0x34843bb405983aa01642c381bd0e5e005c02981cf0a3a092c2a9857307b252e42c685550cba206c030867f217e18bc4428c15038e2b0a02cc1bd002e014c0e7851d033a18bc1d785530ae601642c688191036209485d90b70ef21d244b28d9f28a605445ef8add18d6263405e8ba0838f092c2a981c7124612a42888061056d06f60de80170c9e0f0c029851d0496073c2a9857307b216342aa881900c223bc2a985730b1a206c3bc8d570d820f642aa92ff002e2aec55b8ab5157e2f3424282c1030602dc1a68a7d051e0e3c11541bd802e193c0cec51d0aa6005c2b9858d10361de4416896482db19b4081911d07c626243098a7480cf0d9c03340c5818a0e820adc567092d01462c28050828f0f943a8412f877a4e5a085c24b178d0186175806081c7051c17440cd819a340206fc04908b6209c26d806504ea17748998428819f06a44c2406387864c4a028c1a90655005e00180cf0062037c2a9801702b6014403180e30aea080c85d90b70216283486e8869217e1f442c684710415042e25692ef270d018e0018aa1143a018c5c040518062033c0ad801701be154c0018bad16f2079454c4017819e005c02880df02b6042c395863b10ce28542578b9c8217033c0ad805101be00c407185750aa6000c2c78819037a0a1c13c8b7c81c7000c5488a9911d6277a06fc05102b6038c10a816d0aea038c085855300a2033c00180df125a02dc44e8b8112ca1ddc3bc81c922cd037e2ba8553174a04bc2c6813d10e21e1406f416d81c6042c0288031019e2a8444e8a968217056c028843f001e042c07188ec821700c406780030832206485b80e31ca62a4423f8aa081ff4fe435d40e39d46005a067c0cf0aea05b40ad81df01c60e5c97a40e383be03fc0ad80cf02da00c4001810b0a26038c0ce847f14d503fe0ad80cf0766154c028816d002e000c75185c70c9207b40a581ff01fd07b66e6935f097e1ada0f2c3b1047643d20efc16d002e0144395863a821710bc085416d819e15d402880170006056c0ef827725ee4bc497a87770f0212b443581ed02da079486e82b683db01440ad81df019e15d4001801704ee4bc497a92f70eee42ec26684ad077a1cac75185690e36442c5f086a703da144ca1482c908722d3a13bca3504ee05b4342847f042a296a13bcea314b6038c68e85130eee06f4201420b81be042a0b6c57514c64bdc97892f50eee05b40f2c5b70392042a0efc0cf03be15d42a981e50aa614741ed840c83cb14743a190dc83bf033c2ba89570aa6056c02881e503be082a0f2c0cf0aea255c2a9815b00a20794105c51d01c629ac1ed855504290796067857512ae154c0ad801700a200c400183bd0e563a8c2b4871b0d321474071819d0b1a2804105881c83bf005c1ba8051077a1cac75185690e36442c35381ed0c1609541998680821f3ca4414408f8206023a067c10f002e033c1ba8d9a819f056c08781e5019e0eb402880310aa6077c35090f510be219443490b70f7a1d1c97b89dd06be07bc18182ff02960dfc1be8285251627ac9c2810a83bf056c08781e5019e014401889f311d615cc0ef8aec83ff16dc24040cf80a200c40018ac3113a033a0f2c051021e005c1de872b0ad21c6c88586a703da079430083f483cb056c00b80311d4654d4070872b03ca3c340f789dd11d62a12087c15b002e01440188003021e27a44e285731d46077e2db848125e9043e001803102b607fc087855304ee27cc25781de821f005c0ad80310e563a8c0709535021e3cba13bd0f504ee21a20efc1df13e509de02880310aa61f442b9858f0b1a043c28882158b6e042a0ffcab903fe278a105c745041507fe25781df8ae64bc2028c1ff03be056c50b805100622a6c4af8bb280a3077c01881ff1536056c50b857500062dec00b8ea3174e153c02841ff83be08540ff800302e209da0ffc0171d46056c10a854d03be038428c8171002e000c50681ff0e72092a13cc40311d62ea213bc575137e2e0210ac03103be000c0b88a9084170d7c30241df83be056c00b80310006082c10a82770aea4bdc97a87770ef20724238810a84ef3a8c2ba92f125ea56d42568513085e322a10ac0030062005c0ad81df041628e42a982151d4629c487a847f047708ec085421594ca53fc071420b93da154c55e92f70f0221ac39a8ea3157a23ac57341df83be082c0b88031042a1a7c87f421580062b0c2ba85191125082e0ef800302b600c410a944513c615d4105421582e228fa105c94b147d07fe39583bd272e069450241df8416056c0ff83ad0a32077a105c15b002e3a8c070872b041602fc28c8f388417056c00b8ea301c21cac018953329c23ce20ffc0171d461cac018800303ca15d43f8851903390796070800313c602fc55d84ad1e5d077e2a6815501fd07061308380833b278c0718a36830306041408f0483034f0c7ef4177a03640dc2698f7e82b7075400b41438a3a306207fc5750c7e1632071c5750a9e128206ac5710a26230a05dc61d0cc611944254081883e24642d0401782b6020400b80e70aa60354071810301fe33643c2877907b61d3c2ba80bb1a3a12a40f2842f15c103fe2ba855300060cf43bb87792176206c0e0858d07ae26b2040c01702060354071808081ab00c489f855301c6005c07381430aea03542db82a701fe03e41ed81c12686))))) (q (q (q (ReplayFast.packedGroup 6 0xa948c882a7894a488a152c34d24b204340839441005a0b8c41a83e5068217fc0bd825d033e0a3490b838a85331cbc341428f80062ac45678ac10a522be2140c74d04fe0a047804289800609dc63981cf0006304c56d800300022f741eb82878006505463b428580065114640427b800630bc560934d180d02a62bb855f0c5a1a1485d90b727d2336468492c50d9e13dc3e580a9017509e60018e2f165902f61e6855f075255e42f280bd0fa509de13781d704ee000c1e7942f165a327213bc003079e30bc4aa8c330d8e15dc9458cd110e221d43bc87891a360edc2af83cf074a1eb2137c00303ae0002134c269157a1a7c56142698d42162a125c24b145634a481e86eb2139092e34c88131a52422c378903e8477000c47c8c6e845708ac11d8ee3089a3b4211dc453089e41da115cedb21121144837420b800630745718c231889080e0018e1e83ff09bc15481ff1666111482a41ff88a24da20fec00318261a8c637410180061ae408041fb80062e647218a5683db000c4868c1306be2cfa0e3c0031c52071a0f2c2c506ba042a0efc97f024204a473841c78006071a0e6c003147a0d7452b41c9800631841ae8c1c838f295c50d82bd145907160e28b590d422c9a0e2c69f0d462caa0dec0030d922cd20d8c003147a28b453b93fb14950676001944682db000c6098c7718d22b6c61e855b27ed05ae001810b17de2f4c5fd855b1165053e2bf8548829b0f3c9454149879e43a20a0d36f0e1103ce00188f680eb000c0e2405980060162034c003038a27c42f48a4a80b30b1451e403d86a60a92018c00318a9005e0018e4f14ad000e018801700064cac00b8059000600c401e913e80b719641cf8066802f016401880170292154c02d88f103a201a4289814c80d301a40fe8ac280b700c400b80f300ea050499583b70aa605242b8801700d200c402d83cf0ec60b3453e814f10e221d43bc87d10f5e06d20a7ccf710b2521455a405b91aa052400b806900620a5455b805b02d612bc607889d1815050646a8069006230343b1932b157503ce00b8069006203cc60a814f26562b0a079c55302920bdc0188017118a02dc2a98149036a0de42aa40758aa6052403485a3146501a60348513029101a602c814100ea00c400b814900d209946638819216e05b41ef814d28aa03ca0b6c14908fe05246638819216e33dc412874928a630fa0a6c0310c6e0eec46d8cc680eb01d40188017029209941dd8553198e206c3bc8965016e0a220a0c031002e154c0a48cc710361de44b280b7118903ce0e880f280eb00c42c391c280a3119c9064031829206c40a0816d0b0a06a40a6803100a206f40b6807511d650bc5eb414d82da01640de819d00e905060a481c7002e05b40de80750282053423f8bf4828306f40b68075114605020a4c0590291071e0de816d00ea01640a68a2880a3194420f86fb0d124ecc0078050837b0f6402c87c5002d05360a69404836307440b6c05902da06c40de8ab30496005c23f8636837b005c0b681b113c2092c31b942f154e53c4751814191d605020d8c017114e18da0ced42f144505c675181dc82db154c198801682d70f6c2ba854d0a1612ec65193430e0a481436780e901750546a8789e6829f1d8c51f414d8ef221e20a4c637002d050e97e85e2828333b45f540ef9242294a06ac103052d026e1d682fc810f0e142a34061908a03f202dc2650aea154c2c7805b1346206a02cc1d5002e018402c858702d901860ea808700b210fc1ed809b01aa1d6c03081cc81ab021c077809b07b61d6c03080590aa6244c2178c30813703bc04383db00b2026c06a85530aaa10bc63a898101fd03be04383db00b2005c04d843f028207ec07781430eb607320a1c24b010e01642a989230a3210bc1784141810e0f6c02c80170136154c0b880d5084603be32785690652186c35685450b7a4e7206ac35d11a1021e0ea80870aa603540e7824b028203bc4898ac281ab021c02c81cf085e154c06a8aa70cd62b6206ac3af0aa60f3c59680d515ed021e0ea801700b2026c2a98087039e05041e781fb0aaa10bc55f414184962adc077c3d90aaa0182043c0590aa6073c0438aa707b210bc2aa8ad8810f005c0e78171075e154c1ae83cf01ee035405b80ef085e021c0a740ef885e2bba043c087065203e421885c2817b05ac3ea405b8ae6154cabd405983aa016405e8143002e09946628553039e05042b9805b029218ac89e86c912e2318c4be83b701dd052662389131869016e2a98017039e05041ed805300b5050e00b88f1017b075402c81cf017a005c02990f70aa61554030814100b6302c4898c1e80b7154c2aa805b18c625c407f405b8aa6244c02d8c7e82832b4c4898ae4817b01640e7801700a643dc00b864f0aa6155403080bd0282302c1258947182e248c65a851902860e745924141802e193c05e90f70aa615541d78171028218641ae805b188208c463c868718f505060078c5f18ba15a425e861b00c60e441cd859e817b43dc2a9855500c2005c5698ab915be0d74416891480b718ac2a98555075215cc1ae945301ee12cc2f294d90fa602f4063814d00b6103c672831480b3005c2a98587039e0164132866d01fa040c96e81d514ea087c1c6838307c60504422843b250a04d409f80b702f2358c47881490c5e052c3ab81b104d2) (q (ReplayFast.packedGroup 6 0xa6a029c1e90ca500ce2eb85db0d0500ae01983bf05d6073c0ea802b019a0004029842108660adc2af83b70af6023425091430d9202f643888750f5a1de485f878924ce0592046c3db05ba341c43887851a124a2c9f486c108c605a44b783470c4a21bc0388cfa80a700cc0e7802b00a6033400083a9011a145c19984d70aba18ac24d80bd0fa61f5485d90b722561de466c84f5036a1af407680c7174102f616e83bf00024cdc1b080d306e1023601581cf00660ea41e783bf019a023405e843705ba341c43887d525160fbc23283610c4a0dfc13681370556270a069c099026e08342c840bdab3e1c1c3ea408d805600cc046855f079e0754000872f077e0bac066857b01a60e5416e80d70a460fc407b84b3046202f434c84d3016e00c4265842f220e0a4481240d7819a0b7c13682dd0945034e68388710f0a1f549628cd910060a8c7298361067a0e14312843b19f5023601983bf0056040c0ac8cb90a4603c40334033839e0754000803308660adc1e0806187b6108414380fe8067000401981cf066601840e7800100660ccc1e683b9019a09dc046802b120210ec0b4818302f204fc24d813512d6039c85e406180020ee4238819d280900ce06681d504ee023427981cf0056014c00081150abe0eac030854d0d724924435874901a60c5c39781011dd207b412188ff01ae060c0198fa881af035c7c89069009e10b2019c0330ea64cd2069c5270a6e0fba030c1d504ee0eac2af81cf00560334480816903062524293853701a60fbc09a87d30faa039c85d90bf03764924350843480570754030802b05120d9c1a681cf06e605ac07e81b3058212c20d9c1b305820cf20d9c68f058213da07ec33b08661284231816f0d9607d43e387891b2d0186015800104ca19b407e92dd00c2075439783e327a221420c7c55f076105ae1c8837f06fa33cc1bc402b833606840d281d5039e16041a68053000206cc0c7862f0c9619cc33c8005085e24c421c87ab0c2a0e2c1b9836d049a130c0b6850902d61b0401580e70b3e152c3d6828e831f0a34069843b031e04fa0d9c42f00020a64000862f036602dc7ca81ff0eae0cc20d9c135094a29d20d7c331050a0c120c7c4c5259e063c40a408d84da02344a4819f026604ac96740d7892a035c0d98001035e135c35e819d8eee1de43ea819d196213d20cec0012af20d341aa941903390d56abc834d0002138c1d0815906e20d54a0c849a89c700041638371043215520d7c1d526ca06bc0d9937f22261ddc2718571080a444c34c8d8a8ae306cc889937f0eee1e0443584e326ca18bc34c87cd08ea0af41608397253a0dba271c699080a000413b854d097a139c2968d20835f18bc0d741b383aa000420c855f036611fc0ea8001048b4aac20c41b383aa000420c91130d320754000841926fe1e0443584051b1643d41e041af800219b427140d7880a125406b937f26ca1ddc31790bb216e09144ea40d7880a035c0ea800108320e840d781b3057a0b1c27a837101324c6c2aad59f093506ce00081d508320ea43ea87790aa906be20280d70002075420c83a9074215cc3e987d521761de40d981af0a42156405b8dab08e2039c68285708ae7000415e82c709ea0dc44db959f0772086424d45718ace101400081d508320ea48f386490ce618ac24d857109ea32c42aa457191ea0dc430a83610bea23622aac1b3035e152c6de44958002073c199937f0f0221ac2af81d508660ea420287090d321a8434f84351b16120a06bc0d70ca2125222fc45f22d5154e14189b88007000c48645518006327a2a7c00319d1000600180008a9b000ca3c42e180060b822a3c00326a5025e00180968a7b000cae145378006519a295c0031bad149e0018e2e8a47000c855451f800637fa28ec00312d11466001891e8a2f000c4eb4513800622d2288c0031495142e0018a2c89f7000c5b744f780062ac227ac00317f513a6001893689af000c64a44cd8006295a25fc00314d112de001851e896b000c25a44b180062f4a257c003180d12b60018c4c8953000c62244a1800630f224dc00318b112660018c80892f000c537448580063232241c00315e112060018c5088ff000c637447580062fca238c003193511ae0018bb488d3000c642446580062bd2231c00318e511560018ae28897000c575443780062b3a21ac003158110ce0018ada8847000c4f844218006261a20cc00318ed10360018c688817000c63043ff80062dfa1fdc00318490fde0018a3c87eb000c61543d7800630ba1e0c00318250ee60018c32876b000c50d43a580062e321d0c00317710e7e0018a9e873b000c5d5439980062e621cbc00317610e460018b5a870f000c594438580062c721c0c00316150dfe0018a8a86fb000c59a437980062cfa1b8c00316bd0dbe0018b5686bf000c5a8435b8006281a1a7c00316910d0e0018a768683000c5f7433d80062fda19dc00317b90cce0018af88663000c644432b8006267a18fc00318f90c560018a60860b000c60e430380062f9a17fc00317450be61ed857b05f221c43c28d09037e1b0458742fd8d721a5a17dc64b05190bde055812d286d0bce336946080ff0f3c03f42f18d0219fc2368a4880f70084237807a85d3453402786a4856f000c0eb8c76856b1bfc380807c855302fc0608b04854b49640e7834d2882) (ReplayFast.packedGroup 6 0x3a8c25f8511076a026c3db850b03a20f4413083b3084615ec68e8777217642dc3e48cd927d20c8c62b409b80020ed475184bf077a1cac28883f7075a0bbc1ad81ef0136125c2b4871b0d3207f495d42ef875a000475184bf077a1caca14850b04c251d468e42db80021444266801707520b6a16fc92107ed0b6e315842305a3133404b8149054715dc15142ab87820b2c1ff420389420b2c1d241fb840607ea152c0c101920e72151c05908050a6603a87f507810a2620c84cd051e159c144840c852301640ee428f80ea07d2144c3b700ea1b7ca0883c0850b16b4ae54255a82e0ffc29283fa849b159400042438dea088c1f0414f8ac6119c0a7422b86e20e04342835e842b0a6c3609406841f016414d420d859609cc08a81fa83fb54e43df40c9817e032425f41cd84e602fc66a41b78be64b8a0d8d1452b5906be0ac845683170efc1e1869482b321f40278fda828f158441541178c16263a086c3cf07b20cea083c72f0a9a4ac2072c7030a9a444a067c10b058a0f02045c08b08190246266849702b205541fb408b858a0d0202cc1d300b2033c0cf81d1039e03940a383c100b2033c0838017012205f42c1810d02ea11fc0c38155034a022c11d8f7e81cb045c02cc18b028e073c8e380e500b2042a072c18b01ca0f1c92c81cf238e07440d781b1096206ce490847483630ea400b83ef03621f54a24848083630ea40d883ee835f062c92c81d1039e005c048817d0b0612f48ec84390f3213b4273814b0a9612ca0c5c0e5072649640e88147238e160c0d4833b078205d425084bd226610e420682ef0aba14a420c40cf83a2051c048817d0b06033c0d38117078204340ba847f06da50141bc8781139a21ac1cc90dd036e106208bc0cf028e02448e3817d03a2160c08b810b28a604343ea944908e9045e1e583a9028e07440e7801703520fbc3ea8779217e0b141fb90dd280a045a086d1d9031613b48d584a50e5e4e9a067c10d020e07440e78147002e068410e820d035e033c0ba41b1807a1f4a0d7c1d1028e073c00b8107021a087410691c7035e06dc0e341af83a2051c0e78017020e043410e820d019f07440e7814b020e043410e8159002e024437e814b079e12cc2e5854b0ab2033c242804b08ce354a0acc0170c52125a0a3c1cf03a2056403a84cd028e32dc39d8164828f471c28f8159039e05f404b81af0e76051c0d341af83a2073c0ac8625002e0244072838f0752052429080f7016e4b0c21d953f005905660e881cf002e056492c80e5034a067c1c68383078e01d418784cd012e1a641f8958906861f5c6818745092e1bdc28d842f0629056631281cf238e16bc04981fc828f01d41b9850b0582151a08bc3432896125a048c1d303660d340e791c702fa07442c18147009e10bc048925901ca0e341c183c70872045c266850b0a22025c1d494010fa642dc01e872107ee197418993b30bba1e648ec8424822f07440be8147085e024492c843901ca0e0c0268049035201d408b82ef0e5e264a08bc1590e5e153435c8f731dd2045c7a04159a77a552421285dd0fce265438f4091828e013402481b3069a073c8e381d1035205647eb8439038e06ec0488137051a095c2ed85450c9e19e426194590b3e152c0d8417587821284490847e82b306cc0e791c703a20db40dd4147836605642d7842f087205d40d0814682eb169c8de817482b306cc0be858324b203940d281a1071a0e0c1c9842f041e209c21581590626175c2a6822b035d06ce21781d1039e074c00b817d22b6160c0d9925901ca0e341c18393039a083e8ec88990fce10a20e6c82702b20c3410641758b4e05d43f3842a836707440e781d3002e05f48ad81070b5e18942d381cd1202079410686fd036508363978100839b05f48ad85af098a169c0e691c70352067c8bb92611fae220412a41fd83a206ea0e5d437039507d61e0847f288a10620f2d14d2292109a0e6d1c7039e07440e981bb8a56133428582c106b506de0db8075078232dc0d488a32896103423f87f502aa1dec3fe81fd09b210bc20541b7839e13320d9c1a908ce15ac28141a386ca4ea20cec38324a905ae80e902b08f23c5a0b2c367108d05669508427104e14ea09fc3610291041628793ca82071b1c0a440fd85a2100a078c56507d903b6aa4828c81af158c4078d3a819b29747d840c78ac6479a01dc03b07360e24002862f19b500a60ea84231d4620cc19980b7005201d421a405b9d4613dc21a83d906665114a0a82150905000e00b800106ba0d84001837104320ee2001c01706c2073c1f1834d0006086416e837f2086016c31683808007073c1a68003019a184410385f70c5a031a069c73d05b503361ae8434818f0d741ff408da7fe0e6200bc017011a14dc1ab80750a21023600b80c7039a000c1a681dd011a0792063c075002e0d841ad82dd069a215c0ee83e5106a1434107850b057a0ed41df8d4f22f2480c34c81a30296444c1a14017899a005c03a81ec802f133400b80750a6d005e1a6801703ba02361f1820702f6520ca1381b705ca041495e87130631005e266807507820cec00b808d02f60f941ec83c1069a031c152860b0c1e1512063c2e5068a1b4c231828719da0ca423f408d86760ebc266843329321e143c48779217e21d436f940521ba103423f84191faa0ca472986ad103e))) (q (ReplayFast.packedGroup 6 0x82ca298a4e841707e410387770fe9081e2bd83db217642dc9f487231ca605a43608321053507e60ed81b905fe0b8418a82eb0052102c4db820b058a1f4c895830283b75534438878503b608342bd8315091a0c0c94d88b10222081c0fc420d83b60004342833083b755343ea878510e208349f481690af60f6c72987230d821b24190811103b6317c4db82bd058e306c5f28219168d0836aa6878527d205a4438857b07b6394c39192c50d821b2432e832102220a6c201848d17ca0b241b48b4683f30b241a741f38222003c03341efa4662b7c91981d3063d079e1d583cf07de1f4c2bd85e50faa1de4a75855f165a09aa07ac425085603d465941cd8a5e3a9a0e0c57d0c6105560aa88ab05a506363c389db13d505f606080bf174d05ee15e8a2482e311f423d8f808283073419c413da4661e044358777216e0f342ae82c506060b2c5b3928d0af64ab45f485cb0dca4922071c0e305cd04460a08111186a07642544111827a04446238171158e223c254413d8952310409e81d3158d05c60e984a8822312a4088928d170904f62ae83a9079a04f462381411486241c91985cb0f0221ac37287088283075c254413d89524a345c281d70221032e21485fb084d02f611481f305061e4441e889680b7159c15a807d03d245042c9403d807a13dc27480c8807b074419d810d165900a60ea803d00b609940a081d103aa0f740b88091077600a49978213019602743f68540805300a4395817c80b707440ea805b012202f416184f6817b050402d817103aa0244161813c80b7074402d8171070e0754048814106fe05ec14a80eb29321eb43c2872b03ce02f20bdc387070a0f7c132941728aa0dc43bb946d0fea0d7a02dc05b02f605040e884f702e204f608584e90e56063202dc1c102f607440b881d50122050402d80eb29321eb43c2872b217e079c1dc813d0a9a0cfa0f3d0bf0ef2501486e86c708e216dc48541c182f605040ea809103a205c439580bd82fa02f408584e9031b032427a417d886a0ccc22594110fe902f6a4c87850ef242fc05e83b90fea135a05ec55f21ea02f20bdc37504ca05ec4218ce7040e523c2da417b83aa025a0b8c1d502db01d4048414181fe04541dd8905012d03fe0ea8090817b10d44a083fa807b00f404880bd03a201d425784a1079e2cb403140bd807a024403a809700c602f435083c10f7215dc02c83d6817b025c04880630e061cbc03a81bd002e00f405e816d01fe0a6c2af814081ff160c0be80fe82db1c0c14787b90a4222da07fd1d9097a1f9c0f391ab208d02f6381854b116e0a2204bc1d1007b024403a8097086a10dc03183d5075e4374596885f08661b241ea835305b242dc3e0803d0f921c8419384f704be4b4a04bc09100ea025c28e84af0192018a04bd35d0122018c07580e700ea025c9ef885e812f1c0c86e810b0c5609ec14b825502d902462898091084602f404b8510817b05c404884230a2602f40c684f302f60fdc07f834303670ef4482418d82e202f40488423080606cc1fb818f06860ef42118905031906ce908818da69a14420bdc171242202f605e81718122077205ec091084602f41fb85130e560d0c064c18f01fd02f605e85110122108c395887f068502f60488423062e144c04bc0630abe0edc04b93f7017a4a6a048c0c902e2074426683a9002e0a8c0a486c10d8e0a6c0c68d73012203260e884cd002e14441e4959f0faa1de403194eb0f3a125c0bd83b5027a03220bdc1d1099a1444acf87d50ef2018c3ce80b70792005ca3b90da82e3074426683a9002e0b441b3809182f60a8c1fb81d1099a0ea400b8091285e08540a440f3a80a43b42ab40c38e524f6a04dc5ad0c2901a60c186d305ca476417e4063813601a4079817100ea030c1e1864f03821caca7888f12006018c34c838f07fa0d340d982c3070e1544a3f836e836712c40d9810a838301a408a809b01e605c406188f1037506f61d783a90781030e08a81fb0186027403a8299037a0e941ff835107fe0e9416c872b03a20e7c68994db072e11ac2b489d3087213f20dec2c9018701d41c383810aa20d7c1d680c3041a06f40e8812f06fe07041c241bd877a1cac1be8551070e0d340e88d1306fe0dbc36f83d30ad21ddc885871b21761f040de86470d4e0c9ca4c8cd90b7a07e49d7838482e301a404d80f302e23a8c34e41719d46045445181fa81e7026c03480f302e24824326856b022a228c2c28059277a479c97e91fd14ba3ec47eb932882e301a408a809b02e203ce0798069022a07bc1ba81dc83fb0e7c15f84f683df01a404d80f30d3a07f414c811501c201d4097872b1e3a07bc15f83a506a60ffa14cc115054907f6034809b01e60e8c34e41ef89620d4c08540f380d203cc0e88059079e01d408a80170b9614f2079c069022a074402c829b0942103414c936d0eed026e0348115013607bc07983b883df106424d81ef03fa0cca16dc09f285507f620c82d90792045400b82cb058a0e8427a83e704ca25ac33687d305621f040fc86c9064d07be611849a8137126c0e8833307a601a4364857b0e4621d43c4809b293213d204dc3df00ea526c1dc406980d2026c20c83430936073c3158332813701a40ea834280d3000428882db013653c424b82df0e560004a7884970e3207449c986a900d2207c201409b8002) (q (ReplayFast.packedGroup 6 0x14f4a2987d3217601642259499263a0d0205dc1f30fa602ec85b814d17520ca41ce83eb00b2081c54c40bb817607ce1948a15073a0ea4a299197059a2de45c381f3160a074c3f58a9881772e9c1948a15073a15643e987d5216e1de40a69523175202e42be80bb03a62a6205dd0b7058a342496284b90d8a02ea195c2070fa50ca60eb839c864f0d34383887086470ea4460431f83b20242106c25f1d6101fe03f820d15ad01fe18f89ed059601fc54d4321863e27b4543820d059a2b5a106c1d9090501fe241928d15e60834579832110d60cfc44286990c5e0c8c416807e86470d343ee43218e921e04ac4879d069a02dc4e1420d841a2af218fc1d709050c661cf82bd09ed0c569458462861f1a647ed81c4860b030456a4303a136294a118c23113f90bfe2b0929485fb418412f908885df2f644f78a52820715dc0814223907e1dcc147825f1ffe088c7e642e7887e181a172c43f096d0b8621f84b485bf10fc2084075889201d216cc44700e90b4e255807485a3146c03a42c3888a01d215dc44300e90ad62048074854b113c03a42a38a2a01d214cc45300e90a5e2288074851f113403a4105879e0412144c66d123107ce0f9951683f704540fd40eda4ae03b2053c2b5014d04b609684f884f70adc52c426b8bae117a078c0f10351013e0278429085613743a0417f876e05fa0b8cf8502e23be212fc44100e909561bc833b05760e620bcc54f09f60b041c040c5897a26748ec81790189093621d866f0312044a124c1ab029d08a604882f9147d08664f389e3041a27ca109c5010a0a122a105c1211cd504f609e958e83ff3a0c0938e5483f3396cad4812580ea146c0be411f99a6047c0928eec83e70b2ca6941ef9d06048473441e983d22c141658b3883d30b241668b9283b707fc2308074836b11ec8df41a9800205b20cec24d0aca05b20c2c02b012100f601e84f482f71b1c20141698c9207a415a948c82bb3c6c093902e827b04a40918f12823f047c08d8e56822305ac78884771e2502fe2038074811f143c2af83b70d3e49a425d886510d21ff43a384d5036a101436b407582f601d4047840b001e044409e8c0b09a2318c0f78699017e293c0ed8c5b270e05a4342877715a62e4499590b703522f549a38c5f1fb605640a3815d1a8a06742d7818483b701d4047840b022204f460584d118c602fc0f980b70f3a1ddc10381da83e704443c9817b811e01d42058111027a302c2688c63017e293c317875505aa2e443288c5a827b05ec0478075027a1a840f7c17b00ea023c0f7813d98c6102c3948075011e044405f8ad3027a316c69f840a83df023c03a81ef081605ec4478ad283df01d404780bf149e1d749b94111811e01d4205811103b7074c569417b80ea023c0e9840a8223023c03a8c5d017e293c205857b0222317c2be817b18c61a7c0079267288a43fc42f8c0b172242ec85b8d212932450c2a181db17a907262be8729196505ee03a808f0efe102a088c111028321c47294111811e01d462e80bf149e15643bc92e70cf62e44363909b0f5a318c0758ccf17a902fe03a808f03ae102a047c1d903aa0c5404780bf076604443c287790f3a1b7c1988ea3063d04460ec814102220d3c0e8845503aa0c54a4c830307be4b6a0a0c1d903a211540ea82e106561cac0648330822307640ea83150592023e01482fe80eb01d40f7817b0596072454b407582f607cc0f7808f00ea082c44782cb173a05043b881f90221082e0bd82c503de0b2c5b341f983de19b40bd81f921aa0b3447a8b0282f707cc0f7808f00ea284c0bd89e90d0a223c52d417b811e07bc50981f300ea1a1452d865702f507ce0fc808f14c607bc1658ba483df084c10581f903de307c10c8ae5058a2fa431581f2843307e40f781a90426307c10582c5059a2fa45a583e707e507be1058219022201d4315959f0faa1de43af81ee84330864114800f04160b341628067162908a610c821304160b345924219842a084c1058075058a2efc0e99463157108561b2873284270f3c59681f904260724572421383f2082c1628be918460444a3182cd1695082e105808f03f2298c106c3cf1659082e04780750416074c4f4420b841618ac088420b811e28d40fc8a6306ce1cca0fcc77f00e9050e946864d04921ca437c85650afe050a0edcf770221033606b8f03019a350a0e4c1d300e9023e0eb8075811e0c54165808f062a01d417083eb05fe076c19883c3079e0724a1794530b9611a43ea831f0ef22104a02849910f6258a0edc3cf011e2cb4170408f811e04441ab83c900560bfc00083310756465ca7587d509321de485f8525063e0fc486d879d26fe1a6431780b702960a84426408f80560bfc00083eb06620eac0e78455079a076c181800329d60fbc24c87d5217e1494047831e83b700ac15e82fe8347076c84f81a32151076e0ed86e10dda425a0edd0a10dc642320d1c6e7212905a60fc81d9027b07e4239813d02221b249a68d09053621d43c493e902d20c843f385fd0f3206ba09ec1f903b6081c42f87d3027a068ca298b91251a521c63141a3840e1ddc1058a13146a293c16089ff0346052c35e420b81d61eb436086c70536060c190413d84162f5409e8a24841707e40ed82070eee003c105820d2466302c0338b90841b0c5c50981f31469082e0fc82070fa6) (ReplayFast.packedGroup 6 0x242039d1412a4d016e81381271e29005e00b8115238a07ec039805b13ee19b40418777270e01e2041c57d2176188466c4073822a0a6c02d8017238a07ec0398079911e07a2039c3db17fe4e1a02ec05b05960b3400b8115238a0f344fb8025120e157c36085c911d203249458afd12de0a6a02dc1fb00b60b2c166877f1619016e0fd805b05921dfc5cd405b83f61dfc5a04025804a071c04d402580b6009404d805b002e04540cc819b085e0a6c363808300e60172012c1990049016e04d842f00f2016c01281a51f1e035c0908f5281af06947a84079822a026c217829b0d8e01e404181a502ba035c0938f8f0de63cf206bcf8f0de641e2041ce651da6048c7964079822a026c217829b00f20484363907080f3045404d842f05361b1c7b4907100b6049c79b405b80b601ce05580290136045403980db0ac619448f39207054d01ce0148d3f022a03643c7867901ad016e014809b022a10bc14d801705ee464402e804d00960ddc02d86c700f204a48288fa120e201cc7c440799d123b747428ec500e7133c00b809b022a01ca02dc05b232217c4070878f111a456433c90b280b7214420a843103b6020c248860d0afe119c0cb805a80e709bc03f816f085e0a6a02ed4570be202ac0e5842f0321010621c8168804b0094014809b00e60484a5680790c1205540ef837705d606840f7819b0232005c4288459023a3aec0f1829d00ba04f43b291310ed2133c02091fb0fb620243f282e505be03a42cd82050d9617341908ed302e63b420aac6f10dd63b443cc8ed2827b52b4039819b03420ddc08c84f103dd01e609080731046214408e822f0bce34ac3ed883105ce17144144025a95a01e40398e79004a1bcc0ef4025804a01e609e8073002e214408e8849022a19dc73e82b3053e2c44589862b150100961a6813d00e6091c08a8e7910a204742f380170052026c0cd81a103b604641bb80790e52055473d85c105ce20c43ed80251cfe071e21786da82ab18bc33a8e7d05660a7c5898a81163e0f6c86d40798d021a0c0e680331bb601e43558cc0827b2144100411d9cde0484750411984163a1a039c94d025e047400b8072819f123c0fe407380e652b40948115150221240678f5b0dda1b9c7af86451ec1033e83e86771e8e1afc116935d1621026e067812f0052045408c813d02aa0b4c03285f3245e44bc0f484ef013615120aac13d034a04640678029025e045490380651f1e17cc966912f0c2a080c2ea84ef27b204347958f8702aa05f209ec119019e00a409e95a9038e091c90388890be6080c30a912f09de07e20e3c12300ea481c78f413d8252049c72e825f240e396208cc0cf10a2046412384a5027a06f40948e5d051e397a0decf251cb60a64793413d824e048c7648ea1045e3b3c76581e30de604f40cd81a11d0e07fc02f813900720bb43cd80b90e6d046642880cf005204bc00b8115034a01940508853009204640de81c7024e3d5c46f82d91eb506f608a8065014201249ab84a5225e050c15491c5037a0b4c597837b1671046609081190379050e13289c90561033e0678115002e07449cf80e1232201340a181db281220e408a80cf03a2050c8c8804d03b6174c91341d1822a033c0a180290ac6074402691e71a7e07f633c81da83a304540678029002e01ac2b181430156467c016800f0d86092426384c1111210f40ed85a904c5050e02290d0819f045406780452469033e014812f002e0744090811d022a32ec65e81430be207f40ed8ebb129a2a04075882f0be6080c06780bf17ae0b3458b4203a39221f20fec5f1009a495c06e810b015e051a0a1c11d024232ec2bf81150ac64f742f191fd1a7e050c4288a811da2107c33b80eb019e08bc34f8b1e83a307440948f5900ea0a647ab92071eb5074673b8e7504be0a3c73992071cf1071e7778ef305b23bd20decf1f1e4e0b64792412f83b200a204bd34f258500a60dd8115012e071c097811502da06ec0d9803d1fa606ec08a816d038e06cc0978029037a0b241c393ff06e106f60b68519037a0ffa097c11502da06ec0148017073e13dc21a82c906fe0dd409793ff0665071e0dd8029002e0a540fe94990f0a0afc0dd8029022a05b41ff83af002e0a540fe85190ef21b7c1ce8ea3037b03241d041b38e5606ca086c10d037a071c0e886a31675074694682cb0fee2c1a0e3cb2305964a3457e41bd821a0b3416481bd0d464a345ba41bd85920b349468b948377045400b81dc821b071416689aa821715fc7d8918c819f045417782c5059a2c6200bc1d3002d023678c8f350de63cea00bc08d022a07440b68017037a033c19d8103041d033e04681d1022a05b406781bd0376071c1628059022a0a6c676847f002e05b408682870ad2186c34c877d062a0a8c43882db0ef21b7c29e403d807a042a046c1d3022a05b40e882c12916018c9958203055602341e48b2c8583074499581fa84df2cc41668c3883e7350c33b8d3e83cf091c09a809082e715840b9930701860c1c40241a98afa44ea045c0bb0352022c25681e7005605b20f3c3c904dd022e0d480bb011602440f981e704df2cb41fd41e7817606a40f3826f0681079e0458091039e0bcc225835f06c2079a137c2c1042a0d7a0f9c3cd039e112a045c3eb01160bcc166835e835302ec26b83eb03520fec13780910786)))) (q (q (ReplayFast.packedGroup 6 0x404950812d024209fc00a801706da092a090cfe310520a3c7f041018cea031a078c0bb01ba109c05d84ff03b6069435c824a81bb10ec07880dd035a06ac01640f1800216040c185090da602ec0ec808500b234fc2cc842701ca067c08080f0821341dc82782d920dd03c60c38d3f01e1041e84f9095051e420a078c4390b021bbc3408683094a0e2c070903502123484078878301d10406000808503b234fc2c085990176109c072819f030e060c21d80a10a62142436986c10872016408b860f0dde19942a28d6b01ce1eb481a40f98d72417484a8f391f1a45fc269817c81cb025c0ed40dd800216040c185090da610e421d80bb03b202142cb800f00a2140c213846d08de01f401680dd0c4a061c0cf81db0baa174c08b84ef0e5200f40b280788177000407c843b001e02ec01681ad08de051a05dc001001e0514a0786d50ac2060c25e858102c2056416791e1032a069c3d9836d248e04f2042c1d7000101e60b68042807b060479980ba8003060c03c81a50002026c1488085013200f40cf81330262061c1368b4525860e3c00f403d834a0a4404c858105ba0b8c136846f01f64adc437803c800306cc000829080f3064402c8079281e03941b5836d066e003c44c81dd00560004121822a81cb01e40c1843b0b0206440d3821d035a11bc00787a300e101e60c88183020e069c0a58079000207540728121048a11fa072c0e5020207d41ae83b8820f0d9c1b5836d00f200ac00081070476232c0bc419180f20754000872e831319dc33c8189022d05d611889dc82db0a9412f8ec282cb04348bf413d827a05946fd829919750596152828f198504f609e8cbe82a703a400a8f330c6a0b445384145806615f40b184bd09d6059406f91e081ef291c51880f3149903a6074831f14a103a60b689eb028a28dc048817514d618ac52280e906c228043f58a27251a5452074c16d13d6051451b862b148a15ec1d483cd07d62294048814902064cdc07486c108061f4c85d90b7040e29942ac84b301ee054c052896f1742289a0bac16d13d6051451b862b02ea29141b08a010fd60854a8b417582da27ac1e683eb012253ac401832b14c9051618f8a51028a1fdc532414582da27ac18f8a5102de024209fca01017e280a07ec62f051a02dc3ce878110d61ddc85b90b304ce0e6c1df8d631042548410a9267067e1a64189830d0296012c1a680dd046e0c8c94580fd14a5005600a8403063e284407883a9028a285c048816d13be18ac3fb8a0f141a04fc5058729143a1c44934413f82da277c2bd87eb12de27d4360813e828b0054201831f142202440a28417141a514c3e9820700b2277a0a2c015080605d404840f1812200542018145142e03c40baca1d03a60be44ef4145863e28440788a1d296649a485f814482e70f244a2414581220f3c4a294eb288a283c1b08a0d03a627d44ef87eb028a282a078c31f002a100c0b98a17142202440e989df0fee18ac5068a0f221a03c411e8ca482e728440488811141a074c4ef816f8656514a00ac015063e284200ac01502da277a00ac14d10ea1e244388779002a287466883cf0d8e15dca1788870abe06fc0bf87ac802b50bc5068015141e15dc3ac8105142d05b60e98090802b053400a887682d727ec4fc93f9141100f60f6872f007a0cb47aa40c9805203220b4c16904f205d20b4c53707820fd429394ea82bf41fc12f906682bb11f414180ba82b7406481380751d5d010e0ad904e806b010c2094013806a004c8fc415b9da201d4837415784be0b0c76c40bb81762e4a0aac29702464514843413d9bee0a5c707413b8d3e2bb2096d07b21320a3c847412385860a9482b4119a7b20c44a7c8614822305ac0da8110812f025c05ad14500e1025e2b0829080e301c482e907305863b7a038c07120a60a94763407184be01d476a40538706480a019c03303ae00cc2b0852f030614b4284819d0ac60d9c0f2805303b616fc0d381d90d8218940e980710066158429781830a5a14240ce856306ce079402981db0b7e069c0ec86c103a60b742988d59234e0e3c6a780e1206a1eb407380b508763432038c15f06ce0b740388d0d0dde3e9c18683bf01c2025c81a40538066165c0ce8561030614bc29685090ac60d9c16e819f06160efc18885bf23be1a0a019c16d0c4a14c421d80331ad603ec1368d0d02c900ce21d819d03aa1cbc62181830c4a0d9c29684a5006647641a3856d10de1f7c0084033887610e4312819d0da616f401980530ada058c3b640d782f20952054c0d70232047409080a9073e13ec658871126fe0cfc0a5869902f20d9418840a9857a0cf405484f6824305b408e8119079e04b41d4862d02421f541f7834d058e048c4cd941906fd04b608e811901ae04b43bb87d310be4dfcac4833f02960b5a096c39f0b020b7485d90b719b24b1468480e70cba1b048b1821f094e11bc26f836703ce410c1c1956e82471604342862d057a13dc4ec83408243157c1b1411d8232035c1d08333023a1fac1638370823b0af427a4119839e05b206bc02b01ad022e1a082bd0115033e09680ce81a7000420c888524ce1494317847f081a03e40ad4039876e1de485f87b526fe1e7419f9267007204ec0ab869b01a503a6848957881b7000404840d783760242064c1cf0121026e0ea80788117022c20640798052) (q (ReplayFast.packedGroup 6 0x67c0a38051085e0022028c4bd021500260098439026606640cf80c30082002406e86810cda487c3cc919b06220142004c1330332030c04880f9001217644c186b481f318bc0028039087204cc0cc801300ca003c0a3819f01860104084824b0a061b6423789b1005a441c049933d044603e2084c10905fa0a3c15d905a828f04cc0cc862f0bb600148ed80a7a81a17f40534133818601040308087012204cc2ed842f00263e540a3813d0296022c25e800f04ba122c2a4885120c6188c725865b0872167c1c582470d56053e0b589dc82975524950915b001e084a0a3c0910cf203240548ca0828b056c0a282c30419051675682a5203504ce0ed8679085e01c203cc6b91356010a020c42f033606840d2801300f204f40ed80c301220104045940d097a02d4930823f0bfa1aac15691408083076c09e80912a9244e4243804080f3069404886790ce6032405481b100e1010e02180791db60b0c82d412d9fa205d2094c0e1015a42ca090c5fd29f2092a08ecb3b18da0d640098c388003085c000411982de0002063c0c70001045e0f98000821b0bfc000410ba3c20002083c1a900010406085800081ff1dfc00040fb821a000207cc30f0001023e0478000819b033400040f583920002078c0f50001032e06580008187030c00040ed835e0002072c147000103760e0800081b7053c00040d785f2000206ad1bb0001034e44780008193224400040bb90fa000205acfdb000102ae6a18000815332cc000409b9a7e000204bcd3b000102462be8000811b15fc000408b8ac20002043c1d700010216394800080fb1cb4000406383b20002030c1d3000101562cc80008073165c00040318b2a0002015c563000100a61688c6480230a948434003a25e0006000809b0021000601480ff0056000c1cc802901b60324219827b0122000403083c106ce0b749cd941910be034a000c02b00060e6419d8261019210cc1ed802901b609ec18b800108c60c54143803910e100ae0148184800700ac1f5801100aa0eac064803108ca50bc081814d086a0d3400188710e0e0c62018c02b07d600a406d8011012200c400180a904ed00c62bd83eb00aa0eac01480db0e5e0f3c97c865d0cfe18bc86d402b87d60004008c029012200ac03180310b0200a406d872f00aa02440158011010a01f4360808701160234292885f216e34240648318811b03241cf862b0749021e02a80c9094210cc2068c4b073101f601480910056036c39780310b020154008807d010b00a404880db0cda0bc495b407d885e00a4048809900fa1a0421d85ee80fb00a404880990b0201f48ec8fd70336094a03ec0290122026405a4011885e003c01480910132032406a843b113205a431283730fbe004407d8693005a4efca4f40318052036c3978091005600c436d908500c6088404c8eeb00fa0a9484b40638052018c0484083905e00648d7407d85c21ea40fb40639312035a02ac0630052024406d8055056e00a40488277000310bc000405580c600a406d8091023a0ada019c47f00aa294c0198bd90cda01f43bb93870482319203ec47f216e020c7298c6c80ab075c23f403394a652643c488751ca64a6c63680171871007e00a8d1d01d1005e2178013815600640c180010176004c0d28093033e0124022912f00660154394801705ba0c444038383077e007c8ef8fbe80af4154798815d210d005e00981a50156024c02a8045017600040ec80850b0201a400b828d08720e2a00bc6b902ca005c090801504fa023202ac0330156004c0248001008a44bc0cf8093034a02ec0ec80850cf21ca41468439023200f430a8165002e00540a9810f04be34c2019c0ab002601240008045033e024c0d280bb03b2021402c8581030616640e0856500661b0436a80550c2a174c02b9559225e0f8c33690f1194e039c35c80f902be01f48348f4102ba3faa03ec7ad04d1015e8ea821a80ab01447d6821a80a31ae408382330389004e05580bb0002076404285810306004c69f859903821594019809701ca46a48ad836d066e041c11a81c4802702ec00085810b2e003c02b8013027a076c02885492a92127433e4013800216040c180570a121b4c00785970156006405d81d9010a19dc33c87290076205c2df80510b3e045c0d8801302ca0d9c7f4953e802701e4a568f671db6423c7f080550025015e0558019003602ec00081d9010a01640c1853f0986021c33b86791ad61ca4126843909fe044c03e811712de17542eb8165008601e476d908f1f463f8402b8129002708e400940878a7e00040558019003602ec0ec808500b2060c0ed808709fe456c06e8d6b0226076c39480f1244603b2078c3e30a86003c1e2832f214e0d2a06ec4c303b6520402684a50e5219d4123828d22fe005442e812c815710ec0788367030602ac00080dd098a00b40e684c30312021c0cf8101100d021e1b382dd0306076c27f8087083502ae00080f1047a0d9c16e80dd098a00b405d80850b02060c05081a70156076c15c810189fe021a055c36705d200340f280ab1106350c9ee884e81e3000406e81cd0e520374262802d00020734261853f03b2021407886771ad61e7c0c4867901565562078c0bb0d720374262802d0002073404280f10d4a034405584ff0202092c05d808522fe00040ec836d002d04066a181d90d72) (ReplayFast.packedGroup 6 0x55244318f9509b6450400c859f093a188c21e807d026a006c12387b10d2a04ac12b890b0316106c1a6806106ce04b436387e31d4a3a62017c845002e1c3c33c8031007218bc0078065139e10f47d885b129f21a54002802f043e01440d2804680a304c4a8290d0805f1524167810b08de124a00bc679002e16a42ed81db00ca00bc21e403f9e420aec7984017810e005a00dc5b10cb6188ca3e40178cea021433c8039007e006c00b8844807f00e433c80850cea006c4e7802900ca021401c843d036e00fc10f84e7034a048201fc03f028601148c8403f80c213849ab401b83b655244318f9520c603b400d8019043e211421e81b7028601840894029810e00a4017803d8092019422d80a0805f00240178063010e00f40639437006900f60438029085e008201ac28d0079005e014801710a100be01481a5010e019421780a1008a00d40288f11000600bc7a58009022200fc80c402f810e00a4217803500a206940cc8f97002621447f684f300c2067c7bd802f064a408c6db8db52a3600e4812402f80be3ef40f0813900ca02840228f11005e103c3b787750e6e1e840528f4b26ae129414a901f0bd60812028c063033e00a4028842f002613cc168811d06c20d5c5984035806a10bc12f808700ca00a40508045002621440cf80510332000c004882900ae3dd47bc8171063a0894597405784be133c17a80571e1e154c8024057844a04fc5a68b3101820c7477e4035885e097c043806500520284022801310a2067c0cc81a5000600244148fef1e2604447be8f99205607842e8805f01d2133c141803510c202e418d403f823603a2010c01b00420282014c029013e004c0448093034a067c0308063012203d40348009001e00fc2158275104e1f9c18884df098a0a8401680ad01a2038c1358fbf07d100fe00480c70053067c04f80930196014400981a500c2018c02d803f00ae00a402a90290c8a3d4a014c0510052409c7c18099061100a6028802914da030c04e4057833e027c04980cb00a2016c01f8013034a018403180870186015c014825f051e29b403d809d85a2027203dc00900a201546d180e1024a3c8a02bc09f00b6030c0cf80930196014401f8009002602240cc81a500c2018c043807b0c4a01546d1802d01c23efc7eb95c52586129402b82bb1e423ff47e59057017a416202bc0571fb901ee35c807b135629b404c8177013b323c5968c2081330d74368407b821240dc7c58fa3049e3f8480682f5063a300202dc009033e027c04980cb00a20694031808701d2016c061807b1e6603846d186b922fe416c23b908e80f7030c07480510026097c03d86b922fe0264810407b801201546d180e100f5016e0cf8051013e004c0d28063010e016c80c904901330b44523835714a501ee12f828f20be11ec791406980c6010202dc099007e027c05f84730012016c070810f142d016e04c809f0026291c004828d286e02b40048129051628e41dd83c314a61e54538403f813e11cc01b80990126088400482d300b60944127809d1052078401f82b5017e01a41399521195e0a341499457286e0bdc05680af02521e34051828b055e059c1e1807b1e9a3df40cc85391f3101ee03d8f5920023e0c17a829d178501ee37586f10d72420c84080390a0501a604f80090442024c04c8473006e0b4c02d8251007e02fc00980e1021e04445c4812f06ae2e5201fc473203200fc0608f1e807f4134414827f03c2515ca1b82f70252028c7ab81671f0200fc6a681990f1a14e47ce405b813e016c00984e10cda487a02dc0090cf9015602a80410012016c07891452b3a00e40268f0280b7016c2f980550c2a004c0048069216604dc1328fd680d300242f980550c2a1894009805b010e01a203bc4a5048d01a61b982531fae082406380e12a7e195202dc5f300aa18541b980c30c4a010404880930112026401d802d08de067c0cc83110b7e1ad44ca868c80ab183c2ea85f300261f9c02a80870342066ca92954701ba19dc1fc8e3f13ed0156009860f10a217547a78fa727b2183c043819301ba19dc19a82b113ed010600480c90186010433b805500ee02d402d86ab0bae12f404580910be633f202dc077016a010406180550bae022c03084bd0122021c004823f03e21adc4ce84df018a01a402d803b0fc2167c0268247051a03a410c801504520a04342812680ef0104061805502c216dc3f040558122014405d819302c620148ec4041808201440cf81da8083010406185dd00b601540cc806504ea029a02dc091033647642fe879906ce46a202ac04109ca177400480550d56571421c85bd00ed015625e804109ca069c048818304ba214472585070186022c030808703e2053c0628055083a013409e859f023e535459080d7024d015627284bd085e0432020c5b7016a02ec048843b085e0874007807b01d9009e0b989e4801304cc0cf814700a20664061804100c6021c31780910872002433c867300aa02a406e85310a9616fc032845d28fa0c4400982f701f2016c077917f01ee14cc1e4802681df03bc520405b80b6049c1ae835301e630e2093c35306ba30fa02dc05b205a049c12f8f1081f303e40a58c271812305461682d306ae0b44813414b81f205640a582d51801056660689ab27dd052ea4883ab114103e68bf8a31147e22b451940098266))) (q (ReplayFast.packedGroup 6 0x1c00780ff15ba0014363800d15aa000c182800919e23cb436d879d0d0a1ddc3c08a95216e21ac9a38011a1ba2a9c0338ab6801f00340038063000a003c00880ff18d5004600286c7000603042ae801101ce03ac002806301fe2f7c3368d09016221c41f18779223a02ca008d3810009003e2af83b70af21b1c1ed818f2136394c3d6887110ea1de49d1878902fe06fa006c007001e000403180050006018407f800d011a1b1c3d680e701d64f745ef400f8002018c002806101fe003444e808f0065003656e808f113a2b5a003c0ff000d002e000809f0c260db412e400780020014003809f0c2609741a688dc800f001400182cd00c2018c02e8007151a15dc1e786c7282a05341d58149064e29f2003c063000a000c08a82cd004a01741628007163e50bc1f1932f1656084401d8658800f1b1c48340058012018c043829a8007021c002800300c6001c030800b0aee1b1c729887110e642dc85f910103d618b40c78885002a03f451c400b93ce33444f64007800a00040018613013e076c031841500c203a400389e7079e50544de89e2800f018c2bb80050006001c1db80010c26027c004825d069a05ec0a440058006000407f806304f615dc0828a7100c227cc08c89bd147d000e07f8003001e06e4006800501d2156c03181410ef2007c00586c702ea1b741a6870713f1002e005800c801f00341d5806100222772006c00500c603a4003806113cd001e1db855b03720f6c84d818f1ca61e5c66b8a53146621d434c8a1102c61e241df85cf02a10016000806300c2001400389e7113a0c0a003c0050756000403080ff00c615dc2af8007029a1b1c43883a700ad002e1d58010800f034c002c0ff0007018c13d8a0907520042000c0090016000c0d281a10002076c002809b01aa022c4a8400580060694004800b00c60684000813d03b6211404380850062003c0029273012e176c24386750916095c253806b087a16cc03982630c720a244fb4005810e0a6c00b808700aa0a3400a82a303010006043882f111200640468001000a19e433b8007012e091c10f8083021a0a340a940058136020c038400380c600240068003108a001404182590092070c1a44005801a000c0468009108a002c0158f0319ba119c04d862f0c7a19e4002800f04b61a4406f824a80070034004800b011a000c000801303b60d242d985a90bf206dc01783008027021c14d8f8f111201c40018087002e091c07482a31e650036005800900260034422801d00423e3c00d814500a20a9412f82251d1900864228852803b021c006800b0012000c009808d00020a6c151801b03b600fc0238021239a0d24032805b002e092c090821d24ee1a5200dc0031f1e01c400b8034801b021c0058009240e00f409e801b277a021c01e8027240e0a6c00782a3049614d40068031034e15bc2d9846700e5006e043803d240e00244a8808d00c20004014824b001a136c0d3810d0ade007434a80530035004e011801280531d9c142915b0851008e9038087007a04f40048023004f1d9c142804f034d008e9038f5280270184004800b010e21140098f8f105e22242f9806f0c2a0a141138347048e017a009c1db239a3d4a005c0090016004c015808714ba3ec4066809b019e02aa005c0090016004e04385f1087a20bc2d495ab03b60bdc02281008017018404380090056194406880d9011a0354007800b035600b4032806b027a19dc8fe400b818e119c0468023010244ca004c091085e00e4005802b001e004c004804d091203444e5843b005900260058009012d004e01c842f00160244054807d008200a4015800900263c0c04880a900fa021c9d6804d14ba56749ee91fd0bde27da005c42f007201a4212925705f610bc009803900d210943f38061010e01640c68039085e01a40059145034601f40429257006e004c021808700c206f4013807f05a604ea02cc039085e01a40059145002610943f381a300fa021401b9549000e495c043805501d2005431a827b0c56293202ac0770cf9010e7318f3505323cea01cc029085e01c401c8009018e030c02c8069085e021c06a80630052076c00780550cee10e421d86b900f200ec02183cf22fe03ec307807500f614040cd859f028a1bc4a56407b81222334284824d080101d6043843b0076003c014951b048e52b405b809d0de22452013c07f13e6009c4f3405f93ba27ec31589fc80b70aa4654405793ce3fd44c8401b85ba211442a937a80230d840814007800e10140ab801b00ea3b32003c00700ae016c03d805f0056119c04b80c7009a0044ace882b1112045a02fc05700be01ee7138de50bae1eaa02fc05b00be048c826405f80b6015c003805f00f603948a29075054a055203dc0830021017e24f805b00ae017c008c01120e9017e04391af009a0a34123801503020a94087405b80ae001c7608ee11992175c02d842508523a540458019009a20bc73084bd0b3e021c73d8ecd02360a3413e801480b7175c6648007011a119c04b804d0856041c04d86771995015e02b8ed9051e3b3202bc297053241b2011c09701b6013421585ad0b52008c264404f811a013a028c0511ff601d4750405184be0a9474f4047a11a417415d9072805f005c340401ba0ae055c8364017801200bc0048845002e1c3c2ec8679006200e4007813d03b6) (q (ReplayFast.packedGroup 2 0x1e743ab86850f0218bc54a886b04ca43748598ab68003018c0308007001e03fc56e80050d8e000c0068305022a004c07080011c121e743bb8781216e21ac9a3801104e100060068013001e002436d800500060454031945701c201840058a810016000433686ef28be0254025833700da069a009c06300c2) (ReplayFast.packedGroup 1 0x1840318005000e00340078ad501fe2b74000936710e24d1c553806300c22b540028003060a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41712 : (runProg 6 (evenMask 217) (s41712,get4 s41712 0) p41712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h76 h78 h80 h82 h99 h103 h104 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R (R Z7605 u104 104) u108 108),(R u1 Z3 1)⟩,⟨Z959,Z4790,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5589,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6612 u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3985,(R Z7815 u104 104),(R Z166 u12 12)⟩,⟨(R u24 Z1111 24),Z5197,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1947,Z5769,Z1947,Z1947⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6747 u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z334,Z4314,Z334,Z334⟩,⟨Z1330,Z5316,Z1330,Z1330⟩,⟨(R u99 Z2230 99),Z6088,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6948 u82 82),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4529,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5441,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6388 u82 82),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3458,(R Z7249 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,Z7694,(R u65 Z24 65)⟩,⟨Z989,Z4814,Z989,Z989⟩,⟨Z1756,Z5618,Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R Z6648 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z190,Z4010,(R Z7842 u64 64),Z190⟩,⟨(R u24 Z1157 24),Z5220,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5956,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u60 Z2959 60),(R Z6810 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u24 Z363 24),Z4350,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1370,Z5340,Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6150,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6994 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4570,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1499 93),Z5467,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3505,(R Z7375 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R Z7722 u64 64),(R u1 Z44 1)⟩,⟨Z1005,Z4838,Z1005,Z1005⟩,⟨Z1829,Z5663,Z1829,Z1829⟩,⟨Z2768,(R Z6688 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z262 14),Z4190,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u24 Z1206 24),Z5242,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),(R Z6004 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5371,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z6212,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,(R Z7035 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4653,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7516 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7756,(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z4863,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5712,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2805 63),Z6726,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z297 u78 78),Z4234,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),Z5271,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z6048 u82 82),Z2180,Z2180⟩,⟨(R u60 Z3054 60),Z6869,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4474,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u60 Z1431 60),Z5418,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2356 109),(R Z6292 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3388,(R Z7150 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4770,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5542,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,⟨Z3633,(R (R Z7549 u82 82) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R Z7612 u108 108),(R u1 Z10 1)⟩,⟨Z968,Z4797,Z968,Z968⟩,⟨Z1725,Z5596,Z1725,Z1725⟩,⟨(R u120 Z2660 120),(R Z6624 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3990,(R Z7820 u108 108),(R u76 Z175 76)⟩,⟨(R (R Z1142 u82 82) u88 88),Z5202,(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R Z2916 u61 61),Z6777,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u103 Z342 103),Z4325,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1352,Z5321,Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R Z6098 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6956 u82 82),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4534,Z555,Z555⟩,⟨(R u93 Z1487 93),Z5447,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2456 u64 64),(R Z6396 u82 82),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,(R Z7270 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7706 u104 104),(R u65 Z29 65)⟩,⟨Z993,Z4819,Z993,Z993⟩,⟨(R Z1761 u97 97),Z5632,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2720 113),Z6658,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4021,(R Z7852 u64 64),(R u1 Z207 1)⟩,⟨Z1186,Z5225,Z1186,Z1186⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨Z2979,Z6815,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z372 24),Z4370,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1383,Z5347,Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z6162,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3304 120),(R Z7011 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4595,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5475,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R Z7396 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R (R Z7741 u104 104) u108 108),(R u65 Z65 65)⟩,⟨Z1009,Z4843,Z1009,Z1009⟩,⟨Z1833,Z5673,Z1833,Z1833⟩,⟨(R u120 Z2772 120),(R Z6698 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4203,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1213 24),Z5249,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2133 u97 97),Z6012,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6856 u104 104) u108 108),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨Z1411,Z5377,Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z6222,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7106 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z758 80),Z4666,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5519,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z6518,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,(R (R Z7523 u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R Z7767 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4871,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6731,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z302,Z4253,Z302,Z302⟩,⟨Z1304,Z5279,Z1304,Z1304⟩,⟨(R Z2184 u108 108),Z6060,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3061 60),(R Z6882 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z512,Z4493,Z512,Z512⟩,⟨Z1444,Z5422,Z1444,Z1444⟩,⟨(R u109 Z2361 109),(R Z6360 u82 82),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3417,(R Z7156 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4774,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),Z5549,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2586 49),Z6556,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3641,(R Z7559 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7622 u64 64),(R u1 Z14 1)⟩,⟨Z979,Z4802,Z979,Z979⟩,⟨Z1736,Z5602,Z1736,Z1736⟩,⟨Z2670,(R Z6632 u108 108),Z2670,Z2670⟩⟩,⟨⟨Z180,Z3998,(R Z7825 u108 108),Z180⟩,⟨(R Z1146 u82 82),Z5209,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R Z1971 u104 104),Z5802,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z6799 u82 82) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4330,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1357 u82 82),Z5328,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2247,Z6130,Z2247,Z2247⟩,⟨Z3196,Z6982,Z3196,Z3196⟩⟩,⟨⟨Z564,Z4547,Z564,Z564⟩,⟨(R u93 Z1491 93),Z5454,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6408,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3491,(R Z7291 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R Z7712 u108 108),(R u1 Z36 1)⟩,⟨Z997,Z4826,Z997,Z997⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5641,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2742,Z6668,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z4026,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z5230,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5980,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2991,(R Z6832 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z384 80),Z4378,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1390,Z5356,Z1390,Z1390⟩,⟨(R u109 Z2315 109),Z6182,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R Z7016 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4602,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5489,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6446 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R Z7495 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3835,(R Z7746 u104 104),(R Z87 u82 82)⟩,⟨Z1035,Z4850,Z1035,Z1035⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨(R u120 Z2776 120),(R Z6712 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z283,Z4214,Z283,Z283⟩,⟨(R (R u24 Z1224 24) u56 56),Z5256,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2152,Z6020,Z2152,Z2152⟩,⟨(R u63 Z3018 63),(R Z6860 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4446,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1415,Z5385,Z1415,Z1415⟩,⟨(R u45 Z2332 45),(R Z6232 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4685,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1564 29),Z5526,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7540 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3882,(R (R Z7801 u104 104) u108 108),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1091,Z4887,Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5736,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2832 103),Z6737,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z321,Z4262,Z321,Z321⟩,⟨Z1311,Z5293,Z1311,Z1311⟩,⟨(R Z2188 u108 108),(R Z6072 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3068 60),(R Z6893 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4513,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1451 76),Z5429,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2383 45),(R (R Z6372 u82 82) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3425,(R Z7169 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z904,Z4779,Z904,Z904⟩,⟨(R u80 Z1638 80),Z5566,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,(R Z7581 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7689 u104 104),(R u65 Z19 65)⟩,⟨Z984,Z4807,Z984,Z984⟩,⟨Z1751,Z5610,Z1751,Z1751⟩,⟨(R u49 Z2682 49),(R Z6640 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z184 76),Z4003,Z7834,(R u76 Z184 76)⟩,⟨(R u24 Z1151 24),Z5213,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨Z2946,(R Z6804 u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z356 24),Z4343,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1363,Z5333,Z1363,Z1363⟩,⟨(R u60 Z2254 60),(R Z6142 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3206,Z6989,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4563,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1495 93),Z5459,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6420 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3498,(R Z7345 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7716 u108 108),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),Z4831,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5656,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2758 u56 56),Z6678,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u14 Z249 14),Z4031,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1200,Z5237,Z1200,Z1200⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R Z2995 u124 124),(R Z6838 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4402,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z5364,Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z6196,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R (R Z7021 u64 64) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z6502 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3560,(R Z7499 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7750 u108 108),(R u1 Z91 1)⟩,⟨(R Z1039 u82 82),Z4857,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u99 Z1847 99),Z5700,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2780,Z6721,Z2780,Z2780⟩⟩,⟨⟨Z292,Z4226,Z292,Z292⟩,⟨(R u29 Z1255 29),Z5262,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z6030,Z2162,Z2162⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6864 u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4451,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1422 60),Z5401,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6270,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3373,(R (R Z7145 u104 104) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4702,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5535,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2553 113),(R Z6540 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R (R Z7544 u82 82) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3923,(R Z7806 u104 104),(R Z162 u12 12)⟩,⟨(R u24 Z1099 24),Z5193,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1937,Z5754,Z1937,Z1937⟩,⟨(R u120 Z2877 120),Z6742,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z329,Z4290,Z329,Z329⟩,⟨Z1323,Z5305,Z1323,Z1323⟩,⟨(R Z2210 u35 35),Z6080,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6909 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4518,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),(R Z6380 u82 82),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3452,(R Z7219 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z936,Z4786,Z936,Z936⟩,⟨(R u80 Z1648 80),Z5575,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z6604 u104 104) u108 108),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3707,(R Z7587 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7606 u104 104),(R u1 Z4 1)⟩,⟨Z960,Z4792,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5591,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R Z6614 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R Z167 u12 12),Z3986,(R (R Z7816 u64 64) u104 104),(R Z167 u12 12)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨Z1949,Z5772,Z1949,Z1949⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6756 u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4318,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1333,Z5317,Z1333,Z1333⟩,⟨(R u99 Z2232 99),Z6090,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3158,(R (R Z6951 u82 82) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z548 76),Z4530,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z5443,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6390 u82 82),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R (R Z7265 u104 104) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z7695,(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z4815,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1758,Z5619,Z1758,Z1758⟩,⟨(R u113 Z2713 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z4011,Z7844,Z194⟩,⟨(R u24 Z1158 24),Z5222,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5958,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u60 Z2962 60),(R Z6811 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4351,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1376,Z5341,Z1376,Z1376⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6995,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4571,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3506,(R Z7380 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,Z7725,(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z4839,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨Z2769,Z6690,Z2769,Z2769⟩⟩,⟨⟨Z263,Z4194,Z263,Z263⟩,⟨(R u24 Z1207 24),Z5245,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2121 109),Z6006,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6845,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4425,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5373,Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z6214,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3331,(R Z7082 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z749 u16 16),Z4654,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1535 93),Z5514,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z6512,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3574,(R Z7517 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7760,(R u65 Z117 65)⟩,⟨Z1065,Z4866,Z1065,Z1065⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R (R Z2810 u39 39) u56 56),Z6728,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4235,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z5272,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2181,Z6050,Z2181,Z2181⟩,⟨(R u60 Z3055 60),Z6871,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4486,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1440,Z5419,Z1440,Z1440⟩,⟨(R u109 Z2357 109),(R Z6350 u82 82),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R (R Z7151 u64 64) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4771,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5544,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6550,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,(R Z7554 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7614 u108 108),(R u1 Z11 1)⟩,⟨Z969,Z4799,Z969,Z969⟩,⟨Z1733,Z5598,Z1733,Z1733⟩,⟨(R u120 Z2661 120),(R (R Z6626 u64 64) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3991,(R Z7821 u108 108),(R u76 Z176 76)⟩,⟨(R (R Z1143 u82 82) u88 88),Z5203,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨Z1967,Z5796,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z6795 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,Z4326,Z343,Z343⟩,⟨(R Z1354 u82 82),Z5322,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2243,(R Z6114 u82 82),Z2243,Z2243⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6957 u82 82),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z556,Z4535,Z556,Z556⟩,⟨(R u93 Z1488 93),Z5448,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2457 u16 16),(R (R Z6398 u64 64) u82 82),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,(R Z7275 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R Z7707 u104 104),(R u65 Z31 65)⟩,⟨(R u24 Z994 24),Z4820,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1762 u97 97),Z5633,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2726 113),Z6660,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4022,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5226,Z1192,Z1192⟩,⟨Z2043,(R Z5974 u82 82),Z2043,Z2043⟩,⟨Z2982,(R Z6817 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z375 u16 16),Z4373,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1384,Z5350,Z1384,Z1384⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6166 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u120 Z3305 120),(R Z7013 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4598,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5476,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z6438,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z7490 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7742 u104 104),(R u65 Z66 65)⟩,⟨Z1023,Z4844,Z1023,Z1023⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨(R u120 Z2773 120),(R Z6706 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z270,Z4206,Z270,Z270⟩,⟨(R u24 Z1215 24),Z5251,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u60 Z3009 60),(R Z6857 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z459,Z4431,Z459,Z459⟩,⟨Z1412,Z5380,Z1412,Z1412⟩,⟨Z2329,Z6224,Z2329,Z2329⟩,⟨Z3341,Z7118,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z759 80),Z4667,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z6520,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,(R (R Z7524 u82 82) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3879,(R (R Z7797 u104 104) u108 108),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1082 93),Z4874,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z5723,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z6732,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z308,Z4254,Z308,Z308⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨(R Z2185 u108 108),Z6062,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3062 60),(R Z6883 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z524,Z4494,Z524,Z524⟩,⟨(R u76 Z1445 76),Z5424,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2363 109),(R Z6362 u82 82),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3418,(R (R Z7157 u64 64) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4775,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5552,Z1606,Z1606⟩,⟨(R u49 Z2588 49),Z6558,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3652,(R (R Z7565 u64 64) u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7625,(R u1 Z15 1)⟩,⟨Z980,Z4803,Z980,Z980⟩,⟨Z1737,Z5603,Z1737,Z1737⟩,⟨(R u120 Z2673 120),(R Z6634 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u76 Z181 76),Z3999,(R Z7830 u108 108),(R u76 Z181 76)⟩,⟨(R (R Z1147 u82 82) u88 88),Z5210,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R Z1972 u104 104),Z5805,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2934 113),(R Z6800 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z347,Z4331,Z347,Z347⟩,⟨(R Z1358 u82 82),Z5329,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u60 Z2248 60),Z6132,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3197,(R Z6984 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4554,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6410,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3493,(R Z7309 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7713 u108 108),(R u1 Z37 1)⟩,⟨Z998,Z4827,Z998,Z998⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5645,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2752,(R Z6672 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),Z4027,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z5233,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5986,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z390 80),Z4382,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1391,Z5357,Z1391,Z1391⟩,⟨(R u109 Z2316 109),Z6190,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7017 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4603,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5492,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,(R Z7496 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R (R Z7747 u64 64) u104 104),Z88⟩,⟨(R (R Z1036 u82 82) u88 88),Z4852,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1838,Z5691,Z1838,Z1838⟩,⟨Z2777,Z6713,Z2777,Z2777⟩⟩,⟨⟨Z285,Z4215,Z285,Z285⟩,⟨(R (R u24 Z1226 24) u56 56),Z5258,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨Z3041,(R Z6861 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z477 14),Z4447,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u60 Z1417 60),Z5388,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6238 u82 82),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4686,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1565 29),Z5527,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R Z6530 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R (R Z7541 u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R (R (R Z7802 u64 64) u104 104) u108 108),Z141⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R u120 Z2867 120),Z6738,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4266,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1317,Z5296,Z1317,Z1317⟩,⟨Z2189,(R Z6074 u108 108),Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R Z6894 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4514,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1453 76),Z5431,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6374 u82 82) u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3427,(R Z7171 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z906,Z4782,Z906,Z906⟩,⟨Z1639,Z5567,Z1639,Z1639⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6566 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3689,Z7582,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7690 u108 108),(R u65 Z20 65)⟩,⟨Z985,Z4808,Z985,Z985⟩,⟨Z1752,Z5611,Z1752,Z1752⟩,⟨(R u49 Z2688 49),(R Z6642 u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z185 76),Z4005,Z7835,(R u76 Z185 76)⟩,⟨(R u24 Z1152 24),Z5215,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1976 u104 104),Z5845,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2947 60),(R (R Z6805 u64 64) u82 82),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z357,Z4346,Z357,Z357⟩,⟨Z1364,Z5334,Z1364,Z1364⟩,⟨(R u60 Z2256 60),(R Z6144 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3207,Z6990,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4566,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1496 93),Z5462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R Z6422 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R Z7346 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R (R Z7717 u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),Z4832,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5657,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u120 Z2762 120),Z6680,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4041,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u24 Z1202 24),Z5238,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R Z5998 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),(R Z6840 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4403,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5366,Z1401,Z1401⟩,⟨(R u109 Z2320 109),(R Z6202 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4649,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),(R Z6504 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,(R (R Z7500 u64 64) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R Z7751 u108 108),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),Z4859,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 Z1848 99),Z5708,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2785,(R Z6723 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z294 u78 78),Z4227,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,Z5263,Z1278,Z1278⟩,⟨Z2170,Z6034,Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6866 u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4462,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1424,Z5403,Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,(R Z7146 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z823 80),Z4703,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5536,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2554 113),(R Z6542 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,(R (R (R Z7545 u64 64) u82 82) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3931,(R Z7809 u104 104),(R Z163 u12 12)⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨Z1940,Z5755,Z1940,Z1940⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6743,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4294,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1327,Z5313,Z1327,Z1327⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨(R (R u60 Z3078 60) u64 64),Z6921,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4519,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1469 29),Z5436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6382 u82 82),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3454,Z7238,Z3454,Z3454⟩⟩,⟨⟨Z941,Z4787,Z941,Z941⟩,⟨(R u80 Z1651 80),Z5579,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2614 113),(R Z6606 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z7589 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7607 u104 104),(R u1 Z5 1)⟩,⟨Z962,Z4793,Z962,Z962⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u60 Z2648 60),(R Z6616 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u76 Z172 76),Z3987,(R (R Z7817 u64 64) u104 104),(R u76 Z172 76)⟩,⟨Z1120,Z5199,Z1120,Z1120⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,⟨Z2893,Z6762,Z2893,Z2893⟩⟩,⟨⟨Z340,Z4319,Z340,Z340⟩,⟨Z1343,Z5318,Z1343,Z1343⟩,⟨(R u99 Z2233 99),Z6092,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6952 u82 82) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4531,Z551,Z551⟩,⟨(R u93 Z1485 93),Z5444,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6392 u82 82),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3462,(R Z7267 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7696 u64 64),(R u65 Z26 65)⟩,⟨Z991,Z4816,Z991,Z991⟩,⟨(R Z1759 u97 97),Z5620,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2714 113),Z6654,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4013,Z7846,(R u1 Z195 1)⟩,⟨Z1161,Z5223,Z1161,Z1161⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5960,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨Z366,Z4362,Z366,Z366⟩,⟨Z1380,Z5342,Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7009 u104 104) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4582,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1501 29),Z5471,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z6432,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3521,(R Z7381 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,Z7730,(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z4840,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z264 14),Z4198,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u24 Z1209 24),Z5247,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6846,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5375,Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R (R Z7087 u82 82) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z750 u13 13),Z4655,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1552 u78 78),Z5515,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2526 49),Z6514,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R Z7520 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3876,Z7761,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1070 93),Z4869,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1894 u39 39),Z5718,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6729,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4246,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),Z5275,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6052,Z2182,Z2182⟩,⟨(R u60 Z3056 60),(R Z6873 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z505,Z4490,Z505,Z505⟩,⟨Z1441,Z5420,Z1441,Z1441⟩,⟨(R u109 Z2358 109),(R Z6352 u82 82),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3412,(R Z7152 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4772,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5545,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3637,(R Z7555 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7615 u108 108),(R u1 Z12 1)⟩,⟨Z970,Z4800,Z970,Z970⟩,⟨Z1734,Z5599,Z1734,Z1734⟩,⟨(R u120 Z2666 120),(R (R Z6628 u64 64) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z178 76),Z3994,(R (R Z7822 u64 64) u108 108),(R u76 Z178 76)⟩,⟨(R (R Z1144 u82 82) u88 88),Z5206,(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R Z6796 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4327,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1355 u82 82),Z5325,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2244,(R Z6116 u82 82),Z2244,Z2244⟩,⟨(R Z3183 u61 61),(R (R Z6958 u64 64) u82 82),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z557,Z4545,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5449,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6400 u64 64) u82 82),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3488,(R (R Z7277 u64 64) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3771,(R Z7709 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z995 24),Z4821,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1763 u97 97),Z5636,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z4023,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,Z5228,Z1193,Z1193⟩,⟨Z2045,(R Z5976 u82 82),Z2045,Z2045⟩,⟨Z2989,Z6829,Z2989,Z2989⟩⟩,⟨⟨Z380,Z4374,Z380,Z380⟩,⟨Z1385,Z5353,Z1385,Z1385⟩,⟨(R u109 Z2313 109),(R Z6178 u82 82),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3310 120),(R Z7014 u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4599,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5479,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,(R (R Z7493 u82 82) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R Z7743 u104 104),(R u65 Z68 65)⟩,⟨Z1024,Z4847,Z1024,Z1024⟩,⟨Z1835,Z5675,Z1835,Z1835⟩,⟨(R u120 Z2774 120),(R Z6708 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z276,Z4210,Z276,Z276⟩,⟨(R u24 Z1218 24),Z5252,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2150,Z6016,Z2150,Z2150⟩,⟨(R u63 Z3011 63),(R Z6858 u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u14 Z465 14),Z4435,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1413,Z5383,Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6226,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R Z7120 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z776,Z4674,Z776,Z776⟩,⟨(R u29 Z1556 29),Z5523,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z6522,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3595,(R Z7525 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R (R Z7798 u104 104) u108 108),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4883,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5732,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6734 u82 82),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z314,Z4255,Z314,Z314⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨(R Z2186 u108 108),Z6064,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3066 60),Z6890,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z525,Z4495,Z525,Z525⟩,⟨(R u76 Z1447 76),Z5425,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2381 u78 78),(R Z6364 u82 82),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3422,Z7161,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4777,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1611 24),Z5553,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2590 49),Z6560,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3668,Z7578,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7629 u64 64),(R u1 Z16 1)⟩,⟨Z982,Z4804,Z982,Z982⟩,⟨Z1749,Z5606,Z1749,Z1749⟩,⟨(R Z2678 u124 124),(R Z6636 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z182 76),Z4001,(R (R Z7831 u64 64) u108 108),(R u76 Z182 76)⟩,⟨Z1148,Z5211,Z1148,Z1148⟩,⟨(R Z1973 u104 104),Z5809,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2939 113),(R Z6801 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z353,Z4334,Z353,Z353⟩,⟨(R Z1359 u82 82),Z5330,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u60 Z2250 60),(R Z6138 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3198,(R Z6985 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z593 76),Z4555,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),Z5457,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2471 80),Z6412,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3495,(R (R Z7312 u82 82) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7714 u108 108),(R u1 Z38 1)⟩,⟨Z999,Z4828,Z999,Z999⟩,⟨(R u99 Z1799 99),Z5653,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2754,Z6674,Z2754,Z2754⟩⟩,⟨⟨Z244,Z4029,Z244,Z244⟩,⟨(R Z1198 u88 88),Z5235,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5988,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z2993 u124 124),Z6834,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4386,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,Z5358,Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6192,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R Z7019 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4613,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5494,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6494,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3555,(R Z7497 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R Z7748 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z1037 u82 82) u88 88),Z4853,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R Z1839 u35 35),Z5693,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2778,Z6714,Z2778,Z2778⟩⟩,⟨⟨Z286,Z4218,Z286,Z286⟩,⟨(R (R u24 Z1227 24) u56 56),Z5259,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2157,(R Z6026 u64 64),Z2157,Z2157⟩,⟨Z3045,(R (R Z6862 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u14 Z478 14),Z4449,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1418,Z5397,Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z6254,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R Z7127 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4687,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5532,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2550 113),(R Z6532 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R (R Z7542 u82 82) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z147,Z3885,(R Z7803 u104 104),Z147⟩,⟨(R u24 Z1096 24),Z4892,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u120 Z2868 120),(R Z6740 u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z324 u39 39),Z4270,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨Z2199,(R Z6076 u108 108),Z2199,Z2199⟩,⟨(R (R u60 Z3074 60) u64 64),Z6895,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4515,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1456 76),Z5432,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2386 45),(R (R Z6376 u82 82) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3428,(R Z7180 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z907,Z4784,Z907,Z907⟩,⟨(R u80 Z1642 80),Z5570,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2605 113),(R Z6568 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3690,Z7583,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7692,(R u65 Z21 65)⟩,⟨Z986,Z4811,Z986,Z986⟩,⟨Z1753,Z5612,Z1753,Z1753⟩,⟨(R u49 Z2693 49),(R Z6644 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z186,Z4006,Z7840,Z186⟩,⟨(R u24 Z1154 24),Z5216,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5855,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u60 Z2957 60),Z6807,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u24 Z359 24),Z4347,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1368,Z5335,Z1368,Z1368⟩,⟨(R u60 Z2259 60),Z6146,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3208,(R Z6991 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z599 76),Z4567,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1497 93),Z5464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),(R Z6424 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,(R Z7354 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,Z7720,(R u1 Z42 1)⟩,⟨Z1003,Z4833,Z1003,Z1003⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5658,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u120 Z2763 120),Z6682,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4042,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u24 Z1203 24),Z5240,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),(R Z6000 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,(R Z6841 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),Z4414,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,Z5367,Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R Z6206 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7025,Z3326,Z3326⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4650,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1530 93),Z5510,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6506 u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3566,(R Z7512 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R (R Z7753 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R (R Z1041 u82 82) u88 88),Z4861,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u99 Z1854 99),Z5710,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2787,(R Z6724 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),Z4230,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨(R Z3049 u124 124),(R Z6867 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z495,Z4469,Z495,Z495⟩,⟨(R u60 Z1426 60),Z5406,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6274,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3382,(R Z7148 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4768,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),(R Z6544 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,(R (R Z7546 u82 82) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,Z3982,(R Z7810 u104 104),Z164⟩,⟨(R u24 Z1107 24),Z5195,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6744,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z332,Z4295,Z332,Z332⟩,⟨Z1328,Z5314,Z1328,Z1328⟩,⟨(R Z2215 u35 35),Z6084,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6924 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z4526,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),(R Z6384 u82 82),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,(R Z7240 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z953,Z4788,Z953,Z953⟩,⟨(R Z1654 u88 88),Z5587,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6608 u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3710,(R Z7590 u108 108),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z7608 u104 104),(R u1 Z8 1)⟩,⟨Z967,Z4794,Z967,Z967⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R Z2651 u56 56),(R Z6620 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z174,Z3989,(R Z7818 u108 108),Z174⟩,⟨Z1141,Z5201,Z1141,Z1141⟩,⟨Z1956,Z5777,Z1956,Z1956⟩,⟨(R u49 Z2895 49),(R Z6771 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4322,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1349,Z5320,Z1349,Z1349⟩,⟨(R u99 Z2235 99),Z6094,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6954 u82 82),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z554,Z4533,Z554,Z554⟩,⟨(R u93 Z1486 93),Z5445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z6394 u82 82),Z2435,Z2435⟩,⟨Z3463,(R Z7269 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R (R Z7705 u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z992,Z4817,Z992,Z992⟩,⟨(R Z1760 u97 97),Z5623,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4014,(R Z7848 u64 64),(R u1 Z206 1)⟩,⟨Z1164,Z5224,Z1164,Z1164⟩,⟨(R (R u103 Z2027 103) u104 104),Z5962,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2978,Z6813,Z2978,Z2978⟩⟩,⟨⟨(R u24 Z369 24),Z4369,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1382,Z5345,Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6158,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7010 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4583,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1502 29),Z5474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,Z7390,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R Z7731 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4842,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1832,Z5670,Z1832,Z1832⟩,⟨(R u120 Z2771 120),Z6694,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4202,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u24 Z1212 24),Z5248,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z6010,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6847 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4429,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z6220,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z7099 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z755 80),Z4665,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z6516,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3578,(R (R Z7521 u64 64) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R Z7762 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4870,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5719,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2817 120),(R Z6730 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5278,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),Z6058,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3060 60),Z6876,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4491,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u76 Z1442 76),Z5421,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2360 109),(R Z6358 u82 82),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,(R Z7155 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5546,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6554,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3639,(R (R Z7556 u64 64) u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7621,(R u1 Z13 1)⟩,⟨Z971,Z4801,Z971,Z971⟩,⟨Z1735,Z5601,Z1735,Z1735⟩,⟨(R u120 Z2667 120),(R Z6630 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z179,Z3995,(R Z7824 u108 108),Z179⟩,⟨(R Z1145 u88 88),Z5208,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z5800,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z6798 u82 82) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4329,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,Z5327,Z1356,Z1356⟩,⟨(R u60 Z2245 60),Z6118,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3195,(R Z6963 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z558,Z4546,Z558,Z558⟩,⟨(R u93 Z1490 93),Z5452,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6406,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R Z7710 u104 104),Z35⟩,⟨(R u24 Z996 24),Z4824,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5638,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4025,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),Z5229,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨Z2990,(R Z6831 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z381 80),Z4377,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1388,Z5354,Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R Z6180 u82 82),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7015 u64 64) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4601,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5488,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R (R Z7494 u82 82) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7745 u104 104),(R u65 Z70 65)⟩,⟨Z1025,Z4849,Z1025,Z1025⟩,⟨Z1836,Z5678,Z1836,Z1836⟩,⟨(R u120 Z2775 120),(R Z6710 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z277,Z4211,Z277,Z277⟩,⟨(R u24 Z1222 24),Z5253,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u63 Z3016 63),(R Z6859 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u14 Z466 14),Z4442,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1414,Z5384,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z6230 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R Z7121 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4675,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5525,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,(R (R (R Z7539 u82 82) u104 104) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3881,(R (R Z7800 u104 104) u108 108),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1088 93),Z4884,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5733,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),Z6735,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z317,Z4258,Z317,Z317⟩,⟨Z1310,Z5292,Z1310,Z1310⟩,⟨Z2187,(R Z6070 u104 104),Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z6891,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z531,Z4506,Z531,Z531⟩,⟨Z1450,Z5426,Z1450,Z1450⟩,⟨Z2382,(R (R Z6370 u82 82) u104 104),Z2382,Z2382⟩,⟨Z3424,Z7165,Z3424,Z3424⟩⟩,⟨⟨Z894,Z4778,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5554,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6562,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,(R Z7580 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7631 u64 64),(R u1 Z18 1)⟩,⟨Z983,Z4806,Z983,Z983⟩,⟨Z1750,Z5608,Z1750,Z1750⟩,⟨Z2681,(R Z6638 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z183,Z4002,(R (R Z7832 u64 64) u108 108),Z183⟩,⟨(R u24 Z1149 24),Z5212,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1974 u104 104),Z5838,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2942,(R Z6803 u82 82),Z2942,Z2942⟩⟩,⟨⟨Z354,Z4342,Z354,Z354⟩,⟨Z1360,Z5331,Z1360,Z1360⟩,⟨Z2253,(R Z6140 u104 104),Z2253,Z2253⟩,⟨Z3205,Z6987,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z594 76),Z4562,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1494 93),Z5458,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2477 80),(R Z6418 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3496,Z7343,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7715 u108 108),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z4829,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u99 Z1800 99),Z5654,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2757 u56 56),Z6676,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,Z4030,Z247,Z247⟩,⟨(R Z1199 u88 88),Z5236,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2056 u56 56),Z5990,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2994 u124 124),Z6837,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,Z4401,Z406,Z406⟩,⟨Z1395,Z5361,Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6194,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z7020 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4614,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5497,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),Z6496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,(R Z7498 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7749 u108 108),(R u1 Z90 1)⟩,⟨(R (R Z1038 u82 82) u88 88),Z4854,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R Z1840 u35 35),Z5696,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2779,Z6720,Z2779,Z2779⟩⟩,⟨⟨Z289,Z4219,Z289,Z289⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨Z2159,(R Z6028 u64 64),Z2159,Z2159⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6863 u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4450,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1420 60),Z5398,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),(R Z6262 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,(R Z7129 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4701,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R Z6538 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,(R (R Z7543 u82 82) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z160,Z3886,(R Z7805 u104 104),Z160⟩,⟨(R u24 Z1098 24),Z4896,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1936,Z5745,Z1936,Z1936⟩,⟨(R u120 Z2871 120),(R Z6741 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z325 u39 39),Z4278,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨Z2205,Z6078,Z2205,Z2205⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6900 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4517,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1461 u124 124),Z5433,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6378 u82 82),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3451,(R (R Z7207 u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z908,Z4785,Z908,Z908⟩,⟨(R u80 Z1644 80),Z5572,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2612 113),(R (R Z6602 u104 104) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3691,Z7586,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7693,(R u65 Z22 65)⟩,⟨Z988,Z4813,Z988,Z988⟩,⟨Z1755,Z5615,Z1755,Z1755⟩,⟨(R u49 Z2694 49),(R Z6646 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4007,(R Z7841 u64 64),(R u76 Z187 76)⟩,⟨(R u24 Z1155 24),Z5217,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5954,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u60 Z2958 60),Z6808,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z360,Z4349,Z360,Z360⟩,⟨Z1369,Z5338,Z1369,Z1369⟩,⟨(R Z2264 u12 12),Z6148,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3209,(R Z6993 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4569,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1498 93),Z5466,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,(R (R Z7370 u104 104) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z7721,(R u1 Z43 1)⟩,⟨Z1004,Z4836,Z1004,Z1004⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u120 Z2764 120),Z6684,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4043,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u24 Z1204 24),Z5241,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),(R Z6002 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2998 u124 124),Z6842,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4415,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,Z5368,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z6210,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,Z7029,Z3327,Z3327⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4651,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5511,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R Z6508 u108 108),Z2522,Z2522⟩,⟨Z3569,(R (R Z7514 u82 82) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,Z7754,(R u1 Z102 1)⟩,⟨Z1042,Z4862,Z1042,Z1042⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨(R u63 Z2802 63),Z6725,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z296,Z4231,Z296,Z296⟩,⟨(R u93 Z1286 93),Z5268,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,(R Z6046 u82 82),Z2179,Z2179⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6868 u64 64) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4470,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 Z1428 60),Z5410,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6286,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3385,(R Z7149 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z830,Z4769,Z830,Z830⟩,⟨(R u93 Z1581 93),Z5540,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2574 u82 82),Z6546,(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3632,(R (R Z7547 u82 82) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3983,(R (R Z7811 u64 64) u104 104),(R Z165 u12 12)⟩,⟨(R u24 Z1108 24),Z5196,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1946,Z5759,Z1946,Z1946⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6746,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4306,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1329,Z5315,Z1329,Z1329⟩,⟨(R u99 Z2229 99),Z6086,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6946 u82 82),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4527,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6386 u82 82),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3456,(R Z7241 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z957,Z4789,Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6610 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3715,Z7591,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41712 ok41712)
