import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 129755526299716) (lf 57349)) (node (lf 237595) (lf 7084369458605781860368) (lf 237595) (lf 237595)) (node (lf 105565532897432) (lf 7822203208151649861676) (lf 105565532897432) (lf 105565532897432)) (node (lf 999920077649821850) (lf 1044926383417786406) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 79791760605869320014209030) (lf 3211609) (lf 891820483057057840) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 864774696171208728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 954858786031042606) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549))) (node (node (lf 783705509597364358) (lf 85767007789084) (lf 1098992671576195142) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 98966515908636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698375) (lf 963875880890449984) (lf 7449698375) (lf 7449698375)) (node (lf 15906676909) (lf 1071971069919608844) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025317) (lf 105563719991326) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 10403037198) (lf 65426915254343) (lf 65426915254343)) (node (lf 8658018415) (lf 8560262109091584475156) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 15973613678) (lf 2483101701)) (node (lf 990895282651873420) (lf 123154966773776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 819749697698054188) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 882806692436803640) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3162467) (lf 1044953867785797680) (lf 11476787339)) (node (lf 57727112224777) (lf 117657945423896) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042086981) (lf 98963563282484) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 936849886690082824) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697043081) (lf 95668450738216) (lf 1099005866386817128) (lf 114908697043081)) (node (lf 26941189365777) (lf 963856087936237596) (lf 26941189365777) (lf 26941189365777)) (node (lf 7718215763) (lf 15033172044) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946281) (lf 140747018862606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171548823) (lf 83572547584016) (lf 118208171548823) (lf 118208171548823)) (node (lf 30239992635415) (lf 864785690750451752) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 747682760227078164) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 9076626829067826954262) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 140753461313646) (lf 13221666949)) (node (lf 417827) (lf 783709901133512728) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 963864885774172204) (lf 12685058205) (lf 12685058205)) (node (lf 1013431976714764496) (lf 1062958374113345606) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 1044949475108126776) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 810733698323644444) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 7896071254737473241142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1044949471886901256) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944596496403) (lf 11543273516) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695639569) (lf 864777994169024542) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972254741) (lf 738675560167014408) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1107999867072856078) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 711647913478176784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 98961147199528) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 11007123492) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 140748495257636) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 828753594659766310) (lf 13355786375)) (node (lf 1026919682631049378) (lf 783709903146827800) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 864786790799114286) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1108016360619688046) (lf 1876163) (lf 1876163))) (node (node (lf 2080514063) (lf 3539327) (lf 1107999870696734788) (lf 2080514063)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 117659958689846) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908964) (lf 90169349013516) (lf 1908964) (lf 1908964))) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 95668115193886) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 738675560435449868) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 7969732111551181389844) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 774698305845559312) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 123151745384488) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687640) (lf 16510050422) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522845) (lf 15838576688) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 140750642741316) (lf 1204357)) (node (lf 1269907) (lf 864770298393133072) (lf 1269907) (lf 1269907)) (node (lf 499739) (lf 95669054717996) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1107976778201088038) (lf 6510321693) (lf 6510321693))) (node (node (lf 684626317392527492) (lf 3440987) (lf 1062957271447273520) (lf 684626317392527492)) (node (lf 57727112241189) (lf 8265006119719660945432) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922744) (lf 1008901981559586862) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 774708756708950046) (lf 9076770970644182138950) (lf 1187857)) (node (lf 105015105872015) (lf 7896026204447548293148) (lf 105015105872015) (lf 105015105872015)) (node (lf 183625824419910) (lf 12885819456) (lf 183625824419910) (lf 183625824419910)) (node (lf 925807) (lf 8781325797102559870990) (lf 925807) (lf 925807))) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 963857187447865374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 828747553117241358) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652350) (lf 108861718052886) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 129756868477016) (lf 4630618117)) (node (lf 1288063580369010710) (lf 702645109585575960) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 855787295240175770) (lf 7896071249239915102252) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 193520556802136) (lf 114362363895876) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1155085) (lf 3211625) (lf 1108013059601662000) (lf 1155085)) (node (lf 57728185999369) (lf 6346391615862070296604) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 98963563315252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719))) (node (node (lf 114358941237384) (lf 13087146024) (lf 9003056061838852423768) (lf 114358941237384)) (node (lf 62125695688745) (lf 7896161312436369653788) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 1008922872280514644) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 7969741115451901263886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 6420169578360718196752) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 963864884028997672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 891797948303196180) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 9076843001849941131286) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 6789149506826970382372) (lf 1006706695)) (node (lf 1466531) (lf 954846689523728408) (lf 1466531) (lf 1466531)) (node (lf 1548445) (lf 11543642156) (lf 1548445) (lf 1548445)) (node (lf 1153045214430691536) (lf 127557308735592) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 86321394720901) (lf 3211639) (lf 936857587298123844) (lf 86321394720901)) (node (lf 59926672416805) (lf 954848888546983964) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457193447558) (lf 100063074910262) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129453998121) (lf 8707836055084459556872) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190542357) (lf 11677319203) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 86868935114782) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 882790748243132424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019665060905138) (lf 101165002326036) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945346069) (lf 810727101253877776) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 12080021544) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 13153894427) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457297) (lf 108862791794726) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1071947978161651750) (lf 11208417415)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 8265006131814288850990) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750407) (lf 783709901133471768) (lf 9076770969544670511172) (lf 25840603750407)) (node (lf 1062952877763674252) (lf 7084333436405832597532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 614411) (lf 954868679756546112) (lf 614411) (lf 614411)) (node (lf 15906726059) (lf 13959790604) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 13087146056) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 98966650126366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 882790748511567884) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 7305739396888977145876) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280507017) (lf 94567664025616) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953542185) (lf 116555749425192) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 828752501791981604) (lf 680011) (lf 680011)) (node (lf 3473695) (lf 17180917808) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 129755660517446) (lf 1204359)) (node (lf 10478164980977407000588) (lf 9664266256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 417835) (lf 7822230229749414133804) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 108862053597232) (lf 15101305045) (lf 15101305045))) (node (node (lf 83572548509830) (lf 3318163) (lf 972886377069330480) (lf 83572548509830)) (node (lf 31338833174537) (lf 10201137176) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 819754093328646196) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 140746616209416) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 819741998096760862) (lf 9076843028238220197958) (lf 26939175837705)) (node (lf 855780147877691534) (lf 864776895462899740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262753647902734) (lf 117655261069384) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7449960495) (lf 101164599672846) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447049751) (lf 5756068777307456864272) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617969311018801217558) (lf 972862741193359374) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8657838145) (lf 129752439291926) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 129757942218856) (lf 9463472261)) (node (lf 855771350710796430) (lf 702645112269930520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 94565516771372) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 1062957274601717828) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42333143932939) (lf 3178861) (lf 1108016358136594480) (lf 42333143932939)) (node (lf 3154485291) (lf 711654508132024348) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276495052932) (lf 116560312827956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 936857583271591944) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 783720897659125804) (lf 8781713156148537688168) (lf 10134659219)) (node (lf 35737416605737) (lf 963856089681149980) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 972855590743572494) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118208171532423) (lf 702640711807500304) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 864786790262095912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 10403102742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 101166076067876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 828752495148138532) (lf 1543626759)) (node (lf 55528894341157) (lf 10200875032) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 98967723868206) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1071975465952673819) (lf 843843) (lf 843843))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 8781541999571487998020) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 10469310492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 100063074943030) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 8781695088973470040072) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840614172431630340) (lf 954862082686738484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 774706002426953758) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 1044920334828765192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662549) (lf 118757188632596) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 954842291477217296) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 105558217064488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 1704091) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277079) (lf 130853024677926) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1044949473900167206) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862534705) (lf 95665028399150) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 639585917098639368) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 83567984533528) (lf 9445777908613570691140) (lf 96216999387275)) (node (lf 26941189316623) (lf 783712104586002460) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 1008911876090331200) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 140746884644876) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 123151745384515) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 8264961087021922041886) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1044920335097200652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985325) (lf 7305793440084505690132) (lf 17248985325) (lf 17248985325))) (node (node (lf 119309428007061) (lf 7822203192758487072784) (lf 119309428007061) (lf 119309428007061)) (node (lf 11511025036863824265240) (lf 14362001448) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 118759604551736) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 140750776959046) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 9664299024) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 129752774836272) (lf 14832803997) (lf 14832803997))) (node (node (lf 80396297311661228071944203) (lf 3473761) (lf 1153030364848504880) (lf 80396297311661228071944203)) (node (lf 26940786647049) (lf 10201169944) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 7822284277342989189172) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 114358336487432) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225005488064790536) (lf 954849988058832926) (lf 9445804931310846591046) (lf 1225005488064790536)) (node (lf 1071961176664227982) (lf 864776897878818844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034097808) (lf 116555749425228) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 118756785979406) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 7084234350616960499728) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508531) (lf 123155906297886) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415315) (lf 1107970730014720014) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 828744798566744086) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 140753058660456) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 711652309108768792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 11543347244) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1153029267149291588) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42334217707533) (lf 3342701) (lf 8781532985775163473976) (lf 42334217707533)) (node (lf 11745452171) (lf 711654510547943452) (lf 11745452171) (lf 11745452171)) (node (lf 6912811079) (lf 12080513076) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 8781541966586139164680) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 94563100622883) (lf 9445804952201567518828) (lf 14161207443)) (node (lf 62126769446957) (lf 10469900316) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369477) (lf 698136016694919176) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 936857583674245134) (lf 1990771) (lf 1990771))) (node (node (lf 7895918115861830975622) (lf 6346391609265000529936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 963865983540641832) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 891797948437413910) (lf 1777753) (lf 1777753)) (node (lf 3457291) (lf 118758262374436) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 516151) (lf 7896026214343152943150) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1108013062084804712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774704907278172292) (lf 3408255) (lf 1044949475913433156) (lf 774704907278172292)) (node (lf 95119232770189) (lf 7084324429206577840156) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 954863184077553718) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249700) (lf 9445804897225986129928) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 783713201681711134) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 698136016963354636) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443416757) (lf 135249863294996) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 6641602564839673528336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 12885426216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 15838961772) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375389) (lf 13288128560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 891813885987192880) (lf 40134926082057)) (node (lf 819750800901554310) (lf 819738699897421848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806492703664705601584) (lf 95665028431918) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047258181) (lf 90169080578056) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 89620666974236) (lf 972891882009591878) (lf 96217938911371)) (node (lf 34637770711055) (lf 7822230220953321111580) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 8265096213702441074752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 59930162339885) (lf 1044912086343614476) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822230218758660702340) (lf 1008922871206674499) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 7822284265248361283614) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 1107970729880502284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753864851644) (lf 936857584076898324) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 972878684850667668) (lf 7084360451406527102992) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 6641611587432091074604) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 91269867372582) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 108864805060676) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 130855037943876) (lf 77978150488493595035746308)) (node (lf 253979) (lf 7822239221555506102288) (lf 253979) (lf 253979)) (node (lf 105565532881048) (lf 7895990184446622285868) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869320014209028) (lf 3277145) (lf 114362363183152) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 864774696439644184) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 116559910174766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 108860778528776) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908618) (lf 107212853313564) (lf 1107999870830952518) (lf 783713206245908618)) (node (lf 91277957943850287122137102) (lf 7084369465202851627036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5033746447) (lf 117660629778496) (lf 5033746447) (lf 5033746447)) (node (lf 130307833233580) (lf 81373390077966) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 17044108140551) (lf 14362894422) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702591025301) (lf 86868935376926) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 738675560569667598) (lf 48934106488855) (lf 48934106488855)) (node (lf 210015311806574) (lf 9445804903823055896596) (lf 210015311806574) (lf 210015311806574)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 16510484598) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 9664593936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 123160269340830) (lf 891813891691561016) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624270987) (lf 3195235) (lf 1071975465952673840) (lf 13624270987)) (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412128261) (lf 12080185396) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724123619464) (lf 100059182333987) (lf 1108013065641574504) (lf 79724123619464)) (node (lf 62125695688749) (lf 1008892084881031196) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933395) (lf 917580) (lf 5704933395) (lf 5704933395)) (node (lf 70926084202605) (lf 6125057700878335901710) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 100615582834823) (lf 5829873768000938803216) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633258007) (lf 94562832187432) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 85222083657748) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 8560181045397803286550) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 135256305746036) (lf 13221798021)) (node (lf 1351843) (lf 810731499300388888) (lf 1351843) (lf 1351843)) (node (lf 1548469) (lf 117659287601196) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942040) (lf 1071965573368102982) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321394720907) (lf 3228021) (lf 1107999869891428408) (lf 86321394720907)) (node (lf 26941055131661) (lf 819740897712603164) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023044231) (lf 8265006136212335362102) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1071971069651173384) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 13087637548) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 86866519195678) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327403610133) (lf 747682759421771784) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 8781623034677966864398) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 86871082516496) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 954862082686615592) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 11141341222) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375377) (lf 11140464678) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 114360349753382) (lf 10134610055)) (node (lf 1026915284114751620) (lf 7895990173451506008088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 864786791067549742) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1153052355081388059) (lf 1876131) (lf 1876131))) (node (node (lf 3154255887) (lf 954842291477438480) (lf 8560262135479863541828) (lf 3154255887)) (node (lf 846771849111306380) (lf 774704905331245084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101460469257547055112) (lf 1008906379606097974) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449976939) (lf 9395634188) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 810734799445983262) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 747682759690207244) (lf 134704738771141) (lf 134704738771141)) (node (lf 13798700558169410289718) (lf 8560027921910960783380) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094462613) (lf 7822194185559232315408) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 622632) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866671256) (lf 17181139072) (lf 123159866671256) (lf 123159866671256)) (node (lf 3359007) (lf 15972810800) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 13960265798) (lf 1335429)) (node (lf 1269899) (lf 7822284257551779889168) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 6715425585324827770924) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1153012774474874918) (lf 6241820749) (lf 6241820749))) (node (node (lf 684626317392527492) (lf 3473755) (lf 1071964470836232240) (lf 684626317392527492)) (node (lf 31339370061863) (lf 864774698855563288) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441906360) (lf 123156980039726) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 8707908146763358076998) (lf 9346855575561)) (node (lf 131404458746023) (lf 8264961085922410414108) (lf 131404458746023) (lf 131404458746023)) (node (lf 183623408467982) (lf 7516815432) (lf 183623408467982) (lf 183623408467982)) (node (lf 7584210991) (lf 9076473702282449567758) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650327059) (lf 917539) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 86868935409694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 882790748645785614) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105473) (lf 13959872534) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 130856380121176) (lf 2483200005)) (node (lf 1288063580369010702) (lf 702645109854011416) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 1585337444088905816) (lf 972885277557686299) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 15944059559947) (lf 3228009) (lf 1153049056546455600) (lf 15944059559947)) (node (lf 89462576903014139050622984) (lf 6641539521041959993372) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125358554259650) (lf 12080218164) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798663) (lf 8707745983091911983112) (lf 7986798663) (lf 7986798663))) (node (node (lf 114358941221000) (lf 1335336) (lf 9076843038133824847960) (lf 114358941221000)) (node (lf 35737416622097) (lf 8265096193911231774748) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 123159530176596) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202545) (lf 828740400520232974) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118208171532435) (lf 6641530507245635469328) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 1008900880973791272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 114359612375060) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 9445804904922567524374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 7969741127546529169444) (lf 1543577607)) (node (lf 1351717) (lf 963853888912687128) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 6715425586424339398702) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 130855843250203) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3252619) (lf 7969885260326791331908) (lf 95117487743109)) (node (lf 59926672416781) (lf 963856087935942684) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 12214403126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 8781623031379431981064) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801155093) (lf 13087653934) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 10603528222) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 891797947497889800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 864770297587630096) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322663) (lf 963870381587218472) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 13154607172) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490065) (lf 13960003622) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 30239724216359) (lf 7084360455804573614104) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 864786793483468846) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 78074452492296) (lf 1892515) (lf 1892515))) (node (node (lf 3154370575) (lf 810731500307120152) (lf 8707908145663846449220) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 783712102170083356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656485138570) (lf 12885491776) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943819) (lf 127552744914956) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 589891) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568007182266614972436) (lf 7084369466302363254814) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330671253) (lf 891797947766325260) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 936849887495389204) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007063) (lf 7084333429808762830864) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542169) (lf 14227767336) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558296054108602394) (lf 882795697320525860) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3490079) (lf 107764488110136) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 130855172161606) (lf 1335431)) (node (lf 10478164998020038606868) (lf 954842291477512208) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11584834534455200006170) (lf 7896017206044386557996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843421) (lf 13959913520) (lf 1843421) (lf 1843421))) (node (node (lf 83572548509828) (lf 3375457) (lf 1044943972181000240) (lf 83572548509828)) (node (lf 57728185999399) (lf 954846689524023320) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 7822239241346715402292) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 936839991085285384) (lf 15906676901) (lf 15906676901))) (node (node (lf 1224988445433233416) (lf 86866250981406) (lf 9445777909713082318918) (lf 1224988445433233416)) (node (lf 1071961176664260774) (lf 7822284264148849655836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1835217) (lf 14362001480) (lf 1835217) (lf 1835217)) (node (lf 7449927727) (lf 107761669537806) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 684626310882066448) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 963857189192777758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 1044920335231418382) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 70926084087873) (lf 130851950936086) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 130857453863016) (lf 10000343173)) (node (lf 999886538786652302) (lf 85772107743256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 11543314476) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 1071964473856475204) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740152582149) (lf 3195245) (lf 1153052355081388080) (lf 24740152582149)) (node (lf 11745468587) (lf 7822131141761518780444) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276495052932) (lf 963869283820683316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 7969885227341442498568) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 9445795942803289505896) (lf 12013707411)) (node (lf 26941055115281) (lf 117658213859356) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309182611) (lf 14362214486) (lf 16309182611) (lf 16309182611)) (node (lf 70926084153393) (lf 1044913185855242254) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118209782210711) (lf 702640714223419408) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 95662343831592) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 738675561106538518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 107763145932836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 891802890870849572) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 7084324427007554584600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 876611) (lf 1153040262265569368) (lf 876611) (lf 876611))) (node (node (lf 702640716170477700) (lf 3416479) (lf 9076689904751377694788) (lf 702640716170477700)) (node (lf 90673421184014633310388236) (lf 6420241642551826022428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 12214435894) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960348811304) (lf 9076842994153359736840) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1071941932593037320) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 127553281785876) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945329673) (lf 79172353720336) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 963875879145439272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 14496235547) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 135251071254566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 1153035864957255718) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 810731503327019032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 11677532206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 81372987424776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 954846689523949592) (lf 8781713136357328388164) (lf 87420906365063)) (node (lf 61026184060967) (lf 95667980976156) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 105560633081920) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 7305649320498383061004) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 6641530511650192507012) (lf 13087146060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 819742001116659742) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1062934733606715404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985277) (lf 936856484565254164) (lf 17248985277) (lf 17248985277))) (node (node (lf 119309428007049) (lf 783705507516235792) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719541) (lf 123152819290152) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 3227941) (lf 127555697705016) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1089541) (lf 3244337) (lf 14497218648) (lf 1089541)) (node (lf 846763051944411276) (lf 116557896908816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 7084369473998944649260) (lf 1548443) (lf 1548443)) (node (lf 1810589) (lf 130852286480432) (lf 1810589) (lf 1810589))) (node (node (lf 9597722763) (lf 3490145) (lf 127557308317744) (lf 9597722763)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728707) (lf 7896071253637961613364) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 972852292208689160) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 10603749406) (lf 1044953874765250648) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097808) (lf 14227767372) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 127552879132686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 684626313029550096) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 10604118046) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 698140415546802196) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 1107967979624464406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 135255768875116) (lf 11074117765)) (node (lf 303139) (lf 8264852997332330070040) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 7896161321232462676012) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 114362498113606) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143932933) (lf 3285391) (lf 936857586492817464) (lf 42333143932933)) (node (lf 15772016811) (lf 86871887822876) (lf 15772016811) (lf 15772016811)) (node (lf 4899528711) (lf 864791188845625398) (lf 4899528711) (lf 4899528711)) (node (lf 16040911047) (lf 9076689871766028861448) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 94568939356204) (lf 14161436819) (lf 14161436819)) (node (lf 62125695672337) (lf 774706000279437342) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135158341) (lf 698139315229851656) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 8781541969884674048014) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551489900690) (lf 6420178585559972954128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091735) (lf 1008901980485435432) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1044920335768289302) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 8781532974780047196196) (lf 9597689991)) (node (lf 125906229502117) (lf 774702706307989528) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 8264961095818015064110) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 1071986464089030764) (lf 1892581) (lf 1892581))) (node (node (lf 774704907479523460) (lf 3441023) (lf 1062963874422947908) (lf 774704907479523460)) (node (lf 130303739125925) (lf 774704902915325980) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 116560447045686) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249700) (lf 78074720927756) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579221) (lf 7895990176750040891422) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 698139315498287116) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 140747421515796) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560988180) (lf 6715389541134645952528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 117653516124200) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 15972810779) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391773) (lf 1703984) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 114361557778480) (lf 79790579942186610048679940)) (node (lf 1035927981531652258) (lf 819738700165857304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806492703664705568816) (lf 11677564974) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 810733699330375708) (lf 1044949476047650886) (lf 96217938911367)) (node (lf 61026049777679) (lf 7896017197248293535772) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153036) (lf 954868681635692608) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429734148749317144652) (lf 8781532961585907662860) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7822230220957683957892) (lf 116561319690324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 698139315632504846) (lf 1761367) (lf 1761367)) (node (lf 140753864720572) (lf 7969885233938512265236) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 972878684850667656) (lf 810727102864588816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532897460) (lf 6715398563727063498796) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 13960249412) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 134153572876356) (lf 1106053)) (node (lf 1286299) (lf 819734304535265296) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1071947981182058534) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432583) (lf 3359067) (lf 972885277557686320) (lf 84122371432583)) (node (lf 31338833174565) (lf 7822284261949826400280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 963865985285799982) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 13959757832) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206245908614) (lf 954848888547205148) (lf 8560262136579375169606) (lf 783713206245908614)) (node (lf 96218744414351) (lf 819740899189112860) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698319) (lf 1008911877164236864) (lf 7449698319) (lf 7449698319)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 15033172003) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 10603790366) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 747682759824424974) (lf 65426915254295) (lf 65426915254295)) (node (lf 210015311806526) (lf 10066722838) (lf 210015311806526) (lf 210015311806526)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 17181573248) (lf 1409392645)) (node (lf 1302559) (lf 6420169582758764707864) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 864785691555921964) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1071957876786708536) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3309923) (lf 1062977062656868400) (lf 13624500363)) (node (lf 57728186064937) (lf 10201464856) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 954862082686812212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 936856483759947784) (lf 7986864231) (lf 7986864231))) (node (node (lf 936828446616682632) (lf 13086818344) (lf 1071986467645800556) (lf 936828446616682632)) (node (lf 35737416622121) (lf 85769423781916) (lf 35737416622121) (lf 35737416622121)) (node (lf 7718232147) (lf 963886876006727764) (lf 7718232147) (lf 7718232147)) (node (lf 62129856946225) (lf 738668407435853838) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879239) (lf 702640709391581200) (lf 118207768879239) (lf 118207768879239)) (node (lf 34638307581975) (lf 94563100622888) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164807) (lf 828747553519894548) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 1153035863883513878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 140753863966836) (lf 7231862348606289805445)) (node (lf 1368227) (lf 864774695634141208) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 1008900882047959084) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1098987171132375110) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95117487743115) (lf 3277173) (lf 9076770962947600744504) (lf 95117487743115)) (node (lf 33538393350181) (lf 864776894657396764) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200121538) (lf 864791191529979958) (lf 126458200121538) (lf 126458200121538)) (node (lf 1908841) (lf 1107999866670202888) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 95662612267043) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494582086001678942224) (lf 954849988058611742) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327135043605) (lf 85221278351368) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 82473304375316) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 774698303698042896) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 1008905279020367912) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 1269808) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408145) (lf 101166210285606) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 972868784883105830) (lf 11208351879)) (node (lf 1026919682161262724) (lf 8264925054926368129048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 7822284274044454305838) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1153052356893474926) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 9664225296) (lf 8707836088069808390212) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 94568469331996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 107761535320076) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 5100863555) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 8264952079822667284510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 85221546786828) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 1062930883168043028) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507029) (lf 8264916043329066860560) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558553) (lf 963886874261880872) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 747687708499165220) (lf 761939) (lf 761939)) (node (lf 3408159) (lf 16375513136) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 118760544075846) (lf 1597573)) (node (lf 1286173) (lf 864770300809052176) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 101165472088112) (lf 6241820701) (lf 6241820701))) (node (node (lf 79174032212100) (lf 3490139) (lf 1153029265336860720) (lf 79174032212100)) (node (lf 26940786663433) (lf 105563317338136) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 11677859886) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 878297595452440606) (lf 8781695123058330501190) (lf 26939175854093)) (node (lf 131403384938639) (lf 819740901605031964) (lf 131403384938639) (lf 131403384938639)) (node (lf 183625824419854) (lf 622664) (lf 183625824419854) (lf 183625824419854)) (node (lf 7584210991) (lf 91268994875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836371475) (lf 917571) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 10603823134) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 8657969249) (lf 118757322850326) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 135254426697816) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 7895909108658213191704) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 864785693971841068) (lf 4362575917) (lf 4362575917)) (node (lf 193522637217884) (lf 972885282054144068) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 24740152582155) (lf 3309929) (lf 1071986461069115440) (lf 24740152582155)) (node (lf 89464347826477860678565896) (lf 6715326497336932417564) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 116561454579844) (lf 7896161325630509187124) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986798631) (lf 8781532959386884407304) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 783720896249823267) (lf 9445777919608686968920) (lf 1204243)) (node (lf 62126769446959) (lf 954848890426392604) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 14227996756) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186217) (lf 882783596853985294) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782145171) (lf 6715317483540607893520) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 94565516541992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 972862741596012564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 8560036937906308562980) (lf 2617319431)) (node (lf 29140078370853) (lf 1008889885857480728) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 810743595539005486) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 130855843618926) (lf 827459) (lf 827459))) (node (node (lf 95118293082253) (lf 3449251) (lf 8560181070686570725444) (lf 95118293082253)) (node (lf 59926403915789) (lf 1008892084880736284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 963870381587398710) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 9076770936559321677832) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 29139004465157) (lf 98960878886964) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 6715389548831227346974) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 114359612276744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1675403390463279156) (lf 108861583835156) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 48929945346057) (lf 79169669365776) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 1008906378532012072) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 13288824902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277077) (lf 118758396592166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 810731500911099928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 864796144030826654) (lf 105564793733166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 6051171642093026263048) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 819738699561877528) (lf 8781695121958818873412) (lf 81604190059559036492267526)) (node (lf 1062952877763625100) (lf 7822203199355556839452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710789) (lf 954868679756578880) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670533) (lf 1597512) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025196665124454420) (lf 819741998700740638) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 114359612309516) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928128694) (lf 7969822183543728963604) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094446217) (lf 783705504831881232) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638497305) (lf 1008923970718318632) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 108863999754296) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 134153707094086) (lf 1597575)) (node (lf 10478164998020038606860) (lf 1008885487811264528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 8264952087519248678956) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 118757658394672) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3408225) (lf 1062958370958917680) (lf 1006739467)) (node (lf 57727112241161) (lf 963853888912982040) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 882780298319101960) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225005488064806924) (lf 86866519416862) (lf 8781713137456840015942) (lf 1225005488064806924)) (node (lf 1071952929991475342) (lf 7896071240443822080028) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712272) (lf 15033172040) (lf 1712272) (lf 1712272)) (node (lf 909359) (lf 108861181181966) (lf 909359) (lf 909359))) (node (node (lf 84023517546404981246148614) (lf 6346364587667236257808) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 117658348077086) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 1062934733740933134) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248821441) (lf 135249997512726) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 134155988795496) (lf 11074084997)) (node (lf 999903581552459926) (lf 6641539518842936737816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 963864884029259820) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 1098986071620747332) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957921293) (lf 3244397) (lf 936856486981173304) (lf 24740957921293)) (node (lf 11611234443) (lf 7895918118056491204636) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 810742494416699427) (lf 9076870068527682142312) (lf 14161191059)) (node (lf 62125695672361) (lf 1008892085954936860) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929188018558074372242) (lf 15033303136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242032) (lf 1071934784022118414) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 118209782145159) (lf 85771570872336) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957911) (lf 95662612267048) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 85222217875478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 108862657576996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3375433) (lf 972867685371478052) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 774702703892070424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 819750794793762862) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 1062977065811017832) (lf 942147) (lf 942147))) (node (node (lf 774698310208405636) (lf 3359103) (lf 9445624786226239815748) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 6641602571436743295004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745223) (lf 7896161326730020814902) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960214593576) (lf 9445777875628221857800) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 99516071190675) (lf 100060390514742) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 774706004842872862) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 1098963530357309448) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443547861) (lf 129752305074196) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846101) (lf 9664004112) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076626847213796245654) (lf 1008911876090232872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764505) (lf 14496784472) (lf 119311441764505) (lf 119311441764505)) (node (lf 3424537) (lf 12348489776) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 8560262118987189125158) (lf 40133852274697)) (node (lf 100617059360903) (lf 98966247473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 96718788228421268288241712) (lf 954858784151928878) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 936830095480487944) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 10201096216) (lf 9076870048736472842308) (lf 96216999387271)) (node (lf 61026184060943) (lf 6715425576528734748700) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 12885524544) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722662989) (lf 891789696731316236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7822122132367603810436) (lf 622659) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025331) (lf 100066161770526) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 1071941932861472780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248919773) (lf 7969876226739257507860) (lf 17248919773) (lf 17248919773))) (node (node (lf 828746454143238280) (lf 95667175669776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 15033172008) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1071946881670430756) (lf 1827027) (lf 1827027)) (node (lf 3260709) (lf 135252279214136) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 872488965) (lf 3309873) (lf 15570960488) (lf 872488965)) (node (lf 990878240020267148) (lf 117657408552976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 7822239236948668891180) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 134150821412912) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3514795) (lf 129756331606064) (lf 11476770955)) (node (lf 31338833158153) (lf 116558433779736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 864790092018352180) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1044909887320358920) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 94568939094056) (lf 1062977069367787624) (lf 114908697059469)) (node (lf 26941189365801) (lf 10469572636) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 117655261069388) (lf 1728595) (lf 1728595)) (node (lf 16040935598) (lf 130851414065166) (lf 16040935598) (lf 16040935598))) (node (node (lf 87421443301511) (lf 7822104113566684741648) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 783720896249823272) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 10403086356) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 7305739397988488773654) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 140753327095916) (lf 13221601413)) (node (lf 319523) (lf 711652311524687896) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 954857686519414828) (lf 1581245) (lf 1581245)) (node (lf 141302345441489) (lf 972886381565771846) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217805837) (lf 3375473) (lf 7969885253729721565240) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 774704900767809564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6912925767) (lf 864791189114060854) (lf 6912925767) (lf 6912925767)) (node (lf 16040911015) (lf 9445624753240890982408) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 107213927055404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 783713199668396062) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 698140414741495816) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 972891878251495438) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026202252887867526) (lf 6641539514444890226704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 95665028186152) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 1071941933532561430) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 129753378816036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 8707755005684329529380) (lf 10134560903)) (node (lf 125905692565637) (lf 94568200896536) (lf 125905692565637) (lf 125905692565637)) (node (lf 516143) (lf 819750797209681966) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1099009161364930670) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3473791) (lf 1071971073677705284) (lf 1171471)) (node (lf 130303739125901) (lf 7822194192156302082076) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 8265105215404137693238) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638249700) (lf 81373255860236) (lf 15638249700) (lf 15638249700))) (node (node (lf 117110136283283) (lf 105558217089088) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 8264925058224903012382) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 698140415009931276) (lf 134704470319253) (lf 134704470319253)) (node (lf 1103514964915290292) (lf 738671705970737172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560988168) (lf 7084324422609508073488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 7516782632) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638552) (lf 15973179502) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440925) (lf 14496235568) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 1044936275599491120) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 8264961083723387158552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806492703664571351088) (lf 7896161322331974303790) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693637) (lf 9127198728) (lf 7315693637) (lf 7315693637))) (node (node (lf 6420178585566483398790) (lf 819740898585133084) (lf 1062963874557165638) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 8264952078723155656732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 116561118134336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016382146554406048989228) (lf 8707754992490189996044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309060) (lf 14227767363) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 698140415144149006) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753327849660) (lf 8560181044298291658772) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 972878684850651272) (lf 810727105280507920) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 7084333445201925619756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 891803996086911014) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 135253084520516) (lf 1138821)) (node (lf 1302683) (lf 100065222246416) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 783720900679024684) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1098969578946330662) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3391835) (lf 1044942872669356080) (lf 84122371432581)) (node (lf 22542605918217) (lf 7896071238244798824472) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922748) (lf 117659421818926) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 8707836089169320017990) (lf 783713206178758790)) (node (lf 131403384971431) (lf 7822239228152575868956) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449665551) (lf 123158187999296) (lf 7449665551) (lf 7449665551)) (node (lf 62129856929839) (lf 675618012652552206) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 954849988058906654) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 85221681004558) (lf 65426781003847) (lf 65426781003847)) (node (lf 210015311740990) (lf 101165136543766) (lf 210015311740990) (lf 210015311740990)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 127557845188696) (lf 2483134469)) (node (lf 1288046537603203086) (lf 7084252369413516525592) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1400987) (lf 7822284272944942678060) (lf 1400987) (lf 1400987)) (node (lf 1585337444088905816) (lf 891820488761327684) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 1071984262045827120) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 711654505716105244) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 963869282075770932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751))) (node (node (lf 114358941237388) (lf 10939367464) (lf 8707908156658962727000) (lf 114358941237388)) (node (lf 26941189333009) (lf 10469605404) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839151123) (lf 117661971955796) (lf 5839151123) (lf 5839151123)) (node (lf 70926084202601) (lf 747675606690611214) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118209782161559) (lf 6346382602065745772560) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 954857684640038952) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 8560262110191096102934) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3195205) (lf 747687701318516772) (lf 1105927)) (node (lf 1400995) (lf 83567984312344) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 123156845821996) (lf 1548461) (lf 1548461)) (node (lf 1153045214564909264) (lf 1107994370387132486) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293049483) (lf 3162487) (lf 9445804923614265196600) (lf 95118293049483)) (node (lf 26941055082509) (lf 85767007567900) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661100425350) (lf 105565330604086) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129454243881) (lf 8560262102494514708488) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 29139004497941) (lf 95662612439086) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 1008893184392364062) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726248130400632900) (lf 828747552714588168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 9932505108) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301653) (lf 783705503087001616) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418983) (lf 98963563118632) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332425) (lf 12349300792) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440913) (lf 107763280150566) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1044926379994775590) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 783709905562746904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 7896071250339426730030) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1153056754939986038) (lf 1990887) (lf 1990887))) (node (node (lf 2080497675) (lf 702645109250031640) (lf 8781623064364780814404) (lf 2080497675)) (node (lf 1062944631225090188) (lf 6715398554930970476572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 12214730806) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 108861046964236) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 13086851144) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 810734801861902366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 7231952420594004721684) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462601) (lf 774698308261478416) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 1008922871206674472) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 90170355744804) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 16509747248) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 127556637229126) (lf 1138823)) (node (lf 10478020865789331144716) (lf 105562780467216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516123) (lf 810742496027377708) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 107762541953072) (lf 6241755165) (lf 6241755165))) (node (node (lf 83572078723204) (lf 3539291) (lf 114362497417264) (lf 83572078723204)) (node (lf 57727649128487) (lf 954846689523990552) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 135249057988616) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 810734798842003486) (lf 9003056051943247773766) (lf 26939175854089)) (node (lf 131404458745999) (lf 100066027552796) (lf 131404458745999) (lf 131404458745999)) (node (lf 183625824387086) (lf 963886874261880904) (lf 183625824387086) (lf 183625824387086)) (node (lf 909419) (lf 9529851918) (lf 909419) (lf 909419))) (node (node (lf 47832446984211) (lf 1597552) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 954849989938020382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 114359612325902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8657969217) (lf 127553416003606) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 140751984918616) (lf 4630814725)) (node (lf 105014031999119) (lf 8264843990133075312664) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 105564659515436) (lf 4362575901) (lf 4362575901)) (node (lf 193522637217880) (lf 1044942876092203076) (lf 193522637217880) (lf 193522637217880))) (node (node (lf 24740957888523) (lf 3342697) (lf 1153051255569743920) (lf 24740957888523)) (node (lf 1400875) (lf 7084261378811794538524) (lf 1400875) (lf 1400875)) (node (lf 125357547602052) (lf 8265096207105371308084) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 9445615746041636225032) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 9445804941206451241048) (lf 1543675923)) (node (lf 62125695688721) (lf 116558702215196) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309215443) (lf 1008923971792142422) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 114358739140622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 7084252365015470014480) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 11543085096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1044920335634071572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 11006246948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 9076545771971115532324) (lf 4764803079)) (node (lf 29140078338053) (lf 83570400231448) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 7896017207143898185774) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1044953871208480856) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 3187075) (lf 8707755023276515573828) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 85769423487004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 1008906378532192310) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807456308923179341512744) (lf 8707908112678497615880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801187861) (lf 98961147322420) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 7084324430306089467934) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 972862740790706184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 13959856148) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48932092846103) (lf 79169937801232) (lf 48932092846103) (lf 48932092846103)) (node (lf 7010591510958326464662) (lf 12214255656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565912) (lf 1703963) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162391) (lf 127554489745446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 8781532975879558823974) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 7896017195049270280216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 963865983540854830) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 6124958618387998687240) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 83567716098072) (lf 9003056050843736145988) (lf 87420906365067)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 963875879145537600) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 135249326424076) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136348821) (lf 116553870311491) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593222676) (lf 7896026205547059920926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 972862741059141644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805122822326) (lf 8560117993903508357140) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119307280490633) (lf 783705505100316688) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 117655261069352) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 972867689868099620) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 13960151096) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 135253218738246) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 79172354015248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 810742498443296812) (lf 1548467) (lf 1548467)) (node (lf 1810645) (lf 127553751547952) (lf 1810645) (lf 1810645))) (node (node (lf 5033271307) (lf 3440993) (lf 1071965570347876400) (lf 5033271307)) (node (lf 31339370061861) (lf 83570400526360) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 864790089602433076) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 891787497708060680) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225005488064806920) (lf 107212987531294) (lf 9076870049835984470086) (lf 1225005488064806920)) (node (lf 1071961176664260750) (lf 8265006121918684200988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034097808) (lf 917576) (lf 15034097808) (lf 15034097808)) (node (lf 16040935654) (lf 13959806990) (lf 16040935654) (lf 16040935654))) (node (node (lf 87421443301523) (lf 6641512492847125954576) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796967) (lf 1008893185466564638) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1071941932995690510) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248813248) (lf 140747555733526) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 135255500439656) (lf 13221568645)) (node (lf 999903581552459918) (lf 711652308840333336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 94565516804140) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 1107993270875504708) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42333143965709) (lf 3309933) (lf 8560172056890246201400) (lf 42333143965709)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 5839069255) (lf 123157382692916) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 8707754990291166740488) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 107213927022636) (lf 9445804950002544263272) (lf 12013723795)) (node (lf 35737416605713) (lf 123155772080156) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 698134917183275016) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209264) (lf 8781532962685419290638) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 6715326495144419672198) (lf 711647908646338576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 954858784151683112) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 882790749182656534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 13959987236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3408201) (lf 1044925280483147812) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 7895981166252251250712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 7822239238048180518958) (lf 4228309023) (lf 4228309023)) (node (lf 942115) (lf 1071984265065775208) (lf 942115) (lf 942115))) (node (node (lf 774704907479523466) (lf 3383707) (lf 972891881875374148) (lf 774704907479523466)) (node (lf 90673421238059478307602444) (lf 6715389547731715719196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 8265096208204882935862) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 9076870015751124008968) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108257235091) (lf 954863182198366262) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 1107970729612066824) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547829) (lf 134150351650836) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846089) (lf 6420241635954756255760) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 105560632983592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 15570526312) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522841) (lf 13153894448) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 8781623047872106397734) (lf 40134926016521)) (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601592) (lf 963865983540887598) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 82472499068936) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 711654507528044572) (lf 9445804930211334963268) (lf 96217938927759)) (node (lf 25841409253391) (lf 7084360458003596869660) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 7896161332227578953792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722466349) (lf 114358604922892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309074) (lf 963886874261880899) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 864777994974527518) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1098963530625744908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864851676) (lf 8560172037099036901396) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 972861642219094152) (lf 6715425569931664982032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 917544) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 1107975678689460260) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 140749837434936) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1409359877) (lf 3326257) (lf 15839395948) (lf 1409359877)) (node (lf 990895282651873428) (lf 1008885488885170192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 135250333057072) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624254603) (lf 3539297) (lf 130855843250224) (lf 13624254603)) (node (lf 57728185999397) (lf 963853890657894424) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 105565196386356) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1071931485487235080) (lf 7986815079) (lf 7986815079))) (node (node (lf 114908697059465) (lf 107213926793256) (lf 1071984268622545000) (lf 114908697059465)) (node (lf 35737416622125) (lf 954848888547278876) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 14362001484) (lf 5839167571) (lf 5839167571)) (node (lf 16040902830) (lf 135249460641806) (lf 16040902830) (lf 16040902830))) (node (node (lf 100615985504407) (lf 684626315713904656) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 810742494416699432) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 738675560972320788) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 7969822184643240591382) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 135255903092846) (lf 11074183301)) (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005191888) (lf 1044943975603830854) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 9076689898154307928120) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 783712100156768284) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 7822284278442500816950) (lf 5839052807) (lf 5839052807)) (node (lf 16577781959) (lf 972891877848842248) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 107213927350316) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 819741997224230942) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327403610181) (lf 10402988040) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 1071971070053826574) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 7084261372214724771856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 11677319208) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1098963531296833558) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 135250937036836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 8560262117887677497380) (lf 11208302727)) (node (lf 810742502000967812) (lf 7084333434206809341976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 516127) (lf 100067235512366) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 1108016358136594459) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3506559) (lf 1098992671441977412) (lf 25840603766799)) (node (lf 130304812884133) (lf 7895981168451274506268) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 963870383332311094) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908966) (lf 666609713886167052) (lf 1908966) (lf 1908966))) (node (node (lf 86321931657349) (lf 954868679756505152) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 783713204097630238) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 10403020812) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 774698305577123856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 589864) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311374647448) (lf 16509747227) (lf 119311374647448) (lf 119311374647448)) (node (lf 3473693) (lf 15570108464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 1107986671322202160) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744825) (lf 8265096203806836424750) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 101164197019656) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 864776894858919964) (lf 1071971073811923014) (lf 711647915559436422)) (node (lf 91277957880799342247591950) (lf 810733702350274588) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601103884) (lf 8265105220901695832128) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726061) (lf 1062963870664851468) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 117655261069347) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 864777997390446622) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 9529679886) (lf 48934106587159) (lf 48934106587159)) (node (lf 134156258083004) (lf 1044949472692207636) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (node (lf 101717040857240) (lf 783720898263105580) (lf 101717040857240) (lf 101717040857240)) (node (lf 1663131) (lf 114360350629926) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 127556503011396) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p35334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ee11e88baa517002400281b6a51300140dc48bb8d46015413844c5892e13123e8c8bb0fa10e4e03384c8871f0e4c20b838ea50f1844942c61d0c8146b603691aca507068431085b0a503058c30c85728b431684262527f8d161b5a93ec0310112003c06a41bf837e3d240e98ff0837f07440eb8f50837706fc00881baa4f70fa493b5045a08a49ec7dd829d1fe549ee15082a91f6141167448e7f053e39e27add0451f820d8c7ad5279848600ec12f527794ea0fbc64f5275a4ea3d447f881c71f1949d693a8f49039e3d1293ac1d503923e1a939c13102e52036460880ca4e31a84368526f8ab61802936c6e50e3108de20d84150c3e08da1dbc3bd076e10a2935c467079d49a609881b8a2d745ac1804b2381722c8a933c837115d49961bc817284ab08ec01382cd04a9497e0988178a13f026c07e476f813603523b6c76d0cce1dba84ed09d213e1c8484d5185840e4614300415b82b6497a324c4632375191e32485ed0c8d20d64708413108620d2931c3ad24c3236c414c8cd105112ce24a8695096618642b6847ca4bf186423e4221840a088292ec61f0c81496e04d80d2a4b3082c10280d2a4af026c07f525586e605ca929c247056a0062928c39d04e1493e23184808027004c339524d8d7a1c6a925c48f00b21302462c8bb118949261a68428a48f106c21382e2a48b091435e8672a48709c4920c71f0f5d48fe09c859b0a6948f635e805f04f948ee2a99230919701f43f8c7f111a21ec240dc8cb103548e6367826f0e3e229a40bc8cf102d48de03e884f119e1eba91ac011002e03fa919c2b3062121c64668870a4631254917c037096148b62278474894b1234252522b919e213a914d22924563f3c1418fbaa4570a6c1478faca4533ebc7ef82891f85489e11d8254a44b017404552238d621b5a910c2450d7a19cc00a827ea43f1d04300521d86be19ec0158256a43719e426d86d081430acc05080fca4333ba40868f16a42f1d643bd5215826205d206dc4e70c0e13da06bc0d7000e036a8b9c46922e54836906862aa427080c22b818504514846101845b01d608aa907c62d241b11e427fc89b113a20fa11ac207046913e627c85e709fd482e2c9848b8f4e1f9a0bec77b0efa1cfc347867282ef05dc004817c8913090c01a869707020992049c48b082a1222048c093000a0242904c04109591e7e001879f0f39481e37584ea899b01ac26652058c5a480e3c39201a2aa224a3eac8cd0fa9133624b85ab0d7e13328ffc68b095547f612283bf04fd47ee394869d0da547de027811123ee3f628fcc67b04a9477624b91dca3ef0444026804723923f0a8fac5670bb915a62ac85690c010d561aa84289057478441551f3802e06e28f8d143164e02e457251518f1e4542416c8bb1059131e24b84c6a3df12541218043003147b634884aaa3d71a4425951e985660b8a8f3cd970c0147968f088a8a3c71a6402184ae9097224442551e191a21fc2263c5a3098d477e35a91d6a3bb168c2654a8f8a822a3a8edc13308511fe601f838702f11e963d287f8814f082c05348839176220a8ecc497098d475e24b84c8a3ab1aec8e9c6c30625472624b91c88f5b1fb431687ad113d470600b81c08fc747043f151d18e0a0c5a285c50b239f1ea43f451cd912618b28b4c6930e0521a68b48868a3971b9438b51c98d8613228e3c6c104fd0a061228280a38b04c40db514b8c2a452a8e1c445043d470646b8892a37f05b40ad8018a37b055c0b38018a3770acc18b421f8c32087a8dcc497099946de24b86c3099946d612286c3050146ce21d8486909321243dec8cb0f7946c621e8486a35708148d5486591ae21923e6c8bb0f9922d646588b4a35f184c221877c908f234442351ad8d8609fa43ac8d710e921ee3e588948f531ea4434480b91a6202a43cc89d10f51e9e3d38878a34308148d051ab887608828d4c84b11221fda8d3c439231122062e8884711a222028d0c61b2341469642388d11151468e103820b01fd46862248220a33f22f439a519d8d721c5a8cdd0310e4a40ca8ccc2b306251b8635986d68dbf1b7c32d86e0a32f199c3368716a32b196c32e871691ab1ae43b548bd91aa235c45e519380e639f245fc7a9117d46463848782a31f10e4240518d87f2454a8c5c247049210a28c4c2b305d145463849150a30f016c046800701fd1f6e41d87cb91a61f6a3d5c7ab0f95461609c82349043234c41051838932126c30051818a3e164a8bfc37122f545f61a6917b856610fc21451798882058423e5177844208742208178a2eb05a40fe5173840e067c11a51718d121b5a8b7c695096145b63f7871f919e1fea38ec71d0cca1c7a082c0e122b1040e081800f02092286470847510831eb442048158f5a20523cdc79b114219628b5d1670f0d45a646088dca2cf2374408c8c1102145960988018a2c7081c11b51618a5215ca8afc2030686114423c822b22bb20e48adc8d70fc54566101870908be1e1c115915791be1fae44e87eaa2ab235c46a5153886e12028a8c4530f0e453e23c914d91aa235c41c514b888a08828a4c201016a08548a3c115228b1f6c46987c4a287450c61c80b713d1450e05a80bd1431087e1028163043d11f6102821e88f711f4202847aa2830804304842f042544fe1018451045144f61f2844d08f544ee37784270c01) (ReplayFast.packedGroup 6 0x4cc63e59140a65f1064110532d876a06f2966c05525994cae45392708d031a04253532983121302993c2f104dd4c9620a83d8a64710ec23e532188ca08c298fc469046141661a7813ca0a31acc43f504986a604f2823d04720b2412414790508dab0ce48a846d38daa192c369531d8c3e08ca98dc56d22dd4c6603091d8a62f00dc98ac68b095d4c0e6f68600a5eb1e8c4004499813e1262975d2b50cf200b44548847094d4b2602982f10d4609ba95ac6790d9d4a8e35d91b88b3f167c91f529f8d0e1b5a94bc2c306b61e82949c691095d4a460618018a4f746549115265a32e4c0a92ac4692487187c8b150578d62472a826c6150439411e823905705164132823c293054a411a91cc6bd04f947e635a91b8a2ef460c97a514989b24a4246bc2912485234e102917691a310d48a448cf8d4648e2466c1f1253d230626a92b4914b0124975489d8e4a4b2244dc04d2545214e02c88529123123c949484f80b2213a447c46f24f522360999254911704cc9324889847647e2109c201042508ae101822a84a708ec12942578476095a10ac2010429085e1008216841f0804107421184020842254c48d095108b6101822c8453080c11442278406089a139c23d04e509b611e826c8983123c260426f847a09ba421c4db252d1fb642187ec8fc3210c3f047d790861f5a418c89d106120de44e889a903f20dc40f47a391221e8a3dfc8910f7d0266460809890c32304430485991822162403c8c1100d1f2646087c8904723344114805919a20123dcc8d30f711e8646987a090bb234c42e483391ae20ca413c8d7104d1eee46887ba8f33233c3cc4659914a19622f5c88f0bd5221e44485ea910b222c2f54833910a17aa418c88d0bd51ee644385ea882720cc20947a19062104a04cc7b90131000e3d080028f331e6400147a38f46000a969c20525a54c4e35d84c4a577185492e52878ba64a1a953c1f3012148fe02c92a687af125c1eb523d89ae4aea1c9c4970725481e122923c84ab19fc12a449b893648fa24cc499240d487614f921ca4131254904518f88c6463a263c06b098d47b624a91eca3d712548f551ff892a47fa8eec06b23b9452e102914a827b082409e42bd848e0af213ec24504f909ee122827a89d71264275421b840a086a10ec2050439088e102822284cf090c133426584860992130c24304c1098e121826284f3091413c44ad892a12b21abc24906ad14d624d853484bf090c12f4233840e08ca11cc207047108c61038230895f125425744ab892a12aa8e3c069238d4a9603492a4a36b01b48da51e3892a478a988c423083e0f428d2c5290b59231e0cb80188f3b03bc00c42ed89b64692173c2e708320bb232bc8a9114e2344467879d118e000c32b8762a52f00b494b530f82e64c3600b80d0a4730a3c91c530b80c245f635d91d686171a4495e430788ce45f213fc05f048a48f435e8307061609fa984c35902f14c1e44a8628a59b0a4c966427f84fe4c161d98428a6071ae43b45239847a0bcc3949238a60300dc94751a5805a486c8d29296a5ff022497ec0070201471e12283cd238d4bee33c9270a4cf091493345a18d7e168297cc89510df234c4375297891a19e494b52f78fb611ca976c48f25d94bd690f8601027214d2979c06d236d49be09a86008ad715ac93744a7891a129a978c6770da109c611e8270a59b08f435192cca5df042c03e51ad848a46b2976c58309814a7611e929ca35b0efc8d652eb8d464a8a974c09f0c014b9e03391b8a5cb19e434e87290d9d4ad633b9270a4a31cfc34a9250a4cf1b0495a47b78f6e499c36752e3a4ce1eda970c12f0392065296fc1ed25ad16a6920807a8b4b16a42d252c580d64b1296ec5570c014b6e35a84c9892e018426448b391a222ca3e0c8cf0f814b26165867d09e64b223fdc7fb06894b6600b8106a5af00cc04752a98d161594954482f91ae20bc20952a3847a0a34951487f8e7e1da2427c39b254d174642788cf10fe17422bcc245235915d62ba85ef0af14b5634492228963125425852d38c32087240bc42306211fee40b87faa5a311841e7841709014b3e35b927e8f9f233c3e752cd873609c295ec49525794b2e1c185670eb90df61be83730851020e11e8082a5931b8c37e52c7870605da962c6b523b94b0e334866b00314b061da8428a57f0bbc0804853891e0e9c94992a70b3f167c42952bd807a12ba2d2c5a50c014aee02786aaa5731d0c21443c7878e0f2c21448a391a2228c32c52b7848a09fa928c56d07061d72041c6ad24a102063728702800302040008082a56b0f0413f52b3891a008c25352b18d621c6a954c49525514abe3e587e4a55b0aec2144219843205ea955c02325354aa602084b0a54f08f43578270a54b1adc8fe5243847a072c1cd924301014a8e178826ea5430bbc083521580724852355c48f0d56160426048af915a1b42401c8af10054a7e2b3838302f1167e44888008b37167c2cd8600a53b0bcc137529b891a1a0429f84a6a45f1c2451145b5892e48ba2d9c5b30bea16d28e4c06d23914a6629485b0a52f150425352958d2a158c918516f892a45ba45dc3a7117522be41b88af0d994a4e355858d09814a46938804f115a01fc3dac8910f694a3e0f484cb80ba023a1ebc6bf00c2132a1eac3d5083a0f5a946c03102361dba90ec23b2439)) (q (ReplayFast.packedGroup 6 0xdae3ca851d0872184c9fd836b0a76179ca12933b090e112ca19940d0c1e13ec55c453b8a762c943068d188a77182c3078b2c86d70dac696851d0872184c3ca94252676121c2259433281a139c27d8b8316be2e4ca1e8715096e50aa27dd3eb09f631c4a1f8c8489f750f438a942e86d7147421c93fd0f2a0daa272c4e7286d0dae23284630a3a10e430993fb09ca0dac5cd44e58872509c869877b0efa1d2c378871518f2139c24f84f510b6217c43a88712842321430e86430b72175c2a8814914cd0dae28e80930872118c2328421083e184c9fa836b0152047427293eb09ce1434433885d0efa1bc427d44e58e3a31e40758f1c86d74feca0d853705c60ba437886930a760dac27284e71a161dec30e83811943487c3ae436b8a1a219c1b58d228a77037409184890ef50dae12583db104221743dc84f5093e14f429d877b070232841a5836aa8831c543c3543f832212dc285822ca85750ac284543d8ec234caa1dc147042550e633286d6a86f1e1c434850c8ddb02a48c440a585d2029437684eaa86b04fc10954338a3a10e49fa942526765034685451d8f2a1472a18c4e709f550be286942b90d21e22685ccd11a1631e468e8b8b08ae1c5425b876101d61e24434850e9cbf05bc23e451d8a3a184472f8437242d434e38a8af08a3b184c9fa8e5f086e509421b877b0efa1d4c3ab874b0de21c0c25586650dce1b943b590d30c3a190c2dc8d171a5a348c273860b093e13d442f88710a8e14743008e371c661e0471c50d3898a339c8698d16906320c446f50d39a661d8425b942921a631e424f8c809cbf4fd46738795087a184c3bd877d0d1e1c0c3368e5f0eb943a624f85bd21d1397e3ca8613281a10f43ca86130ef61df434787030cca131469993f5087a1e54309877b0efa1a3c38186650cda1dac22c94250dca1d84a158ca1186231c4a13843106960ac472f942d906a1e22a15cc8d28531c5425b9116a84f1c54638542588c6121aa11c5550c01508625b87610b7a147c2c7541f8c2a4c8aa0ec7610f09506e1008203157150662fa856ea81b1874a065417a73213d2a0ac4310c1602f4a09c14f042d504607b9242a81f17643088642a81b174c321540b81ee0c5a40ac81510d5502643087dea80f00d4047487990f2237aa02c6bf0991500e34b8260a80313ac30053ff8f2a024a9fec795090d4fee06682208fa71f2c3e953f58f2a4fd29fcc5730ade4fde0209292a7a700fc9e9515388c20fcc8a953f588c246c29f9c03f04bd4fc60bf875f07a54fbe30a91aaa7db001413e53eb81d632329f4c61504414f9e03591d8a7cb11841fb8484a7c708ac9f0c11527bf1f243f453dd88ce4c1418d53db8d0a4df2274c1e124d1104e01a8262874b0a5c9be43a1a71e0d8441542c58092043c03d42c183a200b43f88000813308ec24787b10f5e478438f922b244e48fc26082c505820e941d0818f08261e7c2748098a2cb018c8b253d98d5e09ba9ebd37d0222232a9eac13306ad4b7603292dc8ff3159c3fc52d980c64b640e053d3826a05ca9e8c0210222232c9db53cfa5ba0c340d98106a79b075c8fbc07f23ee00029e5c06722f91a062a28680a793211c026823d004619e43cf84a7094a13a4305850d110b1ea4442523980ca48e29e3c6a30da14f1601c821902f6462c94853c38cda1d7217cc43b09010bde33d80210d4601243d887af23c21c7c4448257114a4d4c138834b08620bdc17c882f10120b529b0c01f09ba4d82341c2990d060d8c03d87f104ad4c263429308a78318848b153bf800a09923a1c74306ad086601c8218a3fb01a48fe53bd807e1a5c1c38264a77721dc2c753b9807a12b29dbc67b26f94e9e34c93a6a6c71ed49b153b58d42136401093b38cf64e929d8c2bd08514ebe011807ea75b19b432e875ca75719ec34e872926ca4df2977c01d00924bba9d4c5a3236d4e9e02184b0a74b1edc03e459d8b3a165c30048af8f6a22ba9d1c67927394e862b29208a73f1a2c95e531b80824c6a9cec4a7094a182c28f939b89f64e664308884a72f1a0c9be529d8d524a729cac37f04c94e3e1b0938ea7271a1425253918d6a0e4a9c5c6a9003a042c9c5538f8d06095a9c6c34d07a520ae41583f0a7170bec9c4c07d270f490413753858d6a1b729c1c6b70db94e06361827ca6ff017c047522583d2489295fc05b0236026c95f537d804e0b1c913537b87362f3a016c02d06be095a9bcc055073609c29bbc5a32631221e4388886a6eb1a5c1325373869a119c1e953718bda16c29b7c65b23ad4db60b49160a6d7066c09e5369851e0bc45d9536780ba079c0475365a3c222a43675363915a1b4a426c5f50c811e96017868526c20d7c42687a504ad4d862a084a6a6bf4adc13e8265060e098a9aec69904c94d6e20f82e8a6b300dc046535780ba079c0445355806a097a946c2bf25194c2601784a704ae14dc98453538d460a5413752bf8d5e016438f92bf04dd4d462dd8a1aa5bb0c3435e82808f3b04c43ce9268a4730c3491c45618ac24b72976c05725d94d3e1fb8480a69b0b7499ec6e926794d2e2308482a693161c9a3c62b0f7222529a2c6c104f94d0e2e18a1ca6830aec339533f87d227fa99ec09d05794cee2328486909319f404a80290596030442484a4a6732a942e18d32a66f17d42b85335860e1002999c6130eed) (q (ReplayFast.packedGroup 6 0x8248f786db007e00d400d841b084e0ba4392892f1ad234dc6ad867d1216358c13e869b0d6e35c4153950292170a34485492f859624bc4a1c4f312771c545ff492f85961c946a4892f1bf609f435b8e2f054e2eb2497c2f3051a2e72485c20b040e0bcc354804d04de1ff440088470f6a4d846b781071ab2141c1628d6b038a131c6ae46db8836109c174891f0db6106c21382e904121084105893b1ae6242c189824512860062485cd730412082c497890b1cb60bcc7018245003219a413e490b925e082c10381070412082c70c8245003212544854df385ea041c6ac4d739be6542c6b94df3858e0b2c6f94e199c320bd41788e049c3317fc2fc85f30bfa361417991e69b2b082c10381069277106c21382e91c3224ec6b246db8836109c17486db1c3235946ca893b9bce0b34104820b127613cc7208e0e9b2b106c21382e9123f0824105950e8db7365420d842705d2082410586db05920b2ca878d609213082c103810723460bbc08493888db7365420d842705d21b6c104820b1caa242449d8d6d123e38c4a83950f84c6090c3308018923f106c21382e9123d24f6228847692770824105893b127a00626b6cd6d09e638a2484c427041210841058207062224bc48580191212543c49d490b840e24f4485950f81d6362c2798d58923f0824105891d123e0062a83d50705060a646a155079bca0a346a052a1a5420a6c1478de4a54337c41418e009cab082c1048e41892a006433184ae9c63047c8d14d958836109c17486db0412082c6b98e031b2a00641218df3058e0a0c48e4d958836109c17486db1c0635cc1058207092a125c7188e4100521abc02c95071be60b1c3428283244e1fbc38f932704de4a846ca4933823e03f236dc2090416091400c8661126635cc36d82631be522be02786a10cf222bc03e46db8cc21af4163950f0db63952a87c29b123d24ce24a849712660b2433f893d2a1e35a46b5802f2a2235c439786a109a2545614d9513a6ca2222a88c6612445543e3308495004e13cca8792231c5d543e1648497092a389c33f872f0d420a6c444950da3c222a436649338cc2125449982cb127a13cc1318dea9267098c6b0492f8412082c499892f0031542e1648d60aa130914104820b2a160a9c69b80352a11542e10582090d3a0914a8195098032541e3308262aa0b04248d15503841608248f78d69003600d401f8d371ab6137c97586cf0a8a22b46bb87b50d2e485c0e895011acd485e105820700020b1408480ff1ab11aae30b8443242d17462c085d10d5554061c08260a9ff02f410a54fd848e091418854fb8c3253e60518600a9ef1824a1d54f5a34200e4a5841b1835606c400c54f3840218243dc54f185720c5aa77c607286153b63a987570ce553ae19980730231537e15880e329bd53a62348621036608d2a73c6670cb61d72a72c469033e08c2a71c621034208caa70c621034208d2a6fc32108ba1c548b554dd88d206bc11854db8c12533ca6cc87b0c55535e30494cf29ab21ec31654d38bf617dc2d854d184560b5e3f1862a85a70b5c20382d2a9731754a5c54cf886a02d410a54cd88ca1e5aa65d0d91d82134c87d54c98dce13aaa63c4490ef5152e28f85bf0a95523622f948ca8ff186ca3f54b18c3652c2a5fc42d063e52faa62c69704cd530e30d91788633144c09443158632107c18a54c182c64b4a40ac441102952fe15882d4a97b147c41954bba43e14d2a5cc1630ae152de9888312a96b0ce437b9476a96718548bc54b1889211f2a57c61d0bae1902a4bc613292d52b6298813ca95710ec9a754a9887a1e549f254a7887a1df29fec43d27f9523e22f8761291d529621b83f90909528e0328278a9430c8c15886f7017a0b52a4fc2b104d60bf2a4ec70b2937117c3c3481582c2086a286c301102a1432a4cc46323194f0e34793c30e05525e3ca877ca92b09d41ff51c5877e01a48e254938646467aa48c4372849523e0c88789291b455c11651d181ba4742a45c81306015226349826090271fac4095487886e4f92a06c6112819521619a824d05a210441b3548384c21a5c349877ea9030ac419182d4a8ff11243be547da2aa513aa3dc449043d51de3c79476a8f31874322547788a651d63848d0aa8e709d4935547188a61e12a37c3e924594d3e230934e8b2721e42c954678196519aa36c45f289d51ae1f4833f08e951a63858786a8cf031400c5465869a0e32a31c75f02fe0f52a30c6130ef5517e27384f4a8bb18548a5847d0072031c0a98018a8b720a43f354598d2a12baa2bc6bd04f5515630a847ca89b1114a2654538a5a04f2a28c27501ea0c42a27c7090f0d513630a93faa89703ac116544985c6511e3498264a88b10e4a1254438a5216baa19c0cd23410eae13583aaa85f033410d542d86d6191aa15c61d0bae190aa13c4e70a19506e0b4838ca823019400c519f8e16342a869c5150c8d342e8cf878699b3473c2864cc98c3e45ca5c1c81105f92c363b0834b285921ae21e942490cf11aca08458b88be1e1429dd1570455147635f84c489f703ac38a850d10ce21ac3d487b90fda2374116858b0f110dae9fa851d0872184c9fd836b1992334458684e70f2a1df4100860f284a4cec24386f118ba2dcc22580eb0e2a1434433886b0f5221743dc87ed11ba13d41168789093e162c66c940d19bd) (ReplayFast.packedGroup 6 0x13c40f91c502ee0e0c6df481f9b5246b46cd46cb8412081401f817485db207433c8d371a8e00a4176829b051e35046a186cb10864a6c69d93bd1aa91b2e9338d570d3e16e42fc85fd108a211c91588a90d961ca46a986bd23fa34f42d892ed2372352a176c2ed0d3e1a8c6ab92671a850bb601486790412081436882ed115234ec42391e1094e4a6c9ed85371aaa35041c1803f02f5207633c8209040a0a9440e86d105da22a4456884723c21ed440f8d371a7600a49ed84a72536350429b8d55007e0e1c0bd481d854a1a6c34e88490f62472c40e48498d461a8415282090416211c8f088430f7e1b4c45687b5103e34dc6a58d431a764f6c1228d41007e125c00c481f8046075c8fb9216903b354c6ba802327991efe351869f0d3a1a6c399896d0f7e472c6a947bfa5561efc8e58e5c8f7f1efc3b88e668f7f1a3c39f87711cca382c3dec6e524891ede0e691f68f67082410385a303711d2633c867b1c1e010c6f347398d3e1b4236dc25905c516de104820b25850b1639086cc801737140058dd88283012c0e2807a812f19fc397829b0d4213549b282548017106c21382e90db6002c04b8d3f028200dc6e582cb0b6d0a066e684d11bad050600d8d37006e00d40198d691ae635840a08d7125aa356c6b08d69083617cc21285fd1aee0e442bb881c828319f4397829b11124784454917d1ad6134435086ce812f025c6af40c1809e082c1038107061a358c14686af1211025e00586db0036106c21382e902220304140804f012e05046c98d9505de0c34700828d0d5e09bc48487fd09a647847178255008637c20a0c04f0e5e19d415384d90d424e9204bc04f091e0444165801b012a0b1404b8e2f008601046f88daf04760a6412a87ef0fe61fdc3cc87bd0f6a02fc0a0807a812f04442698096858b1cbc33a82a709b21a843db92ee8503006c8be8111059638fc39782a70e721ec43fe8819068a0bbc3a480411b5236546c692c9058a37f40e281d10d7a0a046dc879b877e388a3a4ce2709e630da39cc6750bfe08242fc85f30bfa082c42391e104aa4c0c8f78e2709e6137c25246fd8e5e375a371d36325dd16de2798c38868f1ac493f40c180164b5420d85f30efd025e279884880171b6c005800d0836109c17485ff0bf210842f984250bfa44ec37e83130f66030414c82a7054616dc04b8df51cae0d1c71245b7884a17f46b08d711ace0d1e34686b724ce1d2204bc5f30bfe1b6c2fc85fd2276109c21086fd06261ecc0608299054e0a8c1a383170036002c006841b05d204442db8dd7012e13cc9c88e26812f0b2c4f080971bd6389c3469384812f0b2c1038b51040a2b6c39281ff0cfa227445b88b90f7e212c40f8097095116de2db8e2f0cfa227427984d3116e212c25245b78d4e123c16586e30d6e16dc6f48e210d1a19f444e84f30ce622c449c87390f3516de35b84250bfa4a9493385b70d1a1d2633995010e9116de2fc84b50bfa16dc6f58db31bee13cc2c68c34868f002c00684250bfa010c6f883471bd103063d9842708421bf418985f30bf217fc2fe913b0db6002c00684251166030424e8ba505360a5c6a88d47068f1adc34592670ce645c43a440c1916634dc165841b084e0ba436d84210dfa0c5c6ee8725003607fc102820b040e352433e889d09e622dc45c8adb16a21efc425881f095203fc04bc60d01ba0bbc08480c1068e025c228842f04561f943e587b90a7a084a459c42708421bf418b88b31267047c6e848b38416081c21384210dfa03fc18b481d8a8a0d8c60847b3884e108437e831705de1b6c20d82e90416081c3d9881d003624cc39288b31a6e00dc01a8d691ae6358433e8345244e35b68f0881891671c941658345103222cc8f0889d04aa2e965d28043006e35025d2cd49006a37aa499cd751aa60b2c01b8ba51c651ece21384210dfa0c4c18b82ef0db6006c3d98d73126619fc91387f3103635b41a2872f0e4a395c6ba86b72722390c02793d709a649fc7194d6d884e1084a8283168f67109c21086fd06260c5c36d841b05d2082c10387b3103b042407f47b3807e082c10491ef05de006c1038d6d1c061c943d98df305960d1440c881d11661ed444e807b1b4e070c0e281d11b6e3884720c3bf251537ce6b484d31be51ece392820b041247bc03e87b10f66211c40d8345059635a46ad867d0d0235dca848d710d6e45c2701cd751c660b2c5d24d6d841608248f7804f1be635b449d8e429be724ec6b54d6d8e4a0b2c1a2881911662274713893b8d860e4a499c01b0bfe17e42f985fd1ae635846fa81110e4a24cc1a28819103a22cc3da889d1bd601046cf8bff00f6013c49d4bff8412081c0e181d1038a37a46d9890b877e06da37ec90b0dfa370249dc393260524ce34d86c30d6e37b46f8804f0cea13649d2492fa5c601f237ec6fd121624bca838299053609f435b8d50925f24bc4858ddd1ae61c9412a87f31036250c1058207020e3602497c6fd121637746b98d611a6e0a6420d842705d2082c1038df317391bf66af86db006e106c21382e91216377439286e31ae6082c103892f127619fc12a87f3116a206c44e86fd1ada250c4998d8a92870bd40868344927700dc5d28dea925f00dc49789431bd524be01b829b050624ec2798e2f125e37ea5d2c4f31749242e4858ddc925f1adc13e490b8416)))) (q (q (ReplayFast.packedGroup 6 0xbc449048f9840a23e41218d61017a249a140cd490836109c0148925006a0b8c45786df1b8a352c6af8dcb058e13343f9881b17460a048be86cb1bba360439489429a9700d46e04d498052249401a88af1b8a0a6c6e04925915e37141058209003224943308029051e0a6c152808f0b6e37046e18dc704ca0fd495b4925892e1b7c4928d478502372a6a0c4cf1c9d34f68d484a49a77133433d93649a7335c41638df0939b27346b44d379b820a5c6e34c4d8bfe17e42f985fd1ad60b1c9814c379bca0bc46c14bf98dca4ac25cfc2090416125401b80189033109c2108818939b0b1c6f5491f806a247a4a2c361173d24c66d681d71b4924b603e9241253916a602685a9253922e609189c6805300a4457c6df1bad21267028dfd108b141c6c24819862636523ddc01d004635a22e8c5410ba11cfe6e584d31b991a0e18f832d13cd195e010801d1ac103060279237247900a600584270412106c10580c100520bb48f782e317490bb68be82ed09be136436942ed9a9613446a440bf9a9a137c7144029818237140058427083600a4171865709c2137c26c80bf1ade35846b48d6b00421a449fb84ab0d96356c2b188451ab235dc02486830386071439f40bf8d3e377436582a70e521eec05f8def05da36423ddc7291bd60bb46c540bf8e521b2c153841b084a1a4494980410956158c1c880bf1b3e35ec176c2c7276e35b44a140bf884e10843658317022200741538205017e0b1c6c1809500920bd455f80bd189a1eec0a382ec8f7702f40a18945128e1e7a05fc7290222007415388190f7647842668d83012a012417a80bf125a24c45fc81430f3d2066088801d0f6220640a08943068a35f49d48e188d3f0a9c2ff85f90be617f49818e430cf64edc394869d2a19195e0148dc51a6e354c6a087290d3a19ec14d950d276d00a60608dc5084e0824210820b23de1a7c69b8d531a921ca434e84d109b6352c6a786cb1a720c5c014828f2702350a014c20b0412090c24b8019007e34ec04a91ef1a9200a433c848d0b42131c8ec91d71aae34f42bd86c300a204bc6a186cd074e195a34fc20b041247bc6e282a709be13647198e270e521a7c365c4270842082c103810723a60e4a34fce33084e108418b8d8b05ea2ef2176c7b100f503066e2820904160bb469f82a7117247bc060801d02221a7c42486cb009e01f43da88ad115d24be97285071b1522be6ee92e51b95212634f8d3f1b8a0a9c21384210416081c42491d70d860c4c452c10702451e6e024804b1b2247746be46cb82220074105820923de0a9c1038e431c4e4b9433c88a9115a211c3da84a723ee01f429b81c3009a012c3658dfd1b7236a40db81d10f351a7e17688b90d3e34fc6e280c10222007400582a722fa472c34d86bd1bfa0134484807d1b1a1ebc38f88a48da745f4713469f801634fc6e282ed11720304088801d041608248f782a7009e01f43da88ad0d3e49c433b8e350ee21b4c71c469f9a7e371417688b901820444153801d115d0306105820923de3714153800b0de235bc6b480230d3e35d48be892f018235ac350804f246e1eda34fcdc500161ca4497869e8183008c8be892f018235aa45ccdc51a7e0a9c00586f1084e106c17189cd0e5222e46b08d75004245f46b586a1009e24bc03e87af24561edc0608bdd9ad22e9634880808183013c15381ff00fa1ec406088471ab2140c9d148b99b8a27343948d3f054e2e9445c804f27a237025d2d17d1bb927366e28d3f054e2f7249cc563095524be08491a31089242e3d98db691730a9c2ff85f90be617f498193d1275601340248e431bfa48e46c648b79c4e22746f5469f854e22dc24b82090416090c34991ef003235a400d803f1ab61a7c90b814103861cfe3d98d5c8d3f1ec43da8847115a1a0497292b51aee35d434f86a30dca35e46b1873f248922de104820b1ad622c4350804f23de35a401188b3925e4ad2458cd611ad6227602793b49093468c6e289cd108b043c0888d58903f0164467481d8d72472a266c29b276d0bb66e2820904160bb42668d371a9247bc6a0829b276e4eac8f08d531152082c10491ef1a820a6c33d927122fa352a266c4cd1b951ce635d91ca899b3714153800b084e082420d8205041647bc17184cd1ac219ec0108739115222b48f087b504ae485c1ac81c3039a074c6ae8d5b008249ca39cc20b041247bc6b0867b23f649c46ba917d1ad5133634882a7103a1ce426646d38e661b4a40ec111041608248f78691054e20743da88ad23f602046fa481d803a082410391f700fa070c0eb81cd009a37a46d9890b1bc91ce633d93b723ca1ce2266c01d054e4edc9e893ab0fee013c02687b50e0613343728e4285db3714176800a8f7f1efc35e86b91c111efe73086c11c09133626686bb0d7e39823dbc04f09810bb617682a70f6e1ec43da8847115a1b4c3df921a8f6f0bb41538023103a19e440f884711524b9490d873924e21a6c3518845099a35ac7218e471bfa4bbc1e092dd1b1913362dc85f90bfa082c8dc84cd1c1216c47308d79279e4bbc6cc44cd899a472c6ba87b71b7921168e58e24903f0a9c01186791086129c94d85371b8e211408891f700fa070c40f804d040a381c9638da0903f207c422c2051ab635dc1c181770386078c03f804b1ab9207e1028207022247dc03e81c3039a) (ReplayFast.packedGroup 6 0x20c6ec86e50016018c03286a9008e00a402b80ed047635ac6fe8db9003a01f43d7871f26a622ec1778e031c8d08ee02b80290016011c354808300ca018c6ec86e501da00146af80dd00ae007403e87b10f5e1c7c9158db10d4213042478dd90dca1c1402b81ff1122162411d9353247e0bbc0c78e0327924a4c71b423b8e0a37643df91ca81db38fc6b88e011b760074357885300fa39643d78def1c0503066b88d5d1ac635e426c885281071aa407680831c7e363470880571ad637640f592ef0f5e1c7c9648dfd123e35ac6c68e43018207ae26f91e31c4d030639480570dc5020e6ec86a90016011c002802900ae08ec26c80830182007403e87af0f6a48ac45685031b0e07ac6cb9293125d07ae0348d7d0e0a07aa281c00b00d2376428381eb123e36f20f5c047112207ac13487bf000a376494991cb1c6507ae02b92fa81831a8426c80571bb207fc6ac8dcb0f621ebc423922b0982140c94987bb274635a2041c00b000a376404192930f75020e2108427062201c4005806f0d421364023802900ae37642ff85f90be617f4103807d0f5e1c7c91584c10af6195c6c38d85253a48fc8f383950dca06ec0418e031b31020e03e87af0e3e03040418d9103d6362232bc4d90d42002c023802900ae01f43d7922b098215ec38f8421084e0c44038806f1bb2081c28386571c3637e4372923f072a380c0dd8e1f0182020c70a81eb1c19195e02b92c90e3a212211dc00b008e001401480571bb2385c6b88d93003a22e403e87af0e3e08ec6dd80691c02192e357889a8477364c00586a900e205fc03785071cae1af40c6d1cb1bb103b6354800b008e00a402b8dd9084e108410392470cae1a7c03e87b10f5e478491588b1091e1c6c177831104ea0c5c03480ed1c2e37c46b88d931b7608ec9eb82c7012a1e7c3258b3b031a1302076c48f0052002c02380570cae01f43d787c12456491c35084c1124e360c6b08db3012a03b40c6819112461e62493c0290016011c02b807d0f5e48ac35084c1091e1f043d8823b124e361c6b28db5012a1e7c0c680ec924f19ec02b86a11bb207fc9e88d591be62f72458ce3f1c2231344448dec8d3f491c00580051aae22e471f8d6b09be389c5d2869e8e37491c354800b000a015c6ec82070e36273445888b9189a36344938b9c9173136426992931c5d22c602b80290d521c6c2ff85f900e217cc2fe88b911622e8c98148b18052002c023865700fa1ec48f089cd11621c3419188891cad22c6923800b008e00a410388b127a20b1c4938d9297472e8c6c149cd9c22361c2838e1a8e37491c6ec86e50e36196c04046a9801601b469b842100ce109c1888047000a015c6ec85d125261aa47008de51bf2358c4e68dfa8d53002c02386a91c36395c6fa8d751c66273626f93d08d53195c923800b008e00a435488010f6a01f46fb82fb173a38c44e684df1a7138c670b84df1c1d1aa6354929d04de38b617d8d869c13380470292e51bf537de6c984df1b15372e9778d5e9a6f372c70b8d650016019c6c3806d1bf2011c02b8df7271634dc70d4df789be478c7074dcb80161084033842700da0c44014807100ae34dc70c88b89a6f10840058067084e01b41888dd90ba31b9435d871a80af376436f80571a8217441d3800b00da2e7e36f80570ba20e9c0058d4100ca2e7c1538d931c7e141c48f8e56973f1b7c02b8d410ba20e9c00580651c22361c2838e1b123f1af48e545d18ba2385c1508de68ba30a9c14c8df080af015c69f43a780760e9a2dbd5071bf2379c1438d44884b069c0fc43a78d260b841314057874e370c02f80571b8a002c48f8d36874f015c6e3828b1b89015e2fc85fd1bee070c0f681f303ce0e9c212824524ce2e7c2d885b7236e24846d88dcd1baa36746e58de100ae17422dbc687270510961d38df71a92109404385b7253d1096704808c874f37dc0f381f300b6017c0308d490bf217f42d784270842109434390570dc20c6c1ec8e2d1b8638c46c68e471c8638f417d83a70b0a3162718cddd0a0e36446cc8583074e1c5462c4e2d9afa36e42838dbc9c4b00c4047491f85c2247a705c0051c1300c4005491d8412082c48e4e07883617cc381868f0ef537de6fb8dd09c071ae438d4df781220484005805f0dbe35226f7c2ef1bdd37ce027802300fa1ec43d78503108e48ac9ce87b69bdf1c7c1374de98d2a24e26dfc03d24b136be213841b040a082c06980d700760b926d6c12100620232465c2090416091403680188ca31a1401788cb244d09b6143807c831708f43e0871f04de09b4076865103161e626d2c5b723ad368600281069b3f019408348b3817e22cc7144d9594421e445074d6f9c26393494e8dfe9adb457423b4d579c2e13647084d5589be13847164d5380da4e026a7c83b08e53536406883c9a97450c4da4d499b8a375c1478dc29a8335046fc82a71c01350614682951c2d22c64588d709a7b13341a2cd6d06892e8e2838df4924f03ac59d47fb85e61fec94e428185961cbc1a24029801637146af810d0222360402d8d3e8017002c01488f90501249601786851a7a4f6a490c9251242134426d8e3c924b389c71784d51c5924866a08e3e923b1984331801891f31a4401b84ae85031b7c6e880291b8a109c20d82810486091417192a1123a23e41638e31048a358c21094fd1ab2)) (q (ReplayFast.packedGroup 6 0x1400d803900760bb46d38deb1c661b2c18b867b1b16012408782f5157e012c03d85a90f621ebc6fd91e10f9e1b0c8db91b504ae47742bd8395028606546db404b838607144854047892e015c6ec82050416232c92c80d91bf6047415f82e10d46362c6f5889b004245b4444401f848600ec00c40019bae00746ec80010046008418580ec8003007c00e8dd90002011c0258083008e125c25a88cb007a1b4a025c01d003e0004023849700ae012c465803d007200ec7078e330e520504084810f2346362a025c01d003e000402380571bb20c2c7078dfb03d601347078d8b021e01f47078e190475011e6ec80a900ae07fc102820b000a011c036806701b249641708109252637ac03e8dfb05ee362a000c01f003a015c6ec8427040a1084105849d0002012c002804700ce0c442e8925901b2042415f82e100fa19446f38c370475012e000801f003a37640258083810637fc02684a48107109c21085d101060c42252c6a300ae376421384210ba22424188404b800219e424e801f003a015c21384210626012c6fc8e1b0d9638b45d9404b83d63864025804904760b06087807c84771ebc3da871f115a4d4c704404b9b0a012c02688ce83d701c406e91a30096042408e869d0e5237fc02688b28003007c24b801d00da232c01c80010212371408781eb234635ea0f5c18f0212125c465803b0d8601b433c8057021e012c11d869d0e5222a445692eb23c21ed42a081eb00fe468c3cd418f80da45f2000c057003e125c465801d007200ec33c800100da45f403684270842063c18b8d52831f037402592e5031d08ee02592e51b89012e2ff85f90be617f48f380831c9900060028207115222b442391e10f6a129c03e80010096070c0f58d9b1c821ecc49841eb83d62ffa0a0c2071bd6369c33d8e330d3a1b3c45488ad23c21ed490e8001028238840e18e411b6d07ae0a5825681db0e9c6f5401f803a376400f86e501da07ac00d802300423764102820b01b20b8425241eb840a082c11d81eb0212034a0f5c23b0582015c027807d0f6247844238dd90152081410580d9057e0b8444481eb094b4a4c6f542c180ae3764102820b1c76496408e80d91b1a0afc17080491bda01f43f8888884773764372823b007600e40028057057e032c16091e111123702160c2c10412081c3d8885100fa01fc08781c31b9a1a84260857b234606e46bd81c51af90b061058207009e01340248dfd1b1a0c3407e423b807600e401e80a900ae081410380d7021208ec3d8807d0002013c026804b0386389c6d48ded1bfa36e433c82c11c82388a11dc0571bb2478411d8da71bd619ec12b870306c61a3c71a423b908e37640f58da90d023914347870283d7015c0ff804f0d4201f43d7922b0e361302076c0571bb208141058e11009e07ac076807d0f62211c8f0823b01b200f401c8e0f1b461a0470e87711c0d08ee02b8dd9057e0b844448de681db081410580ec83d7013c102820b021207ac00d80d283d70424102820b01a6042435080a900ae07fc102803d00761d247078de701ae0afc44487ef0fee48ac42584c1094a139c9d1401f803a007c08481eb1c22386c027925900361a84054805703fe081401e803b1c1e379c06b82bf11121fbc3fb922b109608ea0f5c1090bfe17e42f985fd021e07ac28191e724b200148d145038d42015c10287290a06496406b801b007a00ec15f8deb0cf6544a281c6a1009e02a402b81ff00464b9445488a7108e48ac11dc4c10a024e8a0f5c057040a390c92c8dbf01ae006c01d8e27057e37b497291e51111007e00e805704120814103801f048a07ac34f823b1c861a74394850325ca19e445488ad108e1ed4253807d000214dc023804b038636e40db83bf1c46074490a8da88a07015c6ec82090416389c24a803d0032195c02393b28477015c6ec82050416013c350807d0f621ebc3da884723c248ac45684c104761b8c2818889057e036238dc6790d521292371c0a903fe00f401d8e331bea19e49c986a989ce4e7211dc0571bb21ca428392e5113a08ec01e803b116d08ee102820b0476034c06c811d05c23eda34fc24500ae376410482050416006c01180210a061ca432b85070476019400c8495018222da32bc5ff040a17e42f985fd041603049814503840a082c0608df48477081410580c11b0507ae00f801d03d62732076c01b01d907ae032818f9c26020e08e91a2803f007421384210626007c7088e1b0a0e020c6c340ed8042379c060c2e101b1020e1038e13023a040a00fc01f003a37740268057040a082c394929d0ff6200415f87b500fa006c06c401f803a015c6ec8205041637e46fe8e050e5222746f282e10076036200ec0571bb2002c0148005008e1aa4041806501da07ac00f8df91ac6007403e87b5115a4a4c704401f80ae002c041806501da376435481eb0476018c02380290d46063c3dd801d003e35946b58d5d018235d46ad881f11ae19dc6b392511aed063e351800b008e001401480571bb201f43d787b50e3e22b49a9818f05e61c3494992b51c1d063e005804700ae1a8c014807d0f5e1c7c138922b0f62018c06e80051bb207fc7218dbd091e13042c4818f25264f24719423b8016011c0148e171ae2380472b801d125907ae005800503d503b6354800b000a376407681eb8d3e22e40f58e3e81db) (q (ReplayFast.packedGroup 6 0x4e00983db08a6335a009ce33002605a4229813f166e10bc23c87db166e34ac3068212802738c470284431c620d341c687570ea6004c0848d829c6b1e5c7fb4e338f1e34d2718c4531bde335e59b8d21085e335a717c169071d0bae21f82eb071138b61fa84249c53358407093e08e931d246a694be9c4f37642534e23a55e129a710c0b51dc5335e97b84a68e871d0c6954c7f98fe09ac66b4d379a6e045270fc0b7228d004e103819f0a0611a421483d30d820adc009827c9c3b10bc2534e1b8c1a085270bcb37094e348270acbbb01be2d1a709c4511ac134e669c88e09c2347242d94e0fa2ae08a2706c79b27e208a2705c7cb066e382641d8478849309246d94e07a93647441154e059b8a0c1a463c19d118d380e02d808c972f2e5c6444e01865637ea6ffc19728a537f60fe81f900ba02326fdc1031e1d37e62ea8529250137de104834f22f536e607d8db89beb3caca5190609be7037c22d822a9be320343ef4def97ea0f8c6724deda2c6026c6bc4deb9a6216fc6954de782b205ac00c4de599ca0f945514ddd90c250c26ecc7db08f1372e8ae84789b8306c411a4b9781be2e5a6dfc2af085136f62118419084e368a6ddc42308320e2a6dcc0f9003136de0aa80189b6b0e2c1c6803f04c536ce1a7801884b7096c1724dad84d63c9a6d4d21108b6522a6d3c3a70721364e1898d93062d369680e8fb705123f2a6d1d18b268210a26cdc0e116e1366619583371809365e6c78c8a9b27019495b4d91844211f401c876e9b1f09ac1938fc29b1b48647ed4d8b86a210a26c4c0df0455361e17583909b0b10a48c582b70ce5360e0818d829ab710fc6ad4d839e1e360607180e116b935f65fa8d7b80e62a8a6bcc23522c6018c0804d77807a12c26bac017037935c619e832b177535be28b90249ad739f46b38fc29ad3145c7ed4d6780be09e26b2c2b3087e00048bf82e29ac7104417e4d6181c208aa6afc343066e31126aec25905cd356e1728d5986e210a26abc16f0445355619e834317e51e7e30c879e9a73210423b4d3781ba458a626c469085130de15b86ee97ff1fb428548b1888222c25eec19104512ece1f7847a85d7108c1754ba388ae50fa59dc45d29252a3e14c93d690931e3442443b189a20ec2025c4dd0095273610294fa92730a6c9e849318d2a12aa497c45d28d1020e0418e48925b14a4a5c4927886650ea491c1372659242e0299326921310d43e748d788b25072465c0611b5922e60179392916f01649ec44e980ba13a2459c44527f522c630c8e5e915f1a34132489d851e4b222d0c4970b41226e2329242894b10ec10f43798d261292176c37905d9224621e949690a7186ca634849a8da2116900862c90331194a7047f18c0e18b23e7c60f29fd1f0630792f729fd1efe30f85d90c851eee30784770fb653fa3d9d1e306160b8a3d8c22129ea03523cfc47d0442026c8df416d82da088a3cdc45f0f091e6622181690eb20e323a4c42d066e11ca3a1c60d299d1cfe8ad915504520e7c3c244a78c1e129a38dc7910c551b8e222945c8da7061489f46a98c1218aa353d20b04511a7e1f1847a8d0f08ac9ef81168d03110410f4657830e08a2328c78d0c5a4814449870522b6192406e822a8bff18ac2f5d2010f0916a62dd91808a17139c30585ea8a07067c23483ce89830c4c18b809b2821129e05b8214894b00ec17082668763008c33c91490d4219e493880231152229c423922b094e16fc3db43af8762102c1d742f78a16089a176c1330e85095e026935284771a4c16f826283ff211c8f0930883d700bc34284a6831b017409881e10379050673782831cd903b67928f27050e39c2060c18703122dd200fc2090416007a05fc6911271007603181068003007400080611c16369203dc1851b6100060008d3f00f63742041ce3b09a238a203dce0b115e1b7c6ec8427084223e403d800b00be016c18880bf0106371205fc05b1b01020e02f8d4726d2370a03dc12124b100760008d3e803700bc34292268003376400d801d00024a4c39f40019bb2011c000401d9bb2000434393851b9a00746ec801b0042008c102820b25261eec0608dea803b013c00d80571bb20814105807b010600749499259023a036408482bf05c22e8c3288d8b0a0e38ca00ec08300f6371400d8057003a02fc6c785071c9902fe6ec83a7048a02a4104820b040e019492b801902121254027805700fa1ebc91587b1108e07fc7268e291f6e1a9c9c986850d52130200ec04f084e10841038313017e040c084807d0f5e1c7c00e40bf9b1e02fc6ff40838002415c6ec4013802a004a03dcdd90002415c0278057005201f43d7871f1b8a1a1c03d9383096a212470c93d880f7013c014807d0f5e1c7c0058065003b377494e8dc2803737140028001084e108400d86b7003a01ec18b827c80f70014005807b040e495a03dc11d1ba10076000801b0d6e063200dc01b003a37640009057000a37f470288191089006e00e8dd90002015c03d808320ae09a400d80051032363c05fc04d04d2043c03e87af0e3e35ba041c00500161a1c041407b800a002c01e868700f6020e94f86650e06032c28a407b9c52134c71d404b83a62a3a016c6850059011e35a929e803b00148ef800180e2015c6ec8427040a108400e8001061638c46eb84d909be02fc6aa8e27008e) (ReplayFast.packedGroup 6 0x11fc52c80711ad635e47238f071cdd29665fa8b9714c91d0e00983f90886015c60286ab1ae2322c3a18f2b14b2388482b4f2b99161d0c08484871cfa3b8c2328ab701be3cac787474382123f942438e7d08ca1d0c52c4d719ae2214a82bca2f00e62b32591cb23188d3c960098f2508013f968a48031001e034252cca5900e62eaa53eca7d00e62f32591c0b516453c9600983f918fd399629886009cab10b423c4301856211741808b989c1b1f9c3ea81da9c0b1d8446b85bf0a3e06242c9401380ae004c3c58c8b29be311a6c4c45f22b645547064d8387121a5c1c640138126381400980571b12360c7ea4e058126341a6ccc45d01c6143638a84e70a1931361a68c4c9b13366472a8c6890270ac4702430181be0c044098d888d4f16fc3534db587161a4c6da4e5b8fce1f540ec4e5586560c846154e499be20b520dbc063036d38e602d80889c6338cc68343019a6a117438583009c3711948b14e158c4206cc11c4e058e1a36a23a1c45d17322cdc70287d90e8538168ad8d889bf71b043b54df588ca46326f2c29f20cd371e8a383d2956f2d4c05a8ab69b371f7c6cbc80d05a5363e7928e7f1f8a0a547f94c05980a0c841938baa980b2eec1998c049ae30e0ca584d5b8fb611da661d14502311f4e3e981de854710bc70d40579986356c15180571b1e1bc400093349aab35546b84d8f99860acc6ad82a300ae096c23384009ae32f541a08d0499870a8c02b8cc329620e0c678c79710a5330e02b879700ae356c1a88cc31c663fa2661c10917aa2a2458b8cf100e602dc73e8ee3229200c47244b7d9bca39545ea43718c1a10bc0a482128547015c084837116fa356c6c78cc3060e38146e38d3f0546360c5ea4cc382120dc45be8d5b1b1e015c6b88bd5151244ec6614d8f8566366c6bdc05b00be0c425bec371083a11ac2338d5b16fa35c66f28d551fa92df602b810917aa2a246618e3916f9356e02b8c7f8026341a5aec1a328e50dc602b835106e245fc7ea80131b050dde211837705c90dc602b83511faa0dc42a2cd831a0d0dc602b83511faa0dc42348109002631a45be80df1bf50dc61b880131bc90dc61a88bd518d2330c8c08d8e86a335c45ea832718d1028621f838705c2088a02bcbf51b2e028423182b304b61bfc38086f107e6015c8bd837106a215149119221245115166cb80a108c60acc12d86f100ae35941f983f902120c4c324905700ca45246bd425b887e356c17285f307021dfa050cbf51b2e0fcc1fc825b172e39c46cb85451b8a096c1f983f9087e29945ae80a10ee20dc40198e311cb92e5e73894a304f201a41188e1496bb365c738825b07e60fe453280a104b200c41734a659cfa464c0398a648143365c1fc810926ae3994050454584b6396a1b8c43f06e22d7212dcd9707e610fc20f846508fe1aac6fa8e711fd247dc12d945729464e0c7f18f0f1fbe1c9c5cb425b9ce23f5c7e18c7f1fca151412d9228a3ef12c49d3803d05c53f967388fe31fae151491486e10f023f9a2a2c38106fe3f942a28f469b2f463c6cb51ef8cd219bc38b505785661adc12d8d929cbb10fc12c8e5c84b710fc911905704b5399e23284849cab399c6724d97887e39546cb4df5887e1d5c38087789b2f365c8a980930f16391a6cbcbf5072a365c134827b2946359c35b8e711be9479e05b82109ce30c9c7384e3980e606141f38f871c7239fa8f2c5f7018e029a6cbcd9717e93c1e1358c8a8d4f147c3534e0f88be383ca4d4d7b9af639f4744917b05360dc473c4d9b887e45247834ce396e2338c6cd9158a36f1164a3e509f89a23ac2722c45f1c893c1e36d80889c770d341e74e1599ca2a8c6c08b99030a3c1a5aec2db0851028605083f307f2427c5ae91ad1c76016c7878e1501be363c5b8509f80ba018c8f340a1887e0fcc1fc810923de46dc84f82e305ce02848f28b5d9776316c5328b5d191206141a08f84a3cb46b48e28f0f20ae48a470a509f8212427c8a491e51776316c5328b5d00e6061473b51b787f20fcc8f7810904b202248db8e3ba32646b45268bcd1c762d1a8f7c109251606dc044801701fa479e8db91e5a32646b470a8f0ea327363c193919314f9474e04491490066086a8e8d15511ad47167e18f0f05f63f8a8dbcbbb14ca01cc73e8e71868232226facd811ce237d41548f32a36b01740db51ad864e2fd28d4c42305c54606134827b1ad61adc1548fdea2ff10fc2408d06a29300c40454d799cca4d5c02e8007001235e40de51478d82019413e513b80e60f9c73f4f2b80b6022400380fc9c8f391c62d4f2788be235c0c88e0e9c8f338c5b8829d88b6391a148cf27053a0a447d64f279cf60a1473c4f259e4a0a4c1488e889e4b3f3c1548e7a9cdf2eec5f98bcd168e11547234e6da05240ac39090269af318846bc4e6787ce2a8a732c2311cc3016c97f4e39887e017404482591c71397e02e81bc9cbb00c41714e5b887e121a722c2b30622466406e87051c8a08aa72cc0090379395e13b83129cab11942404e4f80be4d12726c05f256d392600780d29c8f1c2c6c48e45a2ae526a721d28b26ad3906235917a9c7f16fc8c04d578c32355a71ec4011fed38ee0c28f849c7300cc1c44e3780e639fa718c4230721360e55183ef17e9004ea6180131abe2cdc009810901ae450c77140139aaa004a66bc71d1fc5))))) (q (q (q (ReplayFast.packedGroup 6 0x271a930c33706560cf45ce4d75801e35d2926c327063a2772703d15522b60acc2338e06a48f18644595215802200140bd51cf92121f6c72a4d9b817a1bdc6cd89088f9f02f437b87ce9e570c747954f2585d200fca234d63a4261fa4408870b065209ac6b18f24a2cf0cd4385949e9e570ac417e4f2588be061479292129e0f1f644934dc186964cb26c0d27927e6086a1d9c42907660c42496c619125935f630c82209aab018c0dc4ce3819e057c10d4b979dc639f40858f0e96574dd413286930ef12c8e0038b96930b001c00280fe904b0a147db480786ae10a2400c4511c510eb622b83ac8f8f038c99343ab88b21d84783926107551d2621987488f5752c40a9934129c91d2630694128e3309e46b3806903e91b1e45088d685ff459c17f436f87ee024a1b3c19124710c0e3108dc085a3061492340578026015c65b416d87d2341a02bc0571aaa341c2158f2a815b186422280cf02d9015e056944505a2015c9ab42d19a6a0b44718430188b23c1a168c0ad05a22fd4a2280ad28fe1bfc42983410026322c38594f51fc64dd492687190d6248a2168c0ad08722fd41a08b371a4210cc25380b70fbe1f2408a933b288a3602156c14716550aae8e79426815b1d240568fe881f7119c18140b3a80652243bc40ad80262c8c65b947f0de2004c42994030e96186c718843b17ea08143a48d35188e10c4126830108c602b4672834b07be0d9c412880d05a60b4405482af19c6088a056c43b072a4f94177824d0862261c4c2843b0026042455192151afa1eac07d80a9016602b45cc822308be04fc1b787c7104a060c0c088070f460aac15688010d8e09ca180cc470e92322c98483009cb702a48d040fb887603ec73c4e1788b206143e3ce5b04511eae3e382d3101e1eaca7547c78e5a0ab43e394ea9b2f09347d74b23802632dc3a48bf51a6a2cdc5918c470866093470b8d210fbe1bdc6cb53578e3a322485952ff8f1e4bfa9a9c03f05c54d06a7a8db8a67b4684a7a87b10ede53c299ace9b1d3a135474b532d856210c43d053278e2a509a987d4b129ea05e21aec80b0f420d74168530988764cea711ce231ac14c0e2238428a5ff0d0c7f452fb8e4e3f7a97bcfe11fc61c847ef52f5802e004408043658866051c1b28926a5df00e40b952ed8e8e14c41ab52eb8f16511269cc4531a71498e22c8f070ec2062493152e3a9c21db296ac42f25930d0c8a852c7802e002406952c3a2b645547034e27885e389a95ac5d50ae52cae0a58b2aa5630fac6ad892699131c543848c88a55700c406952a1831248e26dfcdbf105d4a6e1a983d2a517119421c8486916f123c45b527fa2b645548a2949b01ba49fa940c5171dd149fe382831aa4cf035c77152598c1e50c2928c41707a538562348e148f9f52046f887ce916f016497a88b6a48f115c413915b075208b413480dd062148fe01c930ea47b067c968523988b21d8493188d69b8f0f846724503a9ca067c6e38502a46f0b8c910c693242d486e13a8310a4330d4c2144805807622ba3e3c8050f8d485e01a82648607456c8aa8d890846381a17fc303081a0bfa90accb707da2a8a905c4330c1a053c10951ad889a11da703c45f1c0d44ee019817297bb115c5ee4fe588b2513a795cd3522a2341a738c13706ad390e3e582129c43010c9ae43658fba208c1b243ad83220eb4a2d82288907118c2414ce385da10a255bc0090022022252cc2e905ca0dce01d937480af46b47388bba8027042402b801308860dcc1a6846714b2081430d8ce2947700ec01c838886e72964a61837316fa2ada1b9ca592962186c0098a3b08d6081c221805702120dcc7104a65888635c42424a5994b2015c3a48a649c43004c2218a3b08d61202615cce5180b1d846984ab78f2e35c47188ff69477301451d80571856100489d4a3b980a015c51d91a11e561d247718c47156e388405a8bf51c8628ba51dc01308c6110c02b81091e5628ec102861b29620dce1b98ce3885231fe15c87b09477015c3a480a9180a04247f28a3b1cf9301663f80570026118ca5287490f16530c6718b99164630128fdc453289d396621682d094fb460472c80d4947729f46028a3b00e62d1a8e9c00502e936d62218db50efd464e18b831300ca495a8c0c00f000a03521d1c3a30fb11cfe22c873f0fb145fe22f8228a2f7110c3ac86170efd451e22f873ea28b117c1154f8588d6121a07dc46b23a603ec02e82309b07360c01a83889c4329f473e810916163f947104e43821206140398f851c8639f289dcb7d1fa93cae0098d5f886e493a615cd5f1e5630aa82bc70501ba0c52795c33317a934e669c8786848f091c12283129e4b516c1d4453ba936117c29d4d838712360c1314f078ec21e22737c30524d5301607093e118090e8e8aa83a30e0a526a1d1c4570406456c8aa822b0746037441782af062d37ee6fd83149c8f06bc0d48018988b1d0c0348310980b115c6b043a388b21e6c1d182288e931d245d5833b17e51d26199834118891d0e18b83110d7a4ada009c05700260f6c6028743069a0fcc6e284431c8e186ca5891a1070602a43bf86f1267a10a422587489c8f015c6028a5914c91d266838c8b0e92311a6bcc007011535ae7448e7b051239e25cbc005020129965918ee294b3015c08480d68e873c9402b8013180a04241fc87430f16) (ReplayFast.packedGroup 6 0x16ba84ac96d0dbb55f4ac884d5099e19a433084950dba3ffa829c46527813bd684a9053059a3bd2ac9c41f05c548ce2319232ab231254ac884971ff15646abe84cf09b6125cab2900eab1f11c47ec558d9fd611c47eb558b8c2a190aaa0c67f2a81562684984db2101561e164801aab0b0c34080558388d65382ac0c5ed08f955feabf9090aafb125cabe900caaff42842689084aafb19a433086dd092a55ee81384d11ff94be684284d32121438e97c8548a19b438c26b84e109ba4332754c4cf09aa3aa275ac4db1d6955e67fe900d09a63a1a735c4571cd555de2359162aaeb1c2481055738c761802ab2c6692ac9427e26f909eaae3133c758556f868611eaab6c23f04821e82ab5c0e1228955a62358234aacf114c23b55658cc21b62982c6310c6e460a1dcc3b92609558e37286e9062d2f0e32d86650e052b060a581471591290e5e18ac10292290a96fc05f25bd4ca638f922b265209c2ab0c67b0d9d557e7dc8fdd05323a1aa7dc43b2849533ea7d94cea8371d64a0d52e399924b8aaacc03722dd555eaab901aa00b55645a54f579eae3e242c290169eaf160c2c08f948a7f40147a5853f1ead40162a18541200955762b894590ae5556e8138fdd054a3fc2aa8c29b2aa155663648b9aaaaf407426a900aaaab18443205553887a1202aa8d54f053e41eaaa7d0c1052e426aaa6cbf51a6a1b2468a554b8652467aa90c6132a4155260f9808ea70f0bcc12b524b851a044402693872495551e28f88870a954ebe1ca857b031914062808832a74b002400283bf03794a3e01a928ea72b00fc9ca48b7812a08f4178828b116d4ace33c84df256537b66f693a48ff71c943fd459f8b3e3f12638c70918e119d626f93ae858b19d4162554599ce0f9468455438cb61da28b6c6af0506242c8b6801aaa4310f4a9055418592489aa9fc80311394ece02f93b2aa7b18dc2ce553b8d2a4582a9cc79128e154de33c84d124e13eb621d821a852b35ac15082951f5954d63859204aa671144907481381d6204a3a7c61f08ca08d21b9c38106e5193e327874e84db0084136524b809a0a3403e4fc58d5e492a7d8cfb11f8a0a1c73f4dd99bb24502422c84528e154c674a84cf1d2d54be3c6862d24021e6aa96c43b1af954ae30e9442aa53017c13e51d38022474aa93c87b0c511de621e8778aa4b4be4314430388ca0c0aa91c18508ae0b5aa90c7950ef5458630885d322c1547e49392af0cad4a861a592a0aa3b0ce472a541b869a0fd4a0d551b88724d3aa8cc609136911d619c8474aa2f0f7423a55138d6a1312a88d2010c5d543e0758cd8906b0ac441a892eaa1710cc109550188ba17faa7dd4fb09be136484053bf84f609e432d93bea47b0fdc91e51e78c1e479a719c7911c651b2e9e586caa9ef10ec7334dff82ae37faa20c45d28811efe30887bea90b10cca7b4651884e0004378841b05d1026602c80988983117c3284247848e13020c5c05103152c3622c8b0c89f7117c27d5203886252123cec0630f39428e22c8c52a0ef10bca804f4388ba2432798d2030c553ca683b8f291e860bcc7985077a0ee428c8325509886a0852a82c41507a5540e007800501b154066ad8214a6d705549b550639d320a1c8314edb88a2195a068c00f000a0342735d3ab0c5939a644a862c972f2e5c7348e6b02223b6a9e8d3d11e2d53fe80e8fdb054e3a12a7dd08709a6424a021c04309593b1e8718ec6a8bb10bc9074ec79d4e517476354cf9d3a3a542688e96a98f196c8dc54bf8bf617c42b954b988861dfa2f5c5eb0c59529620e84150715527e31784ff08f5525e2798ee8a92704d40ba548b85060a6474954898c361dfaa40c4532409355e2208d56a8fb39f47ef82951f85435e26f90d6989b081c62647bb886a1eeaa39cde708f951a6054945b885e0852871d45b21c6134c882545d89a23acaa2dc4d909be432aa1fc6070c0a33b2a1dc6070c0a31d29b5c53126d52b4ea1d8ad906562b4aa1dc33706422ba2509c6070c0a284aa11d1e30956482434a838ea83b186c6c854138ec2340aa08d15d1ca9500e217842d15c92a1e5438a850b8633da543c5c90b762a1a9fdc8d7197d361e30486070c0a2c7a021c0431b0d4fc65c885bb17290dde21f8376869f0d3c0e047c1886a0cc43e053a5a74a3f6a9efc45b05ad4f6605b8aa8a6d70d3c9b553d788a211e29c5c37f27154f467ed810f1d0903f6003800501f94d0e9a189a08abf157ca114d85887e36129e7ccf5185e242458d4db7807236da9e6c7cb121143e687c911b09b23afa6bbc6911aed4f260198390a6c72e049b18b4a9cd3043c0868e68a76f002c300410b9e2e3ba40858e84a76b01849d9c03501194eae3f1822885af0b5c1144d59817202d4558437b86f635626c3c43f007a01046c353a993ae2a842dd8a9ca74b3ba40888e84a747108c20c8390a6af4d5c681539d8cce14d29c9c34f02aa04f2926c06300ca38ea341c68324994e2e8f183810ae936ce8c58db308514d760308128a4c30bd41788fd0a49b4984926935d174149865fe8bb1066627aa83bc2f505e241da341d2610d05428e17d90a2a71328fc2e48b90a70311449b4c62d0fc608aa9b2c09b006203529b1c3e316e94d8622d94d0a6bb0c7419089caa6af16ec67e53418bde04f2993c45129a1275e2e185c91a4d1a0e34189d70662)) (q (ReplayFast.packedGroup 6 0x575444d4e0b885e02d4705950890e31e44334454b8a9621c432b55d98f22576272dce5b29dd473615991ccabc70acc8dd91cd862246248e682e2ab3710bcacd86dcabc3456c89f55df8c3e490c00682349c1b11447068228abbb110c3bd55dba2b64842aecc4530bfd1a9e0c386a690e321c43f342df85b60b7c21455d7851a4a72ac2c0652b09575604d8039001957068b195b7882a0882ad5c6130c3e112423e93e929ea490c11a809b001905f635c877d0dca05f2160c0490581565603391d8aacf181431555658a3e164217bc0e109ce0bda8d2c61d23494eae9d586288edf04743b75561807a35dc258954f8d2a1dfaa9ac6e722cb027c275400d801a4592181c00d060551ce00694729b0b00346c24249801a09226d9c00d1b6536de0068db69bcf00346f34e47801a391a463c00d118d1eae00687aa9b7300346dc4da3801a368a6dec00d1b791e7e006879e848f003412347bd801a1ef2371c00d0dc506c600681b0a37b00348de54ed801a53b28dfc00d237d4f1600693c4a8cf0034a33479d801a1e72929c00d24a54916006924482fb00340be4673801a19ca00cc00d003154568eb949f8cca13aa978c11f1c05193e33b864f25e1522ea458e83099e3a02a45c4dd09ae3fe2a3ec12701150f4e01b84ac83ff4d141e98278826304c40f0803303fd51ae42091ad87ba46b2a05d4050b5d2be66088af9017a32929fac6b71c9909b6026826ca71b1a84ab0467d8e5e19f401782c92a294cc638a8709190931c638a8c70a60b04848a45291821a2fb2944c03300ba07840455261826a461420a847ca4a310bc30494d50429486e1f595c2a3df14a42e9856e9e9305241084d3d8686483a51dc00d08ce0acc1a683071bee082c3288a3b0032493490d4bed85360b1c69e4be7849a0b4a5f2c00d01924a42560cf871cfe07147a44a8994a22f241f58bd894872b045214a4994922a245f385c317c92a262e485bf17d929265248a4d0b76292a543ca871511473600686930f79007e006801f00154716004928899ff1e4467a4cf983fa0ed40fb4a8999f233fc2df8a88a33f2b8437b8b349cf751f473d8e89051a3f3a73dc2a7051e39ea23dc3e9066211ea8abd44122ae48428ccc3f526e5460e1ed80faa12b0cf423d507d8b1a40326f2c42b28d5263e19b8e54931311a40cf83f5271925b607b94e490bf21c442f45018a3e1814313889322aa21d43c287830b1e103c28049638686527a4a5c7970d5524a6304871b09fe1b7248bc8950c5524369988894920703dc23591ba8cd310ac1f584768cc311aca054497a40224ba24ac6212aed00364b6800d1312425433486610dae125c24a95c11a8e4c12006c00d0c4a258c4b6800d0f2e565236ec42f2acd19c606e8de4801b24a4481867113121b74316889310ca45544c7800d23de252c48b892f121a19247a1c0dd2305252e49489030ce2262436e862d1126263c4a589030ce226244c784c10019252e8aa87091e85240e83e800d0ce2262430186090c0e22cc48149298ce224a44c446dda0fa0034945878b0ce226248cc95ab0c5a224c8aa94410dba252a8ccc00d286641f28c1c709284d41f64c7867123de145caba506b865e11748cf50618f1a41824b4c46112d1418622e9534a08f118c8cc4de5a4c247124bdc0cd05c525ce0c28e6a92d30fcc9c6496788be195a006c00d0ce2144a343c07306661a1a49fd047127e0a5c14d828320d524fe83082851bc920d622e8834926f4b0c8e649298f1a263a36ec46523de19a407b831726420c5420c91fd090119be3c5886a84cf118400ad251269d0036337956523de1bc449b95b70dba099c3308015001a098c7db808f03e641f4aa7909d1251099e8f7911f092a4364133909a926f24dc4b386f712d1099e3788661001a1c944b98969127e127c164897b1f6e45ec133507d85921cbc49f466f8cde198438191ef224a1c244c7495b88ba1c5407194368ce31e5430991830c3a41f49fa86690ce21da44ad9022a307191483ec8910de24254318918293074b2c049495b92b61d844c150639f6e522c8315061a0c20a2483e427f887209fa7a1d49b1e861e1aae9c3f7231d52063c89480aba3426c84184d1211d4d2e21b934aab97116490249638f22258a75eceaf2b963af2ae7c3f91ccd55de07b9576ab9b1144a8e51838002460aae5c4d11da95726429856729611bf600086fd1b89571e2eb93e50ed9525e7fd9497203d571620c924e84ff48cc13f918e8f9f10d43e755ad8c1256b2ae1cedb22ba24f2ae0c497092a56fe7fd900b09a24072adec609085e54caacac4952b2a4022adbc497092a56dca6584d12b77136475255b9867a1a1aadbc497092a432484f90faab6b12dc28455b38b861f8c76d55b186623952ad7c4ff08ed4f369e68894aaa3111c3be554faaa2553a468c60911a156b6314887b29091f8e3f18628aa1f4844273950eab57182430389029b530ac40758da8ab53127c7fd4bff8406147c5ff8edaa6970fcc9a55599886e5662ad3c443071956967f68e7f09b23fcaad1c4d31d1156863cb8056ab3f0fe4049559d8c2e15c2acdc7db042556661a683f30719565e1a683f308c20f3aacac497203255942689038ab23242443d862e9f631174798429185223ec2900d2010c4d142e3f0850aaafb3d5c7c6507585360a0c83a53c18c3a) (q (ReplayFast.packedGroup 6 0x16480b828327224c2c81b903f00a622243f791e10e3e22a433192e51f2a136c9bb902c80a70afc16393651ddd013602c9017008e3a3c030804d1dde00c402981090119014e81180471d1e0134777805305e2037424e8059202e0184141826926164c14090903f062a4a744f687fd23c2006c15f89ef01ae127c4f8892d2631013602980471d1e016480b828327b61fbc38f929d261640fa023c059202e008403f900700fa40dc35a804d09ba40b48ee93911f2a3c7c023810f01323bba026c07d206e01fc80386850042013402c9017151e3bbc023813080fb01fc8038685009a016480b86a309be19f403e88cf20760bbc2e8903e80ff013402c9017050601fc81b818b253a227481f93cb1e3d062e01087fd23c21334aa08eef061640ea098d3911e3d01fe03f9022808f0bc402c9017050604c4aa0903b00fa011c81b407d809a0a0c35184df04ae1c7c03e404780b2011c80b413185e201346f087ef0fee1c7c3da929d04de0b0481f869b09ba40b48118499098a0446a9e8512813300bc178828327b602540c587ee80ff016480b939125b64e7c091851480b30a0c02c807f013204c474784d309ae401c816939f1dde0b1c0888347207e4a743fd87fd2076478405f9397208504c604c807f0d5e01641418131200e00bc2679023205a09c49538ff503d61ff48f0954100364e3c81d82bf20862f0c8b841eb84de242c9bc82ef1e3e3e5402d92fd244904c698b807e813301fc35780590506092c04c8e8f204609c4098900711f24e7c81d82e71dde3b8412a89df0fde1c7c137832f186104c604c8e8f204609c425a8283073604c47fa81e70121026603f86af00b2008481180991dde2a3c088924b0cfe09b4177903b17f240fa04cc02100fe0a0c9cf90070d0a02643d787ef0582489c78f82bf2c21026635780590e3e4a74137903f05de1c7203fc059206e19ec1d280991d1e2a3c03f9022813340dc33d83a5103e1abc1418ddf204602642668d3b0fde1fdc397871f2456212c81d889d1f8a23e4803892503d613c427794270a3e22121d2d0370d5e0a0c26c84d11d1e408c8038271013200dc04684cd00b61fbc78f871f1215026681b8eef00fe136426884d51d1e401c816827100620234069918127721864222856508f901fe777867b0d5e01641418ddf074a3a3c010807d0e3e192c12b8f1f05de047404d810100c63e54994809900fd01f6010867b0f5e1fbc453807d244e0cec36743a58cf60a0c995871f257e227478f42718d5e0a0c090811f1dde3c7c1638027121645b43fe900723c24c5c4449036826304c47ac802d0f4a1fbc3fb902d2456212c7e281eb0af614dc0f485de82631abc02c81310ffa214413893af1f890e6e80b828307364a9c81685b31eae2f6a1cdcf950d0a0a0c6ef8ff5109e0e6c3fe859f108e47842c481eb1172561c1d2939aa4830184046426d84da4904aeb56118ede0474a7a80d6ac1f00148ec548988925222b06c3f70ed956de11982310bda56da6bbc5651aed582e00480050379578e097839f038e06529bfc03526fd34ee14d8d3aa9fb0824a338650a433119ca7e846705660c4413a84472bc6519c1049218abc7111c23382b30ca20d54af1520d885e48322bfc57f0f7158261ee959aaacb10bc41c883b22b61f2c89f81c904254db62dd9564a54317549b6521b8856486a7a4c60d1e9139061038e409d53135c75448138646204a34ec3e125410b1634e82c48c7f184431f55e58f1a24baaebc04d2bad46962e991a4ab571884af24fe19fc256aa241c439090547be30891eeac0f1e3c8fd541b8886506a6dec41f1b791b2e03386ca81330a0c04c435d88620d726b1c4551ac50ece23383b294fb35d453e44fb840613ea021d1ed008551ce2209472a2cf11548b34a8f804e2a3ab00c78d17ed576e3038be2ab5f03ec41c4abf81f62afa83bc52d0ae13c3ead7862a92f7576c449492b888a25ea45dd14505ea526a338c34b06cd090e121892a85e719c4179466380aa4a7481f88bb2065091630790768487090c122866324513c36399903285e73c3478e82f31e1d37662178dd8aaf30cbc82f548f8642038c46853e188a64f82a45c7cb112a1fc2a0cc433094d4f863c8920ea31714d4a004e1f9c3e387282fcdf301be4f8282bc42f0c1e084a7dec61f04693d96aaa861128313bb67de8eed1dc358048c58ee09ab710bc6ad83709ebb451482b949a9dbf05fc2c8463f8c3a174c31f42cd9eba3b7c1668f64a097186c10e466b8e2a03aca4746638cd6198c36c4fcfa0960a3c82f4d6ba91655e214ac2951ad63f3c1438fbaa47305fc91c411581c204521d6c761075938360c38e0cac0b39d47bc84d31ee5353e1018d4eac070cfc8a8539b8c16353e273939a8f431e846a752b188664ac28c5c2c91dc53f861028449231520ae1af921d03aa20aa7ded6011f7a0b1c7f05601859a0b2c7d7536d8eb24db2affc3170f7a0c42afec0d30e8555c686690f92ae23a8e7548ea281a7003c00280d2abf711949fe4d6d9ada08a2af5c00f000a57aaafcc34d07ea0e32afbc4f70bd21522afac44f063e473aaf9c46b2485143e25b850eabe3576c3ec55ef830e170c16b55ed88d603dc11855df88d6577aaf5c61f118e03cc11955e98f5a55aaaf3c5c30c55226e21d861527d2226c23e55e58a6206ac2d8489b8e9e) (ReplayFast.packedGroup 6 0x2d7a3e0d0751f9d0b6616c837a84730d8411c47b7a2f61d646d347a188a60ac421687a08f6b1ed487884d322251ed626f84d921a91ebe4478a888f57456c8aa88ba8f4b02dcabc479f869a569a2f3c67f0bce256a3cec7f10edf21eca0c471f8922124c3dc46e38892186c99e46d18e6e22f4a4d46cf9fd63fcc2688fec87c31b3c1f083e5193d1b3e53a83dd15191b3668985c71a4d1abe309877e8d47133499780a68d43187c1d8823488eb10b423a469b833e53940fa80ef01e60d1234cc20524c2180233fc45d0e2a481233ec449283919ee21693e08cf30ac41908d988cef0ce4ade4299851a0a6482746758b0a16047ce46738572029a0bcc01902e605e40638d7c8cc71114110464fa8662f0ca3f464b81ee0c522e8cf9d1f4216047cf4243848653f22d8c2432ba9167e12195ea82fb090c0be45898486577a29fc243113513c61218a3a899b090c5f2400d84860032181c2430605127612194728793090c6db43c58486379a1d8c2431c8d0e9612188c68737090c3d54361848636e21a3c2430f3d06c612181b0868b090c8de42c5848653b2160c243237d0aa61219466854f090c371429384861e72138c2430ce50066121801884df4ae43bd426d8436087420a82698bda08d212bc7151b5105060a0828d05323c8a12ac42b27c1094e22e916a83d71854a57418f88da36ca0c5c4430eb904c6909915d227902661f487c080ff45548ad822928c61e6a03ec5290ba616c202cc46b2605013e229944f067e2282023c2590491008e1e483c5085100867f380470dbe40dc01090070046137c74784d1202e018426d81312059011e36f90370042401c01184df1d1e134480b930b207e01f433c8fe70e52200c36f90370042401c01184df1d1e134480b80471f7e3f9c01a930b00c2136c816804f0b463e543318fd30d864ecc1c98e4d1aa6023c8cc921926a9013e36f90370042401c01184df1d1e134498c9016808f013c7fa80230042401c36f903709a2405c03e84db205a137c747804703d207bc7ca8f59243a1fbc38f937900fd011e0118021200e1b7c81b902309a2405c26f8e8f00c24c147778fe70dbe40dc01090070046137c74784d1202e4c2c81f86790e52011a027c6df206e0084803802309be3a3c81184d1202e4c2c81f806109b640b433c81f3260a3f9c7778729280e3efc023d37d008e0b1c3f98fd310361b0c4a183931e3d0136ac0823480471b7c81b80591d1e013404c8fe7115a1ed4453871f009e405c010900700b23a3c01186df206e0b0478f93cb072640fc36193871fa5013e010900700b23a3c36f9037076254dc81688a9108e4acc29b804e8133008480386df206e19e493886d1202e01f636f90370d4601fa027c6a1009e229c456922b0f6a1edc33a857b0386177a02ccbdf0dbe40dc02c8fbf05363f9a02cc09900b23f4c02f86df206e008401a8fe7054a01f47fa902d09124d9c96f8f570aea14fc2d98d0e82630a6c03e80351f7d026602c807e81170d4ca5640598dbe40dc02c828f1fcd016601090070dbe40dc7f380591e3e19e444e871f114e4f1a02cd023023e1452024c66d0e0500860248021206e010498a404d854e3f9a010c04900824c6c8218677013204c402c804d1d1e478c7df8021271e4784454808b23d640ec162903f031e49c40c5418f89b2062e0c790168117478c7df813100924c6c8218099009a3a3c010938f23c222a43fa88c506c214dc2b2864f09c240b2026c0590092010402f804d1f7e1a649d3826502d2023a026c08b205a0164098809900924c6c82186770316012498d904306c24e3c12980271dde0c2c0268fe68317478445488c103d5022e9d0804880b33f4c024808b0aca4e9c02c8fbe81173f4c024813101320104816825509c2135474790172046018447c930b207640fc1628721114e22ac38f881b259a3e540f0808b260a047c7778fe71e3e0b2c4a1413180923fd40c581311f7d062e7fa818b1d1e01647e9825509b207aa12ac09917bd062e02492df00b23f4a04cc04901323fd40988fbf05420a2474792df1fa504c634c93948133012402082a9053e0a4c7478fbf1fa64dfc34c93a702d20992024c0491fcd01fe8e48fd280fb0a9404c404980fe012478f807d206e3d64015829b0262062c45491e1099a222477782bf007a1dbc811418b9d1e011c7e990370536095480b84d9009e062c81189390e523bbc81f809b023a561212ac04712763f4a0c5c4d9271904c60238fd3206e0a6c0c591e1115223e481d872f127604c480b418b85361334444928d1ddd01268f18fbf008e3f4c03e903705363d64015804920761cbcaa091e1115201f481b81eb026319ec35086cc8093478c7df80471fa601f481b8f590056012417a903f0d7a0bbc34893ed095d01260988e8f0092043c12a903b06163bbc948893903161ca426c8005207e45f480b425585361cbcaa082c9068904c60238fd3006e062c777813103d7472480b418ba5221cbc949903a82631a8414d867b061640ec397950d2a810266aa48ff480fb01f403fd1e31f7d01f602c92cf1fa501660238fe680a700dc920404d859240ea023c0471d1e016480b92db206e1a8c33d8283261640fc394804d2a7e3c7a026c0471d1e016480b804d200e00dc1c9865b095d01360238e8f009a3c7c811811f009a3c7c01780471d1e)))) (q (q (ReplayFast.packedGroup 6 0x5844b0848b130213e409f890702c620644be891b040615b20b0c4f90f22241c245865729621e4409f816102c619544a88565091e102448c83dd29d2255a32ac48d0926195232bc48d092652c4a3d813f12ee195630290e32acd194e29486190eb245ec0b78d57061615da326c62120a611948d094b10b6208d22cac0c30361138e29881ab02b24162245c90709f2122c27194b1091a124c09f81630aca16544b744e3891652c409f8163234202a4271897c834706640d184cc8c0737fc2da83a504611596106856512f2182c4b845dbab6e16d607985b48b7b539425985b581de00622cad5250a9116462358361046115b624684930922181444345658c0a25f2245c48b11e9144625984690c3208c48b181a90bee1334351858e896703cca6e448f8926124410193468917122c48344098926124431584b311261024419448b8916061c288897d123606240bf8959263e1124a58834700ce123a259c49309223c3c2079346891f12342478ff90aca4032245c4f90916241c2ca878b09664c2448d44b38b2a1444483878b091a52c4259885312be57242b68ffc8967123c249859110fa1f5ca58813f03b653d43c588530892123423884b31fad165627c848f092616443d388970c56181c4ba448b891e124c2c8887d0fae1fb4101848b1136180c30389070452112c4ae9323027e076c1ed82f88b1f0b0496945118a2213e22a3c4490c3655848258041263612c434894888a2314442c786050a6e15ec32a848d09261934329849110be214444d886d0a92151c0a581c5268e1e343c0874d118622d437d8595041a123c2ed85b5220e3acc01b91ea8b6b16d47658ec9254600148f545b580c2531c2da4595841a123424785db21ce432c75380612545163e29b857b041a176c6e9426988ca09a499145118c0a12342488511015213dc42e93068a231654288858f11fd1656302848d0926123c248879108a618a49a38893112a102443a886f1e1e16440e385488b1f181424684930c5222544378549027e412a2a6c79108ed144630285110a9a189c3c59309120d1536302848d0926123c449889510ea21bc2c785910a92151c3b0817f027e052c3a5826d11fa566447d4511909e468447b44f9841a261a1d7c26b075d138e24684930922215a106c88f103e123424984f90a220804306885f10da083427185bd113621442a4854702fe1d8409f814f0e961d3c4889599121d138e38f8877111e207c489874f02fe226c2ca85bf12aa3324477420d89f2207c288860d04021c7c3f2885f0fb22304447845f0cae08344778bdd24162554a43894c841b144422f84f9103e1834100871f0fca195c42f886d10aa0834447848d0926123c2de84e3113621442a4807102fe06443af813f029e21640fa83f912a5144628884f9111e207c29b848d0926124444886f123da15342de89651b92505a2a6c88f2a421d2c44886f1103e1234249848f0922151c436887310ea217c4308591040613d40bf874f1229144627c88c5103e182c460888f091e1244480853f29f6153448a894710da03ac38a88650a21231640f860b0b7a2592460c795111d2166447881f11ce23b40a7896911d513e627c898090a3124c24788c4903f13e44c0888f10a223044be84a512d6249448d881f11e92146483888f10b213e4247849112fa26042ec879510a21c2428487a929522374180895890a350b4472885112e9230642c888f09f21d3c664817f12fa26044ac87bf0b2a1e2c3d388db11ad216644784f912d6260447a892d103e57ec48d44f993be174c4be89df09f2216430785d70b72123424988f502921524436820110bf124c248883290b313e410089df0bae174c2dc848d092612444b788f10c1a052444347fb8f2a191227cc975120e13e444789df0ba616e42468493092218549f79323015204fc3fd88e310af182c27b885f0a911fee4478795289a223c9f780a90a7e18544ef85d30c3a19141b5849312fa246c4a0860b0dee353a27cc97512d6223c4ef85d70ba616e424687fb11e6230442b885d10b224149f780a909f21bc44484859891a124405b860f09ed1fee44789df0b721234249860b10b221cc2a4813f283e1fec483485992d6223c4ef85d70b721234248885910c2230427b80a9016e4fbc47347fb8c1a223c4ef85b9091a124c3fd854690a3183c42849df911e18744ad4851891a124c2488201016e21424adc6130f2a190a447c88f12c1226e249848f113501f630e807c928716143cd493b898a476432d8005095d24e625791ee911f223c4c6492d930224962e288f4921716bc467c6bf07251626222914b018e11f40678588918f12b4255800526dd231638f93ba91831234247807509c50886102847d044212642b048bd8cba13aa453c395114d22ee3b68020910f221c2a4480389ea217c2a3448b9006122c76d48b9865a4542456d60f095922ae1a18e2691531c2469c488f88a61e3c44748a78eda1d84010488fa89e21a444748a188ba50da44dc71f10ee1642447c48f09221c2428448898c3e18543224885815246aa427c45f0cae16fc4274851a73213da2cac493091e1d842ca484f8fce1e9c4014847885e388a40fc80310fa1fb44b3454d891a54843a5854d027e507c48048038926123c0c385908ff71d2ca9047f3886e49222a6c54d0bca15423f7c0e301c2) (q (ReplayFast.packedGroup 6 0x14c4a00469f867a1a7a4a7c7f11719251e21591ac833706940cd4251818e0942496c7010eb924961a99302923718143038d1a9203041467941ab8c4211ac8b1823503560d82476c62512b1101e3028607170d0bf620382fc9183574ca4c846311fe0acc10294b123424c0c0a988c08337066c00c489b88b603ac27242ff84d60ca438582ff2bc91eb63d68df2843f05e40b0944510da28740bc891b1fd105e60b087951a622874056878b02f22ccca6b8c4282f305843ca8d3102c2087c0bc918f2c1a574c3ca889b143905e60b088ed22a61e2c0bc8a1d02c21e5405689251ad123b60b08795143a1db444dc021129e35a210fc1610f2a02b46988b330c12226a0bcc901112a1f2c5509485196902b60b08179295623b40b0861b02f246ac0549179015a10f450e821f08c652c430d82050f62027447dc42905db0bb49ea94890093197c02448ed82c205e4a55816102f253d4a5881530c3646ac0549179015a081421e8a1d043e118c15984291183091c366d19727a9087e3b68021128e25aa0bcc161087a1b340b087951a622874056817902c252c430d91ab01521e2c3ca892d043e23b42318205087a1ec4480809d112a22643f9880b0f92046447d88c1153e29bc5258a950dee2f9a460d4eb17e1087e09f88c1172a25c4317862d043e576c0b78aa100e632d467083ed1c2d05e60b0843d02f21b362438221812611846b883fe82f30584a7a94b10c3646ac0568205087a28743ca88ed08c6463c15986cd22a60ecc1dc8429062604cc98781791af6019c28b8623232a12642b58221272a488cab8906317b523b648d896e8d9b1e2c3ca88c10d9a118c15988ec92e3224c44c915b0f920464550921300e62f2a4b7c0a912d72e5482f8c8691f7295c0398ba891db240444992c317291b3636688ed22b6224c436890091db37cc4768a6290db1e3469947a3802e04cc9d846cd9712181c4364291a98a0de4a44421fa75234c2056c161052210f410f853f0c364c8c056867d0a2e1e8c99088c103ca1b3480d4291815a186c0b084652356081421e867d0f624c8404e8a7d004610a43f983b524fa36041488bf0815b186c0b08465264614fc1028a1d0a2e23ec48c82b3231e25ac1be80ac92d714fc2ee896b1fb6406c1a08a4892d734bc99c901a92cb1c24a1b48f59bba1f7a0b0cd331a0628740b092d51665058668f88f5143a05844b082ab172905866818a1d068605822a7c54f291125862358fe085570384ab5870905551cfe39f83108fdb4ea43f648fd81ae23f47784251819e0062127c24f04a219620cac1950fa31f44001495fa3ea40ba4aec0b90dee0b5247aca1d11ea35a24acc5170f2e40924abc6090c0e2c824aac07307da07720dec0690379254e38086ff04e113fe27f87f08e0f1c1c379873492a3227c215946a929f25041a08bf0929b465c1ab4947990e0cbc4a0d43d19bd23d647a8bd306823402496c92d17520cec5f7492d86820ccc620492596620d04565491b92362ee41a08c8492370cbc1938bee923311ac159844511fe01342c88361074a47948b1404d832e054c02649158dee1cd2489c4330429244601b81fc921f034c92b49078bb2555227bc49f09ed153e3a5854e920b145444448ff888a338a3d1c43b22e623fca7246598f461962480c7f11a3d23fe2f68d9091fb23f405c80b715bd23f661a80b5164123ee38e9331204123de09e80188b1318542c448f586860cf45f741618e3a4cc47f1400382c2000a32cc1610cb1228e0b088a28f4705843d148f3a61a06e2477c8ef172923c6231843905664b048c748efa422321a476cdf324263162475d2131611239e0e68f9691cb18f47fe48e388822162462c3370cf506f66fb83070379230e2298e0a918333743b68c05004122d63e38869288102b621d861902b602b423e817906c25254919489b9a664184643488f99665214598487d90fa224a443d2512b7a04349c04885a75217747ee487da2b655aa43bd153189d21ce1938dac90db2d6c8308b928a070d34281485f882e140a13cd4a304f201a499048598c2a4fa423e803908d21a8404d924290af52c42d891a089cb1c5427248559ae2024a428c70d2a1d213e273881fa42203ac38a8cd88fdb1774817473f826e1cfa3ebc453085a510418f914e8e9b0cb4227920e8e7f01a40de471f8e2a520237dc7092901195e228831f2822484227ccd811f5d124e3ca944489231e54532448fa79a1fc2122c60f08be091439f945a82c313e424781610c12124c24894f31cd119562dc81f8891f123c27c460387e6357a2cac5b522c5083621781911ad90586106898702c2241a2b2d5af2a3905862b2816112fa171c4b5456d899a46822b2c16128f623d42e6896a89fb087ca608417082a0324061860284db09b4a71815f02a616d227ac6210a52186410282332b824ba40d8448b888a50ba136c1a129c2538c136841d082a03cc23e93410999102631085b504661654ae041618916260427c890702c21934204891a891f1e344c6448daa2251b2204c9750406186c24684930922181c24788330f16216ca3f86f1110a13f20b0c16109f2241c204896108a61e4409f820d091a124c24885650c0e189c44988951066217427a86f129124c6c71585670bc5159647886550c5e25bc44f8653108219a44a74409a962241a0b0c9072962) (ReplayFast.packedGroup 6 0x23b234cccf518da181c8308d0889eb052464c44098dee1022271c03302450a0e310852905062734079811d0b1d0a0e30c862109ea0324ae0416b8c42138c0b580c9018616d40d8c1b1046505ae31084e302d6176c0d885b50505086e900944082d711040b5821a88130c8c39a41598c42081430d8449234252c4a7a840902b2056c34c89590f7b54d454f46638c0e17aa141d163083e25acae0404ba1fe447c26890dc803723b4331944511da198c00d95d311da198c00d9499103223040258985121e391a025c463087219249199195232e1ef48e68daf100d006e476866308c610e44c0801b1abe0fcc458804b0566189428b8dd106f60b8c48795fc80371e2c476866308c60acc00d84390c4a3984a74918f0a2e3f6c6e883b3077203744c28fcb1c8e0a0c4e99159136d39864768f590cc5201e23182b30872469c96388068a37000428d865093031e2c476866308c60acc00d8981142618b44498da5a586270a4c0c8ed0cc626046af83f30095260600d88ed0cc626045098da49303006c4c0878b11da1934a749519144618ac449889522aa1f2c7f289f71406482c4d6404b840e012c3314da5944613044e14a17938603ac4fa4663803623b450b88191b4a1294a8c86629b4b23b450b88190036284c3314d8d8f1a288a50bc01b11da285c7309053139d285e00d89d50c4a1b7c28c94fe939f286430386629383274c4e389cf1377181c83046639376198c830884f142d26ee4e090611375198e4f98849137504368f187b305c9006e476801b288a0432139d47f0c36198a087c78d1549043600d88ed08721c74243846504e623b400d8439090e119438e8fe92082040c790810d021e40947788e911196141c80c46ad8e2a3232139c1030c4a09cc28b86ad1e7e3cbc3958ea69a1f1734639494d8a52185c300476b8ed616ca3fec0e301c22d82356c78d0fdd198e1378952876f494c17142d996962efc4278be284ff172468d4273abb6363200dc2d904e623b4ae9801a84e723b416c8d0f0036526440c8463056618941398985246a391c8c9894d1e3d09ce32492330d7a393428b93d080373e5447682d9231e454ca7483951a1e118c15982ef08720afc312851726060ee413f83b711e20d4c8238fcb130a00847c591952446015435682731c8e09946d287fd24b60b947db91e12962198c00d8d771ff53e5647682d90c4a3e548c78d0f08c60acc21c851704fe26141ff837b06fa0b8ca58925a9f2b0b64687804a9eb30ffc8c7404b91da414c07c81ab0c42118c8c782b308724c0ca7a87c10eea1c0429492ed23ee0df472e804a9e47181c2604a01801228023e0c2b308721f023bac7750dfe500278fc463056610e4214427f8c9209fc9e84d0f800200a428dc6f11b5d012e312851b0bc6012a16ccd0f05b13bbe1a08ea7864e32326f6ca6920c22a926c6cbf720c22efa6b3c5292b391a3652885c917d50b6647682d90206188423288191cc237b216cc8ed1d4e10e46c693d11fb600c416c8fcb05163fbc23f828285b3017c6b3934f01110a0e6e88283051e3edc80e868d05b20992753c8ed20a6576c3c58ea69db7108c09e92529d9717bc2f685ae904b3f2c4128fee9d7b119440c94e907fe1202759c72920413a9e5df87ad16951dae297876a9d4b0ad40534e99a5264c6c3bf4e938ee22ee2747c037006615c2734c05d00c2510a0d6d1c9280a0f52045c1ad011539968308c509a1f189428b47c1a34e343c17242898f82415483282892141012e5d48ffb1e9e012c74241cb839639ca181c4650c42081c11a83030146166a723c2b3087251248d341bf837e39cc73f81d51d0d38d6abd900c9c574274715911d0e524492715c7250e5e447a711c20923b51f8e3f18df29c2f118c21c86492466385c8cb9195255a491270bc46305661d0c3248011129937fe74c8e93051e3b026f3c2e90d260b8a6f0c01904a2029a6efcc511906053c5794ddd89c2136c75248ed91da374c3c888ec9ba71e346844d539aa640e265dc39f197525ee4bd862c9b93185c9504cbb997e32f424f8cba9b770f8c5034db98f2e35be3128d6e808712ac34a80429b6f18944a54dad912a1f2c70e8c7a9b530d0c9f04da78bc6406a6ccc8950f96482c5c84d7d8c1257a2443c609110d35c630486051625354e26890189a9f053cacd492d888e17bc297877b125a1df2485c1a10c42242c94140598566016269dc46719c534be3048d138c0e2c9a687c03b24b5338e1fe83e11fed3376805901d09a213647fd80371d0930d64d7920b13f130c66188c3509a2568a61ad00f09be3a0a618cff91ffe13647404c05841239925fcc037008207da5f2c3fd07c238d25e9c42f0e992f2ead280370d9d2ee617482e7007e494a5d4c6251713146c80d4b87888a11f2565c6ff153f4eb4a444a8f8dd6292605184ea87c329241f08cc694fb0d0c5fb4a6f86860cac6464a4987c22922525c1b5035a0062524ca7f07d6325251dcdbb05c528061ab8667256d27b638a89f493bf3f94500498d88a6224c44f914710821532331c5b3130e019c1288662930f17bc9b84981943617244d0487188a621c24bec71518d925e6a65909f2b7643224bbc45308ba428a4bad253014d033e06380ce847311ac11c49719c424dd42b7496faa2a18023dac7b51d79033e06781b092d717c40534959802e))) (q (ReplayFast.packedGroup 6 0x24f43ec81cf2bc11b4e70387d883ab4504217814103aa24f2108c0e7042217263128e331ba5084607382110b921b4c54445c984221724544498b95aa573457f45c982b2084407387f1113e210444a87cb11264554312879713163fa41ed85c9144a24f42168ae3067e2af2512cad9158a0cd458c45c992121b74a368c2c8423039c0ac85c9042218943cb84011449084631286070f2e2f9421f87f108023fdc449915522b60acc8a282111eba037405482e326fe048a2e4c15901ce18943cb8de30b912a26a458b5712122aea512d3631fed0846449889522b6451c3e5917f038e084458746d38fe2224c6b2915b16361b4c58749e18f222e024c5c0fb11251726183836588063fdc1aeca8907da49da073c0e702b20d94a19835d0d1a4e248d080a908c646cc3c585c88d1b118c17c865307fd0d760ac943308c646cc3c591a101520d749c485c98c0e2e6c313889510ba262c5ab435d9b4e0562073c15906ca118c8d9878b0c0e039c2e488b106b9172623183ff05f10d761ae85c9109234b21aec6072a463082073c20302b2118c1b282f907b646cc3c59153144a369c66e82af01ce172434689e11a5a32c422f87f10dee0d7444a40e7a61e04b407341db909232e2073d4b1027e468405483950c0e18ac44b87d503b6060c449915522b622542bd8de110ba181c6f680e713171bdca7740e79316526c3cd80e7228937b6a368d2c9bc3181c6e0c8491891369e231815b04ea06d407a8311062a108c15d83d90ece1c5a512d15305662892410cb4b049a2d5a0adc43b2a5a056c266436590420d926b2c893112a456c3e592131212308a410c66f02b10d960ac882115760d943038b9b16ea1c24ae5436586ca123c5ab436588c6181c21c82b30c06486407a824326060d241a982a905c6092c5b48b4b07da0d9260bc7051cad208660b815908c6181c6d387f1112622548ad9213104230864248ce6904345543cd875f22b645fc0bf82b3055e117c10180fb12d20f6c610435d9042202c1ae4c219042202c59c8ae516022b4437b835d866a0d749014c17982e056212dcdf704b61bc438080011aca362c15480f52bfd305e23186070fe2224c44a915b22aa4b0c3e5921322fe1e6c1598927121205fc3af8c1712d221246104c178c0e212460b4daf924e242460c4da7a586224c3f84d6d824e04a401880d89ac711541358f2a9a33181c41b86269a1f1e345cd4cdda96210ec10284610fe6388c987450d8f1a2ce218ec2b1063a14321b9c37305c91e0e900878284e3549c484415984e20564668c78d19193266a198b26976722543e5890914b92bc648480bd1c912bae18e8d9682b305641388a438f1a348a0acc2710f1a1e2c0ac843d2676213c5cd4a25887603344958f251f59280622e8dc08c5f02e405b8ae48b9b1824593427184e2056463d867f0c1251048ab88df106e18bc2e68a390c9a28aa4f0ca5d0b9230fa4b5c0b927b10c0e84d907105164302138c607060619fc6878dec84bb0aa44a982e905ce0adc929825d04e10c0e312851302b2278430b852912d61c7410384650c421804829823520360c0c81080a30b4631c42758cdd0cba50e24f0c6251b4d274e4d9890913cd088611091b29303181c33f496b8c0e18b4449915b22aa25ac38489bb29362d824b5cb9b2422323239ac735190524360e3890c8b9b1734686496380823a624aed2531bc125260028a00908b1e44422492d8a5224b2272c45d09c924a619d895c8a9b114c2a644578f26258a106c45704191ede22187b6809f1e3c02741418c125592076c14101d90a4601d829091d316ecab347af88de1eba3f9c4610fe51a8623486a0919310b436a48a78af6229a451c7911251087e00d821e905711446b645018b7614023b1c45d2a951cee1f38d628e3f0a7c415470f8386290a1d0c29f074113c621f84f084a7037412946f9819604aa352c609085e3c3a251c443058a1dea0acc4a30f2231b4251879109460564250c84f19fd05660ac8b8081cf1a9442e820309ce039c38787b90e761d8c25088c928be1be44514551867e2eca251c4a30aa2181c63d455191d226044b58451094618b444f88410cd231442518c7b0e3e194c4b588e91302128c228862d1126456c11481812702014444a886f10ba2114a4086a50406139c3dc873b1292320c2e4855091d3128c534471f89461c7c304860715d51c7e2bd84a3130225ac22888e90c5a224c44a889f22b61f2c42082290e3e2bca474c45114c223a45128607108a18b49c08893112a227c8ad87cb108208a48a0945b0dba04bc02895e3004a02c43e8496b894605645b045518c0e039c38784a128be036c37880a92912412c3a5813f0aa11c7e2179141038e24f2251c1590946455c3038b8c89471c7c4b544a18946128432c49cd811613324dbccd11a3206143028e6a8f9b0ad415b84ea80071f34001498198da25ae67a81590c0e18b4449915b24222e02460c3e50db91cd68308d2c8d330c945d941598d321e4434c88c10e6a05644b58c7b0fae179c4f0496b8d3223040ac896b0c0e260433d833713e926064608735181125ae403869891db113c47648c1918231ec59386090cfd23b618f8e5491831a64303862d112a1f2c44991550c4a1e5c40388c111da0dc44938c830d563142476d60715e12306b038a66900f181c38f4735a866) (q (ReplayFast.packedGroup 6 0x224c44a915510ca103c3f8889510ba224c8aa81b32aee223c2f68c1f23561bdc43e418183be181c6738459030234ca0efc4b30306056ca1991a12962337406182bd269a0f1454f418381ee08c2072c60701ca1fc4449915b22aa060c48a85e2830705645ca921319c106062e187610bfd03960ac943301ca1fc4449889522b64554405818122a64684054818316ae1bdc5b4882116960cd416941838c4a526c7ae827704ea056c44285dd13ae1c943949029253e409a0c0c60720c2060448a8b608303181c830884916b5039631294330876181c0ac80e5249e454c1ed8d81267218aca588893112e04fc8ad91550faa077c038818117262fbc7ae955f04ea056c2ee40e58c0e05648d080a901ca060648a8b9a81cb2e4c4bf8c41190a4ce4101845f056254049ef93610c563cc43af817f0302060c07288950e221c4c17a8969101632cc218932d059e1cf412741dd8eb251920dec1bd158a07742e186070c56224c44a915510ca235c2c3840f1989161e30385c30c562254449886522aa103c303862b112a1f2c1038b19124e24245128c9d185a0c1c635440f89ce1c248c8944f0a12161c20787b883bb11942e1860702b218ac449889722aa1f5446b887719ce2b8c07b95ed111e05fcb058d7501b2048c03881dd136e0f6cae24ae38c0e18ac449915510ca264410084e70e122b8c8c848778c0e170c315889310ca455457f8b390c0e170c31588950f96249c8a98cb8837b2b14103860702b221dc6808b15091e18b48308c29112a319c3e5846b01ee57b41598927062206f464d4877958a056443b8d330fe2224c44a91550f9606cc4478c1f12123f945844c1f9fca307a447c465056626da0d9cfe5036521de303888f20c22ccc3f888950f96081c303848f124e21dcaf6915311e2304a447c7f1112622548aa87cb2882223c3018c84958b2b145f2c5c30c0e2454313889310ca45545cd8aff89ce4644a278709081e2b8e9a48508958b05643038d3310922e52545c233031a048a469d413198d08c62349163046217b44694a898c4a28942728a8701ba1442512c6070435274e3b08500936f03dc62295ec9323235ca208ae691a712cc28881a9099a234c09180330439245622f95ee921b18ac44991550d1b510463645e391ae2dd20d9d44118b105660ac81b2892b1c247074141885e182422881410c563c3c48682d684ff249c64b415982b2022c67f827e891b22543e5891484ff0564312808b0f2e0d94355827f0bc640ba0acc1590367022c54c41598116290c246864d02b2022c2468495003606cc4c8448d81162e34246808b1486348c0828a18891b022c5c6815908c6022c4e991b30f1650cc512868d136e09fc2464a258876454c6c089e79a462f8c61c8cab13c30cd46cb49d3971a348c59389cd8c1221224c8c49514312546558892716c524565938927195506ce61c94d7164d022e0d9808b0b911fce8dd82a9088e465c8e6408b82b2022c0d9878b087a3e120d9c7f3139a06cc30389150df623144cf49158fe6273400d81b301161fc444a88990f9622fc4a8864d151624544cc4951921224ac4c889158e120cec48a47f3939a006c0d98a5c881b1bdc19c840c8367181c0d994810e0a1fcc4e6801b02b2022c23586e28fe706cc4e6801b13a625420d9c08b139a06cc4f087f301721fc444a885d01161934312879728fe277e37894ee8fe719343038a0d0c5a224c8aa88650fe6277a4f0c64d003630b43f8889322aa21943f98fe518351fce7a18e148367273400d862501ae06cc3f980b925011fce0d989cd00360564045846b0fe2225442e8c4915ca02dca7787f111321f2444a87cb0c42181c05b84a7080a48143928d3683672734045860702b206cc4e686070c5a22543e58909136906ce00d89e713ba18b4449889522aa1f2c4f081b31fca276a0d9c2071c2a06cc3f983052b2d27864d3892713b1274ea74808a939b022c310957702b125463038951085a181c3168895113e1f2c42089090a9a0f9458749518c5a227c4208ae51182308a206c42d239e1034578461992a21fc2045c08b0c3228fa495ca5b121228c230cc08b0c3121f605494ee8d0f301498746198c0e2124552422394ba2424519421186662f9a045c08b042218644f0408b811618641118211003619bc3c8845f17b20384343466f8f2230ba30cc1590cde0842251c78d1891088e0458d8d04231fc4251889510ba181c30c82230116006c1088b568c3308445cd44a38422022c4e1422381721bdca18421190fa022c3128db901160844449801b02b24554a4d870508c61b8a108c8950f96224c8aa808b003651b44e940e788ce4922045c08b01ce17220eac3e516e9022e3f881d5113e2104111808b042250cc5ab84532a39088e0458b9a83ab039c0458b80814303c407a801881171fc4108808b1126456c9098ce7113e210407381d52b9a308c449889f1082056431284450566033449591890c36088c0508cf084471144334915b242632520eac0e70116224c8ad9213198d073e9568797039d022e10880e701161fc20e7c61b28fe2f0c251408b8c4a056444991550f361d7ca4d870522b645fc0bf914501ba3d7423381cf01f609d496194f1080610641e2808b099a088c2f18986839f119c30c915b22aa4b0c7ae8419057209d416089cd0445050621781d50282) (ReplayFast.packedGroup 6 0x22543e58cf5164e0dc468d427f8b9a579c2f0887b04fd0a460ee80e502b2347467789570df507760ac80e503ba164c68f41dd81ca290c13885c303ba0a440ef8440852303942e680e51a46579c44991552bca1234072860318f5077607281590522347c52180e50b8613fc2f2869903ba2db2148c0e50e7a09c452180e50e260a4438985c301ca246c0b785e30e210a46a1991a1123605bc14889e68e7b03941388a430e7a173448a95e7112622548aa87cb2bca25443018b588e7b2e2c592860912291cd60c384948e272454388c0e517191a667938cd28bc7061c4b387e719562f8c50c87d512a9077646b818903b9178668f95e7113e21044388caa8b27229c66945118572006213fc27f1621123624695e689ff24545c6427182b2347c072c2710b920392138c4a701ca1e2c984815901ca144427f8607094609c4286458f8d5634b227fc4ff094f056407284a70a23170c43644a790da129c687434783121d8471f42c18966144407783470b1e0b0420b80c9099a0ec4a294587a55e4f3a27fc0e50f164a2a253c607030e117c9d5403b8076091a24ec33b185d11060ac86250bc22ea2202c405094d05be1a6816f0f6e355a1e2c6250fd90e2e0ac8d02839f0ae40734141a342030c24e40e582b203941c58141039e0f143f8889f10820b4c30388c5175d0f163f8889f10820b4c303846f021205844228761179e1fc444f884105a60f141028307177d0f16312832b116222120e7c0e502821fc444f884105a622543e58e1d0c0e23140e78abc85a70fbc84a41cf81ca11bc0a081090fe222543e58e1d02b2058430388450ec22c3c072846f028204243f888950f9638740ac81610c0e56cc1c5834d039e2aec7208af2839f1fc444a87cb1c3a227c420869915a10506072814105a6073c30385c30e36227c420845313d2395419889d4839f039430382d30b861c6c44f884108a657643b0814107160f140e784411caa0cc45e744418c0e170c38d889310ea57643b084531e6224545a688b1183a147c4038bfb01ee57b40bf84e726da4d1c2838d7e839f039416986070b861c6c44f884108a6073ca8e8e5506622fda0e7c38b069a03940a082d3078a1104102860708de189440384ff08ce073a27fc6fb180d115e1988ace878b181c2e1871b113e210444a87cb08a60f1472a890906622b421e2c6070b861c6c44f884115ca2ebc1f786dc85a7050427f80e508a60564621951d1a6505061c580e50c0e056416981410b8657643b083c52866281a1e2c6070282170caec8761078a102637d8a04878b181c2e195d90ec21c6c44f884108a63cc43828915078a10242a88c5f0566198459f440996e6240c62e43c58c0e170c38d88951126455423795e50811050650e943309fe181c1e287f129024184449870508ae456c481814111d62ad20a0c1410dba0f945b7445798b2230457743c599be230459842d3871603943038159078a170c38d889f10820b4c10283072866270434c855113e50b4e30383c50b861c6c44a889322aa11bc22b95e50b8618943cb86ab0bba394c1838af305a6320a22bc6070b861c6c44a846f081318943cb8b390d560b4c69643c5943a50cc27f8bf10aa20fbc36e8b30871703941c5815908de04240b087f1113e210443886070b860f141f78586878b115c84a8bc6871703940ac838b078a10244ff45878df62f1a204c6070b8657643b089150c0e1c6c44f8841112a1f2c64a8b69081230646d788ed1602060c6284409a8662c043d788a2878b32d41c5c4ff10e106064ee8909135d03960ac80e5030205842e186250f2e1784817418181ca05643128181015a170c28b85e120350af6429895f296107763b08592837b235c503418181ca060415e81bd071607742e186070c56224c4329155078a22520eec6070b8618ac449915511ae535c61185c30c0e18aca6b889505a61f2c8f3813f0f3a10f460c8c3f07e607721c5c6070b8618ac449915511ae22544da87cb087a170cad6890913b2276c1f9834d189a0b4c4f1875922f60e2c374916885a721bc3e585c30c0e147c0a48f4929e613bc2a442bd8302170c3038627112645544328895057a0b4c1e285c30c0e189c44a885d0f96224c8aa80b7094e10143c387050c92277c3e042d38302170c30386271126455446b82d319ce418462f42d383020af42e186070c4e224c4329155112a0b4c1e2c40f16710b4e2e186070c4e22543e580b723ce1e747a4813f05a6399465c42d387e61e7c3ac8734857b170c30386271126455446b8865112a0b4c15e840f14090af62e186070c4e224c4329155112a180c1e295ad05790f1620789fc85a7288c83089f4857b103c4d9424f8c4e224c8aa944115e506060ac8180837b05645f28181943a05e410f88fc81cb06f4303815901ca060415e82d3049e33041e28c672aee17b47f288b311b230a442e86f71cb50f1630386252bca1c2c46e88df117e20dc20486271852491c54342d399ce340446b87610d3a062446d8c9d0f4e22c471f8cfa857b181c15e85c3122a189c5b591d111250af65bd89731981060607281bd0c0e05640c082bd049e2a240c18c66857b12cc68085c3144a31acaf681a90ad9060630381811a06093e2e186270463224c44a915510ca103a0d9c33517cd06065bf89151a0103960de860702b203940ef81810fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65621a94a0830b311c0c28195105e206421e934f12b906560c2882f032a2674326895c832b061441781df133906166238b99032a06144db9499105d06565cc8195105e10f4231886b0f162fd4690833509f2277c59b4185988e2e64417881313b62a8c0c289dd24261f943e58b37121234820c2caa329f61e2c67281850929204e4ed8aa31026484c3f488111916459c5fa49dd999e1b4c58549db905e454c41789db13ba32da4efc4350dee242457887d9055e4b0a4eec245087a277c30b948313c227724efc177055a3d1c19a89dd97c21b4c56649db905e10f45fa84f9866a13e41268cb6933b34843698b36905f267468342c3858620ba4e0c2bb233906564db8b98828b05140ca416d88de05b465b48139026316a4dbc813191526764ce8d2093670ac44768d4d1cb1267662394b51a69205e40b83d8933711246c04897912e34d2281c3f50a05260e180886990d221da485c90b29c525fe46c944092bb1db4615802092ab139ca5e490f8e2a2c32129c25329c9176e4878d20819b03342da85db033a25720afc15f0439254606282a9033602140fd490f9a0e09144878d34924b147c4188300921f24944bf87f312a20f6c4aa8b47121e0fa42788b6492ab25546f7497f924a50cc4954951a8662fd459b842f009d1b1e22986c6924b249469a450388d2140a492c96912a224921b3c34b07ba0d9a4b9c0dd10f925a6a3d94c311ab1e5c46a49658552048a198c331239d257e21789578f1e22a24aac78f243203748ac49518f1e1034623492b966e10bc45c8c8a924b467c570833928ed2456385832d2165243e5a383e316e123f6042801882db05b45fa47f3abda11ac07b8197033a1fca47ac15502ca0062475c61b22f251ec46ad47f2786214a450c6170866111ca858215027e02a42b987712311225e4288c8a85d70cfc1968bba84830e3c3b882ea847f08fc120882e91171d8453f47fb8c261fea442d0f7225e136c89b487d89ce259227bc60b09ce13da25fc4bf154921c638584e710e121de27395b48a170804a0a851f0a1521c6075943690430cf471348098c2215ca3f6c2a905cd1f9e1f18a7e8f57114c3ec87cb0f5638223edc41918fd1cf639e84c48f9f24243ec845323061eea1d6c34b07591ede404915b1be5095e18f82568f4319248c989851c8d1cfe18f83dd06961e82369c60f0dee02f447a89088cf31cfc9814245848a2a8a220c34d072109161228aa50882124c3ca928b0cf11ade35b872b25f51ade7868fe28cf31adc54c4441aa42224434786f10f2a10f4381866d0dd2110454b8a5b0e26299c158845d0cf228c44958201086a1f648ad882f069200042148465242228f233cca6714b62a5ca0f8679133e260ca16444195321c4c21e87950da61102389c79510d51b4e29f94250d6e298451c881314a91ade51f885114d109161228aa50d6e2a32106c3dd04191ade4648a5c84df183ca2d4245954a091435b826f15321e2c369426f84de2a62369d44d134222d453446b7954a091435b8589097e26840828a3e8d6f2a94a2682459532091413746998b5e16cc29788d51bf51a267ed901d0e5e407a2f2c4470bc90dde1bb8a58891b111c38086890efd0916122871d091a1c247f14603a1b2446c26e8ec0848b1e2c12286030d3218f47ed8a8d0686268234cc4470566043434c86b701a645246b586bb0d86475418a846b121d1ade22382b3021a46243b885152b523f6c7b287128d33111c159810d0d32034c8a491d71ad51a6622382b30c26379c36b85150c82555c30e84c48c072a04514899b0d32180a122c61310ce1b4c319863d088e0acc086878b0f6e02a406282451ba23fec3e7866509d61f6cadf900b0d6e1ac4269831502363a123edc59d0e791f3e3e086df2b7d1f068eb839326b91ede159844723120b8c328812702561bfc07880f5006a1dd400c852d12b2177a369c6df0f6e219c22382b3021a1e2c30987c101521f3c122ca81145228dc122860f0da6516a3e7c7db18621aec39e87cf25091f6e090811b0b26555a3e0c4470f8246223dbc7b70f831bc43e047cf823a048418a91c91861039e20180e708011f065468a51067e51da3dbc867088e0acc3c586130efe46248b880a90dfa2964073824514a21b247ef833f15191ece55087af914e29fa39ed5950b2517968bd8a590efd09165408a29146e091453c426f84de12fca2685e48e272a141a1899c8e230acc23389248d332a041a1899a8c07114c713426f897e09bc38e8709208109be25f826f0bcb1454812426f8c2612fc15984470efa1bfc3bd87b3201209bc30185e50c624092301ca91093e2a722f2cde30d56157c67184eb01e24862137c8670c2609bc1598de3088e1dec323902f0c8617d430e85e529ce039c0dd876d1f2e00842c28aa08bcb0acc6f184470ef61aac2b88ce308ce4864981811d26a6222a137c2b31bc6111c3be86ff0ef6254c1628d3b04dd178e76390cd1d450a867db8ec30542447a2f0ca27150a053c53545cd89ba43b22c9c6bb23920c5227fc7af151912362468a41067e297a25fc78f151912f63ed9056891b0cb41948a44888329a452e87cf14650af68aa946c8523139c450427fa2aa581a138c4bd097e19620eec2710b8603940ee8cff04fe05643128797057909fe14881dd01ca05643128cff0f2e09fc3558d872bce) (ReplayFast.packedGroup 6 0x54240578213004a0512337c3f5034e1d9c1ea86c30b6514160c88e6a875f2734579431d8a0a52f2072d34f247a105c0ff40c9914603240728c511bea31b2072c0c9136d033653980e519510326337831d10321cdc23280c90a0620a40668439269e120458083db0c120eba414ccb91832510446e88110e2a11741588a050646094c47f43af996a1c5422e892b0f0a23743d488db105232ac5e48c9509ce0ebc10d85830a11217e42f934e8917122ca714737819227fc06487371146179c3c5928b193d29163b6802112571d8464a47378e6e03244ff473781921cdc2f3878b063a19bca7b94b10cfa078c99048b18e8e0d5a39bcb01291e3062337c0c91146327a281c78d19710c760648a3084b30ca436487368283170c54640c9914605044588df50a0603243b688d30041032622e80c913ce24ac12c94e30b7203746b8821b0cde33fc18e8bd8940b0c8c50248b18282228c6fa8a0f1ba6179a3b1c5bb29b509e62dd8b2e8283228c3b18a45028228a20efc761161d0506520816b116218940ef861b0bba4ea413c81410e3a03cc7944a458ec629143c58a5b03ba28cc2328a6494b7228c5204a4583ba268445a8a98947b1d84503476391461d8c51e8a4183ba2a3251ec4430f164cea3b1c60903ba1d8a2bec4e70af91d8ea2088df106e05643139339275245ec378876314a115f6a79857d0a1128e646b8a76946f077408748a3946e228c62848ff9922358c5e0448b81ba1392066c48b116623fc0a985f1019928de4518807195528c60ee8a74940b1c2c37b8d0a925717544f348a3940a24ac4518a31136d228e0b588a302b128c628189dd990e229c62f48a393ba06844f3808702ca16e457988a303e924264848a5691470f6c4514a25865a0c945fb4a05925611bc2e48a05286611bc3128a2514621e5c59c86ab2bca34bc59788df106e189c2dc85bb13ce2cca518c42f1172201c6914a25a8662894514c1dd1465289621788b903ba2a92502c791140920565908b0513a62c7a1e4cce71662274c5964259887e2774a7080cb04b2564a064d179102a032406183c8940b1f5c4038c3893cf27740b289dd0342021c0fb49df900e2952495c92b18a21e4449589f5125626dca618af30c1236b431649b783ba29a2495c7911256179c4ff492b88de18944958d95125623dca619519136a2f4c511492b8f22179a47bc1dd134121e63b088d710f216a2461c7610bd5225e304879111851cee46b8a028e0f182490644e38072138a35ec19d2641198622d944a8a8b021c0f688f68a4f066494d4525836637c410a43659d723b442688eac868f0bac75f4301882e4c920e0c009000a0702175cddd0c050a4603191f3003909767a88f45039a39ca12dcec121f213547584239808212ba10bc06b037106160038da080d30614223821704b6081c12e82b30cc203dc23580591b1647341888df701960aa435e806912a608e41bb85ed2971097612d8217030a0974945878b22a609e4644871d1fc63f446728c8b04d60bc41488bf285a30d1c43c83008533032c6ae425b842e061422382eb05320acc6af846304b50a661688299173233945fa8c8b0e7634d2175c2d10532070c5be879705a20a640e18e311c790b4610b818505a2454c12e42d1a4320c1c07a824284bb0a640e18797136e085c3558e310a8a0b447f482eb08a6356c12e42eb98d234141948bd485a32c5c4958b3484bb0bac6944217830a085c12e82718566081c33080f700b257b48cb92191ce1097665b829904ba371c1b2821708c606141599433166e33941a58d211732183c1688f0684bb085c0c2836525d606141b2821708c60acc90c80f50486111c388835504ba09dc7228b98842f32dc10b818506ca0a642238dc704e23af444b4271842e0a646458ce51a6a34c41a5870b24c5085e6458cb7112e53a469a8d21053206141b2928b0f1624bc46e88bf0f5250cc59b843308ba080446c956d0f961c2c0a3860f042e02ec0588bf51a620ca427387071a161ee428486f50a4a149c13848979a42225c5cc43658532070c3cb8e3106c902963008775014925263e686008c97183c95845db83f60e0c0fb4299830a176c2238245269e0a6494594450e3a339469a8c8b17322fd4384832904d603ac83494a31e690a662ed82450f160a64a4c918d089611944f34299830a111c2ed8245269e2524065864b05320acc23182e504ca196c8ca8d928533192c0c280cb018a1e2c223934f13be53341d29321046a037408d94a30bda1dfc9ba829890e3117c43849e79a6a348464588711731192e0c2878b088e4d3c37882e10002192c70b80dd19ca348422c887d1a69192e06580c513be0e9499080dd0236528c14ccd3510321db4615871d0e12192c14882991dad277e4ef8d348bcb185c2f24949830a111c2ed8245269e19444a4878b030a111c2ed8245269e279c40c895c93cf34d40c28447269e277e6728d2119162e6422c887092930acc2318e47260600244a48357232e411a4eed4e326d616d21e4c3a50bde17b411a8233083a03cc2da83c90279276e908832d1b9526dea198184933b1c544c1490f9b0607d2417c4310562243a409c59323ad18861a9815728a506c631081b0830b061469a464da4f24d54091464b90321c74384876d216113e693d92a50c950a463848bbb05222f8224aca0111b1)) (q (ReplayFast.packedGroup 6 0x53a4127848a8b530f2430288150916538c06e8af30b52139458845a987922b943eb8af289df0f74587448b962a2bbc3eb8ade879318141e485a9091613bc30cd4d5241516a61e4958312da03dc18b860501f2036c30c85a912ee522c905497781f2123c60946198c0a16a46538ccd029e58222d4c60511d222543e5946902450f2630285a92b0625b407c897f07922c545848619164121e656c94df15d1218607c8b00906720cc2e08ce89067086c3138c65112625b48aa93fa8f0f0c7c3a4c3dd0d8d152640c8b17190e2acc69945399032347a285c8190a1614e431388950f96505410d8c028a73086c63b44ef81f2206465a448b8b76122c285814f0a3e16ec10086271126225441987cb10de1d242a484ef043631ea285c31701ee048c054862710f61d22245c51f0b7603e406495ed12da05fc313889510f253cc2738c9081b7142c06d848b29ca53a406e8cef09ca319a245c0f91366080429c87871852122c5fe478792ee50543ec915512fa1e1a29cccbd184a318c24ac4952881036e07c89b30402560c6778c29017a505427387d90fbe1f2c4198861112a036c29c862693670324ac18c9a8a1727dc07c89b30b76086c631850b17f927de07c89b32bda25b40bf8879197a142c60d49b3819225b44e98c8e81cb067c1fb84b308ca03922d4d5ed12da05fc2d4887590322cca2d4c5bb0c4e224c43a81df0b51094e158871509ca094c18f8b10849f16ec12748158b7648044c843c98b76361c3138893112a455443283c9081e20524bfc0c92b0625b457d89d315e924ae50184950e751eee4e989f68f071c243c1479987ee554a368c43d269d0ebe1d7897e8d030ac418f845b8e2a094a1d7cc27140232fa0e0c31f064a2af206cc1c12a06470406c4349a4023f92125c7090da103e61a483c50d02092c1ac80f901920ebc5ac8aba875f0d645ad824b86b203e41d7845b0692022c1e2875922f6506c37887990d0224ac50488ed063e26cc41c824b22b638bc5ee83db161e1eec6694a09878a506c663858717b924ae1ac80f901160f141a4941b1e4e308a3ccc3c506920fe43cc841d2aa50d261ac80f9019224ac1a483c529862aea495c34906b203e41d783c51256530c50486051ae2195c56e4a0986b203e4045857b06920f14a61827916b924ae07c8349078a530c6c3835901160ebc22d892b08c20d342bd8279078a0fe43158d89112524ae2bd82791b0e0b5c0c88b0e86930d6407c808b0af603241a493f10c12086c1d7434986b203e4045892b0b760f1450483f516ca110c1d783491a592d765ae83ae94130d6407c808b0af60324504892a96cb0d6407c808b0af62c5c495c35901f20ebc22d860912552d7622d892a96b703e40648b5696a3116443e44579caa547422b40f9878a03e4a4c8db69523182457240f9878a530c07c8a9116ae2a445728a910c123702548ca9116a22a4407c8b59891e2e325a8c0f915752d362068b8c886b1fc4593431d891e334a0a2c451086a1824101862b264e3cc416b8893112a263402887cb2ada0c740a24b35a9164f3a548cb3515222cfe4648b388e6f182439b4a91966a2a4433b8d2c95232cd433b8a910c121144216862b1e1e224c1ed898d01f6339a59acb3f078a273459a4b3f878a526458d4b35a9323422592c9af134a1144ad8427984f22cca58bcc430b7630fa586c33d066e2eba4b5c96b1ab22d42585c191105528269f885bb1e4e336a0e7c34d16ba073c47a4989a176163486141cf8416073a07cc3c501f2262418bd5ed033a065c4b680f708d6021c18b498981f2189443fc0f7063103e61e294c308d60f14504834d033e26241fa8b5d24d609dca70917329ca17d407c88f503ea04f42c8803510fe0e3a578c8d719792826578846b078a53845338160830306045044aff86720cd44e54af188d646341e24a67914e2c3c61194d7140d14460108f8b0b1a402a250c1dd02b2128453343c582b20f148a9851092130564533890914592b8e726831495c348d46aa47af8b861eba562c9d5020a2d2a515c6090c0e28aa55ace431129178e76385e3219a3aa475a4a89a3aa4b9a52dc72f1759243e01a93c88e870c5418886b11b79072e0e381ca8a2307743d7890e862f14443a142bb85760c5a044c05f011125ee30d917729111dae3b585ae921f056452d46db856610fc36d44a783ba043c2534829864e417a253c4a722a6032404581dd147e3c9c53f44a794821e440ee88ff0192455c51f44a19e4e29ea1e2c6250b921e5c1e2408b91fe0324250808b172a129c21b934f0eda00844a088511a3d129e53384a715410d2621a860904061c2caf288351c1e23641a4817f0f9650d448743c58d560f12045c4a11512022c41488ff156a25ec5444ab5951223fc06489bb17352ace22e8a0495130564250882911fe455c5444a9d9a5a2a462e38d16951303245c648fd810e23f2543c5b103f5299e0ee8a94894312843c88a6692f7181c4bd4a6794ce2a1a44dcd1b0b8e3432250ca8711fe128447f8a87113633d2543c0c911fe2a1c4038b8c950f03245c04a8582562a06093805b011d29e63048605156529de043801894cf455c47f4a658c1218145964a5f8c1225ea52dc1dd154124ae07594d091ff0ebc62848a380a20512414c78b2b3d0ebe4db80c916c23234a6183ae8e6f26343164145886a) (q (ReplayFast.packedGroup 6 0x2ce4001c12f015e14dc0e180510c1219dc001842f0c1203e4312862d112a227c3e588412282516c49e835f0152144c092400381f2303c3f893811126225444f915b0f962104001913e80a303e40a88adb15aa01443f84151ab9a20fc41b8434825f00545cd845d01d200545a641259f6e4d5409240958c12181c558405188a2227c4208de508b5000e02880f9131624d48a0945b004a04bc0a88095000503a600a8b56815f02bc67e80af1ae203a407c8619193d07063ec814da2b645540a2c94322fd03a658d80af8916070405780db049e30fa057c1c1028a093c10980af190609bc68d87cf19b502be137842f0c12114410188ed063e1eac41c8dd9042a456c8aa823f029a050c057913f04561e142c280e90fa24b82137c42f0e6d084e217860908a2080c38386a50c56224c44a87cb042608541ad82c2849f182430c41458382182407c814515f209bc6524145838605142dd824f0c1218b2127c42f0c1211441018893112a093c8ad823f0f9644fc451822a828b070c0a241c183822b9223dc3dd1615070643081c11072224c23d87f1158d07064308d870c5a10b4228889f108224f472a847b128e0f6c0e044958f9622544a7448b802a122c53c845d1b3218b2245c0f916d1117600a8aba8383070455f8ac288b7114422b8abc889740145c243df82f6082493743c9a3e2352a1d7c17923610eae1a583dd24710e963b7862c8737535c30489fb13f202f4137d4d504dd0e6623b8b0e83271f440c942538862114c33d92970a99005600a947b04a6035c31285170732450c77443998732094c312851701ae2ce4572833b164e02e477b439984a6035c4da8a2304a627a41298a190c4a145c05e86f71dfe2f0c8e5922f1e010cc6304842f1b510c762e087610f050c5e2e08d1684a70e9400a831d04a618241cd831729ca12cc0cf83ab01de18841a28019010e07dc2dc890c862f334c611833118bd094e18e83a5002a13f43128317073253941d580dd15b2094c574439995ce2b5c582833188ba2814673431d874a114c1d7831d07320cc44038c0886630cc4afa8bbe873330e463d82b1063e0e6218ec96d063a308a1d7c01509fa0ebc5728af30d022c3a1d7c96d161d0eaea7284b3033e0fdc077862114ee1a6a1d2c01504da229c22c839b1a3e00541368c43190e2814699439b8c4a0c5a136c5d504d90c5e18b887e84f30f7c1d5426d8a52242a026c42b0e9100561368015009a0f24a6f8c82809b00540268a1a802b0054026867d29c602b4a72826d0b761814313889322aa235c10d8c5e84db005402680f908d6081ca58861b073611243d882b911f5013600a826d01ca09e41d283af08ca10ec02694f50ada16d435e43afa6ae50fc10d8c64874b181413c801501ca09b4a5894f52342054c06185bd0b6a0e949909357075e234ca8043af98ce274c629439988b6334a13cc46f002a03e40afc62511a90396abb95ed01ee17b42fb819d032e1334351815f0031036e07c8c18802b005440c827901ca0e64225860908a6225ca2e833d174d005613c80e5002a036ca6b83c881b7005406483af04f2182410080e501b603e44f88a1d13c6282c495819f07ee539497a8b230e2a05ec32a8fb0802b0ebc13c80e50732112c235860901f2535c3168c3b1822224c44a843322aa1f2c46b8213183a04fc0cf83f703f200542dc875f0f0630f2225d4d7184d0f262f38c00875f09e40728399112e30fa1ccc0e501b6286a13ccb2f01cb036c30280e504f21864064846b08960ebc1e4819f002a1d7c2808398889703e440c89f929ae30321e4c0f90792112ca6b8c12889703e42dd94db13a6302a1e4c7bb14390ebe07c816113f21d8c606439982f20dba13cc0e50c0a036c30c84530c0a03e413c8e0b183109e607c89fe849f114c21782011126225444f91550f962104a9c82150dba39541cc82c281cb093c07280db075e21e440c86d101ca181413c862b11264554a20899115dd0ebe30289af13521c5440c82791f61093e0728453019210ac237860501b6093c569920e849f269c3eb89a881cb036cac180e510ea0582072c6052b06036c13c8a6701ca2c6c235819f002a1d7c280401587ee0052072cae501f2036c072862b113e210423d8453131e2692072cad5118a26aa06dc0e5049e11a406d83f710bd036e12794e90792039406d83af187631f43eb8cf6875f182441980c90866320c3eb87151a720fa45d3424f8792080407280c901b6093c40c83af19aa30ec24a8c7c875f036c4538cda849f0804064850b049e0ebc632424f8192093c1ee848a849f5384225841d0342538c304959b0d4a04fc2dc94ad049e07da285c0c90402142c6328c2719ee20bc65f450b8402142c66a8c3b0e7e31f2285c477091730743eb8c5688ef235c8a689468793039406d8add15da0f2458388a7165220643eb8b128793036c0728aed29ca03742728b1e81cb036c07c9583062e03dc4b680e50c120f2409180a90c5a21ec48943c9992632b422c88c281cb2c1c4538b2881b718141e480c901ca482c21987d90f96455441d889511d211dc06d850b0a9214e223bc8e901921814245845308ee0fa431585c717b5122ea70844b0342538c23b83db28e21c6c3af85b92b5607ec127c0870b6903961e48605049e206424580e51029122e57789811641093e1e486050b52) (ReplayFast.packedGroup 6 0x541398625286623520adc6250572056c289821a857357b407b820708c600540ac831d2aa603e41ff95ed002a118c312955302b2081c07b831d087a0ecc15c85131ad9067600a819c891700544db4435802a0d260ee8a3e863b0acc90c8678843703cc990805d0251067616181dd146605640ee89b71542077454c871504360674a2042ff84e6032451a42598e2a1c245af419d91b223743d4857c832f1bec5b341518566119c90c930301e203d41a28cf881d30fec0fe4015886a000c00a80e90fe605443048d1709822e120a8c015086a182467586fb1a2d03a600a8c731a2e26ec6864015800600543f982b3086a1894074951b08c605445cd8b75032e171c2458b90832f10d4304834882a3182449b40e9802a10d430480e90c5a224c8aa946d086a182400187f30df62e02074c43500061fcc3048d09173610bc074862c815f185c2b989630add005621a8015015e05440cb8a5f0869065e21a8015015e05445cd95e50e16237445f8259169505463048c8d10922d82057c0032a3610d43048819032e03740a880af092e170467082ff17e102be057821a82a3323462f831d190d005621a8609002a054447f90611a1212cc5cd41518c1210cc0ce88491a120544646419d97362e0445c8b60802b18943cb8495000600540ce8434892b000c00a8495204912ce47f8609085e054224ad4e929ca565408f90191d22134c26c84d7201240e481791e3255247fc2b18f5a833b18243168893113e4554420868d128e19fc62f4197887211942409321033a065c0f3896488bb33b465f8cf709ce2e8a22dc3f509e11136215832528dd10d600194331672113424a800308b650cc159846308ba4b0c4498434892b000ca198495094f21c457944959932000a245c2b308c65114a4c951b0c2e1794378877100024c0c70b813b01e203d43ba8345256a188a226c00308b61174a198b271576000c22d94330c4a2bcc27280dd264211340ce819705511176a19951b111e2aea22dc0032866116c58d40e9912603a47038ce688b72ce468986fa88af181c424444d8a26049a13cc70b069609e21cdd14d02890dde196804c839f0fd40e7435b88ce52da04cc45101310d5e3c78914866b108c1bb43198af6234a125c4450495036e00780da828b10ac0a242eb93ae37aa0c1c5b905d50396072818285db172471842d781961b6a161c1dd14550af6104871080b3081c02c427386b2129a045c359011504ee09d88b083bb070c0ee42538f261d32125c20504e5076e1048958822b08243d140e98f22263206dc0170d4501fe3c98d3c802b1fcc06440038006036c00a84a5152201fc00a8dc080ff03a400ac003002a036c07c843d0c2e520c08a81db0dbe01fc4e68bf680ff1824126807f1092345a03fcfbb0d9201fc7dc84d51f6a4724914407f88be18242dc85d50c560b5c2ff8d33112606442c68ce71f6a0fdc8e4807e83b7045430481da822b12945688b39163a0cd4364824a802b045400180db094a005407c8253057a093419a8abb1b362e3215ecaa7091e2d0a129caab091e2d8a08ac0151735036e08a8c3f01b6468405494b1027e045461c82531865036e08a80db0c0a186408a8ae484df10cc137424f86663eba08ac24f05da04540828d2c849f093c50d8115802a0c6408a8b9b0c0a57a208ac31905860cec15e91a10152181431688990f92045218cc24f1446093c00a89c30c0a2122137c605029e09ba18bc3571b450bd654381fc849f093c54e82f501f2266ca5894f52342054c26680851136189437b8b3b062e320c0508318862f171c65189e117bd0bd615e82ed062e2cbc15ec2bd049e171c302861916390bb600a8b910587093c00a85c717090af607c801516d2361c0ed426f956a18aa127c0f9049e09bca58813f234202a415e82031236117c16182ed1a5a094c68b42ed8dee346440781b317be094c5f542c38862000ca5880f9040a10f469194ab092e334c176862718f60d2c44984631b7d0af61618caa84df093c13782bd06b62ce215ec24f1b0e189c15e889284df093c07c82f4849f005412794b1234204fc054826f1719093e00a80f916d2093c3038abb17225364a0a435b9b0e18ac44a87cb24160c5e4e68d2c85eb32e44e68b00858732c41298ca284df2e445c282538c0e127c2e3891710ba21bcafb424f802a2e32109c5bb1a59057e2dd8d1a828b1134a8b4003800651ec07c815f000504be2298f0e8007005409781450426182400180dd08be4da210ac6070f59051658d812f828a000c09780dd0c124e02097c14501d2005409780bd171906060cc8620828b000c22e80dd15ca1144115915b1072115a028c8d90fca22540a2862a800700540018051049e182410a862d112a1f2c6be8180849f26bc5578b11047f181caf44051802a000c1278051110e094c11f89e884a703e41cd89d880a31824028896b29aa516a028c60901f226f402889b8849f093c1298d132bd1094e4d389b10fe2227c4208b24849f268c5548095118908fe3048050842b2d3ca6b89be84272d3c2478b7682a34e04a9982f5290104be04a8abb092a516a028c62d112a227c42087cb28b64504100825280070144001812f166a3092097c48f19e9014658d80038006312409780510006195c6464051825e000c0288c4904de049667387cf1a4502be18b8d3280a3)))) (q (q (ReplayFast.packedGroup 6 0x2e44cd81b30a2e46843ed867d230210a499089230046209452841b3832e2a3205cc19701922a3415e820529ea23c42c84051837a042417680ad032e084451f8a9914ba181c37b80b914a2014440581b28423065c51f80c9151a3c8c54c4197837a08440cb8255047e114c23780c90116000c48c8625059e181c203894b16c50b3e064808b0006246410a85eb0ec22dd20cbc255047e03240458003123208141838b630c0e065a12ac23f085603240458003123201fc30392c9171501fe229807f04aa0cf45a4423f8192022c0018919042a08fc161c8a716e908fe045800301922464a558b80842306f411f821501163c9c108860719a508fe0de845f0422181c064808b00060acc10284672bb608fc18392c310720454655424b820a32a211fc08b295606f410886071201084604595e8837b022c072823f0192022c1088003037a246425282c2837b08140458625000608540de88930496252c4ff424b811623a49a88a130e36282a0dec0c922aa06f418389fe847f084c11f824b094a2682125c9a10192022c0018919058508fe125823f1341092e31287970496085410f8999133e265421586d4837b022c0de42c38116284c1398893059e0324231808b05663692125c85306b2539c0458a1b11d2224c8aa82cf0192022c159824b08ce06f2064c1dd01920ecc10ac08b0006005410f40c9858629a4064808b000610e42bd82c3269e2772064c4350116039421b82c3042a03240458af30f3a31ea21bc2c313e910d61618435047e29a221ac08b01ca0b0ca1d808b0c5a224c8aa86250a2e1c7410a80c91b9e408421a8437075232044aa8c78886f1c246354435811627ac8fd89f287670b0c53443a988a601fa161c1dd0116179c161434b914e1db401081df04de336a161c3b30696022c0018439002a087c9a782c286970d2c1d483b3011600544038a188753022c1d480e5133110c60458ced0f3a2c4a208c08b16321e7467943b38116039447b43a98116005450742158116039410a43a58116230c556434b8116179a11fc08b069501460458050842b08545b0808b0bce273a10ac3a5042a31ec045823e80ff10ac03f42158116085414e8d22874b0e944f9845713dd0e9651189bb14310dbe04580f9043e281c0c8882b07c62752137c08b0b7609ba1b6c08b1add0d2e8e18002869334bc0458b1b141e0e9467a431d86860cfc4ea42ed8116056400d800285ab30d450542cf80062682139c08b0c59094e15987a08427022c072410f8ffa285a045c62505da022c12984370f16343cae783c48117094c3c586ab021e022c6c683c529860fe428682730946120c10f8a4311fe1e9410942738116363412983c529861434b00833301c22342109ca6504261f8a129c10f0a0508461e28996821f18941768a37021e4684054831d0f160844251944526123344b0088291a1d08463c5810f29f610c408791a101521e2ca3f86f1063a10f42438cd108ca0ac41908d0f0f6e0b52087c50d021e18243c5831d2c02290c108944509450846a0c87dd10461f7c40680b708660ccc126825304220b3c3788411294e1de430b874b06da053c696410f8a1a182418e843d0f16334452194190fb21f2c8ad8827112a37cc68788191cce21b49f283db2c1a09ccb0080210c520d2c22a826b021d0c760458d8c85ff077c59942c3914e281a160c9f51386213c50c42899e823cf42c08f3884e301740dc421d81c621ca08ac42b07d20cf4239410f8b0a0ea2059d27927e60872045c78b021e172404580b30a05022ea48808a816728dcb00878b022a1724138881910d610f41ac8487083e343c2868cd101660a245958007000a021c06588a48513182466882e3015257c448940b386b21e2c0598aeb094509ce3c68ce684e3043c4364253886602f437b8524822b50cc475410f8f161894087886b05d9043e08a825304e6143408785030b8656b2129c78d0b921e2c1b788a719cd088e20b95048437178427a81c1828e052c589419da63247640adc0670245045651b94330f1623aa07bc0eb08b9039600a815903ba2a8407281dd002a03dc25086070a0a29fa07bc015078a077407b8607058629b454b8a472866266c4f08a5481ef04540728015078a0774316889314ea2a945288e0701ee29744cd89e081ef077454c8a3314ba03dc111411581ca455c24540f783825642072c01503ba28fc072820708ca067407b95ed02b604541388288833b039400a815903ba067408a82c10f65039600a834904a6086c00a815903ba03943d9421b802a0774546821b002a077417f825302b20ecc5308a9514aa23b418f883f106e23a454982c106390ece303821b002a077453480150c5a227c42083b28437094c923821a84a710d412980f7002a077424a8a830716289c3f8848f1126294c90c91551471125624a8497002a077454c4497802a28a416181dd176618b224ac9030e0a0054161948084a7077400a82ff03ba094c00a8a8c84a70054161801503ba29a4215825315490ece0ee88ed13bd0c76541804d14f5045600a8159022a55dcaf680e50bda223cb05932301f2497a08ac01508ca09cc21d94b128664c3c71181150dd22a7a144c01502b2077418e80f914e909c60ce95ed01ee0d6400a81dd02b21194312827127521774aa983ff077e193427c828914a10ae649184808437) (q (ReplayFast.packedGroup 6 0x52cc62880b9019a14fca59801529522da43358c94819b02e400a94b3019a03b465c878f296622d465540eda96627fa066c0b92966005464f40b9802a012404ac00300262882024c003196d005600a80950a7e332402480cd18da10ac5378c5f191a0f743c786c68093033404a80b9002a52c40a991a128f6112430a861f0af60814076867d0f624c7404f860112f6012429a40eda962054c8d0947b08920cac22786151992187c1ac857b040a2b2c06384eb0c0214d43a086af10a61bc43c5804d28ea339a05cc095002a33242bd876d0a7e02e2072c0032b41025600180cd0af6015c04a8796819b27d402a8015019a1e2c48240cd819a015400a8cc9140e013406fc32d1445033600a80550a7e283a064c057144102e618c8020812b52ac4ae408b8006322a012c49f1fad005600a802516c227d404592ff1919022e3c58105191901fe1a18e28804b0054012807f17361c741ab407f804a1e2c5cd892f11c221042268b4a804b51ec012807f10a651fc1ac94e724da0d5c511407f8f16288c4388a18804b037c700401b83221d847854015804a006ca0f93ef094a0d643ca88912a4252a41bc810329ce024c13d801503da01fc5b080e101da2efa03fc07f16ea08745a5407f81be03b43358bce802b0054511401b804a000c25280551916000c5cc80031a42000c10180570f1652c409f807f0a3e182c69a949d20d62364378886f00361ee203fc0031a5501560018a2080a3000c68340259702283c6848c6d0047037c385832f02061c7479a401b89da153a00ac9f513aa09e4503400380a2114c00183c5042a022c01186091186008c02880150662000c04580f901920acc00d802519cd005602880230c12114c001808b078a0854461805100060f140118609011603e406482b3002a006c0128408804701440458003078a085402a807f11ae237c470883710821fc434f8023158d01fe0288003011603e406482b3003600940118ce7160a181c37d405580a2000c04580f9078a032415980150036009410a80232a3226b43b0884480a301443048003011603e41e280c90566006c0128215293218b4449889522aa219446b8af1081e339a028c003011603e41e280c90566006c01282152932008c58184590ec2198c5884025887e313200dc003078a0854012805100360b0a028c003078a0854045801501f20324a4c8f2708b6331c217888706dd009600183c5042a022c07c80c92932008c0128aaf08b6114c04a83a4804b008c001808b078a0854793801b160a339c30381df2a5d006e00183c5011603e422d80c88007022c0728003004a28c2001c02500a208540458003003610e49a78a4480a3014401280b900a201fc04586090c5a224c02a889480ff01fc02840b980fe0774066833114d501fe304802513f21bec4fe40558f9621948aa8215011618240128055066238746544055993a103c64b4051804a008c5804025811603940288025043e015404581dd05da2874a6b8a5680ab0094028802303ba0bb4516402580a20094011808b0af6170c9a18055146501460288025042a02e4045800300361db421e80c900fe182415984630b72008c139851b112a10a43e5813b288a22841a540b98da2014604580e5004a014405c812f08560f842a6883b0f961ebc0cb412f842a022c23b802302860e6205cc0511482022c0018215003602ae18c88ba80a3084c0558051004a02e4097815902c104be304808b08a64ac42bd8055268502e60a0838a8157009410a808b0006014405c80ab0c2e114c06482b3088e1824233808b0c4a1e5c3bd877d240a1d4460b89528157022c9a8879d02bd01461098023163604bc4da40258426009201dc5dd1ea100960458025015600ec304862b112622548aa87cb290a2684a6d879d00a2297201dc0ab0075064e3848b388157022c10a80ab0d52224c8aa88d70287281c3ce8cd28157022c001801b0eda01fe10a802303be0082028c08b043e235c53d40258116009402886090c5622543e59485134201563ce8a9880a3009401dc02314510096064803b0116000c02895d30116182435488950f96244ca858143004a224c31281b30f3a02ac3cb808b0006032415984470386119c1ca86170c4a1dec3be875112a609dc93f807f033e145c7d2907300aa08f40c9407f80fe2dda0d9c08b0172114c383831d144502e6011834880a3032404580032ba6014405c8023025f34bc1d48b388173022c10a80231622181c3f88893112a4554432840f1631014601189b48077008c6c3808b0c56224c44a889f22aa1f2c42080b90856114caec812f1e621d7c1ed83e90e0a022c229842b08f2065c46b80231b0e00ec67383430e7609bc4d6403b83ba032401d8051132500ee1ad827708ce022c0018527088e0acc28d835512a60ba401d82e48173008c6c3808b0c5622543e580b9032f07740118215043e242205cc0b900460bb41a540b98172065c17686250bba2e220cbc08b0192574c00140b98046361c045862b112a1f2c449886522aa0b54208843104de103c588402383ba008a028c453075204545274023804611bc3128797037a04241b64023832e0f140de810901160bb4056802314e629b430382310fe1008e0cb805100462a92028c1bd02120bb40cb87b2804706f408482ed032e112430d83c5040a0324312846700a2) (ReplayFast.packedGroup 6 0x18f404142eb88c6106c24042b98b6e22bc6a08d511a860a3c6a2409d8a7e02741bc8054813b027421d853f00263af2134c32704ad06be17582ce813b0ddc04e932108ca08d42f691ab04d200e41bc843b1b2206bc1b082b306dd06be29f851706d902761bc80ad002a119421d8205035e215c70d85ed23564c8c01c83b1013a0ae421443798a7e01a21bbc53f03290dbe232843b040a0dbc11a813708510dbe232843b0bda388c991436d8e3a0d44810416d80a202540b643678702100a023c43f085236cc02380cb06b50a2e85b906d0516421a022c2a900320b9c8f6804486b7105c8d4435783ce15121aac08504f90ab626d888110850a1e8138583201d03f673e81091f8639ec1438faf100a22bc07e8b9683bf110c3bd874b055a077c68442d189ce182c24f880283bf110cafd82d1048a0fe4a5495c7090a508c23181df171e0d5469241df83be1c7468e89411a224cc424f90f485a334b4afd82d1040218340a483570292183422f854b1a650d5e5c98b8b09ce551a168d5fb06ae2e4c55c849108c6118412c82d116e50d5e10183571a462ce430584e7283e04fcaa3435790aa2cc21aacc810cd6339a156c61d0c8a14541b58d088007000c156416d800605b21a8c0031911091600182448697000caa6434980060d421a3c003143d0cde0018d208663000c50a432b8006173a18fc00315350c760018c148633000c53842ed800632ba16ac003145d0b3e0018aa28563000c4f2427b80062d4a13cc003149909ce0018bc484df000c5dd425780062eaa12ac003168d094e0018bcc8497000c57e423f80062b3211ec00317c1068e0018d34830353040b181810bb2030c0d188fd03ed08c60b487590ae508ae3ac80ae843f3dcc7bf84d11ef1087674888e7205d046e04d811b2555085630a917901f5084e003800505ae041a106c329064a28320f8c41526b5004e0018012832b000c4ae415180062cda092c0031fe239fc7c381fb039a091204cc121246d01360268069800601a2026c151009a2324699404d82a202646648867024a08044338cc90b3e07c4026878f23b2084a026c867085a06543c3804d067232320cac8671992339c62f892f11b2202c0ca8cd283e3114c2168c511972325418f82b10f1e1c2c49788350d8e23741cb8b82824b10b45808b0f15e62ce43c787868133054459f81f101322e6ca5a8b8c8133083445381250f1e348c04c8bf6824b2324092420d919232e20f8c151167e07c45b08b9b0f1e24bc46c880b032a2e320f8c151167e07c4106809904ae2efa106c25718a107c612b8c7a837b3d5c83e802082a305440de41dd88a210bc4ed415182a2114c5808cb5197210bc3c788a711723254628921912e632aa0a8c42b03e208540a88b951a662ccc68f878f10e2257cb018c8707ba087a0a8c00300d21764229842b02a21e3c10e81dd041a2c9c43e80dd24322c3c2778670841b1e3c215820d12ae0fa410fd15901ba48645e741dd84061e3c229871d045622e463d8709289e139c3078e0f03ba40aa10ec78f08a62e34384944f11ba1ea443b8b8482a3000c03485d91736348c27388a719ce060440f8c8d0566119c90c8a890bca2fdc0508b9f010e054210ac21d1a662ccc693878f042a0fa45f8421d843e0872115c4a7164d087e10f83e917d62b44905822784fe1f6210fc78f085622a210ec4531a5a2e6c59c920b114e1f64673915b0456037490c93ea842b18346a741f18006114c034859f19921fcc0f88d33190e33843c7832d0736513a0f8d1d90eda084c3c781f084271c743b68d1719ce3234a1e942883e31c7422981df03e20846384944f096e237488b87a90ec221dc66941f199960ddc63941df9a46345c673899d191907762bf88d8837b06f42298c3918863124619870910d2513a0dec78f189106cea2788e1108211d20cfcb0d093a342207dc19f0c2a005407d80ac833f04bc4b44183868e060c86b86028193000c064414380063452097c13b002a02b440c8445025e0acc23194ab04a6118c10284290d9a52c2097c015015a04bc0a14197a21e43bc2679128829b4f4402a41438006553436f8c890e3a40ca09dc015015a0334097c61501f71454a5740578006015a03fc00319c9005600a94b30129005600a814301f604ec03f8143002a2584097413b80fe327a097c9ff16d204bc3c78cb8825f092c0768cb881570fec0fd407f802a01fc3c594fb028601fc097878b120a02ac3c78ce702762e6a055c57b015504be03f878b028600542338615040a1124a3d885328fe1a3c3ae835505661f6a03fc143002a01fc07dc4a50f2a2244a909445278501fe07d8143029a00544b0807f16ea270c0978b9a80ff46840548453085601fc1b38a06829b03ec0a18015198e283c4b088d71702237c0c887eb01c2089a03fc47b00fe339a07dc1970856050c66480fb1736067c5a540fb832e050c00a80fb14460534624899b066e365c5fb414d88ce0acc153827517ee49fc1f48839212903ee0cb94b108a210ac00a81b3068611e441c80fb029a07c47ee41b3885627540cfc3e9009d065e0a18d09141e33240afc105170103b622f80ec8287000c2bd814312b905660018bf4828752ac06641418006311a09dc3dd075904be1a1804c81f31e3c229856481db038443e40cd8006568451040b980062e6200ac0150172))) (q (ReplayFast.packedGroup 6 0x3e48af8d0b10760374382880b27ba0abc494413199960e54098847b8686345a23cd44d02750aee27586eb057511de257953b09590536094814c88eb219c0344473896a55fc26784d5210d115e0df917504890e8e0a0819580ae115ca8d8473032a01a402a845d08c60e8a239c19500ae1e2c05c91570115065640c819487471e2c03f80490172054419b84330746506222ec069012911660958129018a367a0cad51b0329115e034812fa98604ba02bc0570749113e40c819487570eac50e444d83863c4478c8f131e3607b41568f02846f1854826847d2292016c11b43e387c65134226844e88ab1d649d1444f867e1b7c7ef444d8d92257c58e44438bae07da023c243008d11063678bcb22dd10fe07080b884d309a40454437802601220c4ce7d03123d1a21ac147016a3d1c91f8ee28863108c73744298b261322203c40704891046060888a86af02141ab440fa87a339a204c65f2a85101e0bb81be86230c444e0831487db012416783ed02b10fce3898068849b32e45a4824d16a90fa6309806887cf471404743e588ce51421e2c467102d0ece1d989388437288c3c78a0e8383086c0e08af6876747bc0209160829732e40a3814a875b0eb47b88f7d09b63dea1d6c3ad1f02133c7bb43ad89aa0eb21d8c4ab23da553a1d6c4d11ee90ea6881912309a24382190c6370b350bb685a90bb09a63a820a4c14905d909a61908268874b01a402a42ad8a820ab21cdc23f016e08f21ccc051289a2c6a120c6ab0eb209041b8c37108010e5e1f78d0881d740140758bbe84b7096c87c84e109ae43ea1cac78f1a2d0e2e7ab8e0c871340ac74681cd1f250de62b991eb0d5d0dde2f7884c85fb0bf45ec4371887e11021b7d28709610db633a90be86cb16042c18fa886973e4474581c51ea90d1e36f8c3086630fbc1f38cc685fb0fbc1f28bce84bb10041c441c984ba07240e281d31f19072674381c91ced0bae34a86ae859b1b2416c42b997e2229c5e742b196fe348c2738b190c1e340427d8c6a854f16d498e427984f22f42146cc6b16fe1c5427380eb19b21982141c427129109e65eb8b4110e22ec2136cb7718c633bc3358cbc84d7261ca57418f8332063a12ac085010e048408f897511f9094ea598244829732e40a58b2c845718742eb895a8423184caee420ba1ee44dc44284df0b3a4c6476c420986ca082426c84d321d9082688684df21a105ae88a872f2219013e034816b01620cb4027870b10ce1c7436f90a6836706cca988e9a83674be426e84d72101068699a81a12122138484941a189ae1364850416babf605ac66495fb0162219c386871d009e1db446986df226905ae2eb80aa828b05140a195fb19d502aea7494e30342279c48580ef0a6223f40554145828602c419688670e3a31c47f1404f999202c402786c902d60cb45e7878f2c0e51dc46d88e10de21e9c4208145179245ec5f5942104162fc20b5d5fb17b1013eafd8ceb10ce31c466480b117be113c1968ccb0f1e51041f1826b11ba013c40882fc81772fac2e58bde816357ec05d816b01620914433960711ba1ea446d87a70e12321c63985c5096e143c28480dd0bd23b7c98e416b90ce31b4058816b048a219c0d985d3190506ce43394e908a606cc62b8c55250e14a4141878f10fa2c3c06e864b046e08ac62541b390ce0f9410484530f1e08441298aed03665134600425390ce0a0c57942118f1e23048db883884134a1c95d864715da1e2c384842f1a7105ae058886714d205ac05d886704120844a7484530f1e094c1f28d5b15e5094e1138ae682d702ec10482110a6e02c40b586150c3e4c3c34391a10f7a076a108c0b110ce298c229878f04222bbca268c0303660f941f58c5911c6313a108c8670162089c53142098a3e02ec05888670e3a082430584e7048a16fc10887090f1e581c46c87b91ca218f473142118412139c30588670e3a147c05d87092c0e392c41840bb90ce31b2058c20910ce02c46648c5e8163219c38e80b12bf60842058c4e70e12116405d860b0f1e52d443e80dd29c602c46ed8924816302ec2cf886718060a9c57780b118dd0846384845910ce187c1088c670bae538c06e887d0f16184c32142119306318205dc8670176320c2cf8cc910ce1efc136878b0eda1c748ec8c8718be116410840bb90ce31ca058c42f093e139c307820104fe216c27b945f017602c437986f5289e1c2446c88dd0f7255b43d485210a46142425c84bb0cb1089e11383708417175c4f3420990ce31ea0e8c60f08be547a0e3c141049a01220c4cab7227503fe7c18fab038e431a041cac11cee07447a2407b91220cc415886f7068d01960c3818916e500a604182090836081410384630052028407a89330016120401c803d023a091403281b91b5606dc1f983bf05721c3c2f985fd0ae2174c17540659b3a34fc0e28db08053106c23184810a36000437880830412081403d91a3000a019402d80d104be05cc2db8029134a27144c989c9028e35cc166407b8416081c1f980ff040e082404181b700021bc4032805b1a7e224403d8dc5051a370a03dc20704f2095403d8252857316dc15c8005003d020e04182eb8dbe0d2c6eb408385d60fdc36f86fd01064b746a48bf681071b7c37e842708c60c4c68b82eb08361b7c1fb82090416118c03285790032002c243803d1242) (q (ReplayFast.packedGroup 6 0x1e7c65c922106c508c63b6840f0751052e122814b061e2a0401a93a31cb9052e1cb814b08063daa117c2a9076d076610986df03b1084e00683e900d2111c48385d9010e02142fa864705d602bc11885710eaa1dc413281570fd907660349287001a51341f48447048a348c117878b0f2a07643bf870105aa18cc07c931905da0bd491d8213048301a41f484470efe1e54006830f150200d4120430f85c20dc41c742f5850604342bb42ed80d218cc37880010aae15843ba95350146049a16ac3e900d25134122822f0f161e54943925d029d076603492871672183c03883e90e961d6465c849d07d610cc16a925d2a161f743ea882303b20da4251840b0c950b5694a856701f24c6410f422f80d24a1c006944d07d2111c3bd86470d564a542b380f92632084e24e821e83a31dd4174414f967234245cd8d33072e10bcae140a58ca20fa422380170a5a0292092c3990f1e33d46818b8103a2327a079cd231a5a34245cd8bff1a6503be38486ac801b00341f48125030612349c282d480c735ac07c40198b9612ca006c129024a01a41f486f9001a52bc079400d801a018c07a80f107e611d40928019057a03bc1fe83e1077a06ec2d182ed01f103be03180f501e2006415e800d029e090c22383f3056611d41f48db304920c3c07781db0376100412e838d048a0e041c540ef80c60af407780f1056611d40928069088e197433286ff0d5e0b9461b82f503761b6424a400d829e03bc03180f5048603c4159847500d251341f48447045e05dc109824900320034a49860109d61b9c35782f505c908be0a780ef00c603d4078812500d251341f494af11ea04acaca80cb06b20f7c246949f0dad053e03481250c3a03ceaca829281df018c03481250ba61cf41494063824a01a41f4814f0bb2174caca8359091a1b5c33280f300c60a4430f80ef045e04ac2759185055103ce1f4812506b21234034814f0dae19940798243074e187c0778235025613ac20e82a90ac2514a1d3c5d9048a174c1d340f380d2053c2ec82450ba603cc1d3c71d20423e2c12cc259030e4cc20a7c14f018a04aa0a7c14f020e019c16ac12505271b7c1ac415d802e0044083414f824a01a4a2683e9088e081cafd861f01de03cc09586450552032c350815d0526107411783a70efe1bfc170877503b604d41c883bd07fa013402782d5163232e40a78cfa877b07d412283e115810e9e1f484470ee20b9434b82f50c02487c09a875d070207d4122838b85fa2b0217ac5fb09d604f41c393ac8527081c0349303026e3ef20aec41f0f9a4612092c1250972158c149412582ba0b74092812885bb4ffc0344125824a0a4e09583e9088e5582092c06907d249741498213052645ec0ae82f50eb2111c09586f1000203141d382dd08ae52942d88db3249a0bf4092429380d2057417a83e924ba111c7108379048a4a1c0df835d052604921bcc0cb06f10bd617a812a82bb05740954379a3d206121b7c0170ee905761f48455088e558406584b900d25484094837706f20dbc05082bd02ae05741fe436f8252115422384b901960fa4034837706f216c43bf870106de0b741709561018a497437880010ef61e2ca90944d08b2041c033838b02d201348318278871701a438e813f07b65134122888d260611b41de838912fa4cc41c5825889730fa4223877f0de200043bd80690c6604ac06295610aa61dd222ac6950256032c2574183830603e20e0c14b03820cb46ef417182e2115225bc78f170112ce6968cfd12be2cba253cbeb067e33f21ccc78f0731128e5bf81871a010e5e1cb8bf687d732e41f58d088943091436f901d203e125c7a7849d9972051c59c44978e5e3f6a24ac5a306b10d8e1b18fb685ab03e416a91f92c090bae94982eb095d12461f486130129123e2fd85311d4a00621f1d1c9006a018498c84c9085245f4248848f011a023ca71866f0f2a0b641798c8d18da0f8c62f44918c7a175ca3e448f8992196c90b448ba3c61b7c098448581f2354c8044483896e03e223dc78b00ad11ce19d834104ad0b2e19981408383070c0e042c9947a2872163cef5058e3bcc1648efc858f0b1c165905c885b440486f84d122410cc649381470fa50bf617e83310fce2a3217ec2fd14a101e603c80f884b7096c07c43ed80d64a8a1cacc3101f10d664bc80f8863b178c07c42bf802606541ac82bf06390d660ac835907da06540e342bf857e071c0ac431f816e496218cd2c725dd05160a287310e5a3f7a0a2cfe90e5e40e20a1c4530cd220e48aa83eb08de486c3cd882b02fe1d7c03e816081f3051467580f91866232468b40f9828a33ac07c8a110286513458e842f1a2e580c5ef40f981f22c740a28ceb072a114c686847b1c4d03e60a28ceb072a050c07c8b851a1a22d44b08c7281f3051407c8cea828b345c0a181452bf62e141558d0c828b284468b8145170a0fcc63988511a190b5673a8f7309be3dfa157d1d9001e00448c541cb83920912041cac10396020a14ec177049749d412241498bee190a001c00305aa0c640a7831e8007000c0a4824a826311ccac4957e81f3114468680f9108e2c7207cc0f9028611bc08482150262091207cc3951a1a050c228846f0212345c4558b1d040a08542248245053a31cc07c8c3305660c1c5ef809101ce0d7471b40f98686114421686f72b9a) (ReplayFast.packedGroup 6 0x116034861d07d2190c02180eb088e052c05581fd03f6011412081a50336254412194f90245052e0218069289a111c1228407037e05d4065803f05321dc451d404587d2111c1d8804301f2082c0fd404381d601a400680f9289a0fa422380430efe1dec37886ff0e0218d431e800101e2180402283b1008e04342978953029602ac0a7820b03ed053e07c824102f60dfc36f85e3098608ba0a5c63d008e043431a80f9289a09140a58175029e032c12082e3083e082c11a414b81f2082c0e4410da73a0312023c1350272072a022c069001a111c1f480430ef618d43bf86f100021bfc07886010c7a1e2c38080eb289a0ecc2968045021a15d4023814f05c6039c0a5414f86fe4f4a0a5c10d01f25134065814b27ce35aa0a5c24501f20a9c36f814b059a053a0a5d02702aa17149984047821a03e4a268169009a059c0f182a700c6544c39e897d05620b340aa404587d2111c021877f00d200343bd8701076603aca2682b3269a0b6c091819d008a4a4c0b88379008e0914027804d1a11011e0e18402808b18f4031404381d601a400680f907d2111c0238043041201143ac82130c3a187c31a877d02960acc9a682db024606741bc82eb1ad5052e30f861d01f204342b8824102960612120c03f06f2138a0c2c61d021a18d430f85f90bee51340b9804d00c61cf40c282b08427010c10480450eb2011c034944d07d2111c141810d0ae2084c37886ff0ee20004a07860109d6001c00b81728427010c1f48209008a0a0c2f2420980d200341f484470e021a5c3be82e50c6a0a0a022c3e900d2111c1d88047008a187406294e70706084c03140c581f21b5c26285e2808b0fa40348043008e0a0c02286010c86111c3b882e905ca03141c093ad09d501161f48283088e194400086f106e5010e2fa85fb0bfa010c2b489308087010c02380628087010c1f484470412011c0758241275a0112120c5290aba084e9f381cb83ee072a022d1c90e8217f42fa83fb08060cd452c841f008a0abc9f3855d03ed01162fe85fb0b4a169c1ec404387d2111c10487410bfa17d402380f90eb2010c1ba838307021d5c172841f056a0adc6c286df0bc60abc26181db0089082e2d38d6a841317d4023806907d205763b88642808f01a400680f907d2111c31e86311bd21df437886ff0e020004078855f243e011c3ae895305660e04171811d0b260d1a078d53509d6028c091404787d2111c00680690c7a1df437880010c6203ac0238423083e0ad43e68283269a157c90f849b024608d46cf815d0a6a175c2cc83d90801011e1f48447001a01a431e877d0de2000438086ff1bd218c407580470bae076c07880cb023a54d417082a9119a1804190953d00de24b41dc837504b903c61f48447001a01a431e877d0de2000437f863105c6048c1c0892d14921802023c0f9008e06741a340478de2000408e9535008e08cc300855f243e126a023c6f100020314a9a86010abe487c2ef85350eba00441fa846d008d03ae034800d289a0fa4223836b07e61e54448952105ba4ff438e8701083e1084086804b01d6032ca9a80f107f2061431885d91941061638486df01f2178c38e820b02aa1ccc7f141558e3a3b442e6902681e34ff423084212a421e54afd80f9048a03c4321861d037607241c18173029700448ec8d6a81e354843ca80f90c62157c2ef953d0dbe533c104872b0f6903ae223800d00d2548416e93fd083e012c1f995fb05c6048c1c0818526e9012e090848905c50036034800d01e2012c3ca82dd03e6191a025c14b001a03c403486df07d252bc98c8213088e0ec407c80eb009e5744025833f05b1012e38e897d0095052e00680f100d21b7c1f494af2632084c22383b101f2021404380eb289a0fcc0a58017057a1db41d488d3009a0554124824103e607a41c693930d1217d43b8864484831b7c118d55701f103c6034844701e20b5415985e505ea1dc41188377015d08c607882d50566179417a87710462111c378800101ce01a49438245001a0bb407c93190dbe0434120835d0d9d0bd611882d50566111c07885e50de2000407382450d560d747f742d58e3a55d4075423180d203c43ca82dd27fa1aac11840f187d201a407887950c8e51e42ef421fa3a6023a078c00d088e1b7c078871d08ea0acc10f80cb006a0de4093421f811e0f9420082fd1fdd07660048011011d052e15480a1024d03c6075901d1d663f6a075c0eb08ea1c74356902081d701a400681d9043e03c416a814b07d2177ca3c8771289a556469194970236032c07c82450dbe023c1cb8f1700c2017c8e98441203a351c250840106ce0c1c91480ea85ab0fa4034846f0f2a0b749fe81df046311841ff40f1829601a41f480f10c8a1dc40ec800d043e07ccaac86df01f252bc98c82311992348ca2694971fde046c80e8f1724323f6c15280ea81e301a40ec800d043e052caac86df01f20fa4a579319046207a404281ef010e111c2fa85f70c663b6c824877d11fa0aa405380f105c61c7491081df0d5a32345128fe2843f003403483e90c82187410f414b80d20fa40a586410c3a003410fc0f926321b7caab414b87d2111c3bf86f100021dec0ec800d00d25134319814b006607bc0ba949306dd052e36f8069088e0fa40ec800d0efe1c049189521289a03e40a594af03e64c64216821f0462))))) (q (q (q (ReplayFast.packedGroup 6 0x13c04c86c9054a348c0128d2c81332fc428f8bea809f013c3648beb05a22f8a027cd2305a234b2025c085010e02643ae82830a66494a022c069001a010c22380190c7a0fa43bd802703e6176436f80450032111c1f4800d00d218f402180270dbe07a42ec81f30efa1c0437f813501d61dec3a990391fbe3ffc7c7847103be1adc0be924507aa32ec0104027888e0fa40068069003218f43bd8043289a009c2b391d325ad009e223800d07d201a400c863d0ef6010c318804f0aaa0a0c02586ab0dbe04d408f80eb01f2009c90c83e10d9d009e223800d07d201a400c863d0ef6010c318804f0aaa0a0c02586df026a03e436780690086003408f8019009e174c1f484470c7a1df437f877b02421944318855f09d6005c04185550506012c3558245004e03ac1f581250e3a1c2407f404f888e01a400680430dbe009c09a804f014a047c38e90331e36141c80740a581f21c741668d23014a1ab480140a5893e34b2027c069001a0fa422380190c7a010c3bd86df023e03ac07c82b32432012c17e8440808b110407c4027888e003403480190c62010c090811f248608cc20f928f05c500660068043023e04840348019008a009c30f924308d22a2a013c045008600640198069001a111c09a811f024203ac07c944d004e013c12280ab0022017c0b986df01ce0b8c9c580a524320bf436740e781f21b7c15980a58e3a0292055c447001a010c00c8027009e4b5a052ce3505e61714643404f80660484042816902ae2ee49298098804f0064021804509d201a40068447026a047c09080eb01f251341f480a50bee18d4752877d0ef602ac04281ed04aa23d49de812d02660264026841f056625f40ff871d079e09b4027849f21723bec8458f3720de434482d8027116d02ae22383e900d2003405286350ef600640218135024203e4a268177070e47a438e80ef2056400c2679012814b01a4006804307d2190c022878b088e04d408f80f90dbe04c405280ab243203da055c76d05720cfc0a740a580d2003436f8043088e04d408f80eb01f2513467e80a524321c744be827905621b2481940a58eda234c68190e919e9011602180190066003408f812100d2513430e8045043e00cc04281e1091e16ba022c069001a010c1f4861d0c86111c09a81211cd247bc0528e92803301a40218447026a03ac07c80450156091400c80e70b9633f200cc069001a010c0228447023e048407c8139003211d4921841f05c634b4641832d0915006609c806900860fa400c861d0c861e2c0228447026a03e4a26814b0dbe03cc098414b815601a4006804307d2006430e811f0242111c90c91890d3246d437f81da81cf039c07c413980d2010c055824501f2172c223813501cf1b7c71a40ab80d2003402183e900321874321878b008a111c09a811f024203ac07c80ab010e021436f848f02620a0c2d685af05d220748e3817f03ce0c5407380f785b20c9419f8c8c81e703cc5648bb7168a07745f440f3864a0cfc64040e784f203cc14680e706523192079cd230652318a073c28d093e0b34145404f98ca03dc5bc40198032010c006806907d2013c32185f704aa111c3bd85f501ce066409a80eb01f21b7c3b6813102aa008415c833f11a5039e042808703f23b6c02540198032039c12280eb080249d200cc0e700d20034122804307d2013c321861f008a047c07580f9289a486493a83db0dbe006407940e780d2010c1f4804f0c86187c0b3404f80d2003402181210ca2047c31a80e70296490c0f8846902aa013c0418d7502721dd20a5c04300ba01a400686350242194408f83e9088e057404191c5002e04e40a581d082bb010c02e8069001a18d409083e9088e021c0a582e90ee205720b3c05d07cd057602e808703ce052c04c95f9069e0e320a5c2830272494a073c069008a00340218447026a047c09080eb01f2513498e80e7048a1b7c098814b05ce0b8c3b882b327461c74026897d05620b34819414b81f21b7c1d681f907d212243bf92212bf2052c0aac76d029f103c010414b82961b2415c414b832e409c2a184a681cf010c0e181d900d251340068043008a03ac08f931d01e6070c31a84470242194407c814b0ee2053c20e841f0dbe05541ed80e700330b3400c902682ab0e3414e414f808a01a400686350296070c02181210ca20fa4223814f05061dd4171800f280d053e0228069001a18d40a587710e02513402180eb088e04d40908651023e03e429a8667232e1d1c36b91bb05be04c41d683910381052e00680430242194403483e9088e1abc17487cd29760a0a022c069001a010c2238135023e04841f480450aea15c483b8d670ee217ec12a82e7048a020c2449274826b00dc175408380ba397c92a81b8808b1df432188f9266d010e022804301064724a8993e70a3a363c1ea82b881070fa42238043010602bc4b180628197028418a40af83fa06fc1224083808a010c034800d07d2111c31e86310efa1dec37886ff000203c4300855f243e126c29a813503ea020c1224045808601a4006944d07d2111c30e80450c7a175c2e9877d0ef6091437886ff0002076c078832101061fe40ba80cb04820b8c20f8fbc808b01a430e83e9088e011429480af05061d640ae8a58808b0fa403484470762187407c8045002e00440ed8c050cba1994a8a86d70bc5) (ReplayFast.packedGroup 6 0x35dc12d426384c60542069c0d3258e06e215cc17d02ea057473e8fdf262e3f5a15bc6df26164004818816920210996264865b2632048403080350826099404783e326d6175c0a4825484db436c88e816921f9097615b825d04da05d486742b7a1ca449c0b49106856b114445542af8b1a3e62154c39d004100be01784a881bf4ccc15485188033006450780df13e90aa6034863d26650a76742817120150a6611e863d03bd031614c861523564c8c45987951122548416e864f0d1e4c6c381866d2596191c09080c48533340c68f8d330c2a22cca5a8c42851b196c45e800f23ad0a2e0b89112850f0c7494982788507342461786f719e909f63b893f884f309e413e8175030a3b2213eceb7014a441a13ccecf224e05f4885427384e63b24755818b1d9d09ce13990e5014a43aa139c19701f2449a0a9c153209909b612e90ea83830f4c1a281c084d71db4010829502b305645f84269830a3a120f6c1ed1d09084e74381751d05082e74482131d0d08269dc83d302550506104863b0416407205ac0b50281098e0a3843684bb062c0ae910a849702a4400424983460154a3f878b0487041405c4241a39600a203fc07f04821f64a0c8336848311ec8db81a2847f14647f7423da0163fec0b4901c8053118c15984390c92464c014898523120b8c1bd9446845f024410841b5836a052e0a581690316424210ac23d04e6085411f421f866e02dc0a84215a832502418f421383163a02108c6df0729009610881091dde0092108c71300a107fe8ca84b0802b005405641eda03a065c7fd41e783ce29f45ec41e7867a0d0468441e3806200d41ad41d18956077a0d5c1ab03a200660848a6f00310746afd81ab03a206541a441d184d206ae028846b29c233240e881aa83b3077c020891083a311ac9fe41ab821205843b6802111a60cf40acc761179d0146084815900aa0cf419983a300a1040604d9257035604020cdc037095e196c2644191a6325654094413d8822008208ac5d1022a42f42c690c4822b160c1b640d1a38a034447940ff8c2a0054a1580ac8187120c805406d809e0454115804f0dbe0fe408a81e707ee07cc061960d027a4c6403680ff004104f63a783db0896045c09e8cb919ce50b43c58670827b0f6c0cc8bc9179e064433887610e663e6a08bcd3303322fc207fc6df12822fc47ef832907e6321a061c04f022a07cc3ca90d2809f04540f381f303da013c98e813d0336380a027c6df009e04540f381f303da112c7a99027018603fc5ca811703a20f5c01040c388962e442a18541206a55647ff40a7930e50aa050c97d1fc5013e36f81d9022a07cc0f6804f06ee0702027c51503b200dc97888f9009e030c08a81f303da021409083d3095e478c1738eed037e196c34a85fb0a5a23f405080a704fa4e8c914804d1741076636f804f03e64c640ef404f822a07b40f181f303ce04540ec81bd0dbe18740ef8061119650148be91c90992534c32d8c05009e021c08f825510260bcc5e1826303fd08369148b9c809f07cc36f81df239201848be857b044a0f6c8c393b5089a10a402741df83be403c813815d1ffd082e7fd818b203508268179009031640e2027c2f32452013c4e341ffa4523bb45ce41e3806e11da0efc1df02ea062c7fc41dfa01a05a47fe41dda85607662f78987280a4f020e8d0270b0a3e3a089c0b701c2044c3e187c522b61f2c0e3c4051ac1070601b84ad037f1844aae41bd8c3a0ddca058156829317c40a440a1814219ca07fc61d01fe510a0dad08721260574850414ba10a05d484040c3822a08540f6861508fa105c82681f30242030c1bb8356803306d400c89cb029627aa00cc019065e2ec20dacbd70032288a0cdc1ed03e6079c08a813d0c3e08d42358b23263904f630f8235083a4c74043811f0b6a0ddc09e4117850e3e3a08ac06900aa066c1fb805102b20cf41fa804900e2114c08a8839107a456c3e4811701ba539470980b883671024370419b874a066c0ac819505960fe40ca9355034305640e38fae8337004c1fd40f989ba03e20ccc6c901f1065e26f80f88317136c07c407780ee03e20c2c4d901f105f626b80f882eb135407c417189a603e20b4c4d101f1057626780f8814b138407c406d814a01b20abc5d704d501ee378807a82ab12446da414f83860d720a5c327041904e60848214826b1a2c918413184221172058c0b100d104b624894b8824b4c64a89818281ff184403e852922c21afc2b891d7000a516207bc0f9036647fc0d040f5836a03d413a83c481e70cfc19c832d173903ae2e580f881cf1df40c5877681c705e4a53816081575234a4d40a586ca3e9c2c6912a813306f4abe4075848a17648ff406d9f4644142c29110809f03840718b3c809701d407c4045890e118c0814043a3c6508c71785590eb612bc7479174804f1b0c036861d2371006619e8018804b2efc4ea832f17ed00661a0832718d50036223806907d2003407580430242047c00c931900c2132430e866503b6009432183e305ce0d6c1718771056a0a0c92988fd0b4e00cc487840304950096034800d00860064264865b0cce4c6403081210ca20fa4223863d0b3a175c2e9877b0f9a1d7472e808e8033111c034800d008604d407c83e9003216e431e86310efa1dec37887010e96009c2eb81f30bb21b7c02580450882)) (q (ReplayFast.packedGroup 6 0x162400142e192c2000a16fc8e500050b76ac5800285ab216400142d19112000a167c95b00050b36357800280fb01f400142cb8c7e000a163d1a500050b167f08002857f57cc00142bda5c6000a15dd41f00050ae63a78002854b5484001429ba7fa000a14bd4af000509ee448800284e34fa4001426fa81a000a132d0d30005098e664800284af0dac0014251a63a000a124d2870005090e30e8002848318cc001423f8c62000a112c5d3000508862ec8002842b175c001420f8c22000a106c61f000507de3ca800283d7191c00141dd8c8a000a0edc6430005073e3208002837f18f400141bd8c72000a0dbc637000506b631a8002834f1854001419f8c26000a0cdc06d010e067c0d38fed03363fc20d3c19f00da069c80d8fdd0242013c47c931723c640a4776955b204e0b9c52d41a7833e069c09081ad009e3f6447c931723c6404480782c705ce1cbc1528bac835b000c090808700da0ae40ba804f07a623e498b91e3095e18447dd8eed05ce1a540218297128a40d20d3c003120e08240d1d00b02ba3fea0cfd2db0006021c042819f0c8e241c320878b041205020cfc00325e2048498591c90992204c053826505e63bb4173820c833705d40ae8feb262a3fca0cac1f900da07da0c4d00b02ea40720bdc003038649d40578271238a14b40df40b380060c7414391ed27ee0c2c00481c9015e048c8e280b3036d05b60b4958c82cb1b141658185032e42020adc15b210a065c74d415b814a062c74a40f18dce03c20aad30b03364224390908a82a31cbc80e414f800618444b8414da1c23b140cb91228267061476240ffa0623bac2798ffe812b2d2c04a8bf681db053c27f40e5a8aa000a06dc2b328924622064c713000502e635d809da3ae01fe030815a80930174091403f8d6a1f02014c0370535000e00183a480470294849400380060b3c07286d101ca11ec0d1844f0485004e7118173007e00e41ad4003802602e40728003013a03b2009c029002608940e181090092008c0a88263086e10cc064807f0312036c03986f1042901fe024807e81b7098c00981c302123d1c0c4817700e61794159826e8193004c21b81510386068c23d810908e610d406d4023844a068c08482ef004501fe08480c90f2e11840a881a308f60d0419d832f073609bc12b820f05664b0c3ec40498212032403487968053004c08480c90f2e0124014807f02a103b60a8807f086d02ce1e191a4812b03b45f14069805204240648029021203fc1104029821201a404a80b30566081478f809d0f2a092423194b123420be409982510a2e00a41208d7b00ce1ac415e40b380d2042430d843b1b21025604e8109020601a63ca8109013a01a423182492ac60254059870281b7041413d40b38c92247c919409588c61e5404e82490e02465437140698f2a027438e81a30e1210fc78e4051833e27a457f8a22807700ec034404f8dbe077a01dc04f0a2a00ea027c5d7009e069c0288df900fa0594a9540518bae069c04a81f72412014204ac095007618ec2eb861d009e069c0368155023e021c0d68425278217ec29883df00df036c47e4051834e00ec36f85d7012a18ec02781fb03ee0c741fa83f700a205340078005242a019c10284790166055c23382bb00dd055e38e817a829b475c3b383010d5e029e0068bc2812b069c36f80690c3a175ca06958b2856029c0ee8443241212443b3921503b501a6289803a80a30f04708403b80a2175c01d86d100d100ee1fb803a80d301a40e74055a55207d2028c14d00a21b7c12d4051834e05342d9815702da01b4028808507e64d14968405180da065402a809500a241ec9aa82bf1f5d05b60ab806d00d205b47f74157834e06f20a6c1a7029a01b40d6414d834e47240f58301130e055c0fb896303061ad40a6421fa41212bc45e856a83d71d9c8eb81eb029b0e4c0a641eb834e07aca57928703ee124490a404f809e087c2eb861d0c26145432041dba3ae0c72027c21f0bae18740d3804f00fa510c0c081658ece233ca0291d70246015e0069502809f087c02b8795043e175c30e893102ca184c02b8773001a520ca739171275a076c38b804f063a47241c9817b862a0bcc9148bb517622e74a5a8bbc809f0214043804f0ada05ec2124165843e175c0d385db02ca38b210fc06900aa01446b441cf82da08fa02bc21f00ad05560d385d707ea06b42d987650cde0d34096895302a905960d385d70c3a0fd40d685af0bfa17ec2d981dd02ca19bc9b583850ee2073c1fa81ad22e21c7416283cb078e017c1aa925309020b32162ce3b083e1bbc16242cd8d0606d214dc03d0255087e309942a835f141c8018169206503d63b682cc80df03d452585a500dd068608f8ae2819b01e473c8e89053639f205ad09902d24232045c5071e25000e03480950076015400181a3087a185c045847329060682045c06900aa033405a80030bca0acc04540cd83460bbc197835119ad02d60348055019a00ec04e8151016a01540d1847324cd03363788069012a00ec04e8055032a091413181a3019a06bc77183191e8d06be04e83410429033601d809d00d2087c02a4003800600ee03480cc800711a43cc8069012a02740bb800329d206bc01d42cd85920082136c25d0c7a09b2145d0f105163b52058c47501622ef2165ce951d2e05a474e42bd86b2) (q (ReplayFast.packedGroup 6 0x3b540b890f080bb07ac11082cb01860a6c23086ab001a01740d2824507e606440e080c109063e220e0c8ef190e2e546218cb519c21f941018a0081870b2c0e08d030596064406141c1a04a1e3c0c88d3308de07ac11084832b1e3fb43558402834b0fcc14881670251017610681eb03ba083c2ef40579dda3122029c05700a606fc0d2805d014e1b7c8ee823c834b015c02984c700a606fc02b81a5012206a68058e85030a1b7c80e41a5844207a48f681ed1ff64b1414e418d89d206340198469035216520adc191047901d684781692105015e02b8053037e3e2c03a88f902a71b7c11e4075a0160a747428ffb030a4e8480e8f4f038a01d202bc053037e054c02981bf00ae24ec98c80e9aa2607b202bc053037e08948f6805700c201fe36f81ec80af014c11291ed042a165c12081bf23be475c5e18dd103da35e43ba40538dbe01fc029815b00ae02440c1407f80a6056c28a804301d20492029c15b014e1b7c02984c90531014e36f807f00a5056e03f815a8347428474d818521210656766912b030a44220add1ed041e0bd413e40bb832a082a03fc1bf00af06b437886df034602ec0e18515014e007400080f123ae1314193807f0a520214129805681f3056c84390a101f23a7205dc24503461b7c0df80bb1d12409c0e9819527ee3d4a05dc245017614520cdd1c5039502ee0df81a302d61b7c0d686f1014e03c40008393098a472419381230a5239ec18580bb0336082a0d1c6df037e23e428a80a70992077a029c25b0306014c8f641a184160654052819b832e0b7a0cad02701f23ffa0b5c213014a061480640cba06640ac0528e8c80bb00a49494053849224ec092403582d61ca4392910a8063062c39490f2805f1fbc511402d805a014c10a805d00c200ec0ca81de805b014c03682150386068c019802d005e3da47b38f6d25b6062c7b7402f8af600bc7f582ad1fe100be36f8ff2805b085403681a3006607e401d803500a615ec0e1802f0af216ac96d803103360684065893f005a1fd444190270a820caa065c35f055a0a7c90e87f5105a3f3406580208343066c7ff8ffd0e3e0aa47e3419b9ea63d440c58f4a806300c47af8f6303163d82018cfb31f760ab47dc402f806a3ed40198f4d048608540cd8053034200c4019803b034a4fd47fc868520963f248068ee7050a15040168ac913a21fdc05b884b005d0696036821503b1068e12182150336023204ac09513a9068612182150336083c2948e691d1e0232029c243042a066c0298e6926b1014e9d38243042a066c0298fb50342090c10a819b00a601b47f641a1826a090c10a819b00a6403c1218215033600dc0368dfd053e090c10a819b00a607849ac803b00be3e249bd8fc8805700ac1d0411388a2038408995b915a106562d986b304861daa0c7c9c317362aec5c084b711550606003896e82c70c7c42d886322b61f840e34157a5aa2c9a0a0c451108d04b621793d681d3067c14b40d988a22082065c39d07e1028e3c58140810b001410a8243033606940fd8195003a01fc2618011010a472401d921504320814a1982dd01d2028c0658499064e14bc8ca80d9062d03a6002825e814708540d28195003a4854a1980670145036623f83fa8147472412182cf02ad02861c1812c810f000c00e819503f615e4262865b272a09aa042c2490412060a026c2791cda1cbc392910d02fa3b4200ec003063a0214006801d05fa0fcc368827b0456021c9fb8194803b000c18e800d23c601341438279000e2fe401e8041014e47b43488ba5024607f48fe87030dd202841fd826307760c4c00e40a1a3fa0fd46e4826a809b000c18e800d010a096c37880a103fa01348bd8931025901361fd803b009a0a0a050c19f24124c6c4b180410ab60c8420d81ad043e1804051809f0245021e96c80d902450216001831d2986151c0b184a5030203a2037c1a32035000e36f800280870a640f54003800602140cd824323b208c2001c0850336090c8ec85f70bda17d404392f102421b7c00180430ce607040ef40038242021c978800300dd010e36f80a100da066c0d68093010a090c8ec820d0bda0ac4026804303bd028636f806d033606b40498121010e4bc4042824323b208342fc85f70bea028405388f9239606d412e81a12a520b64209922104760b6c12a8ea5031e4e4a16cc93f001a03ca0d0c0a70342119cab191bb0e05097605391cb00da048404392f10d26102412e8673034223f4233852684bb54a449f82d8814301b40cd81ad0126048404392f1010a090c8ec85f70bda17d412e81b507a612bc02181c129824654026867301410976036819b035a024c090808725e2021412191d90bee17b42fa825d07a612bc02181c12982465402686731cda25f4819817502d5097612e87310e5e444c896815d21e103ce0798ba106462ec20aac18b02a90ca6799818b1e59054e05387c08007054c0014327aae6000a192d1af00050c86999800284db09b400141c18382000a062c0c500050a6614c8002828305040014027804e000a03ac0750005020e04180028287050c00143199012000a187d461000505260a48002846f08dc00142fdabf6000a17cd479000508ae115800284a7094c00142a7854e000a17ac37700050bb6a1580028303060400141398272000a175c7fb00050ba6249800285c7) (ReplayFast.packedGroup 6 0x124018801f0956003c0df804d00ae013c0428ecf21d605c48854057807a44cc3959130809f06fc00f84ab0092003c0a282b6809b00c47ef4049803e003400786b70062014c81c4031803e12ac00780310de2014c053800d009e011c05a87290091003600680808063003c018804d056e09cc0df801d02ca1ccc060404d801e1cb4397804d003a02d2026c1bf003a052a018c00f006200f4390872f037e422c0c58e6c8063003c01d81bf04da09cc736803102a900ee01d91390e5242ba01dc7330e4e42b200fc00f232a00ec36f803d0cb6013400f804f8e661c9c85691ed2116065c0b48e9f0992425a00fc04d001e465436f801f20661cac3c090a8809b00ec36f9039001e465401d86df007a196c0268729215e47b402380b4809b003c8ca803b0dbe00f432d913923da011c024d0f702d2446201ec03d00921c8439790b2809300f489b8725215500f639187310e5a429a01dd1950cb6003c0df8053008e00ec36f80491cd9007e8ca865d0cb6197c00780010dbe00f40df80531cda011c00f804984da06d4392872f006a0574876403d809a465432e865f001e000400f86df232a012200fd1ed095a00ec004801f0079013632d80468093003c020c6b7090900ee8ff83d3009a03da00fc5990a69003e00791e30082000402b400f801e49ec00780410002348c01d801f037e007402482b7009e020c07f816d013d013e00780011a46010400f801d00920adc08f810903e603fc04f81691fae3b94789804f1f8e481c9bf82ef25223eca027c89d05e20a3c3ff881b0501012693d8394803f007c0074041801e008e05391ca803f007493d81de803b000405c400f8dbe007c0238023003a09148f1800f0f16348c0008041001a46843558b39197231240a38eed017a4fdc76e4041a3c647b402b40238dbe007c0238395023e008c177952905e5008e00f80470dbe0e5412b8d09023e007c02380230082047c0b486df035e3c6a020cc8d023e0c5402f801f008e013c00786df00020424ac78fed03e6501c7738fd9201e2fb47da4023a006022c7fc4011802205f401140119d2e05d474e400f8dbe027400f8047003a09148f18001002200dc02080cd0092003c04b8cb9175a3bb47708053016602fc09840978002412c00e824523c6095c69180971dda30b45728b5508a2192a04bc01d048a478c04b400f800200dc0918007001e041c0208009003a09148f182d70fda32e404bc6f100a602cc05f8f5a8093000404e80110082412c36f801f008e007412291e3006e033412b8d231a1202c456795f5001a2eb2008c09d23c600049498056801f007412291e304ae000400284ad25260b9c050800f0a52156c825801102f63bb41ed8c2d18822d54a0195c28023001400882a70b6a0122007c0a1000a12b4107800f095e1a5400085732526478c04b81ad043e375c6ea81751b99025e817901920723fa47788fc1012e40f2050c005095a083c00784af117a08fc0df85531bc6180200ec001003a030c10a84ab095a197c32e80090a6a00f204ec01f0dbe011c02781bf0909011e000809c803f029c00f80470cce196c0df81b701cd027e77384f31ff1011e0008257003e06dc11f8047037e16e405386df1a460884122807d00e2468459c860f064a32e41f58330810703fc80c8169201101f60008225033a0e5200fc01f0d82472432d86df003a01f40ef84ab047212bc1638037033501f600f91c90dbe1b0432d81d123920074163807d063a08e425781cb274a02ba03ec20f041a047c119818d010600242579076803f007c03e811f05e5021e121894c80fb1b7c73d8bf6803f029c36f800100fa047c00f91e305ce0a547768bac80fb0c54646405785ce015a01ec23f036e00f2023c6650cb612ac2578553007b001c00284eb276d00ee12b8d088003000411f803d0242090c01d951300c500ee000823f007a048400f4001807a048400081b70dbe007e10580bb032e02947fe4001824200048b280f10cda1974332801f037e00ec26385a1098a01f4073403b824200f4108401f824200f4031814922ca199432e8121013e00f4a8a84c500d6534c37081a080031b7c00f80010bfa00f4090811d0076091402381bf072a131c2ce91c9098a4764989873d0cce004417985350ac20d2c0a28c8c810b1cc4397828a808f00f409081a103b500ee00f8001007a048407981db008e0c748e4810d010a00ec29a93e70a3a072c043855d06020b3201dc03d02420c742d3803b039607ec05083fa810b00f4090831d008e17f408885290b4e072c0fd80a108fe02149e24111807a048418e80470a6a47649f384a5010e546ca81410d8cbe14ac297810c81e706fc07987410eed03ce10a8221007a048429a801123b20e52060d019018205a40c28eae803f1b7c053803d0242007c2628394803f014c0ed80010bfa00f409081110729000630080010de218040b58205084200f4090811d001a0a6ca8186df003e03e418e91c922fa204ca838e1901e62ef20b5c601083606fc3be403da57a4ee48f1803d06161974107916502d608fc2a986010383081420d8427038224720b5c1c5024205ac090939f038a3a24813817d201d071695e865d22ca196c18591e32772475c49d824304de14a419382050836109c0e0c2e52a0506963828e6d009a1c84849817d1d39030e110801c8183)))) (q (q (ReplayFast.packedGroup 6 0x6fc2a3807e80ab14541684025804a339a029c06b24d10126016800b04c9011e3b6813c80830174033403fa0f20abc83f403d805a002c048402d801a0102015c08f011a008e006800a803f131c023400d8dbe01e400f81e90019000e00180050046066436f8e8900ee283c19f8fde804b1e3c6634023800a2b14007c78f17b1000e00180050276003403681f9027e008c007878b00e200ac0168d09141e33d458d8341004900b60168a231a462e6c06c8b38805b0cfc01689c3143226d425e812c805b0cfc0168b2702262aea016c02502ad00ae002813b16962f645fb8ad113aa0ad45f14025816e330c8f3400d801e08540df931902a60854001800f037e07cc0f7822124624a547c59319026a00140b093a703863edc0068409004100362c68f4d1fda403c01590148007000c36f800d042a000400781910531008e00780230002000c10a86df0322003414c4023841a08d420a8251001e008c08d802500a607c2012c20d2ad2001434185151fb5008e0d3812f1b21003e00780230a29003e00781eb04420f4c98c81528047003c00080030dbe00340ad400f842a00b417684b51d95001600780050125001e1618b94800b0014110822b037e008c456800703d206a2003c22b000a08840df8023115a001c0bc802524621024288402584560014110800f037e008c4568055008d008e00281bf045601fc98c8005037e054a00fc049008d003e00780070a29003e36f806d07ee0fe4064822b0046003c00f8159277e515c07782a0804708acb06401f8dbe01b41fb80070456003c164815900ee37fa007c0050dbe01b4011801e800f001400783f700da001a007c00f000a000411586df007e0094968876d0042103c0ac8199060500960fa80c90e32393c133400f800203240028221045607bc0f2812b02520ae404d86df1b3e00046c792d102b200f43b688ad003d00260778fe2800b001403681f70125001616786df000a096c00086d104561db400440058bf2001404b40098012003c01282c8812f07dc11586df0306000418e809307f20fdc2bc960d0536118c232802102b2103c164834101f9022e0778f1c810f043c79a40858ec2334a041c22100160994029917a80fb0314056405b80b6040203cc0010a2900ce11b8033251238e41284075971a1f1c5b040678bbe002a02fc00105f10176000805c80af061c4e1404d81ae0132027c027237201ac1ec404d87923b8a007c00f032900ae1cf802a809736ec507403b8eda1ae43b48745079d008e10a80230075012610a802301d1011e80582692039010e5c380d52095010601485de803f007c891403f807e4c0401493b9025500fe263823c807b05643b6814c8077544c28e814c806327541f78a0e805300a4110803b007e08840148091044a00c401081b30b420e52018c03d044208941228029012200fc36f822f1d12131c15c80311ced00f61108029012200fc112803d072a07b40df8e9126261e04746403d844200a4048822502c2544c01e403b8076268403b8a50807f158c1528221005202441128161048a00ec49d803d89063a0a01dc0790096275201bc71d24ca0f12014c001044a06440144035800204a409380611c4900a636f8001005208f2018c117030e112a014c00100ba014c11080290062478c10780110aa612bc32e81c122ca1802018c001150900460008010801b08840184007844200041048129042a1b7c1ac80672372029c35f8007081e0532003c00700021b7c7158129279600341ac403180020822006c0010dbe38ac01481fe800f000480f8001092e000400381352039001e00086df02a20004715930b0019001649d8243118e083c2948601051a12bc00380052a29008e11082151159007e09991028023090402e400f801e3aec0ba8ed2801f05f40529110801b000403a909a8017002c0079319001a00040c48010803b10bc415400d80164c5c006400f801600341e980010491002e0068001005204ac007800b262a096a008c0012035003e10793b8801b0034000804303d6028c005400d800200fc037400b8002073c1218190801300440d14001803e083c0008009001612d40ce9405005a090c112852925323a3c265400b8012003c0059317006e23e4257800d232a0072006c00900164c5c00788f9037e003473692f7006a05d48cd400d8016002401b9195095d002e00586df0531002e36f800f0082002c0048023056d002e007814524f6003c36f803c80131b7c0008123001a0024005831c801b007c0008047033a1b2c3328a49010d002e004807d003d0026006800f0012196c3458691008e00c40df801c801300340008123003e003c11c84af000e00140048a492a2a5324332800b037e1b7c00ec04f007a00ea005d4bf22e200c2004c001095e001400580090472007c043893b003a1b7c0e5800d003e083c00780c3037208340ed80530063032c0d28278803b083c11f85530c0100360008123003e007454786df0186091401891950472003425780050016021c38e8475238a07240df856301bd00c600e8210803f1b7c00780310092013400f81bf003a013e02b803d2149007e02691c9096a0124018801f0956000402790a51df2421c02380f920ce428427986bb023e4c640168329214e10a412282fb01d631d2027c04d009200c4007801d2335013600f84ab03be) (q (ReplayFast.packedGroup 6 0x36000844504e2031c072803905c6003406781b113da1c7402d8388802323643e586ed05450036000800c801f105c0094005800a04e2005c0012986001407d400788be000422989be80070004001800b08c2090c00383ae8017000412185ed000e038c378807d143a083445d82ff005a058c5ca4007800608340028243000e006c0dd40078002001c0018033041a002c11f80571f15002e00080071446000c019800b03d61e2c39a8001000e005a005c001000e000c019820d00ae00040d68a2300061c247c9871d232a511403d80811f21001e121820d001608fc00a801111761db40078099000e12d417b80848023000400a800b047e06b40018033000a0834230934b002248d44c28e39039246cc0b94011802a0044005801d003e000c0028243007a000c0d68461047e00cc10e83890f0200841e08310803b0054005823f0486499404c8027006d005600080150022002c11f81ad00060014121820d0bea47140dd8ae1077e4d2c0b3814f003e0c548ca9223052a2d2c5fb82ab17c50056008800b035a000c0028243041a00548e281bb07764d2c92f81670576007200fc20d0e3a1ff4045401d8002000c0028243041a2b845cb84870872034200ac00b047e06b412180030066001400a81c900620014230934b090e10ec0bb4015801608fc0018243002a02643b6801b88c20a6a00ac2432631004600581ad0126000a005c00300660834005817f030e003c0088241002a2e6caba85110e7209ea00ac0010006090c019820d24ca55d400a810304b200bc78e40158006090c9329575269651141068b55048610245a4824d04c2093a008c0030486004401092650066002c0c3820d2aea2e6a008c00b0b0a406a007c003000a090c1068046801700040018005048608347c58ae127a2000c00280108007000400a800b001e10bc001820d2592270a00ac003041a2e6a007c20d00062e02005c001001608340018243002a2aea001c001001e283c511878f08be000c3f588df289d000e000800f0016288c22f820d045205fc001400f801e041468480010016090c007801501c214ec0c981411a45003e000878b0486002c00a85ed001e554437880431a46058c59c400f8002038422f8d610486002c00a8051001e348c31793e2801f00040058243002a1e3c2c3400b8002002c00e824302c2083400781bb0eda007c00d80250051007e000800f003a090c0b080411e4e281c0828ce6801f000400e824302c2007c00780410f36237c3f5800112ce2a9408289a0801f007c00e845f006a1fac46f878901de000400e845f003e00d43f588df0f36090c0b084bf0d4e1e24382878b0016003c233803b06361064988830f20a23c4478d87270b1e0faa01dc03b003e0f34010403b8002090c0b0801d003e00d43f588df0f3612fc0c3800b1e0900d68a2801c803f0004005800f048608343af801f004e0f541f6821706a60f44233803a803f000400e845f006a05fc01f822d003e1fa438287a90156086c02494271a45012600e80438f1e0aac67a403f806a05fc00e803f1c1e0106000801d01c2086a01fc001003a0384917401f801600fc3c0801f1e2a0004005824302c2160478c401f8016007a01fc00b1e3900ee00c80ef010d00d6000824302c21d7c005800f041a00d401f871d01de043c01d858d1e7500fe9b980ec80770004106871d01de043c784403580021d7c007824302c2045411f8f870ebe2622005c001001e090c0b0820d020648d44c28ae1001600ec18492f3061a0c14123803504464dcc06d80ed00a200fa01dc0010016003c121820d15c20f5401ac0010016090c1068ae101ba00740078161228a1fac46f8029006a2a94032840f2a8a3e8201ac01d08be090c3c788d30e121e22014c2430b1614ec384840e80170004121800f0eda083457081030016119c21880290625002e000800f04861db4106810308121d7c4c280dd003a17e413b827501124e0c9af90450016162a014c001041a040c121876d08ce0c3401d401f84823c8200ec20d170200741068b9b00024bfc4e1401d800200741068b81138628fc00781ad04822e6c8d083432c0e02a446e901b1fde1f240eb8118803b00041068b8113862aec21792c91735005e10689c2802308341218166801f005c121800f0bbe004403791ff0461004612188ad0249003e0088029001e005c122901b1f1607347424017848606b4024400f8002090c10691c503762b841dd83b5077e0f0c00b801d003e00d40d680630d16000400e824302c20a24020800f06290106000820d021d00d60008515048608348e2801703760eec1da83c3003a07ac00fc23f262a0a4a00ec2430d6a013a00bc017047e007a00bc001041a090c57091c502fe0f6c2f680350f1606b412d806b042e49a400b804301a6042c50789b5003a270a01ac035041a090c8e29459048608348e285f506321aac4299272806b090c10685ed0bea15c4029831c8063000401982b901ea22ec2088e7700e60562016c0851a3d00ae000804c80470004018401180020242004c71d0011003e38e919708ce1d0a005c00f17ed000636f800b000201040de802d00aa00440118299006a01842cb8933030200aa000c00103da0156005800100520822008c00b0046090c00880668083067c011805f008100ce0028244801b01540068033044a) (ReplayFast.packedGroup 4 0x1c15f80dd08d6091413181ab2b060af401088d305fe387c016401180020bf400c8008801b001c59c81411735002e03480078006001c03c82ea800f00045078001000e286c00589ff001a020c122400b800211bc10d800714360044503800b048a1a740b080790491002e0008011140e0f74215800b08de086c511801308d627d400c922d04fe20e2009c0030002002c0088a0708de086ca7083ab04690046000800b08a611bc10d8a1904c611a412282c50c9626d2005c0011446270c00589b512be004499f89d480230004511846f1386002c4da842f117227d450c821b081a27a44af801108b6008c1224011800211bc4e1800b144626d44af804b13a9002e000846f0436001c50d800b048a00544ff865302de28747938a06800f001c0058245001b0004511878f2c0e2384420855100022752003c0011432139c237800d000e182c511818f136a004c00b82032c0e111c46c80110f9621743dc86f120ae14f4a2f401780020b02009c0011432288c4da86d313d100360008017048a003450e8013000211bc224821b05aa3814503400d802e09140068013802600041138a22801b000450c8a23001a52d44f4401780022864305846f1446002c13189b5140e48bc10d820116a2139c06e892529c6058200ac0010856050a009c0011369))) (q (ReplayFast.packedGroup 3 0x10f40228f20800b0014004800b001a348a005c007000a002400592d51575002e0828006800b001c004800500164684054800f068600444008a3e8023001c005800f06860024102801108a6513c464915111ba23845ab842b0f5221045b480752ade0c1c0ea4011800e002c007834304964682007c0070002002c0048005154a2e6c709915b10720b4c04a400b800e002c0348d088017001c004800b02bd002617e8013002a004400482e1057e00ac001820705c255a423582b300b204dc1b081e31cfa003c7ee81bf1fb5003e0e181d703a63f547a3837d001d00560f380068027000c0cf807903b9004617e801105c2) (q (ReplayFast.packedGroup 1 0x772000c00700120014000800b170207dc13d82a50de21a3c384906b20822d8437282e90e05002e0038105000300040038009173603840028d0903ee) (ReplayFast.packedGroup 0 0x33e00043c580790006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35334 : (runProg 6 (evenMask 217) (s35334,get4 s35334 0) p35334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h80 h84 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z7448 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4838,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5424,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6426,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z166,Z3726,(R Z7643 u88 88),Z166⟩,⟨Z988,(R Z5002 u100 100),Z988,Z988⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5568 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4155 u102 102),(R Z7773 u40 40),(R Z349 u103 103)⟩,⟨Z1172,(R (R Z5124 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u39 Z1989 39),(R Z5739 u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u126 Z2778 126),(R Z7012 u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z513,(R (R Z4683 u60 60) u124 124),Z513,Z513⟩,⟨Z1348,(R (R Z5265 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2197,(R (R Z6110 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u63 Z3216 63),Z7272,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),(R (R Z4895 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5450 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6494,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R Z7667 u88 88),(R u65 Z232 65)⟩,⟨Z1005,(R (R Z5044 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1729,(R (R Z5613 u100 100) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R Z6831 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z392,(R Z4258 u84 84),(R Z7805 u40 40),Z392⟩,⟨Z1204,(R Z5159 u102 102),Z1204,Z1204⟩,⟨(R u45 Z2089 45),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2841,(R (R Z7081 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z545,(R (R Z4748 u60 60) u124 124),Z545,Z545⟩,⟨Z1374,(R Z5316 u84 84),Z1374,Z1374⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,⟨Z3323,Z7351,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z7485 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4938 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5495 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2483 u80 80),Z6582,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z270,Z3830,(R Z7706 u40 40),Z270⟩,⟨Z1096,(R Z5075 u84 84),Z1096,Z1096⟩,⟨Z1789,Z5657,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6857 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z460,(R (R Z4359 u60 60) u124 124),Z460,Z460⟩,⟨Z1220,(R Z5197 u84 84),Z1220,Z1220⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z7150 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,(R Z4780 u120 120),Z564,Z564⟩,⟨Z1395,(R (R Z5343 u84 84) u102 102),Z1395,Z1395⟩,⟨Z2247,(R (R Z6294 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3382,(R (R Z7410 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R Z7567 u88 88),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),(R Z4970 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5532 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6694,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3886,(R Z7746 u40 40),(R u39 Z309 39)⟩,⟨Z1140,Z5097,Z1140,Z1140⟩,⟨Z1838,(R (R Z5695 u60 60) u124 124),Z1838,Z1838⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R Z6932 u16 16) u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z497,(R (R Z4543 u60 60) u124 124),Z497,Z497⟩,⟨Z1322,(R (R Z5232 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨(R u63 Z3018 63),Z7208,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z593,(R Z4804 u102 102),Z593,Z593⟩,⟨Z1416,(R (R Z5385 u84 84) u102 102),Z1416,Z1416⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3458,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R (R Z7452 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4850 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1471 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6442,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3737,(R Z7647 u88 88),(R Z188 u84 84)⟩,⟨Z993,Z5007,Z993,Z993⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5577 u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z4194,Z7780,Z353⟩,⟨Z1191,Z5132,Z1191,Z1191⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R Z5747 u60 60) u120 120) u124 124),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7064,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z522,(R (R Z4700 u60 60) u124 124),Z522,Z522⟩,⟨Z1354,(R Z5279 u102 102),Z1354,Z1354⟩,⟨Z2204,Z6126,Z2204,Z2204⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7298 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z7469 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4911 u100 100),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5458,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6538 u40 40),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z247,Z3794,(R Z7676 u88 88),Z247⟩,⟨Z1009,Z5058,Z1009,Z1009⟩,⟨Z1737,(R (R Z5621 u102 102) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6842,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4300 u84 84) u120 120),Z7820,(R (R Z404 u80 80) u88 88)⟩,⟨Z1208,Z5172,Z1208,Z1208⟩,⟨(R u109 Z2110 109),(R Z5843 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2847,Z7100,Z2847,Z2847⟩⟩,⟨⟨Z550,Z4754,Z550,Z550⟩,⟨Z1381,(R Z5321 u84 84),Z1381,Z1381⟩,⟨Z2232,Z6198,Z2232,Z2232⟩,⟨Z3335,Z7386,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7490,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4945 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2487 u80 80),(R Z6606 u40 40),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z284,Z3852,(R Z7733 u40 40),Z284⟩,⟨Z1108,(R Z5081 u84 84),Z1108,Z1108⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5668 u100 100) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2647,Z6864,Z2647,Z2647⟩⟩,⟨⟨Z472,(R (R Z4409 u60 60) u124 124),Z472,Z472⟩,⟨Z1254,(R (R Z5204 u84 84) u120 120),Z1254,Z1254⟩,⟨Z2158,Z5990,Z2158,Z2158⟩,⟨(R Z2942 u125 125),(R (R Z7191 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z569,(R Z4786 u84 84),Z569,Z569⟩,⟨Z1403,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1403,Z1403⟩,⟨Z2255,(R (R Z6309 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3395,(R (R Z7414 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7574 u88 88),(R u65 Z128 65)⟩,⟨Z936,(R (R Z4976 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1591 93),Z5537,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z317,Z4065,Z7752,Z317⟩,⟨(R Z1145 u88 88),Z5104,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5710 u100 100),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2714 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,(R (R Z4576 u100 100) u120 120),Z501,Z501⟩,⟨Z1330,(R (R Z5244 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),Z7239,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z600,(R (R Z4810 u60 60) u124 124),Z600,Z600⟩,⟨Z1424,(R (R Z5399 u84 84) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2306 45),Z6358,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3464,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7456 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4865 u60 60) u100 100) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1477 29),Z5436,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R Z6458 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3756,(R Z7653 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z997,(R (R (R Z5018 u60 60) u100 100) u124 124),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5589 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,Z4207,Z7785,Z365⟩,⟨(R Z1195 u88 88),(R Z5139 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z5775 u100 100) u120 120),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u63 Z2802 63),(R (R Z7071 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z531,Z4733,Z531,Z531⟩,⟨Z1358,(R (R Z5295 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2211 u47 47),Z6142,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3274 63),(R (R Z7302 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R Z7474 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R Z4917 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5469 u100 100) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,Z6550,Z2466,Z2466⟩⟩,⟨⟨Z256,Z3810,(R Z7683 u88 88),Z256⟩,⟨(R u29 Z1044 29),(R Z5064 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u100 100),(R (R Z5635 u60 60) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2602 113),(R Z6848 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4315,Z7833,(R u65 Z434 65)⟩,⟨Z1212,(R Z5179 u120 120),Z1212,Z1212⟩,⟨(R u109 Z2122 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2855,(R Z7111 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z556,(R Z4759 u102 102),Z556,Z556⟩,⟨Z1385,(R Z5329 u84 84),Z1385,Z1385⟩,⟨Z2238,(R (R Z6234 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3352,(R (R Z7400 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R Z7501 u88 88),(R u1 Z99 1)⟩,⟨Z901,(R (R (R Z4949 u60 60) u84 84) u124 124),Z901,Z901⟩,⟨(R u29 Z1556 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6637,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z294,Z3868,Z7737,Z294⟩,⟨Z1117,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1117,Z1117⟩,⟨Z1821,(R (R Z5676 u102 102) u120 120),Z1821,Z1821⟩,⟨(R Z2652 u60 60),Z6870,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z483,Z4443,Z483,Z483⟩,⟨(R u93 Z1287 93),(R Z5213 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,Z6006,Z2162,Z2162⟩,⟨(R u126 Z2978 126),(R (R Z7195 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z579,(R Z4792 u84 84),Z579,Z579⟩,⟨Z1408,(R (R Z5364 u84 84) u102 102),Z1408,Z1408⟩,⟨(R Z2266 u60 60),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3427,(R (R Z7419 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7606 u40 40),Z141⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨Z1624,(R (R Z5547 u100 100) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2518 113),(R Z6736 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,(R Z4087 u102 102),Z7758,Z329⟩,⟨Z1154,(R Z5111 u120 120),Z1154,Z1154⟩,⟨Z1942,(R Z5720 u102 102),Z1942,Z1942⟩,⟨Z2734,(R (R Z6945 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z505,(R Z4603 u102 102),Z505,Z505⟩,⟨Z1335,Z5253,Z1335,Z1335⟩,⟨Z2184,Z6078,Z2184,Z2184⟩,⟨(R u126 Z3195 126),Z7248,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z607,Z4819,Z607,Z607⟩,⟨(R Z1437 u60 60),(R (R (R Z5405 u60 60) u84 84) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R (R Z7437 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3546,(R (R Z7460 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z714,(R (R (R Z4873 u60 60) u102 102) u124 124),Z714,Z714⟩,⟨(R u93 Z1486 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R Z6474 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z218,Z3761,(R Z7659 u88 88),Z218⟩,⟨Z1001,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6821 u40 40) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4227,Z7793,(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1199 u88 88),(R Z5144 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z5798 u102 102) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z541,Z4740,Z541,Z541⟩,⟨Z1364,(R (R Z5304 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2218,Z6162,Z2218,Z2218⟩,⟨Z3317,(R Z7332 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R (R Z7478 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z776,(R Z4928 u102 102),Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6566,Z2473,Z2473⟩⟩,⟨⟨Z263,Z3817,Z7693,Z263⟩,⟨(R u93 Z1082 93),(R Z5069 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1771 39),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2612 113),Z6852,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4333 u102 102),Z7845,(R u65 Z447 65)⟩,⟨Z1216,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1216,Z1216⟩,⟨Z2138,Z5958,Z2138,Z2138⟩,⟨Z2893,(R Z7137 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z560,Z4769,Z560,Z560⟩,⟨Z1391,(R Z5334 u84 84),Z1391,Z1391⟩,⟨Z2242,Z6258,Z2242,Z2242⟩,⟨Z3366,(R (R Z7404 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z7516,(R u1 Z104 1)⟩,⟨Z926,Z4961,Z926,Z926⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5526,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2505 49),Z6666,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z7742 u40 40),(R Z298 u102 102)⟩,⟨Z1127,Z5091,Z1127,Z1127⟩,⟨Z1828,(R Z5689 u120 120),Z1828,Z1828⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6880,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z491,(R (R Z4503 u60 60) u124 124),Z491,Z491⟩,⟨Z1307,(R Z5226 u102 102),Z1307,Z1307⟩,⟨Z2170,Z6030,Z2170,Z2170⟩,⟨(R u126 Z2991 126),(R (R Z7200 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4800,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1412,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1412,Z1412⟩,⟨Z2281,(R (R Z6330 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3451,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3719,(R Z7634 u88 88),Z161⟩,⟨(R Z983 u84 84),(R Z4992 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1630 u16 16),(R (R Z5555 u102 102) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,(R Z4126 u84 84),(R Z7769 u40 40),Z340⟩,⟨Z1165,Z5120,Z1165,Z1165⟩,⟨(R Z1947 u40 40),Z5733,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2753,(R Z6976 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z509,Z4655,Z509,Z509⟩,⟨Z1343,Z5261,Z1343,Z1343⟩,⟨Z2188,Z6094,Z2188,Z2188⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7257 u40 40),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4827,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z5418,Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z6402 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,(R (R Z7444 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R (R Z7449 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4842,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5425,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩⟩,⟨⟨Z167,Z3729,(R (R Z7644 u40 40) u88 88),Z167⟩,⟨Z990,(R Z5003 u102 102),Z990,Z990⟩,⟨(R Z1654 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4156 u102 102),(R Z7774 u40 40),(R Z350 u103 103)⟩,⟨Z1173,Z5127,Z1173,Z1173⟩,⟨(R u39 Z1990 39),(R (R Z5740 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7038 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z517,(R (R Z4684 u60 60) u124 124),Z517,Z517⟩,⟨Z1349,(R (R Z5273 u100 100) u120 120),Z1349,Z1349⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),Z7289,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u1 Z39 1)⟩,⟨Z722,(R (R (R Z4898 u60 60) u120 120) u124 124),Z722,Z722⟩,⟨(R u93 Z1493 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6498,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R Z7669 u88 88),(R u65 Z233 65)⟩,⟨Z1006,(R (R Z5048 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1730,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4265 u84 84),(R Z7806 u40 40),(R (R Z400 u80 80) u88 88)⟩,⟨Z1205,(R Z5160 u102 102),Z1205,Z1205⟩,⟨(R u45 Z2090 45),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2842,Z7082,Z2842,Z2842⟩⟩,⟨⟨Z546,Z4751,Z546,Z546⟩,⟨Z1376,(R (R Z5317 u84 84) u100 100),Z1376,Z1376⟩,⟨Z2224,(R Z6186 u88 88),Z2224,Z2224⟩,⟨Z3325,Z7364,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z7486 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4939 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5496 u60 60) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2484 u80 80),Z6586,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z275,Z3845,(R Z7710 u40 40),Z275⟩,⟨Z1098,(R Z5076 u84 84),Z1098,Z1098⟩,⟨Z1811,Z5658,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R Z6859 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z465,(R (R Z4360 u60 60) u124 124),Z465,Z465⟩,⟨Z1221,(R (R Z5199 u84 84) u102 102),Z1221,Z1221⟩,⟨Z2152,Z5978,Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z7154,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R (R Z4781 u60 60) u124 124),Z565,Z565⟩,⟨Z1396,(R Z5345 u84 84),Z1396,Z1396⟩,⟨Z2249,(R (R Z6298 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3392,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R (R Z7570 u40 40) u88 88),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),Z4973,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5533 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6697,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4023,Z7748,(R u39 Z310 39)⟩,⟨(R Z1142 u88 88),(R Z5098 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1840 u40 40),(R Z5698 u120 120),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2682 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,(R (R Z4544 u60 60) u124 124),Z498,Z498⟩,⟨Z1327,(R Z5238 u102 102),Z1327,Z1327⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R Z3023 u60 60),Z7209,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z594,Z4806,Z594,Z594⟩,⟨Z1418,(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),Z1418,Z1418⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6346 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3460,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4852,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5431,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6446,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z189 u100 100),Z3738,(R Z7648 u88 88),(R Z189 u100 100)⟩,⟨Z994,(R Z5008 u120 120),Z994,Z994⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5578 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z4196,Z7782,Z354⟩,⟨Z1192,Z5133,Z1192,Z1192⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R Z5757 u100 100) u102 102) u120 120),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u63 Z2796 63),Z7066,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z524,(R (R (R Z4709 u60 60) u120 120) u124 124),Z524,Z524⟩,⟨Z1355,(R (R Z5281 u102 102) u120 120),Z1355,Z1355⟩,⟨Z2205,Z6130,Z2205,Z2205⟩,⟨Z3264,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R (R Z7470 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4912 u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1501 29),Z5459,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u47 47),Z6541,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩⟩,⟨⟨Z249,Z3795,(R Z7677 u88 88),Z249⟩,⟨Z1010,Z5060,Z1010,Z1010⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2589 49),Z6843,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7821,(R (R Z405 u80 80) u88 88)⟩,⟨Z1209,Z5173,Z1209,Z1209⟩,⟨(R u109 Z2115 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2849,(R Z7107 u88 88),Z2849,Z2849⟩⟩,⟨⟨Z551,Z4755,Z551,Z551⟩,⟨Z1382,(R Z5322 u84 84),Z1382,Z1382⟩,⟨Z2235,(R Z6202 u40 40),Z2235,Z2235⟩,⟨Z3337,Z7394,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z7494,(R u1 Z90 1)⟩,⟨Z883,(R Z4946 u84 84),Z883,Z883⟩,⟨Z1553,Z5509,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6613 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3854,Z7734,Z285⟩,⟨Z1111,(R Z5082 u84 84),Z1111,Z1111⟩,⟨(R Z1815 u100 100),(R (R (R Z5669 u60 60) u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2649 u60 60),Z6865,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z475,(R (R Z4412 u60 60) u124 124),Z475,Z475⟩,⟨(R u29 Z1255 29),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z5994,Z2159,Z2159⟩,⟨Z2946,(R (R Z7192 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z573,(R Z4788 u84 84),Z573,Z573⟩,⟨Z1404,(R Z5357 u84 84),Z1404,Z1404⟩,⟨Z2257,(R (R Z6310 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3397,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7582,(R u65 Z129 65)⟩,⟨Z941,Z4980,Z941,Z941⟩,⟨(R u93 Z1593 93),(R Z5538 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4071,Z7754,(R u39 Z320 39)⟩,⟨Z1146,(R Z5106 u102 102),Z1146,Z1146⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5714 u60 60) u100 100) u124 124),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,(R (R (R Z4579 u60 60) u100 100) u124 124),Z502,Z502⟩,⟨Z1331,Z5247,Z1331,Z1331⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7240 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4815,Z601,Z601⟩,⟨Z1425,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1425,Z1425⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6362,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3465,(R (R Z7434 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R (R Z7457 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),(R Z4869 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5437,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6462 u40 40) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3758,(R Z7654 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z998,(R Z5022 u102 102),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5591,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6810 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4215 u100 100),Z7786,(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1196 u88 88),Z5141,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R Z5776 u60 60) u100 100) u124 124),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R u63 Z2805 63),(R (R Z7072 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z533,(R Z4735 u84 84),Z533,Z533⟩,⟨Z1359,(R Z5299 u120 120),Z1359,Z1359⟩,⟨(R Z2212 u47 47),Z6146,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3284,(R (R Z7303 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R (R Z7475 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z4918 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6554,Z2467,Z2467⟩⟩,⟨⟨Z259,Z3811,(R Z7684 u88 88),Z259⟩,⟨(R u93 Z1070 93),Z5066,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1763 u102 102),(R Z5639 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4316,Z7836,(R u65 Z440 65)⟩,⟨Z1213,(R (R Z5180 u60 60) u124 124),Z1213,Z1213⟩,⟨(R u109 Z2128 109),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2858,(R Z7112 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z557,(R Z4764 u120 120),Z557,Z557⟩,⟨Z1388,(R (R Z5330 u84 84) u100 100),Z1388,Z1388⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3353,(R (R Z7401 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7503 u88 88),(R u1 Z100 1)⟩,⟨Z905,Z4955,Z905,Z905⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5521,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2500 49),Z6650,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,Z7739,(R Z295 u102 102)⟩,⟨Z1118,Z5088,Z1118,Z1118⟩,⟨Z1822,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1822,Z1822⟩,⟨(R Z2653 u60 60),Z6872,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z486,(R (R Z4459 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,Z6014,Z2164,Z2164⟩,⟨(R u126 Z2979 126),(R (R Z7196 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z580,(R (R Z4795 u84 84) u120 120),Z580,Z580⟩,⟨Z1409,(R Z5367 u84 84),Z1409,Z1409⟩,⟨Z2269,(R (R Z6321 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3433,(R (R Z7421 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3712,(R Z7611 u40 40),Z158⟩,⟨Z962,(R Z4987 u120 120),Z962,Z962⟩,⟨(R Z1627 u16 16),(R (R (R Z5548 u60 60) u100 100) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z4095,Z7759,Z331⟩,⟨Z1155,(R (R Z5112 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1943,(R (R Z5721 u102 102) u120 120),Z1943,Z1943⟩,⟨Z2737,Z6950,Z2737,Z2737⟩⟩,⟨⟨Z506,(R (R Z4608 u102 102) u120 120),Z506,Z506⟩,⟨Z1336,(R Z5254 u120 120),Z1336,Z1336⟩,⟨Z2185,Z6082,Z2185,Z2185⟩,⟨(R u126 Z3197 126),(R Z7249 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z611,(R Z4822 u120 120),Z611,Z611⟩,⟨Z1440,(R (R Z5408 u84 84) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3491,(R (R Z7438 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3547,(R (R (R Z7461 u16 16) u40 40) u80 80),Z35⟩,⟨(R Z718 u80 80),(R (R Z4886 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5443,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6478 u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R (R Z7661 u40 40) u88 88),(R u65 Z221 65)⟩,⟨Z1002,Z5037,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6822 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z380,(R (R Z4243 u60 60) u124 124),(R Z7797 u40 40),Z380⟩,⟨Z1200,(R (R Z5145 u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z5799 u60 60) u102 102) u124 124),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7076 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z542,(R Z4741 u100 100),Z542,Z542⟩,⟨Z1368,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1368,Z1368⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨Z3318,(R Z7341 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R (R Z7481 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4932,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5488,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R Z6570 u40 40),Z2475,Z2475⟩⟩,⟨⟨Z265,Z3823,(R Z7697 u40 40),Z265⟩,⟨(R u93 Z1083 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1772 39),(R Z5653 u100 100),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2613 113),Z6854,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4334 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1217,(R Z5193 u84 84),Z1217,Z1217⟩,⟨Z2144,Z5962,Z2144,Z2144⟩,⟨(R u49 Z2907 49),Z7141,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z561,Z4770,Z561,Z561⟩,⟨Z1392,(R Z5335 u84 84),Z1392,Z1392⟩,⟨Z2243,Z6270,Z2243,Z2243⟩,⟨Z3373,(R (R Z7405 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z7527,(R u65 Z115 65)⟩,⟨Z927,(R Z4962 u120 120),Z927,Z927⟩,⟨(R u29 Z1567 29),Z5527,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6674,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3883,(R Z7743 u40 40),(R Z299 u102 102)⟩,⟨Z1128,(R Z5093 u102 102),Z1128,Z1128⟩,⟨Z1832,(R (R Z5690 u60 60) u124 124),Z1832,Z1832⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z6886 u16 16) u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z492,(R (R Z4504 u60 60) u124 124),Z492,Z492⟩,⟨Z1310,Z5229,Z1310,Z1310⟩,⟨Z2171,Z6034,Z2171,Z2171⟩,⟨Z2992,(R (R Z7201 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u16 16),Z4801,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,(R (R Z5376 u84 84) u100 100),Z1413,Z1413⟩,⟨(R Z2290 u100 100),(R (R Z6333 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3452,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3722,(R (R Z7635 u40 40) u88 88),Z162⟩,⟨(R Z984 u84 84),(R Z4993 u102 102),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1631 u16 16),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2526 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z4139,(R Z7770 u40 40),Z343⟩,⟨Z1167,Z5121,Z1167,Z1167⟩,⟨(R Z1948 u40 40),(R Z5734 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2755 u62 62),Z6997,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z510,(R Z4660 u120 120),Z510,Z510⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7258,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4829 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5419,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R (R Z7450 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4845 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z172,Z3733,(R Z7645 u88 88),Z172⟩,⟨Z991,Z5005,Z991,Z991⟩,⟨(R Z1655 u80 80),(R Z5573 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4163,Z7776,(R Z351 u103 103)⟩,⟨Z1186,(R Z5129 u102 102),Z1186,Z1186⟩,⟨(R u39 Z1993 39),(R Z5743 u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2787,(R (R Z7053 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z518,(R (R Z4697 u60 60) u124 124),Z518,Z518⟩,⟨Z1352,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1352,Z1352⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R (R (R Z7467 u16 16) u40 40) u80 80),(R u1 Z40 1)⟩,⟨Z724,Z4907,Z724,Z724⟩,⟨(R u93 Z1494 93),(R Z5455 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7673 u88 88),(R u65 Z239 65)⟩,⟨Z1007,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1007,Z1007⟩,⟨Z1735,(R Z5618 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6840 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4276 u84 84) u100 100),(R Z7808 u40 40),(R Z402 u88 88)⟩,⟨Z1206,(R (R Z5161 u102 102) u120 120),Z1206,Z1206⟩,⟨(R u45 Z2095 45),(R Z5839 u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2844,(R Z7083 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z547,(R Z4752 u84 84),Z547,Z547⟩,⟨Z1377,(R (R Z5318 u84 84) u102 102),Z1377,Z1377⟩,⟨Z2229,Z6190,Z2229,Z2229⟩,⟨Z3328,(R Z7376 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R (R Z7487 u16 16) u80 80),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4941 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5499 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z6590,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z276,Z3847,Z7716,Z276⟩,⟨Z1106,(R Z5077 u84 84),Z1106,Z1106⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5659 u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2628,(R Z6861 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z466,(R Z4385 u102 102),Z466,Z466⟩,⟨Z1224,(R Z5201 u84 84),Z1224,Z1224⟩,⟨Z2156,(R Z5982 u88 88),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R Z4784 u84 84),Z567,Z567⟩,⟨Z1400,(R Z5347 u84 84),Z1400,Z1400⟩,⟨Z2251,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2251,Z2251⟩,⟨Z3393,(R (R Z7412 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7571 u88 88),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),Z4974,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z5535,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6698,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,(R (R Z4039 u60 60) u124 124),Z7749,Z314⟩,⟨(R Z1143 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,(R (R Z5699 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,(R (R Z4555 u100 100) u102 102),Z499,Z499⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨Z2177,(R Z6054 u88 88),Z2177,Z2177⟩,⟨Z3041,(R Z7233 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z595,Z4808,Z595,Z595⟩,⟨Z1419,(R Z5397 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2298 45),Z6350,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3462,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R (R Z7454 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z671,(R Z4855 u120 120),Z671,Z671⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),(R Z6450 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3739,(R Z7651 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨Z995,(R (R Z5009 u60 60) u124 124),Z995,Z995⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z4200,Z7783,Z356⟩,⟨Z1193,(R Z5134 u120 120),Z1193,Z1193⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u39 Z2797 39),(R (R Z7069 u16 16) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z525,(R (R (R Z4711 u60 60) u120 120) u124 124),Z525,Z525⟩,⟨Z1356,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1356,Z1356⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨(R u63 Z3272 63),(R (R Z7300 u16 16) u80 80),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R (R Z7472 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z750 u47 47),Z4915,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1502 29),(R Z5460 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),Z6542,(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z250,Z3799,(R Z7678 u88 88),Z250⟩,⟨Z1015,Z5061,Z1015,Z1015⟩,⟨(R (R Z1760 u100 100) u102 102),Z5632,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2590 49),Z6844,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z4313,Z7822,Z406⟩,⟨Z1210,(R Z5174 u120 120),Z1210,Z1210⟩,⟨(R u109 Z2116 109),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2851,(R Z7108 u88 88),Z2851,Z2851⟩⟩,⟨⟨Z554,Z4756,Z554,Z554⟩,⟨Z1383,(R (R Z5323 u84 84) u120 120),Z1383,Z1383⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨Z3339,(R (R Z7398 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7495,(R u1 Z91 1)⟩,⟨Z894,(R Z4947 u84 84),Z894,Z894⟩,⟨(R u29 Z1554 29),(R Z5512 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),(R Z6614 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z287,Z3861,Z7735,Z287⟩,⟨Z1114,(R Z5083 u84 84),Z1114,Z1114⟩,⟨(R Z1817 u103 103),(R Z5674 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2650 u60 60),Z6867,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z476,(R Z4431 u100 100),Z476,Z476⟩,⟨(R u93 Z1281 93),Z5210,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R Z5998 u40 40),Z2160,Z2160⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7193 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z574,(R (R Z4789 u84 84) u100 100),Z574,Z574⟩,⟨Z1406,(R Z5358 u84 84),Z1406,Z1406⟩,⟨Z2260,(R (R Z6314 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3417,(R (R Z7416 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,Z7591,(R u65 Z130 65)⟩,⟨Z957,(R Z4982 u102 102),Z957,Z957⟩,⟨(R Z1604 u127 127),(R (R Z5539 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),Z6734,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z4075,Z7755,Z321⟩,⟨(R Z1147 u88 88),Z5108,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1930,(R Z5718 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2726 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z503,(R (R (R Z4580 u60 60) u100 100) u124 124),Z503,Z503⟩,⟨Z1332,(R Z5249 u102 102),Z1332,Z1332⟩,⟨Z2182,(R Z6070 u40 40),Z2182,Z2182⟩,⟨(R (R Z3048 u124 124) u127 127),Z7241,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R Z4816 u100 100),Z605,Z605⟩,⟨Z1427,(R Z5403 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,(R (R Z7435 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R (R Z7458 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),(R Z4871 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),Z5438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z6466 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7655 u88 88),(R u1 Z195 1)⟩,⟨Z999,(R Z5023 u102 102),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6819 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4219 u102 102),Z7787,(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1197 u88 88),Z5142,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R Z5780 u60 60) u100 100) u124 124),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7073 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z536,Z4736,Z536,Z536⟩,⟨Z1360,(R (R Z5300 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2215 u47 47),Z6150,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 Z3306 126),(R (R Z7305 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R (R Z7476 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4924,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5475 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,Z6558,Z2469,Z2469⟩⟩,⟨⟨Z261,Z3813,(R Z7689 u40 40),Z261⟩,⟨(R u93 Z1076 93),Z5067,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,(R (R Z5640 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4317,Z7838,(R u65 Z441 65)⟩,⟨Z1214,(R Z5183 u120 120),Z1214,Z1214⟩,⟨Z2133,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2133,Z2133⟩,⟨(R Z2864 u40 40),(R Z7114 u88 88),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z558,(R (R Z4765 u60 60) u124 124),Z558,Z558⟩,⟨Z1389,(R (R Z5331 u84 84) u102 102),Z1389,Z1389⟩,⟨Z2240,(R Z6246 u88 88),Z2240,Z2240⟩,⟨Z3357,(R (R Z7402 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R Z7505 u88 88),(R u1 Z102 1)⟩,⟨Z906,(R Z4957 u102 102),Z906,Z906⟩,⟨(R u29 Z1564 29),(R Z5523 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z6654,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3880,Z7740,(R Z296 u102 102)⟩,⟨Z1119,Z5089,Z1119,Z1119⟩,⟨Z1826,Z5687,Z1826,Z1826⟩,⟨(R Z2654 u60 60),Z6873,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z488,(R Z4475 u100 100),Z488,Z488⟩,⟨(R u93 Z1293 93),(R Z5218 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,Z6018,Z2165,Z2165⟩,⟨(R u126 Z2989 126),(R (R Z7197 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z581,(R (R (R Z4796 u60 60) u84 84) u124 124),Z581,Z581⟩,⟨Z1410,(R Z5368 u84 84),Z1410,Z1410⟩,⟨Z2272,(R (R Z6322 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3434,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3716,Z7612,Z159⟩,⟨Z979,(R (R Z4988 u60 60) u124 124),Z979,Z979⟩,⟨Z1628,(R Z5552 u102 102),Z1628,Z1628⟩,⟨(R u49 Z2523 49),(R Z6756 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,(R (R Z4111 u60 60) u124 124),Z7764,Z332⟩,⟨Z1158,Z5115,Z1158,Z1158⟩,⟨(R Z1945 u40 40),(R (R (R Z5722 u60 60) u102 102) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2746,(R Z6973 u88 88),Z2746,Z2746⟩⟩,⟨⟨Z507,(R (R (R Z4611 u60 60) u102 102) u124 124),Z507,Z507⟩,⟨Z1337,(R (R Z5255 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2186,Z6086,Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z7250,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4823 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6386,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3493,(R (R Z7442 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3550,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R (R Z4891 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z5447,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R Z6482 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R (R Z7662 u40 40) u88 88),(R u65 Z226 65)⟩,⟨Z1003,(R (R Z5039 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1712,(R Z5604 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z6823 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,(R Z4254 u84 84),(R Z7803 u40 40),Z383⟩,⟨Z1202,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1202,Z1202⟩,⟨Z2083,(R (R Z5803 u102 102) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7078 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z543,Z4744,Z543,Z543⟩,⟨Z1369,(R Z5313 u84 84),Z1369,Z1369⟩,⟨Z2220,(R (R Z6174 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3319,Z7344,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R (R Z7482 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4933 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5490 u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2478,Z6574,Z2478,Z2478⟩⟩,⟨⟨Z267,Z3826,Z7698,Z267⟩,⟨Z1091,(R Z5073 u84 84),Z1091,Z1091⟩,⟨(R u39 Z1782 39),(R Z5654 u102 102),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2614 113),Z6855,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,(R Z4336 u102 102),Z455,Z455⟩,⟨Z1218,(R Z5194 u84 84),Z1218,Z1218⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R u49 Z2908 49),(R Z7145 u40 40),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z562,Z4771,Z562,Z562⟩,⟨Z1393,(R (R Z5336 u84 84) u120 120),Z1393,Z1393⟩,⟨Z2244,Z6278,Z2244,Z2244⟩,⟨Z3375,(R (R Z7406 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7534,(R u65 Z116 65)⟩,⟨Z928,(R (R Z4963 u60 60) u124 124),Z928,Z928⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5528 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3884,(R Z7744 u40 40),Z300⟩,⟨Z1131,Z5095,Z1131,Z1131⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z6902 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z495,(R Z4519 u102 102),Z495,Z495⟩,⟨Z1316,Z5230,Z1316,Z1316⟩,⟨Z2172,Z6038,Z2172,Z2172⟩,⟨(R Z2996 u124 124),(R Z7203 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4802,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,(R (R (R Z5378 u84 84) u100 100) u120 120),Z1414,Z1414⟩,⟨(R Z2291 u124 124),(R (R Z6334 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3454,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z164,Z3724,(R Z7637 u88 88),Z164⟩,⟨(R Z985 u84 84),Z4997,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1632 u16 16),Z5566,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2528 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z347,Z4143,(R Z7771 u40 40),Z347⟩,⟨Z1170,Z5122,Z1170,Z1170⟩,⟨Z1949,(R (R Z5735 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2757,Z7004,Z2757,Z2757⟩⟩,⟨⟨Z511,(R (R Z4663 u60 60) u124 124),Z511,Z511⟩,⟨Z1345,Z5263,Z1345,Z1345⟩,⟨Z2191,Z6106,Z2191,Z2191⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7259,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4834 u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),Z5420,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z6414,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,(R (R Z7446 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R (R Z7451 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4846 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5427 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3735,(R Z7646 u88 88),Z178⟩,⟨Z992,Z5006,Z992,Z992⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5574 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4179 u60 60) u124 124),Z7777,(R Z352 u103 103)⟩,⟨Z1187,Z5131,Z1187,Z1187⟩,⟨(R u39 Z1996 39),(R (R Z5744 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2791,(R Z7056 u88 88),Z2791,Z2791⟩⟩,⟨⟨Z519,(R (R Z4699 u60 60) u124 124),Z519,Z519⟩,⟨Z1353,(R Z5278 u102 102),Z1353,Z1353⟩,⟨Z2203,(R Z6122 u88 88),Z2203,Z2203⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R Z7296 u16 16) u80 80),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R (R Z7468 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4910,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1496 93),Z5457,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u40 40) u47 47),Z6534,(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩⟩,⟨⟨Z244,Z3793,(R Z7674 u88 88),Z244⟩,⟨Z1008,(R Z5057 u84 84),Z1008,Z1008⟩,⟨Z1736,(R Z5619 u102 102),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6841,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4278 u84 84) u102 102),Z7818,(R (R Z403 u80 80) u88 88)⟩,⟨Z1207,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1207,Z1207⟩,⟨(R u45 Z2096 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2845,(R Z7095 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z548,Z4753,Z548,Z548⟩,⟨Z1380,(R Z5320 u84 84),Z1380,Z1380⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7489 u88 88),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4943 u84 84) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5500 u60 60) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2486 u80 80),Z6594,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z281,Z3850,Z7729,Z281⟩,⟨Z1107,(R (R Z5079 u84 84) u102 102),Z1107,Z1107⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5660 u60 60) u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2635,Z6863,Z2635,Z2635⟩⟩,⟨⟨Z471,(R Z4387 u102 102),Z471,Z471⟩,⟨Z1225,(R Z5203 u84 84),Z1225,Z1225⟩,⟨Z2157,Z5986,Z2157,Z2157⟩,⟨(R u113 Z2939 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z568,(R Z4785 u84 84),Z568,Z568⟩,⟨Z1401,(R (R Z5348 u84 84) u120 120),Z1401,Z1401⟩,⟨Z2253,(R (R Z6306 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3394,(R (R Z7413 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7572 u88 88),(R u65 Z127 65)⟩,⟨Z934,(R Z4975 u120 120),Z934,Z934⟩,⟨(R u93 Z1590 93),Z5536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6710,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4051,Z7750,(R u39 Z315 39)⟩,⟨(R Z1144 u88 88),Z5103,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,(R (R Z4556 u100 100) u102 102),Z500,Z500⟩,⟨Z1329,(R Z5243 u120 120),Z1329,Z1329⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨Z3045,Z7238,Z3045,Z3045⟩⟩,⟨⟨Z599,(R Z4809 u120 120),Z599,Z599⟩,⟨Z1421,(R Z5398 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2299 45),(R Z6354 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R (R Z7455 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R (R Z4856 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5434 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),(R Z6454 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3741,(R (R Z7652 u40 40) u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z996,(R Z5014 u100 100),Z996,Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z4203,Z7784,Z359⟩,⟨Z1194,(R (R Z5135 u60 60) u124 124),Z1194,Z1194⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R Z5768 u100 100),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z528,(R (R (R Z4712 u60 60) u120 120) u124 124),Z528,Z528⟩,⟨Z1357,(R Z5294 u120 120),Z1357,Z1357⟩,⟨(R Z2210 u47 47),(R Z6138 u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3273 63),(R (R Z7301 u16 16) u80 80),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R Z7473 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z767,Z4916,Z767,Z767⟩,⟨(R u29 Z1503 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),Z6546,(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z255,Z3800,(R Z7681 u88 88),Z255⟩,⟨Z1042,Z5062,Z1042,Z1042⟩,⟨(R (R Z1761 u100 100) u102 102),Z5633,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2591 49),Z6847,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,Z7829,(R u1 Z408 1)⟩,⟨Z1211,(R (R Z5175 u60 60) u124 124),Z1211,Z1211⟩,⟨(R u109 Z2121 109),(R Z5853 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,(R (R Z7110 u40 40) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z555,Z4757,Z555,Z555⟩,⟨Z1384,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1384,Z1384⟩,⟨Z2237,Z6210,Z2237,Z2237⟩,⟨Z3351,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7499,(R u1 Z92 1)⟩,⟨Z900,(R (R Z4948 u84 84) u120 120),Z900,Z900⟩,⟨(R u29 Z1555 29),Z5515,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6630,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z290,Z3866,Z7736,Z290⟩,⟨Z1116,(R (R Z5084 u84 84) u120 120),Z1116,Z1116⟩,⟨Z1820,(R Z5675 u102 102),Z1820,Z1820⟩,⟨Z2651,Z6869,Z2651,Z2651⟩⟩,⟨⟨Z478,(R Z4435 u102 102),Z478,Z478⟩,⟨(R u93 Z1286 93),Z5211,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,Z6002,Z2161,Z2161⟩,⟨(R Z2970 u60 60),(R (R (R Z7194 u16 16) u40 40) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z575,(R (R Z4790 u84 84) u102 102),Z575,Z575⟩,⟨Z1407,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1407,Z1407⟩,⟨(R Z2265 u60 60),(R (R (R Z6317 u16 16) u40 40) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3422,(R (R Z7417 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7593,Z139⟩,⟨Z959,Z4985,Z959,Z959⟩,⟨Z1606,(R Z5545 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6735,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,(R Z4083 u100 100),Z7756,Z328⟩,⟨Z1148,Z5109,Z1148,Z1148⟩,⟨Z1931,(R Z5719 u102 102),Z1931,Z1931⟩,⟨(R Z2731 u125 125),(R (R Z6944 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z504,(R Z4595 u102 102),Z504,Z504⟩,⟨Z1333,Z5252,Z1333,Z1333⟩,⟨Z2183,Z6074,Z2183,Z2183⟩,⟨(R (R Z3050 u124 124) u127 127),Z7242,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z606,(R Z4817 u102 102),Z606,Z606⟩,⟨Z1430,(R (R Z5404 u84 84) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6374,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R (R Z7459 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z696,(R (R Z4872 u102 102) u120 120),Z696,Z696⟩,⟨(R u93 Z1485 93),(R Z5439 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6470 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R Z7656 u88 88),(R u1 Z201 1)⟩,⟨Z1000,(R (R Z5025 u102 102) u120 120),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5599 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6820 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4220 u102 102),Z7792,(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1198 u88 88),Z5143,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z539,Z4738,Z539,Z539⟩,⟨Z1362,(R Z5303 u120 120),Z1362,Z1362⟩,⟨Z2217,Z6154,Z2217,Z2217⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7306 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R (R Z7477 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R Z4927 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5477 u102 102) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z6562,Z2472,Z2472⟩⟩,⟨⟨Z262,Z3816,Z7691,Z262⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1770 39),(R (R Z5644 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),Z6851,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4332 u100 100),Z7839,(R u65 Z446 65)⟩,⟨Z1215,(R (R Z5184 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R Z2865 u40 40),Z7133,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z559,(R Z4768 u84 84),Z559,Z559⟩,⟨Z1390,(R Z5333 u84 84),Z1390,Z1390⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨Z3359,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R Z7506 u88 88),(R u1 Z103 1)⟩,⟨Z907,Z4960,Z907,Z907⟩,⟨(R u29 Z1565 29),Z5525,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2503 49),Z6658,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3881,(R Z7741 u40 40),(R Z297 u102 102)⟩,⟨Z1121,Z5090,Z1121,Z1121⟩,⟨Z1827,Z5688,Z1827,Z1827⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6879,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z489,Z4487,Z489,Z489⟩,⟨Z1304,(R (R Z5219 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2166,Z6022,Z2166,Z2166⟩,⟨(R u126 Z2990 126),(R (R Z7199 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z585,Z4799,Z585,Z585⟩,⟨Z1411,(R (R Z5369 u84 84) u120 120),Z1411,Z1411⟩,⟨Z2275,(R (R Z6326 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3439,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z160,Z3718,Z7614,Z160⟩,⟨Z980,Z4991,Z980,Z980⟩,⟨(R Z1629 u16 16),(R Z5553 u102 102),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2524 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z4123,Z7765,Z334⟩,⟨Z1160,Z5116,Z1160,Z1160⟩,⟨(R Z1946 u40 40),Z5732,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2750,(R (R Z6974 u40 40) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z508,Z4651,Z508,Z508⟩,⟨Z1342,(R Z5259 u102 102),Z1342,Z1342⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7251,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4826,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6394,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,(R (R Z7443 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3551,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),(R Z4894 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R Z6486 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R (R Z7663 u40 40) u88 88),(R u65 Z227 65)⟩,⟨Z1004,(R Z5043 u120 120),Z1004,Z1004⟩,⟨Z1723,(R (R Z5605 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R Z6825 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z386,(R Z4256 u84 84),(R Z7804 u40 40),Z386⟩,⟨Z1203,(R Z5158 u102 102),Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7080 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z544,(R Z4747 u120 120),Z544,Z544⟩,⟨Z1370,(R Z5314 u84 84),Z1370,Z1370⟩,⟨Z2222,Z6178,Z2222,Z2222⟩,⟨Z3320,Z7346,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R (R Z7484 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4934 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2482,Z6578,Z2482,Z2482⟩⟩,⟨⟨Z268,Z3829,Z7703,Z268⟩,⟨Z1095,(R Z5074 u84 84),Z1095,Z1095⟩,⟨(R u39 Z1783 39),Z5656,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2615 113),(R Z6856 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,(R Z4356 u120 120),Z459,Z459⟩,⟨Z1219,(R Z5196 u84 84),Z1219,Z1219⟩,⟨Z2150,(R (R Z5970 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z7148 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z4773,Z563,Z563⟩,⟨Z1394,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1394,Z1394⟩,⟨Z2246,Z6282,Z2246,Z2246⟩,⟨Z3378,(R (R Z7409 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,Z7546,(R u65 Z117 65)⟩,⟨(R Z930 u84 84),Z4968,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5529 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2508 113),Z6693,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3885,(R Z7745 u40 40),Z308⟩,⟨Z1139,Z5096,Z1139,Z1139⟩,⟨Z1834,(R Z5694 u120 120),Z1834,Z1834⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z6905 u88 88),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z496,Z4527,Z496,Z496⟩,⟨Z1321,(R Z5231 u120 120),Z1321,Z1321⟩,⟨Z2174,(R (R Z6042 u16 16) u80 80),Z2174,Z2174⟩,⟨Z2999,Z7205,Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R Z4803 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1415,(R (R (R (R Z5379 u60 60) u84 84) u100 100) u124 124),Z1415,Z1415⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6341 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3455,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z165,Z3725,(R Z7641 u88 88),Z165⟩,⟨(R Z986 u84 84),(R (R Z4999 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1639,Z5567,Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4147,(R Z7772 u40 40),(R Z348 u103 103)⟩,⟨Z1171,(R Z5123 u120 120),Z1171,Z1171⟩,⟨(R Z1950 u40 40),Z5738,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2769 126),(R Z7011 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z512,(R Z4677 u120 120),Z512,Z512⟩,⟨Z1347,(R Z5264 u120 120),Z1347,Z1347⟩,⟨Z2193,(R (R Z6109 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7266 u40 40),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z618,(R (R Z4835 u60 60) u124 124),Z618,Z618⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5422 u102 102),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R Z6418 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,(R (R Z7447 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35334 ok35334)
