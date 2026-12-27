import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 1108013065641574504) (lf 57349)) (node (lf 855771350710796430) (lf 112155421147152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 14227767374) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1044949472155336716) (lf 6241820749) (lf 6241820749))) (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 6641539521041959993372) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 882790749048438804) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 108861718052886) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 7379562407478526738462) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 1062950677531951160) (lf 13758980235) (lf 13758980235)) (node (lf 202317522370608) (lf 127556637229126) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 118209782161559) (lf 711652306021711888) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 6494001586253917896712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3219847) (lf 936857585955946544) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 711652309242986520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058205) (lf 828747552714588168) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 130851414065166) (lf 15101321431) (lf 15101321431))) (node (node (lf 80396297311661228071944203) (lf 112163272884240) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 11812167728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 96768029491236) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161436819) (lf 13087637548) (lf 14161436819) (lf 14161436819)) (node (lf 35737416605713) (lf 8265105202209998159902) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 1098987171132375110) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852433461) (lf 134156257230956) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 954848888546885648) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 1008905279020580916) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 8707745983091911983112) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 8560172056890246201400) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 95667712540696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1564855) (lf 792710508485935116) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1153049057485979662) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 10939990040) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 10469621788) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 2097275) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 61029271330887) (lf 1108019659154571380) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577781943) (lf 1153052357497307172) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 918828887084204048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543159) (lf 1008906378532208694) (lf 4362543159) (lf 4362543159)) (node (lf 6510256201) (lf 9003074032256896827400) (lf 6510256201) (lf 6510256201)) (node (lf 3490077) (lf 9076897063737167347768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 15637815463) (lf 900803493592891416) (lf 15637815463) (lf 15637815463)) (node (lf 141300197728433) (lf 747682759824424974) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 9002749779680795328532) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226311) (lf 963877533110681628) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 783713201815928862) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 1062940781927301158) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 13960151096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238247673875) (lf 117660831105102) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025331) (lf 7822230230848925761582) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 8707538817509052563464) (lf 16309215443) (lf 16309215443)) (node (lf 17249001711) (lf 9003074048749571244070) (lf 17249001711) (lf 17249001711))) (node (node (lf 85837127663780156267462668) (lf 1008905279020367888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 116561118134336) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608356753915930) (lf 135249326424076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260711) (lf 1153052359644790852) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1108019662711341172) (lf 1138821)) (node (lf 8191210140077751713934) (lf 1008922871206674448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295240175770) (lf 117661971955796) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 82472901722126) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143287027277830) (lf 107212584452112) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 7822131141761518780444) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 10403102742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 130851950936086) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035244958226898321416) (lf 878297596391964716) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781505959783715651750) (lf 8265006123018195828766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 140749837393976) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 17181491270) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 819738698689216528) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 7822239241346715402292) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 7231916385199915925512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 9002902917461288992816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 4362592311) (lf 1044920334828765192) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 6789194530728616263694) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 548880) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 13154607172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 13959987236) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 95668451000366) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702701) (lf 8264925065921484406828) (lf 11879702701) (lf 11879702701)) (node (lf 130306960662733) (lf 130855843618926) (lf 130306960662733) (lf 130306960662733)) (node (lf 134706416615604) (lf 135255903092846) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759285257) (lf 810734797835190288) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 1153029265873731592) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3408145) (lf 8707755016679445807160) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 810731501045317656) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 114359612309516) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 90169885884436) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 711654507528044572) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 891802896575283236) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 17181229094) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 105564659515436) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879339945998) (lf 936825697433911304) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974965) (lf 936845490656772134) (lf 974965) (lf 974965))) (node (node (lf 237595) (lf 810743593928343568) (lf 237595) (lf 237595)) (node (lf 3825639449) (lf 117659958689846) (lf 3825639449) (lf 3825639449)) (node (lf 5704851481) (lf 936826797213990924) (lf 5704851481) (lf 5704851481)) (node (lf 3440927) (lf 9002902928456405270596) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 12416589989) (lf 109961363914776) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151800) (lf 891797947900542990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1153022669609173012) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863536651) (lf 774708756708950046) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026049777679) (lf 6715425577628246376478) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 140748629696550) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 134152767569976) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 963886881576763476) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 8264961095818015064110) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 101164197019656) (lf 1744981) (lf 1744981)) (node (lf 17248936127) (lf 936849889374437424) (lf 17248936127) (lf 17248936127))) (node (node (lf 990878240020267148) (lf 954863182198259728) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499755) (lf 112163608428616) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 9002749775282748817420) (lf 1810587) (lf 1810587)) (node (lf 3391789) (lf 1071971073811923014) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1153055660595642472) (lf 1138823)) (node (lf 1351843) (lf 6641530511643681980440) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 129752774959212) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 91268994875406) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490004103) (lf 94568939094032) (lf 13490004103) (lf 13490004103)) (node (lf 7181033515) (lf 7527046286976412385308) (lf 7181033515) (lf 7181033515)) (node (lf 125907840344261) (lf 114359612391446) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 7305739397988488773654) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225005488064790536) (lf 918828892922937388) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8781505959233624260750) (lf 109961766567966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 1062957274601717828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 16376266868) (lf 16443662515) (lf 16443662515))) (node (node (lf 6715326495144419672198) (lf 954846689523597328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 864790089736650804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839052823) (lf 8707655911099364409352) (lf 5839052823) (lf 5839052823)) (node (lf 3383707) (lf 1071971072335527984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 774702704026288152) (lf 15369412773) (lf 15369412773)) (node (lf 4228309023) (lf 1107970729612066824) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 9002803819577788989454) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 810737553325326360) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 7527136358968959959068) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 15838961772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 135250937036836) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 864790095440904244) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 7527082324569524437036) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 1099005862830047336) (lf 130305886822541) (lf 130305886822541)) (node (lf 134705476960436) (lf 17181884534) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10330428896601853558792) (lf 918821190502694928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 1044949471886901256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3358995) (lf 1071971072872398904) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 8264961083723387158552) (lf 15503515783) (lf 15503515783)) (node (lf 1441187619047702576) (lf 1098963530625744908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 107762072190996) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 878297595318222876) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 7527046288075924013086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 1098968479434702884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 127555160834096) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 13422362691) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 7822338316140471222316) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097868) (lf 936826796945555464) (lf 15034097868) (lf 15034097868)) (node (lf 974905) (lf 936856485773213734) (lf 974905) (lf 974905))) (node (node (lf 1302683) (lf 918829986595848208) (lf 1302683) (lf 1302683)) (node (lf 12416639157) (lf 8265042170506912530496) (lf 12416639157) (lf 12416639157)) (node (lf 598041) (lf 96766418878476) (lf 598041) (lf 598041)) (node (lf 3178789) (lf 1071971073677705284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 15637880997) (lf 10201186328) (lf 15637880997) (lf 15637880997)) (node (lf 565315) (lf 1071941932995690510) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707908119275567382548) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 7822230222052832739358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936859236700815496) (lf 1044931880975925296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449731119) (lf 13960249412) (lf 7449731119) (lf 7449731119))) (node (node (lf 87421443301523) (lf 14362632278) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 8265006131814288850990) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 127552476479496) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753998954686) (lf 7305793455477668479024) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1302559) (lf 954868679756480528) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 8265105225299742343240) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 936845488911941644) (lf 1728715) (lf 1728715)) (node (lf 3408175) (lf 8707908146763358076998) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1153055660998295662) (lf 1204363)) (node (lf 1351717) (lf 6420178589958019465240) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 698139315229851656) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 108861181181966) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490135177) (lf 107214061027344) (lf 13490135177) (lf 13490135177)) (node (lf 11745452171) (lf 7084333436405832597532) (lf 11745452171) (lf 11745452171)) (node (lf 125907571875973) (lf 140747891458070) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 1107999867609726998) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 954870334929666092) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 954849988058923038) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 114362498113606) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108019665060905138) (lf 130857453863016) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900678) (lf 810733698323546128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407757334) (lf 900818886755680308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1153018270757289992) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 8781713125362212110384) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 10403020812) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 1062963870799069198) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740152582149) (lf 83568118751256) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044231) (lf 16510050422) (lf 127008023044231) (lf 127008023044231)) (node (lf 860233) (lf 107763280150566) (lf 860233) (lf 860233))) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 7084369473998944649260) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 1108015261108060268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13798700558169410289718) (lf 8707691955289546227748) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094446217) (lf 783720896249823248) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272537) (lf 1107999866670202888) (lf 6510272537) (lf 6510272537)) (node (lf 3375389) (lf 9003056044246666379320) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 11208532105) (lf 864774696573861912) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744825) (lf 698140415144149006) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 129752305074196) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 918841536836894748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028745) (lf 882796796832153638) (lf 7047028745) (lf 7047028745)) (node (lf 13429720636300764741676) (lf 135251742343216) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230218758660702340) (lf 13691543628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 11543363628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 936830095480487944) (lf 5704933395) (lf 5704933395)) (node (lf 860217) (lf 1098992669428711462) (lf 860217) (lf 860217))) (node (node (lf 10478020865789331144716) (lf 819754091852234768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639129) (lf 112163071557696) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 13959790604) (lf 778315) (lf 778315)) (node (lf 3326245) (lf 8707908145663846449220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 15637815433) (lf 8265105198911463276568) (lf 15637815433) (lf 15637815433)) (node (lf 1614019) (lf 738675560972320788) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 90170020102166) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 918823944785068062) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403519221927) (lf 819741998834958366) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 1107982275759226928) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 134153572876356) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615985504407) (lf 15033720928) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 135249057988616) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248813248) (lf 8781532981377116962864) (lf 17248813248) (lf 17248813248))) (node (node (lf 10551960982613777399822) (lf 954873077803057168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 13690847308) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 8707691942095406694412) (lf 1810525) (lf 1810525)) (node (lf 3522863) (lf 9003074066341757288518) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 1071986467645800556) (lf 90119)) (node (lf 999886538786652302) (lf 13690830864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 14362001486) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1062963870664851468) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044936279761125512) (lf 7084261378811794538524) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 891797948303196180) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 13959872534) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 10603749406) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 7527136360068471586846) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 1071957876786708536) (lf 15772246155) (lf 15772246155)) (node (lf 202317522337840) (lf 129755660517446) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 100615985488019) (lf 774702701744422928) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 7231871349203642138632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293443) (lf 8560181059691454447664) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 7822131139562495524888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 882790748243132424) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 134149948997646) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 10939383824) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 7822230220953321111580) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 12348489755) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 810743601377476654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 117658348077086) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301381) (lf 1107994370387132486) (lf 121510062301381) (lf 121510062301381)) (node (lf 134706483601589) (lf 135255768875116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677910037) (lf 10469212176) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 12080234548) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 8781532959386884407304) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 8707746009480191049784) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 6715425574329711493144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819226783) (lf 828747552983023628) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 1153055654555844622) (lf 843843) (lf 843843))) (node (node (lf 81000834017446539126980612) (lf 10201096216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 792723704772952100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 130853024677926) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 900827140743299136) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308920467) (lf 864785691690139692) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 140753864188020) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577650871) (lf 1153055656032239652) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640520) (lf 94563234840592) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825655833) (lf 12214452278) (lf 3825655833) (lf 3825655833)) (node (lf 794709) (lf 1153051256106614792) (lf 794709) (lf 794709)) (node (lf 3522845) (lf 1153055657374416952) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (node (lf 12416508041) (lf 7822320290746845429784) (lf 12416508041) (lf 12416508041)) (node (lf 141300197695665) (lf 792718756098211854) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 9002758786880050085908) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603766799) (lf 10940022812) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 7822203200455068467230) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 1071947981182058534) (lf 114912455614601) (lf 114912455614601)) (node (lf 1067481769849749676) (lf 127555697705016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 1335374) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 90169080578056) (lf 14430134419) (lf 14430134419)) (node (lf 17249001695) (lf 1153055656166457382) (lf 17249001695) (lf 17249001695))) (node (node (lf 103914386137229) (lf 12080021520) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992472) (lf 117660629778496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 17181016076) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 1153055658179723332) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 140753864622196) (lf 1204357)) (node (lf 303139) (lf 14227767312) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 936831195394785294) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205143287027277828) (lf 107212852920336) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 747682760361295894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 135249997512726) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1224988445433233416) (lf 810742501865848876) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781442908838841073806) (lf 105563719991326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 891820488761327684) (lf 59928551661581) (lf 59928551661581)) (node (lf 111830139851395719213236274) (lf 15570960488) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532423) (lf 864774695634010128) (lf 118208171532423) (lf 118208171532423)) (node (lf 30239992635415) (lf 8264961099116549947444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 7305703361494888349704) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3482023) (lf 9076689893756261417008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 7084324427007554584600) (lf 11611185285) (lf 11611185285)) (node (lf 4362592303) (lf 1062934733338279944) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 7231916388498450808846) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 1597456) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 7822239228152575868956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 13288824902) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 11678277678) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 95669054717996) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 134154378502260) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706416484532) (lf 17181818990) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1677893641) (lf 819741997224149008) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 123157382692916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 936857583271591944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3457297) (lf 9076689898154307928120) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 8264952076524132401176) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 1044920335097200652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 91269397528596) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 6641602572536254922782) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 1044925283906158628) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 101166881374256) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 109964249645128) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 7527172396562072010796) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879339913230) (lf 78074452492296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913337) (lf 1153018272770555942) (lf 7986913337) (lf 7986913337))) (node (node (lf 253979) (lf 819750793317302288) (lf 253979) (lf 253979)) (node (lf 4362543129) (lf 123157516910646) (lf 4362543129) (lf 4362543129)) (node (lf 696345) (lf 81373255860236) (lf 696345) (lf 696345)) (node (lf 3473695) (lf 1153030369411907652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 11879620745) (lf 112160387203096) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231151792) (lf 114359612325902) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 936856484565254164) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 878296495940796446) (lf 43433863667727) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 7379508364282998194206) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 882802294390292528) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 135252279214136) (lf 7449960527) (lf 7449960527))) (node (node (lf 47832446984211) (lf 14228414548) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702859493557) (lf 100067235512366) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852433477) (lf 107761266884616) (lf 7852433477) (lf 7852433477)) (node (lf 16577847519) (lf 8560118009296671146032) (lf 16577847519) (lf 16577847519))) (node (node (lf 990895282651873428) (lf 12214255632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516147) (lf 13422411848) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 6789194529629104635916) (lf 1827027) (lf 1827027)) (node (lf 3457325) (lf 1098992671576195142) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1153056760107286632) (lf 1204359)) (node (lf 1368227) (lf 7084252369413516525592) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 130852286586990) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 96766553096206) (lf 1826911) (lf 1826911))) (node (node (lf 10268778629) (lf 94562496643088) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 774704903049543708) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 1044920335768289302) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 936849887629606934) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 918821190637289502) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 1071964473856475204) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 16510484598) (lf 16577880275) (lf 16577880275))) (node (node (lf 7895918115861830975622) (lf 10200743952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 7822284277342989189172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667543) (lf 8781442887394336833544) (lf 7986667543) (lf 7986667543)) (node (lf 3178761) (lf 1098992670099800112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 7822194189957278826520) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 698136016963354636) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 936849887092736014) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 15944059559947) (lf 819738699561877528) (lf 15944059559947) (lf 15944059559947)) (node (lf 90673421184014633310388236) (lf 864776895597117468) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821735768159698950) (lf 15973179502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 17181212708) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 98966985883700) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1108013062084804712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 86866653331472) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1062963870396416008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522835) (lf 1098992670636671032) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 100065759117336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047669808) (lf 1107970729880502284) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 108861583835156) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 810737553593761820) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 774706002561171486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 1107975678689460260) (lf 7047028805) (lf 7047028805)) (node (lf 59930564993069) (lf 129754184122416) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 112161729380396) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097864) (lf 8707502788712033533960) (lf 15034097864) (lf 15034097864)) (node (lf 958569) (lf 936857585284857894) (lf 958569) (lf 958569))) (node (node (lf 1269907) (lf 95662746484752) (lf 1269907) (lf 1269907)) (node (lf 101717107974297) (lf 109964048269376) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 101164465455116) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 1098992671441977412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (node (lf 15637717129) (lf 7896161310237346398232) (lf 15637717129) (lf 15637717129)) (node (lf 581699) (lf 1098963530759962638) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9003074038853966594068) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 819744752982736926) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 8264952079822667284510) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 1062946279485440048) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 127556503011396) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 129751499767816) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753462083774) (lf 936856486444302384) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 10551816850382935736334) (lf 12885426192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 117661166649416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 9002803818478277361676) (lf 1728667) (lf 1728667)) (node (lf 3440943) (lf 8781695123058330501190) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1153056760912593012) (lf 1335435)) (node (lf 29140078338053) (lf 6641539518842936737816) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559213) (lf 10402988040) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 13959806990) (lf 6376054863) (lf 6376054863))) (node (node (lf 900803497552822404) (lf 105564055535632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772016811) (lf 7822203199355556839452) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 11007123492) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 8707908120375079010326) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 963864889196724268) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622097) (lf 1008893184392675358) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082829) (lf 1044943975603830854) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 134155988795496) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 819740897712504848) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 8265042163909842763828) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 936849886690082824) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457291) (lf 9003074054247129382960) (lf 3457291) (lf 3457291)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 783709903281045528) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581247) (lf 738675560435449868) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 1071971070053826574) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 24740957921293) (lf 954846689523949592) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 16509788278) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 108862791794726) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 963877534855512118) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 7822239236948668891180) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 140753327317100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880279) (lf 1153022670682914852) (lf 16577880279) (lf 16577880279))) (node (node (lf 828746454143238280) (lf 810742494416699408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 918834384776822838) (lf 31339772813337) (lf 31339772813337)) (node (lf 712777) (lf 140751448113160) (lf 712777) (lf 712777)) (node (lf 3391773) (lf 9076843020541638803512) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 15637733541) (lf 7822284261949826400280) (lf 15637733541) (lf 15637733541)) (node (lf 141300197744817) (lf 10403037198) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 954852741669879836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 6715398556030482104350) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 891803996086911014) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 17181311024) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 13690830915) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 8707529810309797806088) (lf 14430150867) (lf 14430150867)) (node (lf 1693418338862825528) (lf 1107999868683468838) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10478164980977407000588) (lf 918833285130780688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 954868679756595264) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 127552744914956) (lf 1007711) (lf 1007711)) (node (lf 3162407) (lf 1153049061109858372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 117657945423896) (lf 15637880969) (lf 15637880969)) (node (lf 1630403) (lf 747682760227078164) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 91269531746326) (lf 15638241477) (lf 15638241477))) (node (node (lf 95668115988618) (lf 89620801503262) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458762415) (lf 7822239229252087496734) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302231115) (lf 882806692436803640) (lf 5302231115) (lf 5302231115)) (node (lf 7449976881) (lf 135253084520516) (lf 7449976881) (lf 7449976881))) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 1008901980485697582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 17180983304) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 9002893910262034235440) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 963880277192015888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 116561923440716) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 936856484028383244) (lf 6510321749) (lf 6510321749)) (node (lf 3375413) (lf 1153052359779008582) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1099008065410072684) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 116553870327824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 15033172046) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 9003074034455920082956) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432230536) (lf 7526983236581629083676) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 55531042086981) (lf 114359612375060) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 127553416003606) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 13087522846) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384938639) (lf 864777995108745246) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 1098979474550980664) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317388120112) (lf 134153707094086) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 118208171532435) (lf 783709901133381648) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 7084369478396991160372) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 936839991085285384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326211) (lf 8707755012281399296048) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 8264852997332330070040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 864795044384964764) (lf 891797947497889800) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321375) (lf 135249460641806) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476770955) (lf 117660831105040) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 8264952078723155656732) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 12349300792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 3288702993) (lf 123155906297886) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 140750777180230) (lf 130306155323589) (lf 130306155323589)) (node (lf 134705544077493) (lf 17181802604) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301641) (lf 774706000279355408) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 8265096207105371308084) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9002893888271801679880) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244303) (lf 936857586492817464) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 7084360455804573614104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564847) (lf 882790748511567884) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1153056754067488782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 13087473688) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511117) (lf 116558702215196) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 828752501791981604) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 134151559610406) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 7822284272944942678060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423038629232654) (lf 76974940848136) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1112522164304265398) (lf 7231916401692590342182) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165338624136) (lf 954857684640038928) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953542169) (lf 116560447045686) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510256153) (lf 1153055654153191432) (lf 6510256153) (lf 6510256153)) (node (lf 3359007) (lf 1153056756886061112) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 15637880999) (lf 7896107267041817853976) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 828747553117241358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 8707691946493453205524) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 10469531676) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841409253391) (lf 8264925058224903012382) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1098969578946330662) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833036972) (lf 129754720993336) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 47830836387863) (lf 639043) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 7527091332868290822190) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 91268592222216) (lf 16309182611) (lf 16309182611)) (node (lf 17249001663) (lf 7231952435987167510576) (lf 17249001663) (lf 17249001663))) (node (node (lf 121506572181645) (lf 864791188308672528) (lf 121506572181645) (lf 121506572181645)) (node (lf 516157) (lf 123158187999296) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 6789140486433576091660) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 1044949476047650886) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 9003074085033454960744) (lf 1335429)) (node (lf 319523) (lf 14362001424) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1153003977508569102) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268778631) (lf 89620801110032) (lf 10268778631) (lf 10268778631)) (node (lf 7181017131) (lf 6641602571436743295004) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115943859833552900) (lf 792718756635082774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 17181098006) (lf 1892455) (lf 1892455))) (node (node (lf 1225005488064806924) (lf 864785697394393132) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 8781505959783715651726) (lf 900806792127774750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153092) (lf 114362363895876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577896691) (lf 15839395948) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 900803493189845008) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 936845488643506184) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 1044949474571255856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 7379472332187444281368) (lf 15369347237) (lf 15369347237)) (node (lf 4362592287) (lf 1071941932593037320) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 7305703364793423233038) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 878288798956634136) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 100066027552796) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834058006599) (lf 1704091) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 13087653934) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 7084360466799689891884) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629957) (lf 1062977065811017832) (lf 130306960629957) (lf 130306960629957)) (node (lf 1103514964915290292) (lf 135256305746036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410069) (lf 864777994168942608) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 8707754990291166740488) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490065) (lf 1044949475108126776) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 98966247473176) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568176) (lf 1062934733606715404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 96766955749396) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 878296495806578716) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 1062939682415673380) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 108863462883376) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670533) (lf 954873085252239432) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538930286629) (lf 109962706092076) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 6051171642093026263048) (lf 123709085556937) (lf 123709085556937)) (node (lf 974953) (lf 936849888703348774) (lf 974953) (lf 974953))) (node (node (lf 221203) (lf 864786790262095888) (lf 221203) (lf 221203)) (node (lf 11511056563710617616408) (lf 900825483825446976) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794697) (lf 90169349013516) (lf 794697) (lf 794697)) (node (lf 3490079) (lf 1044949475913433156) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 15637815461) (lf 954846689524039704) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231119024) (lf 1044920335231418382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 9002893894868871446548) (lf 7315693637) (lf 7315693637))) (node (node (lf 81604190059559036492267526) (lf 783715955963707422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 7527082316872943042590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035209) (lf 891809493645049904) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960495) (lf 17181376568) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 7379562416274619760686) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 108860778528776) (lf 5704818709) (lf 5704818709)) (node (lf 140753999085790) (lf 8707691961886615994416) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 990895282651873420) (lf 918839882200645648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516139) (lf 8265096218100487585864) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 7231916387398939181068) (lf 1827019) (lf 1827019)) (node (lf 3522861) (lf 1107999870830952518) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 9003083094431732973676) (lf 1335431)) (node (lf 1400995) (lf 8264843990133075312664) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 698134917183275016) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 101164599672846) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370117) (lf 107213926793232) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 7822194192156302082076) (lf 11611234443) (lf 11611234443)) (node (lf 125908377215173) (lf 1071941933532561430) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 9076626829067826954262) (lf 7449927751) (lf 7449927751))) (node (node (lf 82814444134824463330082835) (lf 94568939372588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622125) (lf 7822338308443889827870) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285601103884) (lf 1098986071620747332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880243) (lf 2097360) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551489900690) (lf 711654505045000208) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 9002803816279254106120) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 1107999869354557488) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 698139315498287116) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1153022669206519822) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 864774695835664408) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238059478307651596) (lf 7822284264148849655836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 16375832692) (lf 127008023060679) (lf 127008023060679)) (node (lf 860263) (lf 96768163708966) (lf 860263) (lf 860263))) (node (node (lf 99516071190675) (lf 963869287243235380) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 140753058881640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896951) (lf 7305703376888051138596) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094462613) (lf 954849988058529808) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 900819986267308086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712789) (lf 1071971069651173384) (lf 712789) (lf 712789)) (node (lf 3277079) (lf 1107999869891428408) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 7379562404179991855128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187618913452080) (lf 140747891376140) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 13959856148) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 864780749122306076) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707655931444491223180) (lf 7822194193255813709854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 792724804284579878) (lf 4899512329) (lf 4899512329)) (node (lf 7315693613) (lf 130853695766576) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822122132367603810436) (lf 954875276826345539) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 954857684640317484) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 9002650693891923230728) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852597305) (lf 1062963872409681958) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269899) (lf 963865983540641808) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 918839882334961728) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 107761535320076) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 1107999870696734788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 12416589961) (lf 8265096191712208519192) (lf 12416589961) (lf 12416589961)) (node (lf 614467) (lf 1107970730014720014) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9076897043945958047764) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 864780749256523806) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221931) (lf 98966650126366) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044949476249747592) (lf 1062946277337956400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 129755526299716) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 900815588220796974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 130851011411976) (lf 117112149942421) (lf 117112149942421)) (node (lf 135255903944894) (lf 8560172052492199690288) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10551960965571011592206) (lf 918844280247222288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1153018271025725452) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 1153049061244076102) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 7379409281792660979736) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 127552879132686) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 109962102112272) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 95667980976156) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 11141341222) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 9003074039953478221846) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 10603839518) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 1062958374113345606) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679221) (lf 135255500439656) (lf 7852679221) (lf 7852679221))) (node (node (lf 1253401) (lf 864776894657298448) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 109963242962996) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 8707691939896383438856) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 7822203197156533583896) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 747682759690207244) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 1098992667818098702) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42333143965709) (lf 954870333587488792) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 918820091125661724) (lf 95119232770189) (lf 95119232770189)) (node (lf 963880284776317062) (lf 2097179) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 13960003622) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283283) (lf 12215148598) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308936883) (lf 8264961094718503436332) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1099009161364930670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880247) (lf 1153029267752779812) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122707067016) (lf 864785690750451728) (lf 84122707067016) (lf 84122707067016)) (node (lf 3825655861) (lf 7822338321638029361206) (lf 3825655861) (lf 3825655861)) (node (lf 5839069209) (lf 8707908112678497615880) (lf 5839069209) (lf 5839069209)) (node (lf 3440925) (lf 1153049060304551992) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 12416589991) (lf 8265006119719660945432) (lf 12416589991) (lf 12416589991)) (node (lf 106115557171377) (lf 9530466318) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 135249863294996) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 954870333855924252) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 114360350629926) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497500845) (lf 107764488110136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309060) (lf 13691805772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 9002677715489687502856) (lf 16309199059) (lf 16309199059)) (node (lf 1007731) (lf 140751448358950) (lf 1007731) (lf 1007731))) (node (node (lf 10478164998020038606868) (lf 98961281417232) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288703129) (lf 1008911876090347584) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007699) (lf 129751768203276) (lf 1007699) (lf 1007699)) (node (lf 3211559) (lf 9003074065242245660740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 123155503644696) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663171) (lf 792718756500865044) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 96767089967126) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988614) (lf 107212987547678) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 8264961087021922041886) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214667) (lf 891813891691561016) (lf 5302214667) (lf 5302214667)) (node (lf 7449944113) (lf 17181474884) (lf 7449944113) (lf 7449944113))) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 11677581358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 7305649318299359805448) (lf 134705007206549) (lf 134705007206549)) (node (lf 3187075) (lf 9076680886557006659632) (lf 3187075) (lf 3187075))) (node (node (lf 105014031999119) (lf 1008916274136809488) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 117661435084876) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 936857583540027404) (lf 6510321741) (lf 6510321741)) (node (lf 3391797) (lf 1062977069367787624) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 140753461969006) (lf 1106053)) (node (lf 999903581552459918) (lf 638992) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 8265105231896812109908) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1153051256375050252) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432214152) (lf 711654508266242076) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926090784102505085681668) (lf 1071941933398343700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 129752439291926) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 783720904101576748) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010555477762724118670) (lf 7822284265248361283614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 140749836845083) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 135253218738246) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 810731499300257808) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 7527091336166825705524) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 8707610875103090622472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3350935) (lf 8781541988576371720240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 114359612276744) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 17181032462) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 1335312) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 98966515908636) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 12349038648) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944596496403) (lf 918841538044854318) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362477585) (lf 7084333445201925619756) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 127557308735592) (lf 114912724033677) (lf 114912724033677)) (node (lf 134706416615636) (lf 134156391448686) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1677910025) (lf 783713199668314128) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 116560312827956) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9076680864566774104072) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375377) (lf 8560181064089500958776) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 7379508360984463310872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564831) (lf 891797947766325260) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 734173611149213724) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 117658213859356) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 882795697320525860) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 135251071254566) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 12322920480632667160590) (lf 6493884492663606050824) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986913385) (lf 7305703377987562766374) (lf 7986913385) (lf 7986913385))) (node (node (lf 1269787) (lf 11543085072) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 8265105215404137693238) (lf 4362543157) (lf 4362543157)) (node (lf 696393) (lf 78074720927756) (lf 696393) (lf 696393)) (node (lf 3408159) (lf 936857587298123844) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 8265042148516679974936) (lf 15637733513) (lf 15637733513)) (node (lf 9445602264933595545776) (lf 882790748645785614) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315726437) (lf 9002839851673342902292) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863553039) (lf 13087506460) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770711055) (lf 95668115193886) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 1107976778201088038) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307430383788) (lf 130854232637496) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47832447000599) (lf 1597518) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 7822239238048180518958) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 96766150443016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248936159) (lf 7305739412282139934768) (lf 17248936159) (lf 17248936159))) (node (node (lf 846763051944411276) (lf 100060793061392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499763) (lf 7822338331533634011208) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 7305649320498383061004) (lf 1810635) (lf 1810635)) (node (lf 3375405) (lf 1062963874557165638) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 9076897090125446414440) (lf 1597573)) (node (lf 352291) (lf 15033171984) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 96767426125872) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 90169483231246) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370119) (lf 107212987154448) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154468875) (lf 7084324429206577840156) (lf 3154468875) (lf 3154468875)) (node (lf 117111747322053) (lf 891797948437413910) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 936845489583030294) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225005488064806920) (lf 900827139401121836) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8781505959783715618958) (lf 8265042151815214858270) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052438445024641036) (lf 1044942876092203076) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662547) (lf 15973613678) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 83568118398992) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 8560081958509419560968) (lf 7986667591) (lf 7986667591)) (node (lf 3547567) (lf 1062963873080770608) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 7527046284777389129752) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 1098963530357309448) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818524) (lf 936845489046159374) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 15570526312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 134151425392676) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 819754091852234787) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 7379508371979579588652) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 1071984265065775208) (lf 121509793800333) (lf 121509793800333)) (node (lf 1103514964915290292) (lf 17181868148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410057) (lf 900806791724777488) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 9002902895471056437256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522833) (lf 1062963873617641528) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 7084369463003828371480) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702584) (lf 1071941932861472780) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 783715955829489692) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884109) (lf 7379472335485979164702) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899528713) (lf 1071946881670430756) (lf 4899528713) (lf 4899528713)) (node (lf 1071986469458493610) (lf 13960085552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136348821) (lf 13423108168) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 918828887218683948) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027423944) (lf 6493893499862860808200) (lf 14027423944) (lf 14027423944)) (node (lf 7986815033) (lf 7305793449980110340134) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286299) (lf 900815587817930768) (lf 1286299) (lf 1286299)) (node (lf 106115288719541) (lf 7822320312737077985344) (lf 106115288719541) (lf 106115288719541)) (node (lf 794649) (lf 91268860657676) (lf 794649) (lf 794649)) (node (lf 3522847) (lf 1062963874422947908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 12416491657) (lf 963853888912998424) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620096901296) (lf 1062934733740933134) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693605) (lf 936857584076898324) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723237347941498886) (lf 878297595452440606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 810734799580200990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 114361021718576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927759) (lf 108864805060676) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546404981246148614) (lf 14228676692) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 864786791201767470) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 13959757832) (lf 7852433429) (lf 7852433429)) (node (lf 140753999085758) (lf 1153022671488221232) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 8117414155484147122316) (lf 105558351282192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1007679) (lf 116561655005256) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 7305703363693911605260) (lf 1826971) (lf 1826971)) (node (lf 3359023) (lf 140751448621126) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1153055660864077932) (lf 1597575)) (node (lf 1466531) (lf 85772107743256) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 698136016694919176) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 107761669537806) (lf 6510338127) (lf 6510338127))) (node (node (lf 13490004101) (lf 95668450738192) (lf 13490004101) (lf 13490004101)) (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 117111478853765) (lf 1098963531296833558) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 936856484699471894) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 107213927071788) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 112160789856286) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082885) (lf 1107993270875504708) (lf 114912724082885) (lf 114912724082885)) (node (lf 16309182643) (lf 129757942218856) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026202252887867526) (lf 774704900767711248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641372183) (lf 9076590792574226530312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 140751448440880) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 6641611576436974796824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 698140415009931276) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 936856484162600974) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 15944059559941) (lf 900827138058944536) (lf 15944059559941) (lf 15944059559941)) (node (lf 90673421238059478307602444) (lf 8265006121918684200988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118210990497927) (lf 16509747227) (lf 118210990497927) (lf 118210990497927)) (node (lf 860261) (lf 101166210285606) (lf 860261) (lf 860261))) (node (node (lf 117108257235091) (lf 12080930868) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405331) (lf 98967589650476) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 1071986464089030764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986667575) (lf 9002803831672416895012) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 10603446288) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 8265042165009354391606) (lf 1515577) (lf 1515577)) (node (lf 794711) (lf 1098992667415445512) (lf 794711) (lf 794711)) (node (lf 3424537) (lf 140751448506424) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 12416508069) (lf 7527136356769936703512) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 698139315632504846) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 900809546141335580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 8264916051025648255006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 792724802137096230) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 134152230699056) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957885309074) (lf 13690830883) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93089501971846011145191444) (lf 1008900880974069804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 81372987424776) (lf 5839167571) (lf 5839167571)) (node (lf 958521) (lf 1071971071664439334) (lf 958521) (lf 958521))) (node (node (lf 1286173) (lf 11677319184) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 7822338327135587500096) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 108861046964236) (lf 1007709) (lf 1007709)) (node (lf 3309861) (lf 140751448604740) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3277175) (lf 13355901063) (lf 13355901063)) (node (lf 15637881009) (lf 116558433779736) (lf 15637881009) (lf 15637881009)) (node (lf 680003) (lf 140747891392526) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1153055654958497812) (lf 15906709733) (lf 15906709733))) (node (node (lf 86871016292486) (lf 900827138461597726) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318524477583) (lf 7527091324072197799966) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 1071953478740197424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 130855037943876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 109962840309806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 134149546344456) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248821441) (lf 8707746005082144538672) (lf 17248821441) (lf 17248821441))) (node (node (lf 10551960982613777399830) (lf 109956397858832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 954875276826361932) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 936849886958518284) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3506479) (lf 8781713137456840015942) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 7526983234382605828120) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058221) (lf 747682759421771784) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 129751902421006) (lf 6375989279) (lf 6375989279))) (node (node (lf 1006739467) (lf 109964249595920) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7084360458003596869660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 11812429872) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 11543273516) (lf 14161207443) (lf 14161207443)) (node (lf 3288719377) (lf 116558836432926) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 1071965573368102982) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564533) (lf 17181769832) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 85767141687312) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 112162266251316) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 936856483759947784) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244301) (lf 936856486981173304) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 8264925054926368129048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292319) (lf 792718755963994124) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 140751448162318) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217707533) (lf 963877532842246168) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 112160655638556) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035937878814244998) (lf 2097307) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 127554489745446) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657349) (lf 12214362166) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556295) (lf 1108016360619688046) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 8707755005684329529380) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165338640532) (lf 900814488306286608) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558553) (lf 112162400469046) (lf 35737953558553) (lf 35737953558553)) (node (lf 712729) (lf 8781713103371979554824) (lf 712729) (lf 712729)) (node (lf 3473693) (lf 9003074058645175894072) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 11879637129) (lf 105563317338136) (lf 11879637129) (lf 11879637129)) (node (lf 141300197728441) (lf 738675560569667598) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 17181081620) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 963859940924637212) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 7379481342685233922078) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 1044926383417786406) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233612) (lf 108863999754296) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1237015) (lf 117653516173379) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 82472499068936) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 8707908129171172032550) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020038606860) (lf 954862082686615568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416622745) (lf 12885540928) (lf 12416622745) (lf 12416622745)) (node (lf 1007691) (lf 134149814779916) (lf 1007691) (lf 1007691)) (node (lf 3227943) (lf 1153051260133146692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432230564) (lf 6346391615862070296604) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1728707) (lf 828747553519894548) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 101165136543766) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 963877533244899358) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 100066161770526) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 114361558589496) (lf 15772262603) (lf 15772262603)) (node (lf 7315726385) (lf 13960265798) (lf 7315726385) (lf 7315726385))) (node (node (lf 118207768879239) (lf 702645106632753168) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 8707601867903835865096) (lf 134704470204565) (lf 134704470204565)) (node (lf 3195139) (lf 1153029268558086192) (lf 3195139) (lf 3195139))) (node (node (lf 122606218043535) (lf 13422362640) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564843) (lf 123158993305676) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 8707754992490189996044) (lf 6510321693) (lf 6510321693)) (node (lf 3424565) (lf 1071984268622545000) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p34603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac423d80fd031a130a2bcc5730af217da880c341081143fe19c83aca1fb012c0ac5001a0023eb43a68fb4a0031d643a89000a1f70a8419850f9822e065a405c869101543de02890e11d7e11ec87c84c30d5a43da87cc05121c23afc2d390f78e9a3b1a87ac4db21b543ce87084c31da2169c3a68ed8a1e311e4108804d004543be2ad85f6a1db137486f50eb8d0214b425450e998e217da873c689009a1292415c8511055439644187d2a1c71c343a250e189c2437e35190da8fb3046420447878f0e1f62057c1d5015d437605580f6897b11ec25e50db88f612fa86cc6a90d620c22867c47b219d430611580228f1f1f3c317878f10b91f1686087c4a1af0bfc20450d58a8a434e3c587caa1a3095435586af0ee9433e35884bea19b084c12a50cb823a0642864c1170321431e2a68636a05f182c81750c585260ca418650c3884607aa420c6170bfe151431788412183221c42950bf829a04ec0114147826e051c01150bd8cb21ca20f5c60f03d542ee3068582a173047420450b78d5a42d623d84c2a1630f8485850b387c2106c858c32f08c942be23d86b1098542860e790a0a15b084c3588254a15718242a685348f3f21d43cf50a98c1e050c2c5509f839e427a853c887108142963868726a147220c41448458f7621523c5c78b10891fa644287e8a143184484fc41d03d942761968466a13720ac42887d6a133106c42f50318c2240c284bc7ff10fa1ef284ac17b0385424e0e881d501ed40ce193831d139d219e322903310cd424636186e0a11f0cb483d508d9e2e1bec78c508b85260c22844c6a10d7d421e14986dd045a0b4a842c6790e52194c35f50838ea61d5c77150819dd21d6478d486d8f1621b283fc41b08c941ee1f08464a06b0f7481a506b819a07b2597c215042e1022575c5d50f5e15243c7884690bf0a4c16b47db8fb6220441347918a0217da178c85f0a9a18c4304877705e22bac5e98b2f20d61e444ff4d759036113a3c8c3c703ae0c9c6ba845303a2081440c881f02be1e443c5880310da41ec5dc907d88523c9a83dc7330eea1ba43a68702a0d715348359071173941de40d87bb910a1eea835c9ff08220c9c5dc8b4d20d610a41e080bb03a2081c22680df0f5b2084086878d8f1a1eb2597cbd3165e2aea838c41f05260ca411490570a560b4a82bc229083e0b42597cb2f206241dc1e581cf20da41ac102820701be03c407989ff064e114c40f878b0f5641c482b810ca0e3172c08b9071029a2fba83bc40f169941ce0798206965f2cbc53481cf20da41dc0f4851b019a17dc835907320f3047c1025077839e04cc09f9072a0eb206c3fec8850ff941ce8358205040e05dc0789071929e008a836c47d08fe17da44ec89f113a008a834c33506b5418e067823305b1417e24e802295d72bac5e94b2f965e4192575d06920be418c1e38aeb20ca41ae8359071085a2c42575cb2f13fe41b4575507193fe41be1938450965f103c5975063a0be418a836c42108aa0504534506b962220643c887c5085a072c5f5861f03f203944ff5069a0be0f2c831d06913fe2fac5a68b1120d6103c831506b97d603945885069a06235d2833c33920c141962088aba9aeb27fc193845310321e443e28beb15762c440e480e5085a35d25ccc0e520812bae5758b9901ca418e30f9040a0c30a4c20f8408a0bf0744102818d145a417653485bf17e5416e1d28774a0b30c8c19389bea0af02c40f450398ba640e2523c3cb078e291a82ac42102821152829c1ed03d210840ac505185de0fc41ca4f27866a0e526bac61f03f10bc61788bea96eb0f640e14b6d87be29560a481c485e32db41788b76945b07440bc820485e327fc073831f05e232cc3ba8ed51c420cc407d820500de03e40048019015602a42fb87130b3e28b40cb809b074e0e946ba84091dce107c0d78a47078e2952516c1790e8a191c3508f190eb21d4c7738f2707be1ca2178c9ff0ec20bc45e94337866e0e523f7c69f0ccf19e435f42f1863e10ac178845108a6102c206840f08220f2c5168aba85e310ac18f80e71032207c3c8878b0fde200c3d5886d05e20bbc087810d203e1c041f8828b00ae009c33386b50e9a2dd25e6c685094d2dd61068cb91c4a3b643ac80fb1dd60814134815f1d620e541118245161b1f4456fc8810fb5217e2a6885f13ee111c2228769135e03ec4e780eb1799217e42f8447088211143b2876901f62dd456f8b0d01ce2f363788e2096eb0c9c5e68b75176a038c1e08e131c4a38543a682771c392f360728e2116db1bc45bb4b01863e384a42fc777088e11143b48bcd16022db407286f11c4203ee07d801101f9208e3c788228ff31e3c3fc477d8efa217c322504f811a41360be81c2965f40c45a647f590de1fd2516d03108aa28b40a08b2ea097221c3f75049822e008a823c1d1040d41162ad8584a087019c07b504183960c9c216845103f240fe40c903d910e1f123e6c85b0f9940ee23283f7075940e62ea8548a06f0f6c81ac41908c940ce440885ea063073c068902f884607b23e0c78d0f8140b60e480bb03be40ae08687bb110a1ea2814c6170c5d07ae0e7814303d5409e32c865103a208140bd81790e8911560e781ea88a711541f28452a04b07242ff841103b9408e0e58619085a07da810c0990389407e18e86f10e0540761df842908a5) (ReplayFast.packedGroup 6 0x462608d85f68af715ec8c4523d841a0ba4121523b8cfe1b7a245c471091509161068244a3fb083434991fca3a3083490882e923a148e635391de87530404042425580ea084c1d48254a46f19fc8525235805206ac04352338b2212c28e2c20d238948c634991d4a45f01cc85a522d820e0212915c6c50bed48a636186dea44f20a40435225a29e02028f8c5a123e1488e35184c521b5488623d80770b4e130290fc60d0b09487635184bf88f601b425f47a391021e8a90dc01901fd486626286bea42f1a9435f480d910e20341f951e38d46478a17ac2f50811475610691d49067164441952158dee19643a252138cee022a908c6950a8612ba907c6590ded20ce239869d106648361c391d8a41700f404d5209887640da2c5c47b0d46139425f45878b0e17942c544a788f2129a903c69d00ca11cc1e185bf23b220ce8e384b08f4b03bc3d28832a40b183c0f452038c921bda900c5f10bda16a28ffc3f9060d47f61c38244a3e711e402391f286bf0da41af8408a2bf08348af439f86de055a0b7c39d073e0aea089c11302dd47ee32a8657004547e616e80f8a3ef11cc1c7859923b2471e8e38834a3eb11ec33b804709ba47ce29884a48a5f14bc28f85f6a3c719ec8f151f18b3617da8f7c6270ee547b60c081c2a3d7016434c51e98e221022430c88310c219128f3c0a301f14796106805722bf1a6c8af408b8d861b8a044c4450811000604480010115478e26e86bea3c311c4016848aa3bf1b0c37b50f9836a43e28e0d1c30526415c3955145a3821b7a414d1451051477601685b08afb15f439351db841a1a6c1c78244a3b3083434e8244a3af111c3158770a3ab0b7c12151d385ba03fa8e8c835238e090a34cc4730d32163c25851cf888e0b16315910885770b1415d8408a39b428c41851cb86de05628e4c7450d4e11ba8e3c8510fc547161708242a3871b848e0c6590e4d16c623886710ad6122a2d7c5af0bd616c28dfc079219d46f62ad85aca3771c343428662a37315b42454bcd88f22f328d5c38f2355166634c8599096146de043879790a21e5a1d9c6ad00da13021d8c3b107fa0eca8dac03b22d546ce393833d0e5546ae10691aa90eb1f7c3d2c8750f4946c60058007032146be0038192a35b0834121914f010d46ae3498061048912ee23d84ba8f6b21a43da437f80e612fa1bdc37f07ee0dea8d4c607234f188431b51a582f618a42d651a38286183c2c251a18a9a1cc28cfc4e70cf61afa8cecb97233710342078b36a33311043b84199835e06ac72741958332004c0ca51979e5e3acc1aa8e5ea32b355c6bb83551ac5464e08b81528e63181c31b472b8e62192c39546e78032031c82946e58dce192437251918a9a182429e47eb90de1faa8c7c72117c11fb641287eca31b0a2c177518b8d1208da8c4c5750bed461e05180d2a30b1c3439451838e1a1a14394420787f60fd43128206a3030e7c1ce8408a2ff188c31b517d887a0eaa8bdc661004545e608b81929f633eb47d886f91f5d088e1058031055e088a8bbc11702b145d605180f4a2d7028c06b4f919f1e3e4437c8f8ca0f3074483c85f6827704ec8b542558d5e09528b9c7770c79145621b8514a2e303e414a80a305b145be23c86070c1212a28b6c32f083642e621d846a840b42e4102463f865e11aa31ec63f0bc618f240ac3f3104a2052403c87d100d45ae307845483db073c0f651698c4a18da8b3c0a301a945960ea81cf01a9458e05180f6a2c3085414a8022a28701648a15123a06e448a8afc3890489457621b8464a2b70b7437b5159802a198a8abc69d095f11cc2574fc18ea61d647e0515588e601942585153867210228a8c3fb080e0b428a7cadf0f25453608c8152a29709bc168514993c61c845055147810a1f4e3e9914591061e528a1c473095e4506042882f905e22043c9513f8026006407b513d85260c1a89dc6630e2617da89cc62d0ef144de65c8751194944d6105909b044d44ce215844c90f710ac22747898f1221ea244c471091144c6440882ea25f17a42fa8534a25b082c111512b80d2026a894c3070ded449e12586f6a24b1a7c35f512387c2054a890ccb90e9a32ba88fc79f0fa91c3e38785f6a23b0a4c05480f4a23737640818e1aa233045c0aa511782f618a410440dd8c56111c3b940d981b2002406e4a2d887e28b288ac60d091e14d2889c6270e861dc2888c1cb0862058c0fb510f839610cc07581f8a21b18bc228910b90b2216c410510983a20812237c62308dd1456149832b0619144628885d50a2911be3bb815d88761dca0abc15700160572236c46f07ea11b2883c04b09451e063ca877f800a1e043bf51058d921412881c0a70a36035a261c077098541fe195907e8f6f21f43db44c388f6169c35684c2a1ef11143ba50f38cf6128207ec05500ae01640298051020e03f470c8e811d9a3aec17b82611e0243cc3578f070e9e097476f50f384c23c04109825d04aa3b7c1d4874f1e0d39ee335822281fb041c02a805700a6014423d90f31912382473d8e7d05ee1ac407e84c3215a18a421f8204a1e7041c02b805300a243cc7678e1b1d7a0bdc13090ad04ba3c2c1d48ee10e9e3c4a879c10700ae014c02890f321ee0974882910304c2441c70e510584ba0bdc88291078eb23852879c47b1d6a1ac4879510585ee098470e5103a15a)) (q (ReplayFast.packedGroup 6 0x3ac4c042a78cf219ec7ee42a380a6041404041e583524aac3e9800082d7010c0ad81cf03ca17da050c20b08e61e543c990e515be44c489691d9095e12c415382a3071a0e2c0b587b10efe13f4050504980de4122986c69d04854c2e9568107228d4c263cb8000a60f04641a253058d961022981c07124f5486e037921b03354c060158107228e4b9297fd27b060a063407f52fd810e03f400052fb85de1fd43d85283a5061e5297cc6230ee14bde0399242a37300a491a8829237149862b89260901f18042a4878b101d1f9e335802b0d26014c3ca879321ca2b7c42c822510de421c122833508260b94173880d0fce0ad28add15b04854bd6329920ea5e700a426a929aa5e30d3c10f52d98d124b62977c67306aa0204976c7d30449201633a8804a5d718a482352e98e220d12973c04709454b9633592aca5c71a2402684a8a5c3029c88246cb8d960a7a96fc02d010d4b7622e84088753009c02983a8a5b7045c1b68158a5b3013425352d78a2e17da96ac2f723cd4b4e26d8872a5a319a496552cf8cea4a6a966c67b09ce21ca8e3c04b238d21ce0238872a597122c24486010aae4b26289883d101d4ac633d92b0a38b1a5c8e252c780f243b2962c69710d14afe1a892bea58701dc86f52c18cea1222959c6a325654ade34b802702024ada95fc67304494af627f86cea57715b494b52b98d2e090a95bc2e9256b02148a78242a56713841bf52b189ba1292041c053242220bc04152af80ce028c8fc52ad80620aa489652ab806e0d3c11252a980c20e1c12252a78bc616b2952c17502454a8e2f58636a54300e433a929b069e4a7e416878704494a76032869d23894a6e2b6848aa533134c94b5053a0a612c294bc675225a426c24549af93f626340b289aea52b43941de8224a5270e041225291a1ca08922c5c06d0b154a3e283854ea51b0504210928b8c221152944c2fd01f148fe17e91e6900b00e424582250ad248fa1a5c7950f26439456f8225225a090c122841306960a2c217879b100a0e52943c057246914f63bc84590ee914de29b85e70a7947e634e806515be47e4121527b860a1aac86652338046060c07a45658aca1c54091406380c648ca3d2c3d708c91b1e16086c724f5017e02f921105c61e92942c33906e94a0e8518488a5030a6c331527f8afe12a293ec6510dbd49ee052829ea4f310e423552778d3e477a93ac61124b149ce2208408a4e30e6c0cb51fd80c247f2937c36f0b0149b635490b4a4d7181c2c15269888e499e3159046a4cb182429952638d862192930c6710915497e0b384b0a4bb0fd41da525b8cf61292077c2df01dd496620e8454a4af0e1c841524f8cf64492923c9dd078e27ba918c61103d148368e684b0a40f18ac10151f78bda18da8e8c6250405471e2bf8bcca38301b425e51bb8a0202ba8d6ccc90bed29962db85cf14c9434602e9230a10f1a4c1215083a2ae42068e391d8a0fb19dc35f50738d021292835c625208d21d630581e881df03bc43a8242a0a720dc3f2824289831ac4260502d8cfe470273dc0572359221e0e79052910b105c81648838d2a4742440c5d1240d20ce032883290fb084c8684877a1064202439c479249d21be029923090d3015c8ea486588f246ea431c06523ed1666239859890b701949064859841639ea0eec1c903b907ce0e581f283f3072c0fc48518c2241aa110c20b0441089e1058226843f082c10f4225841608920efc1c903bd07860e481e083b307240ec41db8392076a243c471090d1236238848c909f0ee483e41fb839607ea0fbc1cb03ed07d60e581f4848f0834123423f841a08fa258c4730961090e106824284830834120484b888641ca424c329210d12ce23984b2904b134c923477b904a1dea3e7c8250f9d1f0e41287c28f5f20943d7481790b621623c2c8170f091e6640b87988f0721443c1483590a220d23d0c8510f41028643780a0907b21bc41e47ab90de1eaa3ffc87d0ffd1ece44287b28f3722143cd483b910a20ea08ac8870229200e4438802902721a443b479d91061e72002c88100091c2e439870a8c8b2194322481190c619122f0c84f0bc1203e42585e08f6721242f043f390260fca3d8c81107e51e6e40783f2822b1ec408a477b8f660452050c79b014100163bd80048f071e0c00247858f0a00128e1c67f2385495632c86e0a40b073c90252538d5212ea908c05f242149463059168a3b301948ec43b388f60eca8f5c4cf23d50dfe23d837ea31708448c542238cde088a8abc06522ad445e0e89116a20b11f4882510f8c3e443a883c479220d41fe21b907ea1d711e487550f388f243ca817c1cf205d048e0e98122853f085414f450588fa14120f3c1cf03cd07a60e781e883df073c0f74237842208da251c479094512a623c84a8898311ec2604345842e0d122b3c47f0acd080e0e8820284130744104420183a20802252c4790949128623c84a0a4431ab491051138882444a856c0792159439e23c90e6a49f149c252524d8ab616a28e5c17100450b6e08b91ca85ab0b541fc82daa497137c86d524180da42d2426c5e107e6490442651b989a646e2924c6ad21b5491e01b91b8a48b01b4921c6a921b547ce34091f2a0cf10f4833524190b6204a91fc34702b11f9640b87e48dcf184437351b988e219a48dc523388e648ca857c079215d) (ReplayFast.packedGroup 6 0x75446588cd042243c445080231a2223441568d0091a317a42fa853b080e073c2008c4d1a6e23641848ce105c2249c06088d091b3096c37e8d2c919b232c1fd840705ae074c20081d511b233cc666891111d60c241098023119a31bc680c6fb189d31be2858d00919b33340e788cd280e3132475cccd03aa0744a0088eb1a6e0b8c07a8c6e91d750040ea81d101fe074c0ea8c2b0426008c23c88ea9a0311e437d8d12999b33349ff8c4c99e7236446583fb080e0b5c2fa81d3080217a40ea853b08f2008c1098309122630aca008ccd1a023132666c2a9055a3332615cc2b05c60b7c6714c2b8bea17bc2f485f318c20b84874491383aa074407f48d991960fec20382d70bea074c20085e903aa07446798c3f19ee330c46c82af0a7611e4011821306123354a0082e901fe318a465c3fb080e0b5c2fa81d30bd207540e888cb19e630fc4508cc3055e236429d84790046084c32b88e919aa34ec1118ced0fa21a740328adf04860b7407f891501d6318a46cccc3055e074c0ea89110a1633bc67584790046084c3278c2b0949228661f8cf307f6101c16b85f503a6073c2f481d5042243c4011853b19d6142c48988d901762282680cc3d186630ec16f82ab2801232e46583fb080e0b5c68081d303aa344415582ad1876084401190930cb6195469cc407080244a268ed14f010934461fd840705ae074c0ea891d1242008a608c411122f10b4227491183a60754488891300452426624850b1a1923ae0e88917122623ac0758c670a1630ca465c3fb080e0b5c68081d303aa31346708909004608443278657199a0aa469c8d111a7634744658c110fba439497286bf1a59232e1088c4d07f6101c16b85f50bd2232c48885391857139c27482809197073c61588ca9a77436c26fc4df09ba0a0269cc3fb080e0b5c1088ccd189a0aa40e788cb0bea17a4240853b122230ae05e8890982307540e8869d00ca3042484c3fb080e0b5c6808ce1189a1ba40ea81d108f211ec6888d1d00661a740328909199a0aa433a912d1a721f42484cce108f63474032869d08f2344401981d503a2242469682731856041c26580850f2634e656f8c11a3aa34e2484cce108f63474032869d08f234440198c11080e071c0e78401099219a469d882b106a122c24484af0962180428485570c361ecc421854901be0b7c18388d10182242269dc0650d3a07540e887e321a234e612191d318dd34062fa81d30bd20754109802308f214eca018c4d2812333412b825b1a0234b43a78d3b0ec234e2a04c1cf0552244c4669407817a2252a01c5e90bea11e429d940305562482a01c47928060ab4489850b198e096ca02c6ff1a1d500e61d825b0dfe312aa00c1d303aa24244838022a7ff0aac61d53fd82ca07d29fdc0c103bd4fe612483d905094fde0a493f587be07029f9c6810cfe16029f8c4290722113c9f7c80710394fb636485f6a7d708541098306a7d3183c05585f6a7cf17fc9a353e5830a062c01153e38ab6160a9f0c37327854f7e14c830ca7bb10fc314818d22114f6e32986470e594f6627b84f10d4642d29ebc5ff2791080e314817b04054f56314817b22114f4e30b93d18bfe4f249e7c8450c5d4f363d7885ca79703340f742b78be217b42d642b3856e0fa415953c9882e02ec0ef53c7a1ee4b842fb53c580e616ca9e1c687046d0c3e125827c86170c3c1ff830aa783050c902539588424e529dac285276a09f29dfc24907614ef6178854ea777008c32e8504a7331d0c9cc53b98286160a9dbc17f03854ed633e8236a76711143b953b1881e0c8c22653af8c1641529d6c30d04ba0c429d5c72117dd4ea621d877727394e9e19a81fa824704cc2b18122a74b1074847c437211d4e8e05f8e06a743182c9cfc777272d4e7620c83dd08d14e6e14580eb05dd4e660c083aea72f188c31c53958282079a9c9c0eb0ff30bbc3fc8548a7230dbc394538f82364e363898566a7170e8403a90c8a7131c549835387883211a29c2c0b10bf207b23fbc2ef0f9a1fda9c1c60726514e061fc83f507ee0924184876107594dfe82582eea6fb13ec28948118e6e0e52129c25322f91e0e3c188108f4b10d43d2537b865e4de61ea8464a6ef106c1979375887611929b9c41f06724dc61148374a6df1a04253536d90061cdc427536b89f614329b4c60b205e115402180c50266008a0fdc4310c3a05b439b81fb072a4d9e40387c8a6cb1a142525363888a0c1a9b0c55f02454d7e226882310fd4d7620d832f26754d6e1f0808d038542c620d843b21614d660a08378a6af08a41bb533588360cac99a53558ab616aa9a9c4fb0a914d46325931aa69f106c99d534d8c4a28b29a5c6ad09754d26058821905a14d1e09581dca68b19dc36f86510d7d4d0e20182d2a683156c2c0533f88ca4cf61ff82d2a67710ec3bb846aa41f4724353920ea673053c22a5337887611a299ac43708d54cce21b830ca663182c92c532f854a1e6a996c16707294cae19a880ca653188431c5325a64a143a993c6070c711fe63fc8846a64b20f43df53238d5a12fa990c4810a194c7e168931d852e1b7a98dc6590dbd4c666fc87571c094c5e1248306a62b182c84f53138c1607b2988c07709794c3e21a83d708d13f760fc898f821a20be3d587ca8f63015c267869d010e20bc25844fd8cea4ab21c6c98f130a))) (q (q (ReplayFast.packedGroup 6 0x305c02e8571009209c460c858906f20d4c6104571983e30749568b0d23890d4e2b8835316c132ce64f80030d8634045178d2b0cee022c2838cfb04b632cc60a8c1d18460aa427e80310faa1e7c46c8911182d32ce00186c30cee33ec12d869f187648646594d2d899e13546854c3b8056009c61d4cb383aa0744001867701161b0c67d80f704b6141c5178c9f196601646968cc7188a041c154808518ce1e543ce88d89a5b32cc02c80030cee022c2838c9f03aa074407b8c75010a1e543c990a322621224243864118f716d463d4cd38cee4492659c0030cee022c28386c321c21a7c5178c9f1a16311c669882d091219d4664825b1965334e083879919a60ea44898c689a570e7c6574d2580924f82680c39f1a0232ba68bc47b2181344602c914123d534163b08d349a03000c1fd840705a2096c3618cfb8d3e32ce203840103aa074437b80f7060d0e7e001840703a60fec0ea839f196633ec68090f105a228ba680c4c52486136461284c9184533ee61384d9073d339661384d71a1932ce6598c9e901f1bf468945098aae14244074cb38dfa32ca670c6fd1a3d334e01383a9010a31a402b830519b528be3408a2e998b433c1404c998dfa34a263fc107189131d60828107186531ce37e8c9e80bf027c081854300bd0e8e34186de873f327c001840703a60fec0ea839f0746308c34090f105a21bf48488c2c9863012c8c94a2f8a4a022a1d1cc9f0006101c0e983fb03aa1d643a9874d145e43c41688c75186231446828cd126021bf402b80531a7a339463983a324f531d66298cd326021bf402b80531a7e339c4888c74986348dc340847903a6075437086e50cba417a517c5e90be633ec68a8a2f1a2d0e7e00184810eb21d4c3a6839f0bd217cc6108c2f186228be33f92370e1a4e442c1439f8006327c3a68759005a31fc1cf882715be44c437e8cc519c228bc64c805918f616fc0434cf399e61aac3538ce699e734fc3578ce2945f28bc35486ad1a7d338602b8243063e0212662cc9f000631fc37e802d0e9a1a343488693145e326668f8d230ec2349263fc74d0dfa1e54851866918fd325e63b876118e931ee02c84b0945f17bc2f981d5216a28bc67385ad1a7e314c97f83a918e928be2618c7b0ec2313c5178c9498f732645178c54873f00b43348481104a122c2d88569194a338408392fd010a067464b8057039e33941cf8c7a992f3384083808500b24bf40d3819d03a607541098257192e320c0278cc4992f073c0e88c9699c3073c61a8c5106de055c0ce81b5010e015461b4c97a716055c1b78c96999b0dcc0ad4cc588f6008a63fc02d23ba122424585070ad231fc69e8d410ec2350a63fc67f246e48a469f4c4d88f211ec2794b5183a6073c2f485f302aa49bc0a94b4b8d022342517c1a725f92706334866b19d60134661490983a6075432f917a91a3149425248cb80b222860d780869127074c0ea91fa8e5b1f4c04040b5816a088a001cc9f196222841fd840705ae17d42f485f31196000c3968893008200f429d858311a2242468684ed28092426156850b16a227042b681032126315a468c5f30bd2010401e85830bea14ec39682ad1212142c5a8856d11a2490c6414909808232a246cc09f0206030a468c5f50bd21204263853b1695224e0018c1a8fdf32ac2648cae8e5b17d41fd85e9080a3054020803f007a14ec66686ff18961cb43f78909012609ec5178c4306ea0f2459847ef8d3e13b4333472d986a30ec62283fb0bd210142f98c5106fa162446840039872000c093c6ff195d02d63eb879725f9000e08382ad1196228401283fb080e0b5c2fa81cf0bd210143968219041619bc95687d10fae1e5c3f788d90a72000c2398059261602042658d0d1a56012c1be8c8506aa2a3459880b5024e0012001c5f50bd214e433792ad0fae1e5c3e8820b020e0ab401283fb080e0b5c00184c5189a020401281cf1382265c4498909016a012c0028127190931360298c4c800719bc95687d70f2e1f543cf8107055a4c2c1d48003018624246358d1909ba4bda46cc72d0cde4ab43eb87971196228401281d503a2438446c930b0752016402b88eb98d223ac66d48d98fde133c1fd82ad080e0b5c690821907f617a420285f309aa342c025837d190616141aa856f16651fbe33792ad0faa1e7c08382ad004a23640618003261613143f74c6f899e346246cc66f004a23640258c6f098a139c26e930b00b23462637c66f255a1f5c3cb8927190a06ac97e82a3099e313663592f71a31249e34f919e91b3142c33c866f0d3e242435f84c509c24c2c02c8d0a8e5b232c08382ad114200941fd840705ae17d40e985e90be6075446c892721e2012433e822f04e214ec6268c6f0a1633ec66c8c810352015c040879315be457c68b870d0b061cb2637c69f1662199c2628c6f18f6320463f80570cda0f24941808098df073c54885e90be604c42c18b50989b17a42fa853b16a6142c67d8d1519020d4c59b4927855a0fec20382d7124e1a7c2fa85e91d522d4c8cf853a924f1a7c2858cc7233e3aa246cc8cb04b62364488c1d503a223ae18280fe91b3236408382ad1142009462f8ea9013e23ac3ca879d0186142c66384e7251d23ae01281af0545236612d8265198923462b883551665044e02a819f0225233607f90e891971bec65948a183a6) (ReplayFast.packedGroup 6 0x31848e290e91a22325a60bc4d10006014407780850f2644c456f8401080e0c1c6589211182e33dc3618d011a2233e260bc4d11962434461786c30dee344467948698cd2122202fc00300a203bc6788c4b18da009c26780850f262b7c02f8c9300ea337c27ec69d10d1017e6788c6d1896000c267805f1a5e03bc0288027010a1e4c89885991a0a34ca128cc49000601440778cb1080e100461d8889010a1e5487284fd04a2092c18344fd9a3633b460a885919910946001807d050209440778051187632c46248889010a1e4c89884fd1a6243c482f9301182d34c68ef8cb089fb000c03e828104a201d40778051187632c46248889010a1e4c898879521ca00546788ccb189631b464984fd2616017c2cc8d0f0ce634bc69992631a6122268a88889099e346c26b8d191a1628bc67050f198be4844667505f911233b46318cf119ee1a3c816c54322853126001807d00f231241404c718d2e471412182e918c53126200800300e6101c03c830700a232c4624888120be31c467b8ceb19aa318c6788c3f09ae4ada638d02d21e231c437e8c6ca1e3350c3c98adf219e21bc9628d2ea19f337c85ec6fd19c5417e26d8d40a05b32c42628d4109b2324626a8d0e9893000c0778cef189213646934c4980a201e4002c07700e631ac6488c4919ba350c013809f05be00126a1c3a91871350629290e69a7f337416f8c6a9a7b30bc66a4d3b80ee16a2668c75319a134de3a183b49a6b06040df4d2b8a56459268bc1d303aa196c32e80229a031a9c37b4ccd905248d263fc2dd18fd32ce2bf8ccc98ff2b7c1214005800a1e4a616c2df034a0e1c151914f047d276e4dd80c113b53086586912c9287101c1fd81cf03aa035406c804505a5243e02180d28f47074c0ea821300f2008a321c675007205a68a3912c81db0bf407d4005841a1e8c56f8243047e03b43218169000922766778d29238a337244ad10f111740fc227488999e2134467648818d52477a419c52505ad1f56267883286a7069c2c887b081df000c64f8c390206041c62d80671835000e0018c9f1872040c616400381de1f5404b8c9f080e074c1fd81d50006008c10882d106a62242001ccad01de1f54271800311a202642628c9f080e0fec0e78889111630e4655888105a231fc0608894910309641378c9d110232923eac00301de32b4468840707f630843ea82d1045a08ac36d821104e6224c484866308f6227400180ef195a23441fd84070faa0b441158893045a08444848c210db6198c23d826f04e6327c20084650fde0c9c4a147d5800603bc65688d1193e074c20081d50faa0844341803f04e608dc011847b196640dc3f789430642243a659c47b11a222760e981d50fde22723eac00301de32b44688ca9193e308461c85070066326c15484fd0faa1e7c46c8c2c98ff326c6548c19807219d460c84fc985b424c62d4c218a9e32b2468c681008213a446847ef8fde32a260cd09b0911305e37e8c4e86a70d4c61c4c158bea17bc2f485f3188e0aa48d6439f83a6075423c804100450d4e1548c9a81ff101c2008c2081df327c203840103aa07440778353184e346463f8c2d1a520e7c1848cdd01fe0b84635854313a50e7e0778c2706a6346402c8cb3193e31fc624839f1a4e074c0ea82131a023aa4154826519fe305460b802308f234342658c18982f016460b804b0996343260accff190a3054396c72d25e1305e154808526161e5433a90e51a1a4bc460b4d0181de0e7c12d8d26985b000c361839f01de349c34f86f7080e10046168cfba1260c1a616c003073e03bc693840707f630b412d82d0985b19dc9098c2d225d32ce0e981d5187643c460f4c758cee48a2466c5f5080e17bc20085e90be607540e88309119930b623c869f03a60754109802309261afa1a9c0ef073e0d4c6934c2389aa34321a9c5f501de17a4876853500060d4c20383fb04b60b44372435386a603bc613435386a603bc62443539a56488c1a94c178096321260acc85035233fa489c057244a47121a9cc9f01de31fc69580030cee11ec2fa840703a60fec2f481d506a614d448986c30dc60b4410890c09227009c66e8057010a1e4c56f91c51a510d4e8768d2a81df0e7c6578cb3193e000c20383fb080219dc07782d106a630546168c751846309412d83092432017c4898c1698eb08ac4494c458d421dd2617cc3d19c6336c02f8c60984708440e981d51a2d0d4e1fd840701de0b446598c9f06a6096c6158c7508020c3410881d303aa08ac44c802298430c244894c1f804e00b4622435387f6101c07782d119660754203840103a203fc12d830881df32cc001835301de327c203840121260c3463a8c1f139b273418e83191379307e64f8c75080e100418683fb13ae30ac1328464983b42f437049cd93720c8c4e64c198cea4c2a1a9c6770a4a1b8c328919e81df32cc6168c15193e101c2008353183e0c2434b8913182e027c081805d01de150c8708c2486a7327c65980030cee305437286e103aa074c32e865b00460d4c6118c1903aa074c00186770dc2197432d80230cb2096c027902d02a21ca260cc5070066244c12d8c17183a027c08182a90cea4ab42b8d11f01850d4e1a9826504b6308461783fb080a30741bb82a906a22cda1a9cc23185e19c4616840707f610042f484050be6307c18482e11226)) (q (ReplayFast.packedGroup 6 0x1d429f86410d2a313c985825b21e114fe02c80850f2644c48a184b10a7e164464a453f8a86164462c41e58d2a1a7467141c7895634f4615930c81ff122484d912c8107139c5a54025993e001c00180450086011c012805f038e03fc29f88250fce09940f2805912fe17d40d48083010e24443c9913121e1020e6898c67020a020a2fac0070006010c0128c870bea315c34a902c92ff340c632869512fd244640781a9236e1f5a0f2cd0b190633246348cfd0cea04140f24825800e000c0238d2c8a7f017c0038003104a32c207fc911038e001c0018cb100be19dc29f80070006011c66c8cdb0996009467180ff0d2a31844bfc105205924460e380070006011c02f8cb10472015c696891101fe30ac4bf879315be4714121869d1a3d25fe0038003008600940428087035617d2488c007104a000a475c05704720414042879310df2b7c44e41c7800e000c02f8cb1038e12bc02180471a1a32140238c2300ae011401292350f2a428c9678ea8904b19dc29fc6c30dbe033c37041c780be001c8708c9d038e017c0038003008a010c02382650a7d203e33a92aa8a8315044c3812d13311506098812f12fd14fe6868c851d524a8467f44af8d4619dc1b6c4e10d7d071e003922300bf01f4658805f038e13148f9836d09a2135c6728d0b11d6001c0228cc486db071c02f8cb1098a47cc64842378422011401141c7995e017c03e8cb1039e07540e3847b06da0094016802b00521e8c466823701b621bc60b436d838e017c1b684af0a7e27042578cb1119a11ec3d18911008e010c0228c6719d632046638053020a02140d5879525de43942a08d148a7f017c0e3836d08f614fc3d18047101e33aa29fc05f038e0db42578cb10a7e21bc69486fd19dd14fe6758cd90a7e015c6758c67020a2094042486f8d024b4a412cceb18562092257ccb1119a001c8b2436d838e017c65884af06da001c02880731a5633bc4378cdc86db12bc0e389c106d921be63581051a3a21ba4e0ccb1080e100467d888086db12bc02f807d06da33bc4758045050123ae6958cb086db14fc615836d00a62094441c105010920963c98adf210e433a29fc0df06db1bf41b644af838e017c29f8c9f104a01e408284ae904b11ec3d18045008601e448885f5104a33bc431c10518d5209665881cf0a560364150882500a646e2412d2bb18bd17d663e810518ad14fe02f81c708f61e8c022804300f232c429f8c7d18f2321437e852b190e244462b80530c860a84372453f8a7e1e5485188248a83216433f82a1011514fe0d58000895f31cc1b6c5f50bde17a42f9909321d109460978224846f331c6408683059a08dc1b68284838f017c12881c7095e0094016802b005232c40e781d5119a036c1668cc718f21a04254857f19a112be65881cf03aa14fc06a8d2b01a6150415082cd105a12bc75445418a0e220a29fccb1000e010c431853f0a0e1504851888390d22332431c0450086001c150854121ca216464d45418a82074c0e88795106202140438105033a32ac34884b10b1a424c0c98c57033e31622a0c1d503a2016402b805311d514fe0e780d8838f33b402c8cb1039e07544318cb1038e1502257c78710b1071e3488c0f0162071c0e78047008a27046758cc30a7e036415088590fa21f5c898882b095e12c424484fb0c364b4229fccb10a5633ba128c05f196209444418ced19ee01642a080250a7d15066958cee8a7f1a4460780b11962071c0e78047008a33ac6618cef0a56036415088590fa21f5c898882b095e12c42a0853f25a1220e65885f50bde17a42f981050dfa43a46948d2b0fcf001c849425180be09444418ce1016232c40e381cf03aa01643489143010a1e543c990a321ca44c425886fd182630f461b8d130fce14c442c82a101b530de30d8669186e122261ecc130c3602c40e38047008a344c6678669258230de27d92ca982f0b3475448cd8a5614c4686488399620094016802b0dfa1f9e0e781d51a262334667425184a2017c65881cf03aa1f9c82f8863804a305a3f3c0712125094620384010612094402b87e719da33dc441886318c5305e016802b19d6330c466c531059a036a3f3c25100ae017c05881c70dfa304c60b8007004a01140428ccf0fce233260bccb11a563262128d0bd19a9017e02f82511113000c203840100e20c24431c1d101f509466248cb104a222242678c171a35094602f8cb10d86000c037807118920144077886304a2311c66d8c8f004e02143c98adf210e46ac16e8d011a450946077800300a2312402f807100de32c43618863186e09443b08c54986f009c0428793226231b46444c2f99ce1d8467448639a36312c66f8c93004e1a7443180851a661e4c63f8d0084a3312c61b8c3d18a61344431405f9892094402f8d1b18d233b46238cb1182e0ea43c98adf21a2336c0018c9719c1305e68c84c509ae3504685405f9892000c02880ef00be13443488c1700ea30bc013808522861e4c8988cf100ea31b462c4cf1800601d4658854318da325464bc6c30d56449a636c69100c530fe3618c338a4a1b7a617c69109a230cc61b8d430f2644c40314c178d22134400180511962101c2008307182e009c61f8c33187a21bc44187e3189e20d436184b11a02163c6294c178006134402880ef0bea17bc2f485f3010a1e4c56f8c1718c6) (q (ReplayFast.packedGroup 6 0x3b6a66ec0470951336e00c819699b343941104cd58aa23c52669c067240d334627b924109dd333e0af839499970cc476d4cc9891e14ca663c0a9053d3316072861f03f1330e8eb8d0101b93276399841f0c1e053c0f782bb018a032c199833d06760e543a2802302be12dc9aa4c99891e161a64bc2d306bb0d742044c958c56111c3ba4c93829e07ba648c6f50cc5323e39e866295c3183c5704c8d8c3a2e62645c6e90e05321e05f810c990b0a5c95e4c83874a4422640c61d03f131fe071816303e531f61948eda98f7208c228481182be204261ac421186931e60b6861d03ed1a2e248868a98e7100c16c436386c60b62638c2ef20962062637c141084207ba636c42108a931ae1148286873313241cc4c2d80ae30b2634c1cf27d1319e23e93ba9143015c45048cb899e232a05ac031016931962678d1098c7134c8dc4c6180724a62373c0090dcd317e220939898b3156c9dc4c578c3a4ff262ac42126b1314e20a934698a3009c97e4c4f883e4d5a625c4d9250d312601a92f0988f00e494b4037806e4a6a532c11d24e11dee2e68a648ebb01748ea41cd839a1dea08ac1cd02291c2e3ae870a982f0ca460b4c13882e304a621c07125a930f601c92c09877019498642a78cee0a9a61bc4d523b930d63079338985f10e48354c2b8e9a3f02428c1cf10a1212e0e8884a900b10740f547a386ca2012260c6850f4501e603c84c0984701348c54c1f88724f5260bc4450dea09348454c158bfa18ba609c60527f5303e312863896971814227907727f52b8622a81ed014642fa4fdc24f00ce0a024eac14d03dd274e124917c939f188c8cc49c1881e0c8422549b98c064f22296c6050a5926be0d38e8e930b108c9b4497f867205e41e98863240e0c14488c77901b924261e5845291d704040d581d88f9310c41e1816303e61f2c3e487f5100e4142466c1f9113b20bc08748938c3a05940fb4889864a2212437c43d262d178627d86010bc1218e0bc843f075520d620183f704520b4a348c41f26860dda296c0bd03bd147628e852d0bed0e6601686690d220e6404387950f26428c8988c7b09150e66348802d0cd2172c2df920d09150e5e1cc83eb072d209630f90d503e9201608c92e88fcf015c84347dba146439440247a3809649fa2fac4eb243916f601c86750915150e03481170366065a11bc1d303aa08da1b6c67f2289079661c810118b5036e8518868804b001c86d4005800a306c06d80030fce32c43ed8025098a459429881d5039e034c15085071a56343407f8ea881b70244012ccb1080e17bc20085f301b6000c077806d00d6019c03483070b5600940f2854319da32341b6859113f5150e06d800301de1004035840700ce0c1c0f2802500da17bc2f980690b5632c40e8836d0a8602344d7454399160b7c62c436d8fde23442a141e580da17bc2f980690b56273c4ea808d0b7a2612012c0db000601b42f785f300d216ac6588cd3004a09cc1b64025880201ac2038067060e01b46768cd503ca00921b6c00300da019c200806b080e0c1c0778c2b06da273c4ea89d3095a305206dc7e71962073c0ea8d2b01a61f6c8f982a10bea224c028806d00d63aa43d187ef0d3e036a3d1c1d5039e034c15091650a0e03fc68645f599621f9c0ea81cf01a6459436e91f30fb634ac41288351212026c2fa847b0f4609fc1ef8729196a1d4c65745f5a2ca32c40ea81cf01a60a8428387db0fde17d46658d0f01ff19d407f48358fce459465881d5039e034c36d82a11a56014403580671a72036a412ccb10fce45940ea81cf01a61b7435f45998cea00e42cc47e7800e00ec00147db839e075416680d28beb073c0ea80d50a0e034c1508d0d0cd23aa407fc03901fd16669308355253d150e69f8cee89671a740328adf22b50db6077840707f626e413982d081b732c40e781d501a60b347548d0d00be21bc3e8405f807219d4896402599da019467b81d100ce01a46318c71191a150c17487e315c220d404684b302ca28ea002ccb1004a001406d805f1a5a020c63741c780e6424a06dc005098a32c402f86a320f90016658805f0cee001406d86a306d9001600280db81b632aa002c599212611ec01287a3000a015c0298c60800b100423d80250f46101c1838c9f0b32345c002805f196247d435186f7038d1666002805f196247d423d80250f46327c203840100a201cc18381c70d46477a0e3c8631a1a22740168d1c800b036c64f8025000603bc02880171a321e8c00240db804a017c0e981cf038e009c01480db187630d41388c430bea056c1b985988beb017c06d81c7004e00a461a8c1f187609c4621857f0b331d5c62840db838e00ac64d8cb1004a071c01681cf03aa0b3446680da838f009465881c71a5616640e38059193e17d43ed8863010a1e4c8988c6b242234a23edc1d10c8701c48b145f5880e10040e8830901f631ac4758cdc8b33071c64f8cb100be19dc36186df0dc214ac15082cd1d5232c4298852b0d3e1b0c37b82dd0bea0c1443185988beb32c4295850700b23374466930d0fb64b022ccc0590c86343229fc01722b1071e0018cb100be071c29f806f00e21a7c361805901de02143c9913115be1bdc16e930d19161664617453f8d3e1b0c203840122521a7c36191270005071e02c80ef010a1e4c8988adf0006327c02f8889038e) (ReplayFast.packedGroup 6 0x4e6405d93e914fa0f2c5f253e99ba638548ba8007230d4f2e06f926919c546e63768be4875f0ce41d74c7f98fe2b2281cc439208d31fe5c1831f18fe4e6405d91b92776429c60286f1207222228dcc439237131fe9e58419170610ec2328313164a4e64564828b0866038c05d93bb207a412c63f81f305d6057c11c92f0a7c31bc43fb53cb88320a449e5843908ca0c4c5c19399051618ac516904701be4e445e593bb085e412c17786f118094f2e9cc8b2505222e0c145831f01c610cc5649391082e4eec81e838b19022f2c606833918bd4eee3d3810ca7330a445af47818f02021a9c8cb5f01762b229c5c5e30b054dc6315906c988b1a7c622536981ce04329acc32708a54d5e83b844ea68f0a4c19482d2a673180c99c526188224982466c43111994d0e3018411267304b40ee406b80ce01ac18342538aa23b3a0bec17d04a54c5e21c8468a61b02f40ed52ff8c4e1de49d952fd81ca043a978c3390755334e0348cd2a5df44240379046a5d3107c0a580cb03cd3ad675a8e1305d23b5296ac72706ed4b4e0348190a5a300ec04d52cf8d721c0a8b8d1df22e14b2e20f823302960dd2962c07100ea3822904c069032d41461e18a5c993b043c3818c938f5e21c2348c2350d2131f60058196947f0cbc81b478581ca3012148c29117ca0cbc904429188921bb41939051076e0f443bc8bcb08a610a440c903d052231f463f429188921de41938c7d08921bb453e8c9300fe2fd403e90510ef2037437491d70d4e18ac22383b7064e114c40f886d1032200c1e88bcb085208a44be8979147e073c69c85cb1816327414086b30e050a3e0af81610412037c14882ef0c8a0a3c3c24c93a0a20edc224832708a6207c3d586ed14fa28fc20f81110162324c2e58c0aa0a311243768a7d079611248284c55888a3152960c44320c14af606582d0875f06341d74c938c1e324a51fc327147d49fe21483bf089d28fe51f92678ef23b6a51fc329147d41463bc8eec9a7318ac2238d3898ff29f45c18b2518fe2f2a51fc77919d21de43768edb04523acc1508347147e0edc12e827707a209d42298ec91e3e2da46bd88190cd61a4c02b904b100608843e88adf04860914223862b01ba475c88490470dd21ccc0af80df20a128fe3bc8cbf083e3bb48678a3f067210fc21584090512499c22884111591499e40c904b01ba499c37480df05dd49ee3a18774a28305ec0df4d1782920dea639c41f18e60dd2688c6f521ed328e2a98e1a98ab1bd43798d1692ff1e9c3d490a70f7615242ea81de8ddb25fc3768ca30672073c210843d02820f4c1ba8c550d0e25f468882490759328e376897f07a60ce48a08b5f081e49fa646ccc501ca263a1c5d03d01c60e2c2ed81f88f37329c651879a92ff1bb493d83d306722b244bf8c5f08222c946068c8d18094aee843852ca4f70c9c37683d306722b245c187790882317c208842b181a32fc93f8451083e2064204903d20960a2493d4ccf8666333a95bc22f06e94aae117837a8d5f111437a83090d5e325294dc5511dc14a661988eca8ddb0f7c3bc86ec9a7f02f481546ed9a7e2f2a148c2910dda0bba94bc0e320814a1e0728dc6a5070ffc16c52818492218a937d03d24dd49fe5948b8316be317c215828b181a114440c903d209649ee6408b2502f2218c903823901be0baa938cc05103240f4662526f998a3012931c4110a59498630181dea4831ba43998c94a46b011c2c15225888e18ac8a8522380ce01bc0de521d885a3312909c17f242312dc2d7520d903e112a901c5e50be214ea8d6c149067646b28fdc2171a3947d62858f9ea3bb1114315891105fa411a8eac29708110e2e0e5903d20960e2c40651cb8f1a043a647c177239503460688c8ea3a7111c8dcc0df24cd46de3268726a35b05c49b051ab8ab6468a8ccc43303f1462e0e9833b20c1348e0798d22a2f71de48eb515f82964f2a5eec0e517b9320607184331901456e3f587bea2b3037c9035151a2864e528a3c23322cd45168ba800722d5450e82380a319c1450620f8339225f05049b851298c5628b2893d0470152338288fd04b0f71446e09c814b004543c630f9110a1d340fc0f950cf87960f0452850bd88060c22843d07708a133263068cc8a0bf10b41e5888b1125416e1e58dd2a05b40fc0fc4fc1803a03da747c15f0381350e36182d29a7f0f047764a3f879628fa69ec50119c134e643e807124cd34ce32392029a630a24204468b8dba1a2a697c409052e1bda696cadf048134ae20183f9080e343a512ca7902da2892694c40307f20dda691c0f100452f1e8849079032d2bf65288bc702ca2bf268fcb5701ca2b5a68ec33b004534661938eda9a2f107c8308b2f067a198a3fbd10f08661fda1c5c2eb071607ca647c61103dd1d063a08c8e9a2704e4011478d8f1a208214fc4ff0a020a7a688c4450e821cf46874d0388aa340c0f64d0f965e4a042044bc19782039457e4d0d885a10a457e4b2986360c845944d0b8c56416c8844d05808a461a5b4c42b16d1340e02180d699fb07b422a804322d533ee83b845299f3039470d4cf78c4e3392679d11b1d9d2da62148b6899e30cf42044cef8c96191c3a24ced98e60df2674c0fb19cf338c7134c97883e325a672c07510f9338e6718b7b01ca2b92671c0e301ce2c6a670d109208e01bc07c4cdf8636))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc05b823b02c204523e0c41503921fec400880d0f82175c62946d997960cd453e8a5105ae0b4420486dd043208ac36c85f90c06302c38882f50a3a45342c447118e221ca2433d09718a51b6620a812b2866314a1f9ca51082a141c69c862b03a2072421d841b05420a4405894530f7a1f043ff897712f62e0c53e8bcb025610bc19a835706b6086433987210e3a302ca35828905820fcc3af8cd719ea219c36c546b8c1a1024169852105ea17da9bdc43b01c2106c9bd546981620432a33c7432379519606782d097db1c5c2b1834497632ec45f68b9497630f1c1de8bb0974303945d0546386820eb23c2c785164951861948249087a422a9f8c33527e1517e2a98f14a7e30ee49f8545d86861022a2dc01900160352a2cc01901a9515e3688219268d515620a852d17fd514e20a81d9025629f21ddc3bb06ad514618f810ca6f310d49bc544f86364aee20892ba86b30cd41dc8358958704bc561544d878a4d5c629544b8422084c13f542b826250aaa23c22b019e0b5283dc03b01a934c621c907a82330724058804303b2054c3dc81191a622032a18c41b26f150369c88eda8f5b1eb422953bf899e1a7473d4bdd898a154a52ec3c707922972584cbdd1611315e0728c56a77704ac0ec539181ba0bf4934527b865a10dc9bc51878c0a4df285ec44124f5119e21a83d508cd191638e871f0c8937d637885489907320c1f14bed87822e2a1c5c3c7089503865af80e1164a4e44192838b17ca10b46468c0487172d7c19280e1164a4e445f6939115922d7c592838b17060cb421b83d51bea4e042324f6f849221bc1858403281937d61ea944697db2fb45e5438b864a105c14580e308664eec81e904b071632040fc82ef1796303430986e9086a49ea365c1f502be4efc4e9876121790a3e2188803207a0e440f9823901be0c1a070cb5f01c22f941908ac9082e07241488bab272210940e884470ef20f1c8eb84530e66206440d88030f764f240ec85d7025629f43658bcb051e0cd4214884f1bea20340af8289240e10248c3871528611b2e06e83d902f23dbc3659206a8930f1c2274ca7867e274a365c2fd06610bd62af855d06890bb621489c0851f0bd4198423d86061b2a070d44b17960a445d58b5f15924e441928ca707c229f409580e108c6374493494491c9903865af82911756105419a8ca707c229f409583bd03b21ef43ff835704360d6c38e871f0f72200c8258325087203845c1832d1db50386192897b12ee0a2c217862b01ba475c374873305de0bb41ca80e1047a0a3a653cb5f064a0a445d583bd194e2e0c1968eca994f2d7c192829117560cd420a81c9051610bc9348ca701be20349dd544b87aa4e441488bab159210e43158a2d14fa04ac1e4944aa077092419684392075512e8238dd31c9e51260219186a88f0cb42364a5187920ef45284c1d8cfe3072a22c28907e5510e33e82d49c53504c2f8911499c7338c07d8e28a883213c9f7844aa87f1054301813103b950f6214844e98f310c463c543b8c8e1ca217ac44305ea03748eb82fd0e2a481ca1cc171068950de08e8344a86b1eec0ee54338f7a1ffc1ab536782da18741ca936703ed50c6005834486b3112c83a8358a85f19e4394542d886e0cac233542ba12e0d6aa14c01b001a0352a13c47f08f21602a12cdf71b3604047194c918de6324263ecab718fa035aa10c40f05694a061ef9280a83f001c0aa46438aba17da186c30d0c860c2255bc011000e035a376c01d001e034a148cab70dda0a449349421168e244417e926682a312740a890baa4e30bf44885051a0a2507a376d42117ca1bb453e8b2505222d7c190840f085a0f2c938844aa84740f49fd8c04a8430f6ca104beda8123012533ca670ba2172c5f64a6794ea171c53350cfa362026a828d0cf20a1508655b844508320cb4232541fa19e2ec2743c1631d0d0bd60e882f501b9507625a84f4a83719f433c837aa83314ac3724b47864e0c945a348cd8c3e0394466504386120c2c14c90429643059c0b18b20a82f19643288744a82b156ca09c48f2175504633f86e0a81b1d84a064f338c4e1dd26f5cf6d1e660abc6f553eb81ee4faaa07c06722c5503618083aca817156c306848f0b015026072898f27f5501e32886e0a80b06240c18022a5030ce494053fb8862331295bc043008a0dea594c043256d2ade1488ab716524feca01c33124cd50063a98d76a7ff183487753fd800e03e29fdc3db156d4fa63158ce08d9702a43654b2987b62ca29e5cd8d1c5e04046f84c078b96301a8acc15f22b14cde669809aa2bf1844210915ea65b1cdc99652998ac617da689c40f08a10bae81e904b03e60bac0af823907552ade94c877905222adc21081cf08762cbc4be8b5f266e18ac9778d130dca2ffc05f86d72286377299bcb8305220c7c5928b5f0516038c9f08c049a2730d421081cf0c224a3442886e71a2631b294cc291266e2ca494c86ed066229f41e58f6ea5334cdc5f24b2996524a645b8539985164f8299bcab708424cda14fc29f08114aae4178108a5330c6c18b8b46a2b7456c15a4783828a4aaa11dc23d04761e0a82dc06f0321219e11e886698ff1a948664ab7852231fc82d8ab70dda2ca450a83cb253146e683b8908a0b731fc8dc939901764f2c223862b14fa2f948a1905aa79731fc8dc82912796) (ReplayFast.packedGroup 6 0x42a41f94f43823a0ca41968a5d01c209b413c942f1e86390c1f9814319ae32648db855301da401a7a1ca5d05ba038437493b30bd63d0c8d183f29e8729740ce8f631b8a3d0c34b802b1cf613142a9900a9c87390c07690188b1329740ce82dd01c21ba49d985eb0bc650cc1f981430b1150ce7b18dc520223f8c34b93a7805a1ae473d53678d0e1ca252ec29114b94cae5d58c0d274e2c92982c70d0e52191c87143f387e62eaa974c72b230631663078c58837702340bf81ba8fa7021c3e9912c99cf183c0f64b7196e2047467352cb87aa0f6c1a2453f8f7a14fc33152bd80de064a8dbc5531c7d2dc608e80fa968f1fc42044b21a70e416a512cb2114490e9e00c833f26090476223862b221249a407083a71daa03748eb81cf236e2dc45a386f30606108c8188b2f08121fc408e92e9106a4d9c32686dea36f0e9c76d517184564af2828c60f0b050e9ea1980dd088e18ac8eb80e1039e0e9c99592692212108ca208b2f12fa409c9b38b95819604fc0f343a7a866475c06e86a7088e18ac0708b9508460ca493492ef074e41448b883e31dd90e9e3158447221249a40e78423165e475c39e83a5074e102415d80a903da183c52e92cb189e46dca024a5d94ba3bb2a20c423039e047408b82bb03cd420e2629082972b50cc9954b69874a0f8a3f8c3a70fe1297652e8b69172931062148c40a867038420e931707b650c68eb841d262e111c3159109074a49a406e81cf0fe21024197823ca2e308a48b8542b9ba2359c0808e12a7fb00249fe5423836e44229f5c009000e03da9c3c019002603d289dd06d227514fe29f801d01e94dee00d80f6a6cf348c680534984fe09f404c86bea6574e4419847f38c4e4eca3f8c11d056108be1ef822f012609f2158c7150689078619a841503920a2c21782ef25f61fc43f985d70f761fa440381e105620d3c1ca526f88624d9a0f4c611027e07a2653c173194d487e1ed9386a29b05fc03381c281a3108c068428f82c60a3a84bc15f22f9275630784230196275281dc07521952b0e0958ac29f6318a48de4b6988922da27d6c40d06b507a606681e89ed7363c2668d8a9a7b17b469e4ed5883a49e268cc3e108d933d6046828299d31f1c3fe835a99c7002400c815899bf032c0f74cd78dca3c945ffcbff0dae2d7a650c3c519f6314a641c88b19892da652e83cb1495294612b82d081c32944070411584565192070c11501c20ca45b44161803600549f54115822a1de46748a5102c12dc6193831f16e131761e3845282c305845b4c1151a322f924bbc22d05a905861488161175518fe43692ce82c318fc20583f5022a0a444bb862b2212057c18987710e6605845168b69179631061dc94408bbb183429d85dd0a71294608a87788c7f04543bc89770c7e337c5c143a385a21b0c1d14977822a2f923ffc4150ffd20067698ed50df23b423ffd42b287d1f062a88e1a8f7b006c00a80f48ebf006400980f88e3b01f40de463f8c7e04543bc8ce88c7f2b241488bab0c7e0c4c08a8291082a2e0c5f28bcb085e114440c881b2096200c3dd943f0a5a302c5ff87790c1a10bc315844703a203748eb86e90e66213c0af920701be0bbc144840905ea4fb4680463f852218fc5d547118dd24b3a31fc1150ef2105431584470626045414880dd23ae1a9c0b0817907b2481c06f8b8317ca0f1c43d881b103e1eec3d5943f0a5a302c5ff860d28d2477c68086c91f6e14ec2eec48f0aa5058652e8c831dd9045607081150c7e2b241488bab0db210ec2ee841b0656105438e83e10e222f2c5ff8b2502c214b2388cc1710921c441de8bca8e230a4c148875f024a04c4605860d0f7a03bc42f84090e220bd464c858917ea1afc29286b91f591ef614987bd0be633fca0985528f7b1834204871105ea32642c4823b0d7e149c29887671f611d7e5e58b2508620cd420a82930ebe0b4410c835724de1fea3afcbcb164a10c420a80b103b249bc3dc471d94a22f2c19a8415052629f4592812b02c60a3c3dc87fb28a64d241ab46d988760caca18463f81c2045421d841b03a20cac3158d310c7e2b241488bab052610241998291082a294436c94550f7e1ef441e87ff14fa30145ff812b09f6181405e835728ae144a36cc71d28a602c436c471d94a2105420483330f7a1ffc53e812b06ae0d6c36c821928d60fca31fc32b08360f54a3084670ec240ea2eec41b0c7d0456070937b022a2b2228fc6490e5108ee30685f70a3e162208ac41b065e10ec148811517562e0c5928bcb01c610cc19a83bd03f63034313823b016202f40778bff01f6301488787cd0bba0f8418f8ce28bbb2eac5e58335082a072436c8c5d28890fce3908c0a84770a445d58bcb077a2e0c59280e3066a07ec6068415047650fc296945303b2302c5ff83e1024a156c90f941317ea421418f86b91ed508ee5e58b2502c3508c3dc4115822a0c7c5c14119885e4caa08ac2911756058469c841b065e34c420a8a5128aa1ee43de87ff12ee25ec5c18a7d179604ac217833506ae0d6c10c871d0e3e046408a828905a104660e8843b0522328408c8e4c82c30a445d58d3908360cbc698862b03a210ec148841514a20fcc4bb897b170629f45e5812b085e0cd436c82890f820d6c38e871f022a1ee462985d50ba6301407386f10ff1045621781c9101a17743af8c4119ae)) (q (ReplayFast.packedGroup 6 0x21a9c5c55b27164d52904c1b72411534e20e8ae0a9a301045e654bf8cda52fa740d4d11d02164c78354d18b22163c745456d8ada39442b58e5a8adb15bc2b68ef8a99f160c9b28584a97319bca5c54cd9e16133477f54cb8c46154aa64c2f10c71531e16e87e6a56b041c02b92b4a97f00cca5f4543870216342a154c580b200a40d48086a5b7012496d54c38cd2135c8f054c1a286347a840d08122a9489e02282c322d532ce91391e0809b013465954bf8a16122296fc4d725bd52f696c854d25c552ee34e875d161a017aa5cc2ab225952de342949282ab05549ce815aa96b1b5c50154b3883a079aa58c69f0d560a02172c42d081a0cd422582e5103152be215831d08a20fa417754ad885a1864886539981d64e62a55c0e515f952a61e0943ca017189421c91089a5f00b4336848a91b319d480547d385561f4a3efc41f20c234ba2d0c5a126951e7e3ae88d90f3e1f7aa53c067013548b6013922ca94b00ac04251558d3a455234ac6950ef9528e1a88fd2844f00e411354a1855e35caa4fd087204952763048638a937181c2c054999b12131c6c55497883a339aa4ac5f10bce160289ac60d0b01402e89a848c9f6f3aa480583511f6d507e009941ea927181c8224ced883e08a4676522ba7e648ac36f54918646344a3d2c32f08361e92a47c4430c5649a488481711a4552361dc844ca9171a8c25d5449881a51229f0c0eb27c1522620a81dca61b181498653b98c1e4ee21ccc0590731232e01588ca8dcf073c373547b882251ea653c3d9194d1e0e1ef8782a90f107498b54858c0e303a9f3c41527cd520e20380050da20fec16b548180563aa2050c06501410d2e01a834aa46701bc9195479882251e2a2ec1d328b91a4633c8690a8ff17fc473547d882e077aa3dc417169151e69ab81dea43f04d490f54638cf6518a449c42d112546660719198a8ef4f2c08281031a9151d6008800701a53906720862ea85718649e74e6990aa18ba6e3d42b1cd2352c0838dc699bb14c466e51cba396386a14ec29d0d9d51ce2f885e70b0951c61fe83f506ed442e8858452a8df006400580d6a8db142c6ec411b82360552a2ac21128a9451e20f82d3228e0b5a8aec41922b951ae0548408a8d317fc4d1498d8b9a173c4c64b4b882e2d2aa32d11b08a9518e02384a6a8af10440ef5455842a0b4aa29c5fd0bf62f5aa22c5fb12dd4ade95b916aa8831b44002521f8ac6487a978c18125e1380e15582a91c0550ce33d84a6a86317ec5f053a7a07e344a68fcd1f1d9d4cae21091fb06f20ddc108911aa60b0f7c0a490209f8b08447e252ff817a29fa974c6190f1e07d296ad2d5112e0c5444852d586420c6c48352a5867249ce22083aaa43f0cec95251f5885a11428e5cecf020a35ba8dbc72506ed468e2ff85fd157d42e6004800701e942a664a844724424422414c829114140b62b0873b0b5940662ff85fb15893f8e8fa8fae9f8b084c13e4fc38f76304a7dec4410ee93d8e75182af1dc93d0e34084a099bb1a0466e4f3b87fa0fd41be4ed588821cf4a314e69820a040c6a24e458822103c54b43678b9e0d9a720c7c503ed2a1605f80bb150938d6216902c86cf16dc2e18a7286bb0d9c1ae4e0d867249ca6e2c6850e4d347e6ec81071add347632985669a1b05ec2d54d0981c62492683d03d2221336e21081cf19af2cbc68e840885c70b8c16f8ec293f3170c2e689f89783194c32387269613084410b8b089743173c2e18a2296e3170c58f4b098cc2193c96a4afd8c3210b4579c62f0f8a07e2512c5cf144929762e685c3179d28962e18a5a90c30f044c447ffa396114a3c4c3c313c91e160088cda8edf004c003815a85cb10cc0e582e48e9f304c83b8d128d6f01d42d543918e421ffa1a0d4311da90b9681e8803101a07cc172839081c34e24204405b80b603841938be481c3016c18980e0851b058c706405b80b63b6a107ca2515f90386070841d2171016e148805a823b10ec90f405b80b62dc416e844506521dbc17c82fd023a09a413b8275041e3b246bd8eb319ae3c7c08085070d720a343f3420f9c8a1d34720411d80b62dc422287710c4e1dbc17c811d06520cb416e820f16122bcc1e38fc50682518c5e5873718190d0652e8ba101c1083e222876f05fa0be41968e351c8a2ec43a783ad1c820d047a1405b8522016c5b8811d0f0a083a146c7dd1bc63c548518527187a3bf2107c329065a038410783e3051a3cbc1f9814319ae3264a2f46138dea1d122c4c7e70727453c625428da5d24c12107c11d065a111407081cf073a389c07682f327661024309840b17ca4104592405b96e20cb419480e114ba016c9468cd680b704745b8832d14ba0ca416e873301c216245848d1f23362bcc1e38e69178234342268819103a200c3c4884f02be016c10786b304f21d6c1f981430381083e19a83c70e66466c226881910060e4c11c8d071a122034146820f1b8a3ef4383869304861adc3ee897b10c139a608e8589065a2c2457983c714ba0ca416e80e10e7a09245d0cdc504da50bc7e18f3b07e60d540a18e6895e72e845794dc594ba0674070945f01320a0c611936720323d8c6e290111fc61a4c9d34589865a04742c48bb11c6a03b497f932b1795390e8ce90408b130474194832d14ba038439e82491e86517c04c828318464d9c2c48e432033) (q (ReplayFast.packedGroup 6 0x1e9600089488edb0c9c382465f881a0f14227465b8c461db232ac62726a9193631385a885c7037c171400191562264000897d0043173c4624017879e43fa000c0010042106c84780210caa005c3d240018bba00040108919125a000401089190cb61954326865f0a7e223c00089211c41223e44780e311f924863788966923310dc195908a91cf3b1c79482e91c49171620d908e85c70b8c75a447d824a0772010c021113225f445588e712424f4c4b34021923211f444c802124de25f431385c51189008644c8551004124663268c350c1e197c394942691bb193432f847912811bb62e194d88bbb000464a862b1fb511f623e8805113224644be447d88fa22644be9319120a186447385ff279e521a23ec02107c210dc196801d0dda22644be865b0c9a11f437089530aa2177446e895d10a9237644c897d11ba18ba4aec7bb290e239a4a9c89912fa185c30a9289183e2582371c1b70b5d0086371895324de00824a9c6e30cb6193423e84790bc61b8429948ef855e0aa47c748bf886e4272371c65b0c9a1b8c45f4899800211ba447c88f11320394477488f81d6039c44748ff885a524245fcf0d12421b5c4ae48bd87c20072452d0310aa1227e3bc8f14824f00140938c9e8fdf10ac228476b9de251b478647679fea098c83f45b1864625a22bec32b1fe9008632d864d08f21bb43708536803b107423240018fde254c2be865b0caa1bdc00082fd24d2003c4be801d0042189c3b38e270b6e22944b080e511fd0086007876b12f900762d88cbf0ec209dc89b4001804215f400088ab001e25f400b801d21261dae2e1889e803b003c4be85c3113e316c64f810518350006010847b002e007431587670ed603dc76d8f091af600040828e26804300842be489fa0da18344b745b1997e1d8489040218132003c4be847b08fe22fc31385a9117a008430693708afb003c32d86550dee0b742a890528003003c4be847f08f63134a7087670b5222fc0ce87ef08f216c4000857d0f26227c77d45b188fe11ec2d48d790b1e25d22bec00f12fa11fc23d87670b5222fc32a864d0fde196c32f8059005a021463287950f2632e485184b320da16c47638f2d04ca15f40e254e188f611e47988d7b1dfa3c240168c648043003c4be847b0042005c23f88bf0b561d0c0c850538caa193482986bf1e163c543a687611e25414e23d8eff001e25f43f7847909e213bc04c88bf04ce163475e869d00ca414aa6ec42d082241baa6bc327021d53360b28e8292d317fc20894ac91bb17fc2fd88dc8b8b16e42e28968a93720f442b548791564f5c4904fc39f8621527edca2d1fb54dc60e89370917b173c2e188bca71717fc4425319888e18ac00e8ce0a513185c30c88fca4df073c308906ca4130f3c23451eb8876102245fc5cf0b6e22fa3fbc0eb0fed47262a88f0ca0a311e423f9050a1331bdc64a4fdb8caa197c3a28fc1888e4f527dfc62b0bed34362658d7097bb0cd41de873724dd252e3148d0c92831ca42c3493ba6a6429c3dc48f7929223dc48cc5c312dd23de23d84790b9e16dc462897518b205249c5817b0302239c0af890512821044811903f295117be07c9268868317bc31c41678dae3772007c1670caa193423d8479001e18f43bb86bf09e209ec04c8ee112920f2c462400f8682003a0aac43b02a9003e0b3854f09da003c47b801d01aa005c455893b29c2378c48c895c9277424c0f28c1a923302f447348f7839e5372456c32b2131227e89891ea868319540b3864d0a9a1afa0b3c7ef12a6059c23d847909de2524455889f29ae0744482834112cd227e1938017003a18cc44f926901ba4a2476d4341802e00740f880e501ee316ca6b416782ce1934007865f0eee18f41a088ad185e189421c948722ce18e4234860729e6106c20c872f12ba22ac4738921017a1b5c98c48ad8eee22ac44fc017003a03dc482889f12cd0d063bb863d0fde18241a0854d0c7222b43128fc0916f3efc3ac900c915b1fbc61788f70fde252c44fc0e51c4d0d062a6889e82cf193423d8021002e11e423f801d116e13cc1f083db07aa059c90481910c42074461784390b52338406f91850eee535c1a09335118a22ac2fc949b0b962374444891882cf005c32f801d20162f7407b91c902ce22fc49d88ff114a2584a7380e51c11059e4a087371d16059c0b688ac97bb11ec23f894d8c4216aa45bc3e10c9a197c1ed88b70c16107422a872929c522de3f788b70042003c1ed815329de172c4a647ef898a195432686bf08f253345ee847b0fde53847ed54f58c4e16aa975c43925d52f765ee94cca9e7196c32685290dbd3cd67c28f35055e37ba89ec3dd22b93fd621b913c9f83005c7e047a58f4a43327edc4791fea131c2668fda9feb11ec23c8fcb09a63fd2a78c6250c1618e2a77c47908fe49aaa76c2ab00bd53ae15594baa9d30c1407c52a98d2e4aa27b7c4411edd538e010800f08f211fca718158a9cf058c0b388fea9cb189c2fb54e38b02183c0a948d980722362720c61908623902a6ec60b29ad533623d94dd2999538623e847f0c62537e31985f6a9bb131432a864d0d7d536e1e992f0a64b02f4992446b883211aaa6cc5b712d1526e23c847f2935535e311906c8fa719bc3e9408182020202a6ac05529a9497e56f913124be09120b4c059005605a2a6ac02b034a) (ReplayFast.packedGroup 6 0x43944608251043523561098ec50f7a388c46a83311dad235696a82df1249086e0828ed71e2209dc2938f1b29863be206dc3d1001a006c05c83d5119e034c06b891d126e0f64460871b039e0f5410883810e4225144b5832111aa235c13b8441165e078c06d91951c923aac0cf87471cf20e9475840db8a0e084c10d83551aae392c72b805700fe1a4c4a78245091e1f7406d8e5091af073c1088ea106aa39340f18441165d23560e78215042209d413d8ea11da20d543a38e4d1db2078c8c048cf923a193c33087291bbe25141908dd104ee231e3a98dda89cb437418840f5839e523a05cc8d509ca02ec05c80b10882235c59780f5119e107449288df24d223b421689c1103240f4662892881eb02e446a84e5017602fc18b88df24d2231c1ea80f511f3038c474c0e711f5231e93484410162084c00a801f042e0eb41d58e150e86040407181931ad2231ca6988f891bf005400d80f891af07443de80ef194a079413a8c1a91ab10f4272864f0426085410888d51d4e424418448d589ca02e432e864f0422235c08086e11ec609d446a48d78172139446b843d002a084400d8f6311b603dc17e8d0a91b7383c1578e1e915f38d422944e5817213941e883d907aa242c457890d081a110446d88df11d210b448a88190896246e1898160922b10b4a4348dfa7ba16fc48d48db817213941ea890d08820f44485840d0036241c96a842b0896206481e93e9121a241c215891511d1139605c84e5120e236c21f88e90f7a038c70a48db89ca241c05c8ca5165e0c7c765833108c23bb2272c21101723a8c1098eb70cba193c10b838105ba10f44e983ad09ca1f7487282230dc23b92272d1d9048208fc76f869301fa488477184e51ad102e605c891c91a722bc1e5890c81730edc05c88d311ae085410b821111be236c2044ea79d3e3ab41548ed29d3f0abc1568ea091bf326c1578cb091b702ec4718421083a230449b83c51289235e32e864f0dc12356a508d6291a702c4109800d002a084421a843f087a1ef4198827d289633cc276809a81eb0cc470940b9876e084ca5a80b9254a02ec109821710c6231c108815f0302237c30e80f506ea05242da88da81eb02ec20c88d5085a0c849d381f6817352d405d80b90132235c07a81810b76237a07ac3b70426085c93940b9817252d405d88d301ea084c1db821710c6197474f82af1d4e35dca088d729d4f040432e864f1d4e1b8470f4ea7802a4dea74fc0150422006ca6c40f58422084c1db8283042e218c0ce801500360d4474f8d630202383c75480f525660b749df8ea6a96b02c49ca93c1296a538649b872112d553666b1810101ee383aa69c213042e184491881ed03660fd41d554b581624e54327866127821cbc32e82111d5e0abca52c6e11e41523e21a841d165d521e81e8915998a2452a3bc3f90d9d4f2e049822b04f9372669192689aa34f2ca3b8d51020e3722a3fd4b5138d51b62a8855309ce14ea9e6c10f279a18baa32c66321f61a7c27754458022001c06a4f2782da0ef439b84311e4d222e44581f6a157181c24790ab0be2160aa15c605017a51e2a13ceeb0e9a3b8aa02c44320d524ee49d852ca7cb110c925410b89f61eac41e878b0216143c2a2807d09024eae25584f2a72f19e48525371886e0cb481b52f3883a182c98992f308a94cae82392ef15c14c6639f873b0cc54bce8059137185d4a560a183e2a513188c3bb843b0ee130c62c28c310b0149be312884aa49718948358001221148ce9ab9338a41b182c9cb4c218056015c6108244a3f70afc1658408a35f02540478022a2c301c4a7440c3855a030a89bc0a30086000288dc32119f64f22441c053110543fe868914f054543ee36186a90cc543060298027010141e62239078a17f039427d8824a13b188492650939c1a1d12824c6c5014e1412000c001209141b600094d2a0a70004a47505180025192811c00126553fd600091fa99af000466b4cdb8002336a7edc001223534ae0009404991f00046474c9180023242691c0011a4531560008c549a1f00046874ccd800234aa3a0c0010e812b860008ae0930b00044c24c6580024f920a3c001028d313600090be92fb0004919497580024582331c0010cc5008e00080228d2b11cc34a496f8d26015c015896f048a25d41e1808692eb19ac94a879492df015c335802b0fba1f8c8728797044a0f240434967a1b61944282496188561fd4906495d80da492a4a9cccd25e525264a48d6d098e35aa4a4c4d5099e3bba4a0c04109451f6e08b81b3007a1f6a496d3230b55248639591830b0524165cf86d7166d23f633b86e091ef015ca5248e180561f9c42c82dd21f5237601e80690366026a462d3ab17391e9620885ff2856077a376c12d03b51776193910c88ff000416b82d30146430211bc29310de10f420489d3000a01bc368823705a511ee21d8f3288f3100c1fc8374846f000411b80028043002c8d7400f80023b5464840018bba2414007897d004211e4376800108f6050c8284001801e25f423c86ed0c321e942ff8001024a4f3c8124001801e25f400088f711b911ee007897d0b6e238223cc00f12fa18643d2847b08fe189c2d5815f204640f4429847928fe18ba23cc00f12fa008423c8c59288a18ba455c125204922661908d12911f1044a5445dd8bba0086010800f12f9)))) (q (q (ReplayFast.packedGroup 6 0xf047b18726868317a41a042c592e23124162444b92e2188c64d42c591c6202c47189710fd624dc4e9890108960fd43dc880311f624dc1e3934d127a0b1421483351021274e1e3841110161eec40d89169017256493188a6889725641e388f5120210b45ee893d08822cbc2258b4b1239112e208880b0f76206c225831328825152405c9590c0a104432e864f042a08440ef80b110151fae3f5841f11ea2404216897111c6104410a8015003e229c19389d31182064c4498165207a322440c8e0d08960efc49e49d391ea24044b8861d085a24cc1db83d313a6222a3f5c8e3123a3294191841112b2304c060874f0f7e0fb43f588f9056932964b88c498c4631244b58c9ba34216ec4a74c498b6a25c2584c6232939274e0b6893c9267085c1088932926b18248b44371801a007c2479413292a0dc40a9493386ea052458449318422195c3278213269124a67538ddd124b3a7c6e682ab1ba123d60e888f492471044919491b887e084c10b818d1a6d245641088170c5d23ce216842911e5243605d81d8921713c413d84ee920f195c3278213001a0054108809b11fb1afc14048fb918216fc4b848f5888e2cba44dc0e31c61224644d83270646224244dc89b064a2432476c8ed120e0c8c49248ed86320c7448648e98c32466246ac43b11aa23a447a891d11fa106420e890b11f623b4460490b87c223d247ec91d11aa085410b84090422326c1558c9e91f7003400f81b902a523d648e88f508c923b6108893711da238a47cc6d712b123d647488d5083a23d2476c12b11d923d6a2586d10cae193c006801b0dae256435f84eb09da034c29b48f191e20abc1568f3691e337a41558df291d323544748211123a3b6c1558eb291db39341558e4891d3235410a821711d210241088c9b193e0aac48e48e988be3f1246ac00511aa2cba46bcf391eda0aa46fc48d5883a106446b800d0036512c06988d491af107420c800d003e117c89189370c9e19843948211232d235632e88fd0cc208446ee8ee51d5a3a9ca17890b06a23c82469c215042e106ca2a9441081122c629582d090c719743278215042250a4405c6df05b10d5675683551e4118d6312801500364744884844301f1169621180d6879b1974327903108461b7ca2a43ab801a007c303860b02b50e4e072810c86ef195c00a90f482c311140b042eb9ab239bc2658e6a84a3153431a42378c0213ec964421b882a513207ac329046d036e2a6863c817319743278213001a005410b8211003602e406d821b0e36094422083ab01ea0ddc811837b0832034c0d98dcd1ba61b846ee88d30556374413c87551bb503d606d80f50882085c10980b904a201f448582eb10c6003400a809b04360c941c9944b09da3b3a1c9c71b11a90bae10982170756057c1d688f105d6246c1c980e512650e4e95581f50c3a1d0c49a42eb91e2085c4918393051610cc18b810905d61e9a07ac25104361c6c06d80b9001a007c108801b068e202c04c88d701a6035c30880f50b4a0fd41e68159091e4d022d2c1cf0426085c1d683ab165e167c2d28611039e1c6c0f1852f27c615b44b540f5801a006c10880b901b6086c46b80d3003e0054128880b013222c40c980d711be03d402d85cf118103d607a877891bf153492848b181b6086c1088213042e0eac8be843f1161235e6e683511ba5202e12880db0426003400a82170036026c43180f701b6085c109821b04a2003400a809b10c6202c21e871b042a0c1c46ac27910ed202e10887bd1016233e47c88cf11d922c63de880b1162038c467c0e5125122c610880db0436084c10b917d0f7a202c47488ec901738541a88e0e8e4f034c6e9425181b6084c10b92730422084c06d821b01720e041288dcd1b9e374c6a2867306a200ac11287d10fae2b7c3cb91d923ca375c6f092210aff1314450425181b6086c38d800d002a006c0699023126e0844109827d001a006c069857f01ea09422bfc1cf0cae193c3308217042210f41968945078e3a8c687835503c6393a10dc44104350f36006801b01a64a2c06b425184260844198827c843702e4006801b043609440698c39042a1984327838101b6085c10983ad075610243938dd31b9e08446e6857f1b960d3c0d688c1030240840e283b31bae47643ee87e10eb243944058ddb18920f3413c83211ba115fe2b483710afe464c6ea81b3007219d46a284d510524782128c21301b6085c1d6864f001a085400a801b19b6461210dc01b001a036c00a80b91bbe034c81180f51dd2086c128843d0f7a388c1c983c71a1223d21c9c8f101c6248a128c01b001a005481182111d5e3ba465a8215042e10240f18e5b069e24da10dc01b001a005481180f504223abc7748cb50426085410b843f10c610240f18e5b069e24c41e588b081b702e43278213001a0854330821700360e041e883d5119e034c0e780db0e523b1410d93dd087e10240f18e5b04a209dc13a8f1b1aee1a4c02b8393048909461088eaf001a006c0698215039e085c20481e31cb600d476b82131d8a0844757865d0cae193c00a90b51e0a47643ee90e52972529210dc64f0cc20f4439480db00360e0405c83d507b2233c00a88d5087a03dc1088eaf001a006c0698215039e085c20481e31cb600d416e82131d8a035c711830700ba09dc13a823f1e3635dc3ee866b2146) (ReplayFast.packedGroup 6 0x8de72e88f700ce01c46bc8ec70a123ac44928237122709c477548f79cba23dc758825b1d8e09b476c827304e235e4775823780523c4c0d792cd1bc2041c4898236924b09b476c48f79cba23dc76382611db23c4c96692b31bc23c1c396c2a9006a099c6bc810700b2099477581af0e5923de47b85438a863c1a47bc0851db209e46bc80351e264b346f088f7099e015c04380b50f263c8c8fc8009010523de0d482771dd514260428ed904f235e4015806f00e63a2c1a98f06895f1d5479640a18dfa3ca2042c0a11e0e02146bc806d1e2632d479490e10dfa3c72042c5091e3a021477d802b01423c1c25787db9c4a150e9598f128a13021477d80a11e0e1bfc2a186fd1e460b744408f28810b015c0508f070a123c7404291c521a23ca471292f70b2b136c789408580561f7456f90e5010a4b94a5c84c51bc247cc79145098142478c78344af85be1424a5c8f230a863c742578f128a87015c26b87e715be0212257c0a1095e3c1a284c7d70f2e13544414237924e3ca2050c2370142133c6bc40a1846e02842638efa81433c4c050867b046e131403288d1259a3c8c6f082230fa22b7c8e291251e5108de050869d00ca0c4c10c85091af23c4c27682371df623449668f2305aa37844928223137e1f4456f831f048508de05085091af212ac11b854304f63baa284c0a10d3a01940158f130a1237840188107256a19bc47b82dd1e4649dc7944509805602849668efb0cea14243e88827297244b461e8f230542141c37245098d3a019456f82430eba0b7471280a301f647e403791ce8143019478e866b0fb614246bc803101423c4a284cf1d0fb61bf465b8cbb1e26165497287d10fae1bfc56f913110563c8c868915722aa234430d8efb183214242de47db899a3c722cacf1d099a02866f0866b0d3a019465b8cbb0b2a35e4015808515be13f43f38e2505ba028c07c806f1d16497c0508086810b00ac33587930fa20214192912c8b2b19ac2ca87d1104e1bfc79188d11df600e402f85bd044a0a842b487210b2f470c796459595be4abc8688e248a87150c9508e5c8a871a7403287db0fba20c4122854322a908de783827b1d1619d465b8cbb1dd6216c92b83870fba420485190e50b2a165c2de8c3d29da4ab411b48f791ee453c69f4e3584ea38863ac8eea9bf3029c28d91049be3073c313855b0a5e3162659c02d196537a60058007032d35663138d5891df23bc6f84359881a0d626e7c62b20f11bb630186ec9b9b07449604dcb86324e626bac057245935660c094669a7f015c8e24d37883650b200bc435002d343e30393409a1706d496d42278cea089a684c679230933361ff8ccc8a4314848244c858db6321265ac4e324892f1e9778bc6874f074c1d3435988520d6263ec78518f932962109050988310346204c9b881a4fc2644c3c3265900c6018930a98f718ac85446918cee1a42624c62726321dc244cc42d11312d2e3bc91128abf157c2c149d38856174c2ea85490ff2211c1f48c7a91a72474469841b0626263ea2a86d1000a25c610a821723d5234e4698945063a24aa469c96b123a234c4a2496b864e229a431c16d1d1903fe07f8f2b042203fc1fa821512d6116c46a82d1079a5154431852b1e1d25ae07f82131d860fd400a801f088e11043b28f2912d624f41c4838f1dce3a240c881b508aa182c3bc496b8ef223b6162894481ff1da44b589711e3e084475983f50cba195c327821511da0a8416894550dbe14c42838efd243203fa476cedb11aa1114476497187ea1974327896b1db625c437086ff1e4925c6108865d0c9e085416894550dbe14ac78a496b8cba195c17d86f68ae300c42b8912c85c70b8c75a8e2105c238424acc60528f1253e1dc83351f5924ce19482d0926318643c7c78f11d10eae3de8215042e1864071929718b6384c713840b07561022469c4370656234a48dc411293d23ce207929691830c5c073938a902310542964635836a18d2405c36f07c51fae31187728e4f34fc93143ab88b61de21bac8e901c6263a1b8c4110c0a07721b5c2c512f10da620f8374858b0da41d582c511c6085c10888c10e4e0f2c1b8836b06ea04942088213042e113c40c881b207a1eec0ee85d312c623d44809111221e222c49e909712550dae47182c507560da446083cb06e2107c1b5891c86e32304327800d003e19843948153126e524c09594e11ccd0dae1fd83ab11820f2c16287270c42238c5a5892312b225ac304855b0bee0dc42e8894e86d30da41db83ab058a238c327800d003e1984460872712460dac4b5872902a6524a393c42d0852240448d893c86d70f4431083b71182248c4b5855b0b5a181c10a8015003e06440e888f5088e17dc1af836b28e50da61db83ab058a238c208800d003e2304393812502a60da43a188f5127a23cc4808163111e222c40d85d328691c9e1db88c10e4e25ac327866129261ca41b588c108221d0c47a893d11e624040b1888b0c3e258a393c92308521d0c49e43ab858a238c1d583df076e193c330872906ee25ac2088937287e0e443dd83eb1ae90dde31086072682524c0da935506ee1cc21d5c727058a193c33087291262188432b800d003e1fac13c81c502b60eac9a0919f0e611fae32786610e5221da393c93307ea107c10982c525e2197432786e1001a084400d893d123a)) (q (ReplayFast.packedGroup 6 0x3b1c0148efb005a00c400087e30f2e2282000c02f1d8e00a477d802d10520004783804d1d1601dc8708f12809b0004783804d1d6200bc76380291df600b4789826d25663b646168e24800300bc76380291df600b400088370f32228201bc06f03fa2c82000c02f1d8e47641c1838118760b7442d8e8b009a3ac48aa91570b1a0004791927711ce325490d400180ae00a477d802d041a19b4697848900021e5445040018c363a2c10880291df611c465b8cbb090a00dc72e808100921dfc04e80e900023892026c02f1d8e015c0148efb005a32dc65d8675006201343ca87932146439456f9131187a16f402f8225257e18041a4834d1e26018c9598f07187647648aa915705160e142ab861b09f62132031cf2d0cf20a840148efb187a141c2de913115be00bc7638675041a11c465b8cbb1c4a018c0458f23297e0a943698de1156e4384783869d187645543be82e70aae205438540818ab207342f040639d8e3ca447392b8809b00bc76380291df600c401688a0806300a426a8efa805f00a477d82671af213540178e5d00523bec12d8eb10cea099c6bc82651dd6098476c8213009a3c1c02c80311bc202043ca90e500c63c4a040c0291df600b444194d50b29018e0148efb04b63ac433a82611db2099c6bc804d1e0e01640188de1005a52e402f8f2305425062026c0291df6099c6bc802d04ca3bac1308ed904b63ac40268795214643942de94b900be4afc2b48f230542165a026c0291df6099c6bc802d04c23b6444187da805f00a477d82671af200b41328eeb04c23b6412d8eb10352203c3eb8797054638942a184cb298900a60148d79005e3c7402682671d8d01360178f1d005235e401ac27904e63b640428eb0805f00a46bc8035043d00a60178f1d01023a2c0148f0700ee43b2014c029005e3c740268eb104e23bac65c804b01023a2c12d8ec7022e06bc10884cf01063894037913700023784055802718a21ec43c9858d15be47641c0819b03fe15ec03192d881070134758802f1e3a096c76384cf04e23bac0d7892509fa041498487e2810300bc78e804d1d6209c477580811e0e1f5412d8ec6810300a40178f1d009a3ac41388eeb09ba471c3ab8f2c809b00bc78e804d1e0e13749638ec725863a2c0d380810a12437a040c029005e3c740268f07258e3b1c0428ed909ba471c796802b1e26020413b83511dd501360418ec7005200bc78e82651dd601347968063238d020e014802f1e3a133c050802b0cf6012c65c83530d3a3a2c78992cd09ce020c28b8de1094e3c8c2bd866f04460abc05a87d1184205a40ce8adf0702040461d8e2505ba07fc59040a1805200bc78e867b00961294031c4e71e250136339802b11960d44976402f80520284789821f098a00a429385251bc23c8c0178eb1016a06740d382591d1500be1a7821f098a00a4349804d005e1e543c990e5226208dc2478f1309b6149c2928f071bc23c8c03182231d16342c758402f80ae087c2628029005e3ac40158087033a3c4c0d38e8b0142096608b804b091e149c2918887223100be026821f098a09a476c8d751bc200bc11bc0a10051013610f84c500523bac11b896f1db23ac402682591bc20b0c69284ae809b00a43c98adf23fa1d547458f2d022e1304692903100990966013857e846f1acc03e831306963784142821f098a09647838059260208dc758434b84b20d2a2cace8b226e38921a5ceeb00fa087c359802909ea149c26084ae8143130405042598b2a087e01491c7014100be2938f12805300bc76c86411dd617d410f8f1d005e3b643208eeb0d1209646bc8e5d005232dc65d866b0d623b1c02b8c4b06961e543c9815f21ca2b7c0de8225048a0d1c1c083e308c63cc2358c02f1db2190412e8eea8d131a4c2b84641843e1d6478e45f584d23ac22b8c25d1d8d09660178ed9043e38d478e41fd81f207f4a3540c384de3882050c7531e5900be789821f1e3a00bc75886fd1e5209643448c3e813f136c1bf402f805e389410f809f01863c8c6bc80851d8e3c740508f0709a2016498086fd1bc23ca40519160814302147638f1d01421ac418291de813f3c7412c88d11e2500be04f802f1af200d62748f12805f027c262802f1d62087c78e8e5d006a014c44193010ae21e546f08f2321ca1a0429888590542022c0504571843e030e37f8f1c813f00bc758821f1e3a030c6bc80530dfe3c8c8f98de12602027c37e84d1000e3ca49218f068187010404f80c31bc1027e3358103013e0aa42b886ff0a0e41cc79140c3a3e60962017ce5d0d12030c01780291bc235e478984e910e5096637f8f22818717d46bc82590bea35e4344821f1e3a3b1c86887dd0f3a3c4c27488d121ce21cc79185071bc2040c04f80c28beb087c78e8e5d035643fc1a7cec7046f095c710421f9cba08dc712821f1db20d3c78385f51af200a49638ec7010a3ac487680771d1630b4489434f843e3b6411b8e251cba3c4c96684e71bc200bc1a78ec70c82439c3968eb08c830d3c76392cd1bc2027c08185070a4a3c8c06187a10fae096c1118eb0869f4b346f084e70d3a02147588d4121ce3c8c28382ad0f3d087e72e82371e264b3413b8de11dd600bc13c8d79035e09b41308eb1069e02067638e2500a64b346f080810f2a1e4c8728adf043e089411182a10c823c8c1218a2f11cd) (q (ReplayFast.packedGroup 6 0x11dc239847502ca22a44b280e5104915663bb894708ee0f2c4b288a90c3e039419388ae84a3182412845578c12431a23bc8c312ca188c2ab861f039611dc2398475115203942a28843108e1ecc3e783ef1989155e30f85590aae25b22b8c7430b5d155e3038623234218e44ad87771152251c193842d0aae4aec47245598bf21804863895a8aaf4ebc861919b12ca2e6445445438c524d5229fc41922a51426356895c89fb039c215861713a6443481483e926fe214a257c1ff041112261488a0e890b145c8c490fc88ff2114408444b88ea11dc3d943cd881a04ac9ab81d887570f041e183bd14890ea670188ee873f01942638699239a16f21ccc32910dd0e16312821522110e0e2928f42803f00e400f4377a10e077a1b5c5930b1e3a421acc02302a605640628ce686ab3a442c78e9486a700ec033916701724b421a7c67f0d8a00ba006c00d18910d360069136869700348d74349801a4c62173c00d28c90b6e00693e4858b003492542c3801a372215fc00d26550aee00692f2854b003423f400f801a003a12dc00d20d909660069052846f0034652421f801a44ea10bc00d1fb508560068d2a842700346474211801a32420ffc00d1a4507f60068740839b003457041a9801a0e7a0b4c00d18c9051e006814682c3003462640b9801a2612040c00d12f900c60068864805f00343314023801a008a00fc5bd0cea4a7a00dc06123b500562f19108801b02e40068015005e18b40189266802b00bc46982a1112100364bc80b902c2189430580310cae193c1098211001a4d2431a845501020fd4a1188df11f9003605c8161006223d4210890724a2193c33087290c4a073c0068015003e006c2a6808118ce05642bd8d0f11f5058605c802f006205841e6889082c300c40b087bd1c26233c451888d01d6225a0b0c03102c103fe30591a6817300c405c894511da00c43bc896b1db503de34d800081d302640de40c38e6e000205cc8d50836263a050d111207e4072045c5fd1c81021680e816321d1020e20f8e0c8103182c006801b08aa169443a40638b0e149c8bf4031862600c44a280630102238c162836b082217fca5691dd12010206018894500c6111445383130cba193c0068215002a084400d81cf19b62cbc49b840b08461b8448e8083017224f421483350772113440d87790101020e0188063088a073c59784230816085400d8015001a336c4538945126e0f1c32786610e52182c48e865d0dc20c4c10880b908a624f440d8429066a020404183551e423b9472c929529c1020e49b893d066a251421483c70c460c4c47c8083055e0a943cd86570c9e005413b82750c6e153417890db12921ae44398dda810724f44a28937078e193c330872904220d6475194e107c60ddc2254081997a3acc660932f1e49018e01888a70626005400d80630bde25e4495894507562402031c031066224ac4a28217058a40bc0e782bb01fe1bc44b14031914e197432b864f0cc210ec031841b065623d4495853f1202038c0184063914e018c4bc83130cba193c00a801b0dc224740408901017224f421880f70422258c64680e511b502060e8897124d2107406f938b11c5018e196865d0cae1bdc237404d888a1faa01ac6b91e3500c662d8b2e805f10740e78970805b08b49a3402984663fd2000c02d00523bec00084d31e3900b6000802d005200bc2798030805b013476c80011e3a00b43448e20805b013476c80291df600bc6bc802d00023c7403187dd0fc6428c3cb94c30eb2172c7758035010d018e0008f1d005e35e43a98f2d009a3b640318e2500e602040418de118a206740d781a703563bac7458e5d006a0dbc12e81171d8e1f9c12282dd070203e407d90f9001207fc2ce815918d2464a041c04d1db200bc6bc80011e3a310c8f394c71d8d02060268ed900523bec0178d79005a000478e87952146530c43485690a0e0db479194bf0df2378491f8f2880c7000478e80291df600bc6bc802d0ea63cb40268ed900c6530c43485690a0e02043ca90e50eb23bac1b68f230dae21642fa4081805e35e40008f1d00523bec0298c631cba0ea496f8de1033a06bc0d380431dd60b6c7454063805e35e40008f1d00523bec029804d1db220b43cc878725be06bc7758f3104d209742318eb111c23b1a026c0011e3a1bf4794804d1d8e00bc6bc80631e461d64775808100a601547128e8b07424c0a040c0011e3a1d64775804d1d8e00bc6bc80291df6020412b8eb0810300b415587d30b963182031c001005200bc01884f3009a3b1c77d8d79005a3c743618881060a38944418795214630dc4348f2d0a0e48ea026c0291df600bc6bc80011e3a32e402b80850dfa3ac47948211009a3c1c63187531cba3cb469286870dfe3c8c79890fb05960afc3b491e8809b00040178029275600c6789802f1af200c40008f1d00523bec01690a3251e21a2018c0311db21f743ca802f1af200a477d80011e3a19a43a987591e5a3bac798868908c600d496f8953033a39741b7825d07c64a4c763403580ae15c2018c79500523bec0178d79005a000478e86fd11063ca471292f707323c1a017c0011e3a00bc76382631c4100be0008f1d005e030c758402f80023c740428e351db100060008d79005e00d4763400180023bac0178ec700623ac404282771db100c64898001805e) (ReplayFast.packedGroup 6 0x52c591846f0eee4e843749335158e300c5ae80e50c3e02ec0b7c88915d60e4a0a5c7772819043e0a58a7b0796043c591814b1702283407188b4821f05bc5c0814b085611240508a7b108a283460180e70de2274c23e8ac70822114440d881f0f761eac9a1945703ba043c5f98c0901620494855447da062332a0b7cb81141a2114050814b1806039c37889d3085629ec2ba83cb114e2b1c229892328f22fcc17884111036302405887bb08fa38a20a5cbe3108a052c5c08a0d1646038c3bb8688829721140508a7b141a30bc06f8625170218243bb863b1806153437888a717e50286506816f17c60c9c0b78be302962c8c53d8a0d117610b45fe92bb158e02845ae80bf0cbf323460140a1839e10b40508bc920ce2ea442d865e814311a405048bb96462e0407183cb116b22bc234c61f180502162168084829728340b78be3064e29ec506816f17c62ff40a588bb158d052e506884514f62ff40b78be3051a2e0416d940516ba052c06f80bf17520f143d6428d8f7a2b1c2159269239e17d45ae80bf1a26207c3d5846882df2ff40b7828c88cf03643728166851b2c8c4228a0d08de1ddc37493a1158e230c1468c0301ca22d42058415117e0f6c5d4428d862621143bb8b2314f628345c080e3062e2d7420d846701f62f240ca828c918702f460180e5116a0f946464469a6d2300a0b7cbfd108a28340e882bb087230bc8058ac7017a1ddc9448de301b2028c06a841b269e37a40b78468917746e493147818da2451a16dc60b05b515d6223862524d2473c67091430dce31a491891a10aea237433489490cb9043e03f810e8d331a6425343ef87de1e02322c3ef0c891df61f7877c8eff0fbc3bf48b9884620da45ac61f127522ce30f80e5127522a619486d1288d229e03f86b91939228e27385809143324c0884897861a1ba49a94891834e3a32446c4ef0d5a3342443c6770cd513f619386f109f9220e18d842b051631c44e0488189f21522437ccf1212521a619583db22b9219621683211a26216e40c903d0f4b331460141038f4a25a40818afc908b21146064859958e2d742ff888901ca300a426cac717022d744608c028d9709247b780df0d9521162e78a7a908702649fc484188865014884817103fd20de305931308aa010c41b414b88424c4c3058c6d029620dc67e8c7d23a120de21f8385014641aa40ac43507aa00723a0c61f0de203ac88790d326a51a6600585668d1303ec71345599f86305223ac6b9203d11ce2ae942e88e31a9c90a444b89264f621f7c47508e611c434c85b70896257c2ac926907dd112e1f787410b7a1a642e78447089611c42ff847308ea205430b88410c5e037c42e911710461a2445a48158d32173c1f7844727aa22e23a0c69907de111c3a0479d8d5a20523ccc3490e15156606f884087df0fbc481444b87de240c2258699183e1e72225c7990d310fbe0f8844b07de1564454444b88e2072434c85ff0c32112c734482d8ea20002414c68509411d069ea8740902b42d4261880f80e6481a3f5c41128791f8e208816d0c3a222a3edc42d28f11f5619a83bd07211ef6215944e8f671bc4219939a8a1304ac1e4906888e311c4284897a8f631de402d46e1887218a437092ea841318a40b482088f4341d44a745098a1223923cfc40d29511426284879e819b031c06680228f3f170c4b64535a92a14d2284c5090f3b16dc4b945098f321e7462c84970a1205fc0ba80230ab6183c0e786270bee029c9e0479d8b9a2542284cc590286189c8de93550a1206f22f7c60f031605a40b085ee8f37481c2a18073015607fc07c47998b9e230a3a0c5cf0e811d5605181bd244600ec01147418b8622ea396c60f20891c2e0b48fb08dc30d3488443af888e1d0c1d746d38c2e1512100c44303fe0802362c213239d1ac6315857e8d3311c44bd466382c248122bfc41d08720afa2b7c439002a4962238c56f08e225ca2b7c5b50cc6251c4b684778c0e4e7a175c12b05d511c62388663128d11c623884770ade141c2bf87771dfa4e0c87984a31e3e010426c8d7a8adf1ddc310847708e23bf431c93830c7a148c250910712aa1a1472f856f1e5d1a2644788b28cc715fc2dd85d1118625cc7e086628cd7311435f4669a4d24bdc63d4663920622a421685588cc3188c32ec609299218da32bc6212379193e0a38023093a160a320c4bb097a191c00384a48c6b12946874559920615644b246018b561786356837e85b7108c81780c508aa032c16d455981ca15622bfc47712a10b163058423205e031422a80cb088e0b122a3c327257511de45485e10a9a256c2a3832708ee18942f0854d08e215fc47284470c16442482385f5123e33f405f86d70842144449c883f078e208c3f6942107da103c22645f58c16108c817834d08a911de23b89028bc311dc2f0890324a223922f0c4771206178445445ef892e4f8a2f0c5470afe24d44ad45bd831a1d0c7d845a584ee09d427b43b5860a0ed22cbc33907a6317a2cac31b2265151e454854722e6251a2a3c94712ca15344ad846f0dd211dc238847308ea165430280bd0a1e20e4853854701be30bc48145958eee11dc2ca920d1191165615d88e48aff11c423a92630c0a4c922acc47308ea187c86a81f888ef156431e857f12e6156423b84730a9a256c4b288a9217e058c889893e8aff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134477880411add279624b84f293a727c44ef897d136927064f889a1111e27a24dfc4111345135e4df84d70992343226bcf0109ae35b24dfceef1de613446b549af83a64a624d5c041009606f2492c9250192008a2a0c5411342264409589de931f13d4278867b095102261498088930b27944ec89ab12fb10b4a24486190c2262a3c4c3cb0f1125ee30c8af292f31b244b1c0ab0a090eae4b183aa92bf475428243ab8756257a4b9c61912e3170c58c496f9a021dca4b1c3ab12c525b60c78187004525ae818895b8c5a256a4b2cb7d01ca2b9a4b1c3cb078e290a4afca4f07922e124aed18f172d256e3bc8cd492ab170c4f4493f927e31624a8c5c31415251e2f292a6928b1b3c017472da7c6460c396493fa6ca46aa49ec5c3136924ee2e185cf13210d8e20183628db71b7436d802e924b24940114933852624ca49cc4b50d7613ba491c0c5124512be22184ae926f259c2fb4935a7da3212495c49b226924964ba91ba9247032c0b4491d85260ca448e491fa37e4bdc84547198ac21c6248ec42322e10c3e1ef832904520234187491390ba208ca2448f582fe23d2159c0c50565241e2e18bda9207173c2e18a6c9203170c5fb48fd87fe4bbc4ba48fb8c52110c8239109030a07fa47cc5c3160d23de0bf935a91eb05d401148ef82ea04cc0df41bb818a06ec01148ed92ea1022473c02306964eda472c2d105aa19dc98e48e388724bbc21180f9228600241ac94b291b701cc01148a98b862f82442c423225d220e99191bc90cb03ec70d485b84220c3242cc5190aa121361b38c0714f11e3e30f878e8fef0f2c3f6ccfb26851e9624784f08dab0fac1c8451181ca22ba1f7d49b0a210dde20883768567032c011421d8daa087415940fd81fa0fba3c7c40f17311e3620785fd017e1b5c3c78c150bb2144c41f88230fda1e323c7c40f10aa21743f488230f1b0ad41f69490856b02fc36b82b48cbf1c4c08f856688e3464c72744698e661d346458c9483c31bc49a940a1941a0784050832516b902860508469141a07842e2831f170111a60f08a0d064e2f8a129c31311a9078632f8be304a62d745068469158e02ec238846f0dd2300c0f08b230c3e03940b741e1941a02841298b5d08e211a4563865f17c607845c093a917521ddc05d88cb290a4e44304872b181203643908df283c311bc37480bb05161e940f08b230fee300a0f0d3a917524a24399846f0dd2402c9a6815f03c22f2232fca0d08d22b1c1298b5d01761e34591842d0cbd1e3650680a104a62d742388469158e02ec9a6926917921c7606f83c10f5911a623893a117c6028423893af1752094c5ae8a0d078e114c40c881f207a1eac234878f24d2096406f81e9190e2ff2234c46917c511c66068a0d04a62d742388ac70bfe222442c80df0f1911c650680a104a6303423893a516ba2e043d2938b0e3a2b1a3d2c0df01c61e369348b228e3b20142e18c0888e330345f18a0d04a62d74050871d08e22b1c9eb87b9207a1e343c7cb23085a1e923c6c471158e4f5c3dd881b0bfe103c44280df2952481c0bc8bc888e3103c238862b145a300c12c8bc90c2e07a42148bfd0bfa443238ec253141a2134234c25316ba2834234847190ca2c8a234cb81141a094c5ae80a10c5628b48e79269244a2f240af80df17520f04441924118810a3638e811084a70284129828d083611bc3bb9289266a4c3c238428d97c60a340508253052611142348ac7141a1e34591842d10b653723c6ca0d0142094c149844508d22b1c3c68bfd0822188c9a6855704b22f245f994a90d72207c43688a90ed91e362a38727085a037ca028b2288d3073c30593af084607ac22a8ba90812302409283c70e420ccc22990751f590a365f18a0d0142094c5c0878d158e10441468b2301c611a4820478d851a2c8c071842b275e40bc5d480b1081a51443c68450851b473c93485f5158e1044312842b051a11445fe881f0aae21b45f986b9203e300a31dc41503bd15d63998c4084a718ec2ba8c0d141a094c8188ac70bfe2e043c7893116451e3e05088c90c77094c6068be30c761e3c0e89031158e17fc2088c030c2e40a4886885d0852208c5e4845320ce0f1c5d4463b8c7630323c7cb2312d240c4563463b941a2f8c46d8b8084a7303450680a117fa238c4728b230f1e2e0431d8ba904a62b1c05e88110f7e1eac1c98c0284a7303450688e5164602845fe88e30f1e094c5c0478f8c3217f43c748e5814228345fe88c911c730342fe8be311c62c8ca558c0291c717f446d8b8111c22b1c93187bb10aa40a460148e19176096246dc4fd180523563bb8d1891a7192c92a48cf8c1218c42fb48cb8eee303a464c41b065e34c207ac41f07a60ce407a48c3878221ea45dc423172922d60f48258914f0cbc16b4845819a42823e2c10f06891a263958ed68c770cac89e45758836423c0504253865640c4129447da0521f149fd42f188760cbc45e414b8562043e329865921310286506884501420c4c193832517c64d3c5ae40a194f6052c5f18a0d01422c8c1e5842d10b6114a050c14b17c628344228a7b021e028417880df28090bc631282f127661ba44538bf30a9a38fc17e8f9685e30f2c22987ff1036207c03e807f0f761eac5f982f1021a49445639343017630245ae848f065226bc9ec806f1c5d052e5068845021e) (ReplayFast.packedGroup 6 0x1ade313887d215a1ada471c32f07b60f843a98f0b04f6472c07d875f11c515568188029083618b42aa8ecf0b82183c4ea813b08aa07b41ac80c50c1e156c0e7841b0c4e17dc1b982b112bd17062e785c093a722b452782d292d7038c4b549c1881220c415885ac934351640c8499f838a130427948d9a58616a20d6c6db11b106660cc8d57035a35a24c4d2eb00512616323927c930317cc4184973a40616a24b8cf9112e23ff437e900292e31bec37f8ffe92d703945be47d983a61f624add31f05a9170618f85c09297472c679944525a124ae2fe8a6a920f038c0738a208b8328f42e08a3892034e1c85c81588d070b5c34182d091d3440436d483197da102217dc4d909a6367a081c185068900a6081802911510be6314817b095d08d611a8ae1160908d607280e715b902ce277804109e900a689c80290fe600a489c80b3197e256c4558c550526107c1508665046a1b7416988d905b2032475984c5197e0d1c2c682fb05f2335c76484b71e12455466c883091b3107c83148ab8c5a517a44fc149282900a6455862d12b602cc7e080290292505444f402981f602cc455921f12b600a44fc83df204202640a281c302fe2492455c95b005202cc1509139131a24ec2e184c5091e08a477e8c471d650ade4a382b70b5e16b44d784b7096a249436d80cf0926480a3f7c4290856272a3c0c62d19a915163b085448a271c9449543738ab616a403b91bc805300a4081c95b0a0e156c2b480b3068e0a84316877914f2502c2478efd11b2504c1b98eb28053144c31680b300521de48388f14805300a43f785ff02061044059878110aa21743dd882324c6409458a812d2952287c2cb8af68f0317fc4b945138fde17fc0818029064e1044059851301fa114457184290fee2b6c2cb8a188a2700a43f785ff1042205c4b940298fde144c2ff902910aa1eeca2b80b10f0202cc316829303a2107c934808901e603c401488aa8f031fbc2ff8513205221543dd9025024a515c05880b30c5a252a289c62d12d6241c14987ef082202cc93488e927ba144c42a885d0f76208c93194a91775144e06f85ff0c5e1764480852d017a1efc3d5883d021a144c1898780920f4f743f78411120e49a406f80b30fde206c40f87bb0f564094092890302f6535c03e93f49297111c0e8877923ae037439f8d0124721f7c32491b319d924be35185ae920f0c9c22884290856170c5b347ef92d62c8c3f78907203252aa483c5c315111fbe4ad80b30c5a1fbc474c4430526074420f92690112462c07980f103fe00a406788aba4e20b423f7cb2312d6170c27e8a9a8dab170c54488e915351b4e11493468a8b32141a441298b9a2aea059c0b313e602cc09486d5081a15143f786d310aa21743dd882327ce1e7c4c283c7122e35644c046d3816625aca3490290da51fbe2a286d50da602cc4b58995085a512441088170fdd15164f486d50da604a42ad896b016651a453c902910a6215442e90a70f76208c81293e70f3e49a4092898901be50544a584ab1406185c27d85448dab02cc4f146d38166281a094c0b312d61b4c36a88ab0252215442e87bb104650fc4e9412992d602cc3f78128915725ac05981290c2e1b4c36a8629145e05ec3f7885310aa217485387bb104650fc4e0926901be2c823f7d46920511b562e189a08da702cc2e189de8253267c50289dd287e1eec40d92470daa5122059ca7912d602cc09486d30fde22ac55c85ff2052214c42a903d0f762044a4493e7024a50545818a5727f635645d748ab960a2acc30c85ff279e2044a448bd5024a50523f7ca790da604a405987ef115617fc81488550f762044a448125282a2f62455c96b01662ae23f7c0b30b9e3f0452c46d3825202cc48386d30bfe40a442a87bb287e2f82369c96b0166170c55a454381be1b4c2a1412981662e5a07ec31b0fdd02ce53c896b016603f42ff8103125e04a4455902910aa21743dd882324c640949f3879f024a505450f8d5915ed22ae2ff8103078e173c5108d5915f210a4447942b103622ac58941298bfe040c4b8902910aa21743dd8823204a50fc9f3879f024a288c0948afa925f17fc081841115de40a442a885d0f76208c9319025111e2bb40928ae9282a2bc499c8a1b02530f6469a40fd954e2b041e39359103240f490e8a8a816727a42ff8b2f2052217441188550f76498c0598a79204a0494a0a8afd111e4f745c340b393d22cbc05985ff160d02ce4f485ff165e40a442a87bb204a515c42e882310ae1eac42990a70c2e10443148a79098a49a406f888f148606740bd8b21016e02cc4978b89025203f4a6b4a43a7ba2e2499c8a4296431d0c85e8b210b5d2cbe3168ba313d229e459785bd078e2f0c214888f2856206c5fc88ab8f7622aca0a4b2f969630043ea8bc293d318b44b58b5d0b7a156c5978b230c2e2e143bc926901be27a406e8b2112952e1642388230f3e2ab25aec96b16b92dbe3a183b096bb170c5624b2f92d62a9a369c4ab0da52c8e4b58ac096431ba4255854a8c03156c3004989a7ba2622583d02910ba208c57ec3c726b12bce2ff810295d710345cc4973a05225cc3174ae181c62dba563c5ad0b5205fc9214601a4d205ec3148601234929e6316889f8aa6227a527c04522cd28be0ab854127ba0f8c1d58e4e93d34f741f183ab1dd9134677f8f0b0992)) (q (ReplayFast.packedGroup 6 0xb9a383c42d11151b6626a89528d5710ac2148b64877f0efc3f54683852a0a5c28245c58c2e186458245b3817e0c5c9b44515825a2e4a0f0d0a703c10a7618f8325164d091e2e78a6a8117140c14e4061820e35a2014c02901164cd4014808b0b8a018208ac83129c90186030802910d2022a030c06100521b6404540618a2a1a0c0308029011610dc1958293083618b483f90310b66045489f824710b6154c48f8cad0b5e28dc04445158d060184014808b0c5a154420d862720fe32b40448515227e28dc51c91bc8a2b189c28a857d0ec240ec8de468380c200a404586830c1a07442ad832b0526106ca728501048e045438546838c52074404580290836022447d884b0016288222cc0051286520a030c06112750b7e35185a8856f10d490442b1808212a2093c2b111d9022e014916d024e00a4045832f08360ada045c08b0052049c16f845901f600a41ed83e1206218a4884818527fa1aaa16fc12700520cbc20d8707056f119421c80fa824f00a4197841b26f20b7c09380970116024449281d3013200a4197841b0c5a40c4313843b08ca40dc137827b0d061caca0a93ff23260adc42c8970824f022c16f8127206200a4197841b0c4e10ec43e8465216640dc00980070d571a0c42d872a824f00a4197841b08761194014841b065e049c1ed83e101160b7c31386830e56156c30689350d560a0435d8d090dee11ea355c3db045a4d9c2a286aa8d0740c4030940b0a82055c4c442df80520cbc20d870726e9049e20380050da20b4c1388126811700a4197841b26f2022c9bb802881171a0c014832f08362124137808b00ce1d9a045c84904c600a41f08683065e018431685511c363b3c75e838d05be269c4e581630115212634180fb00520f8434180610c5a21242a88e1b1ade3a0c0d3838c9313452472d484980521164341832f00c218b40af85511c363b3c04582df19ee3af2045c9d1134e022c4e5470780520f84030898c8d074f740148439065e106c2328989005210e431481d1065e106c88492ef030a1c1c15291430d06102498d92ca8e0f18a401484392212307c4c484030836074401b46aba5ea11ea2d9c41b06560a4c08a8849086e14542be87070d56095ca2e85b3005d274e306849b0b05216ea05941506de054a1bec67f06f91d9e88e917505a117ce2cf94e480c300a4030916c8b670a5c6a141db85260454149884904960844a2e892480c300a40ed85c500c10d8631387610b650d0e19582930836274a030c02903b61b6403086270052076c21b832b0526106c1b0834303aa17cc0e98c9f01de0c340678761004601ac60d810518b6071c03785b28687106c195843720fe0d841498343192e0d7467886dd10b60b421a1c41b01120cac21b83610c4e0a4c4188849022a151423d821106861c1c51b85ac8e0f15f4125892486c30a4c08a88fa848f21242a240618052076c36c80290836076c1958a1f011218b42a882dd0b1a41fc5178767227e28dc7418a39000211ec1828ebd00c20e3c34d82470fc2204c39c87070e120d141b08f1094731cec9654a3780de432a3b3c32b0ece472a517c41b0112189c21b832b109644240c290371441288e2cc8ef094434bac195829308360d149a882a4943f001407789438da2250a502caf50e422c7a15bc76125ea0ada2b8c1810ae121662a888590a360b524f4c6772885277e2f285e30b55277636e854493ab189c85e49a1a40644d20edc02908360cbc0ed937492e33b3c78586fd1e1d252e114847920ad23f62ad892111fa026a49cc295015d2486020803d0b0523f6034806d26a91f4e2ff81288dab09542d5468b896e01ea2e0c09925b114a68df93230761137e14094b121990af67118ed7020a35da0fbc9210b09076e15e802908b20f6c1f0862d03b6156c0fb85530aa2504c26f80fb27fa18a48c9910889bf18b4014832f07c2076c0fb85530ab61544a0983d525d6137c04884e3219253d226fc55b282618342478dc70a36033c5a894e4858346c4a2289a083ef076c2ad8569057a00a422c83db07aa0f84197841b03ee1f4c07d8cf323960244131809704f609bc26f940b091e504c49287a312722d448ea86f70fb20b044b844df812e00a4197841b054241ec8b28f0b1d52006414a8c6125a6102477882b109be16ba0fbc02908b20f8419781f727fa03ec31492ef2286026c68f42d789aa311a0fbc1db0ab60af401483e1065e252c67991cb019e026c034806d29e9076e0ed80fb03b61704014845907b60f54197841b0c5a0744314855119c2450c14a80ab10620b5c29485f683b723f42e082bd00520f6c1f0832f0c5a4bac2a881db0122025c27684e304de24942b186270b521cac345854483b740646e38ba101621864498862f10a6215481e87bb0daa077c0ed83e5082a07dc0d18a3691fb1704316855291c7149c16a47d3865e106c31487d28b8300a419783e10b82116431388e301f623f24afc7610b5d23f601483e1174233e448148e3865e106c3e9d2eb221206143e9809704de23f40b480a305a11f4e19794c08b83170476746b79a96383c70f8e09034e00ac3e94555a5a6472a15ec029065e0f841ea83db08b215540e7841b0c4e238c2ad860f13aa04ec35b845503da0d640488373056247542048349057a1af414048e38c5a40c42a8802907b61cac31388e31e21) (q (ReplayFast.packedGroup 6 0x38c5034b318b9a2faa56ac5c316b52a7e2e189c4945b028c01149698bfe2a2a42dc5c315a91f164b48ac0868b028401483448ab32d8c42d823d0ab21f12481c1350389156657386190b6e17342e18b8116ee2dfc44f880516f22a742ac86c316551f163e285b717011f1642d823d0b1a2b9c30c85cd0b862ddc5bf889f16f2305442e88230d862dcc47f8b2a868b18b45b34315974224ec0728902847b0c541a287c516c62a7c5b988c9047a10e481a831324d2037c516423d887240d41ee841903a244a4934823d1a72102454e8c3502824e545ae9227236a46cca0d8282953f2dcc21c9035119249a406f8313251a2a74516cb2b2716275a3e2c34510b510be329943a868b2d941a24127a252473c0b884470c564bbc93481d1147a4ff420481270f890d16217834513c523062ff8888868b23042178315068a28b460f84fc945b2cb454f85ff23a622221a2c62b088e2304217831503a228b48e78171172e107411e840902960d1238bc717068928e605e80bb166128de9e98b90918310bc3e947f98872007230bc79d24da325211ed2690c56111c663823d204e3252217c849085d177e4f78889168510fe11891b6885f28dc315844703a210bc0148a38885f2e144608419088e074451e8409066610fc1ed89c7051649a406f8419088e119418989eb134610bc0e48a07082e185c37887f90bbe4bea460c5cf11812e1620c862b088e07449348799239e4bbc51e875f087e065a460ca35142e23045384a378c56111c0e8862d239e338451b8b67853a500a51bc029146d1e6612386e18c22496437081ec893b127424d879892371bdc35485a8875f0f441d74295852a46ea18ac31516c60c544eb831516ca111c315891b22a2216a48dca9d16564f4c5be4315862a1f4c424c5b71f8202823e9c5cf14991d3e2ff8aa689fb16dc050431589fa0c549128848862b13f44d1831516ca271a18ac42b062a1d3c48d8a030b6e17342e18125014227fca0a8a0a89fb13f491287d316cb16dc36147d389fa0c6c2158e4508a2206c41087bb102e2d9481485b723464064050889f0fa52d965ac93d7158113f62e784fd14e128e651c91ce96bb4a3495b939496a3103c51a483783a2111c06e91d724d220dc8e74b2f999a0c22327c60d0c9d2c8e1fb925c9643002c003819a962b10942044837847a2d1a17dc2fb106d2c4e6b981ab1cb12c1e72381a71aad2c0e6d884cd1b552bf602584a48e5f4bd4699872e909b06744264afb800e054a341c6830bed1fd60e1836f03790cfe88780eb0f9640f43fa88190de252ba09bc33f026e4d82426c5bf10992be6387871895ef14040114af18c0a086a576c22b02b50dde302837695d30f7c8104a3ba3be1dd250cc803109d1bbe1e393b0828b0f1c43d4135826a051401146eb8dde1bac322490787820f32425c9071476039450c42338466008a331c55b0c0e1894425940501e223ec0b092350cc52b8e4bc8c948633187c18c4ae18c0e161256ec3f90532340a535d3eb294d296e39b8c40930707f43ba48b986460c9c4c1486380021d243a68f1a906f3f3426a8db08b13162476447eb9b1e13547ba47bd9426296c0988a448beb41dc1b843ed94fa0fb453589932742285c05e935d01b21b943f58ddc87db29ac52f8a7d0bea11044c9832710c6289c3de8a350fd60fb405f8a17106e41ac21080df149a0f1c3d647bd95ba29043de88b9142d2b760e882db20ce285c5269263078e33ea431c993064e29ac2168863146a02fc6468a7090c7264c5358a71064e10b495d8a17039e1d0430f80e5148222bc83383c7149917d62fa8a5e86fb256c201837c8f4f065443145f594a610a43118a6b13260c9c95d8a170f4e289c223906b22120f0406f85f50f5a02fc51a47a793260c9c5358a530f4e28d405f940914e11e9e529842914d6264c19392bb142e1e9c5358a410e8229c23d3c42314a610a43d3903d15b733145384a7982be1d0c32b4a63839e108c04447a785260c9c3d3881910d61e7c2298a4d076e0ca41149057268e02c436881110eda01f43598c6a9267107c499491d839e022419f891c88f30f5423c4a5796a64f245014a4f8e3614224e6c40f064652b214ec29d1399290e36b8b48947b18ac22391269473338451bc29501061e12519c247014128be3f18f0c8d970f94296447988760cb436588be85730ae423c4a21842a473a4b8c29912e1247648e81ff0731280620183f906f124ce114893293a326f4609899c93971c845d145438a86481a4c6c32308a5091e4c68246934f1b5c19183ec9287442c81444998932025c35e84f282cf02fc0b3488592f2250c282478d86421e321f6c40f0e9e0fb4442498d8b9e00a431686e50fd647224c4d47f1e1925c621e915292a7265406089a492870a6c184493591fe2a32476ceaf0e8e3aaa18cc319051610cc27d86f12725222e22f8408910b304c060915a90fb10cc4bd893101d6280242dc5cf148121662e785c3146521262e78992906302fc97f47678ece1412170cecf1e1e0b8475e47eb8dae28d23f1c6d715b11b5636a85a88ecf1b34204470b8b9e17342e18a62856b0c9415a43cd88621f8a1e2c3c507990d4e1a991b4853b0c9c14e4509882a14221b1c41f06c514fe1ef8884887f10d429f4385887e0e12361c02901410e66149839885cb0ee417242e78d86) (ReplayFast.packedGroup 6 0x50c48148bde83df214c0e0884909fa07bc81e862d17be2c2c9fd8b4b176507060e0847d042610b423f8819207a48745ac4213803e084c0a181c1109216dc2e680a1282a2b3a23fc005233641ba23ec1c1138d084e0e088490426216c23e8819207a48745aa447d92fa001423e4213953e070600f81c103de226440c903d0426050c90e8b310b6e212a109c1c103de226440c903d243a170c60041ef803e18440028951028613f43138df1235650542ad8c5903de460c1fa8ac70ee9070600f88490b8616dc0508b1f0b9a050ca0a8b10803f16c42ff81c1003e037c2ef89f327a62d220fcc11702b5070600f80df0426186421681f9207a206447f81c10426186400f80df085a07e481e881915e60014a2489ba8427212410981c10bfe11fc4108817104911fe42489a5064e001462e8aca842707044248005042511f62e18b32826f05cc09b41c18382186400f80df085a07e481e8819000a512449a41c1909200145408969038108c630c847e803f212423e82310b8a1f142ff862f10aa1eec2b493c9003e20445a047c581b226745478a8315662ac405f9286803f001400f447d909218b400282310b6217fc45487c5137a2cb45a1847d126240a40728415164e215470d92e90f76154c0af943f03be07745a280b1024a04dc48d834b03791f1642485c511564f4c4f945b1957208c600287c50bfe08c42168af30b62270c42c89ba9097505405042319092001441882138bfe084c4d9823115dd084e9e9821313511f16002884b0c321f144cb8a8d15d62a4a3e2c90306461f12481c40f085a186447f83231032443481e921d28d122ae9e889ee91532b3458293d3135921be19a83bd03f517ee0ea85fa90bb001459b4859922640a2425c8491515084e1e382129063212456c416d877205b2412d02915a507064248a87205221240e08a7e8ef702c431d477182b6074c8c446cfa40642ea0bcc179287117ee30685f70a02193a23fc47f0c5d0bd617a87a3217517767d782ab1ed1084e2ff8212890f4db440c440390320de60af8a1884630f1c88d42138646250a0e0c3c710ba208c4c6401f946e2cb2002c3470b0a00340e082130c5a007c3bc800509f9007e0e082310019001600f80050dc908c698288aa800b0cb40a4855b0c4e007c85d86d1000a147200fc3df0292106400f8403090e345c1bc947304620cf41088944890f0cb422287250e460844017830926661b3c12590dc8807100c3918a00860310a457f41c19062121c41285dd089218b43bc84fd001a0f7c22281410842487c2cb86270fe607043b886f322be18441a481ef0462506c06380cd060233d22eec77b16aa52ac54f41c1881e18640e085fb0bfa2d745de83c101323a3c38341c1881e18642ee89f9013207040af8707078225522eec40f085a18642ee4825a6e222a23bdc5fb16b51bd604c81c2890f25444189019001a1dec2db8487014210dc41286f48ef700342db80a10b2e1dec418c21316e1209612494da890f121c57985c315291dee2e1901918021abc9e9843115551bd637a84310d5e2d5237ac5c316751b9e4188a8515a111f659c847d16851abe072897a82db05b43834565808e4d9217cc33902fa04d4135c1d512e1084e934800d0dea084c04982f884271bd4669800d01e204d4316937122f618ac22194232502024c677821303fe1b9c2b290a50e8a0dec500826b0d5d1bd600683df001a49a4079c0f101e6240a17cd21f05f11b9e8d68213004602349fb456993a227b2297c5c317ad121e2e18b44801b2d94006447ba7d645aa235c5fb14ed003600685b71465007e37a873f08f500361a38585003e111451785b7014247bc2ad86f30a2600321b7d40b06de505218ad13f2579007e00f83470b0a1114517846b06ce47bc07683151c4d11ae1a38585145e111476d846b090d12ce31385ad0b5253940af84ab09f2209211bc6110dce08da243c93b144a0c8442c43018602092c66d443f8a5e0b62201c403087e3332019c4170bfe077200fca2f0c5a33541a38585145e49a4079884b0b1a141c06e861710de1bcc37a83050842107c3bd83671e123b24262848f0ad212cc77e8827003e121c75980331a0a378a5c4c24b012201ea5c3c6bb0d7a00ba437c44303a203748eb83030dea21ba5b3c7bb28d22d9c4d14a2f8c5a28bc3bc4b858c5640e25b3d47d138d12762ad81d10c1a539427f849c945f0d1c9b88584931301dc30b491b853246ea425c5cf068e1614050824711f6170c53b81518ab6054210bc21703cd0e36425838c913f17fc50b42b788320ada43ece8d1cfe118c73e45858b6e0a7e14f80a0868b1eec4d18c13138d0a7e14f83450ab217f428386c313110d1614f823d0d86141c372862d0aa228ba14fc29f16ce15645c38345234621f21a2c34516ce0a7c2ac862700520f743168b850ab618340a4889f0b0a144c48d90bb0aa6194427f85790d7e33fc3ac8d26970f00a482a928d0bf22626372862d0aa224c44c4429f853e2d9a48dc55b0c4e144c1a4891b08f50d966e58a70853f0d142ac823d053d0c5e18b918c853f091c3138b8708761064014862d01f603ac62d93ff053e328ca0a836528152e1e0148b858b8630046e58b5a96cf08f40148b6715b22e064db8a8b27a62c725b3cc3516e12d562e18b548dab42b436a4b5d8b8617345f340eb81d6)))) (q (q (ReplayFast.packedGroup 6 0x2c72187c2f90052103418e8247190240f440c838a85f300a44db81451032412c18e82952186271c3d98a06852b16d45054231800a283c592861d252d00a6118800500522f94311855704d716ec5e94231800a20149d080c38b6a302a014c347018608c40148005100a03ec9d08b250aa20fcc395896b1c7908c65858b7317b20c645a490c3023316d45f040c3800a2f7c9d08c04805300149d08a0e803f01d42be400d92da16b2002c231003e0014222918b001a046406180290526107c316829503a233c41354295818618b43bc801f001a08c40028293083e1114187832920ae0c348b1878103b60c1a135c77922f6184c06e423399e2107c1148c170db64d1a08cc41f07a609ac17c8339250a05f4119401f803e0d9436185b9090a046400f874f0d86185411882950c5e215c43688550f760b74061862d13c62a9c1939457016e244493486e901be0bf418287790e064b3c9e68f4b0d6a39ea242c48502322bd2242c119003e0a544f18af3154d0afe4f18b9f24c62a9a00fc485003e04642e782be890b08c408c848515ea23843e94485a0620a54216811913c62e7c2fe86af17450d9600f811906ca12cc24293d30b9e28a2259c5cf142112162e78a4886cb007c08c85cf130d0a5608c80c3172d08c62e7811904620d9414a4231823208c42ac8b650c32001400f8a2911e6261a118c5cf0b6e046406182310d86007c522447f936e170c57340eb92d603aa23cc3f9237511ae193832313890d9e3139466860310b41804247885a11fa08cc5cf16ca0d9c061801f14be0f1c51a811913260c8422988191042429c40b846b048e16dc53d446b8c56073c53885b7205202842e685d508d6150c53493ff0a0217ba1b3c0c3003e297c513897d103240f44c980c314be10b456d4119803e285c061801f113e297c51a83c72236264a061c367023221a41b38029018614ba1b3c0c30b9e007c15fc0051499030e2e78b6501850a7e3a480008187030c14f862b0876007c15f80a1090a285c00f8a3527a629c215fc01f0b1a18542bf841d057e0d9a061c5cf02320a7c0e88479083602243618347132644a48e789eb0fe2030a23cc01f13250a7e2e7829e88270cb41ea938126f10a7e5b281190bf61074209801f053e091c05086150c5e289c429903d18f211e452944138bf640c42fd81cf003e18442db80a1083a046451a8a271326104c30c84b310a640f423c8a5327f629c2259c6190c5e17342358a690ab65054a058a71024a1c6c07283a909661d0c52945fb96ca0d9451383650c3215fe4c98a1727a228d21b2cb65003d08f6149832b083622b4a4188e883931bc444041198b9e2d941b2862b003e0464242857f06cd046600f8365047a28d45208a1713260724145841311824f449eb80df0bb618543dc920714f604640c68a5286cb17ec2ff801f06c917fe00f8a408bf7007c513436586ca28d22efc9650b87039c0718b1c8217042c3e541f58d4a0ec2075c0eb13ad0436072810d105e07d22c2d02b0c75048e47a8123004507e659081f88a2b1ef428a812b025e2ad22b4cb2113550a5614a823d143514be2db8ba88a471d842d6450f8bf6193a17cc3d305f113f6211891c83df10340f74237986a08da242c41d0f310516206814487df0c9c393434b8e16299a1a2c41d0dc10a7e49583ec852b0d1c2c24231868e0a7a090c1210e2d084e064829483b70c140ed41678a461212019c60f0e59007e0198213003e21244028167068a0d2c0028a9715b2271c1188b36869700cc0b38b52868b17fc2fe8a9082cf059c2ff8213006600141a5834510aa1eec59b848f291218ec09280b107de326433f86ce868b17fc1a2434b8b9a00cc5a64345a0522d620b3c033003e084c4028a968067007c1098805069618640b380330bfe4f4431788550f760d1452b43ef9932504c094c55d0e5100ce0948213091e0d2c0b385ff0c32007c402800527a218bc42a87bb16ce00cc05881250d9e307464c4167803e084c40289a307de1b9406c8167157d0fbe00f8213100a0014553812906962b0440289a3082613f46ac941528162ab4092871b07530ef419a8ce927f504a62e6812913fe4f4c5f5437587523aa2094c01f04262014094434b803e084c4028849170108761a5904d0045084e56a85c312a2212400f8213083a2c7c192908f16fe24c49c28374842721242e1821312a218649e88ac4842726d454493d31631070620e861103d2428422a80c70266008c47a935a80a71b5c5fd401f84262d2400f81cf00a6183c10e86190ad217f40e080bf0c5e215441d85b70142156c62c84810a1e13e4a72421d9092084c58541c1842627ca029c213038221240ce800528a6297447c84c50c3214bc2e189f1172618bc42a88570fd21eac05f86d7064a0fbc088810d043a014c6594569842607045ec447d81ca2f7a1f7c3ef1829084e23e821303822d4c2fe8619122a25f442e447d9062084e23e856908fa13f400f8849000a084c3c685fd078e0c8c36b84531036208441d88170c5e24f42ec932118b117160c08b7488fb07044248005162e18645cf8a03078e0c8423e88ae8b631e840f745698bfa273223fc42b15cd11f60728bf884271e344d441ef885252320e0c1c1003e18440e7884909fa189c4f981ef0286156c9ff8bdf13a613fc58580e5069212ca0f7c1c103de) (ReplayFast.packedGroup 6 0x73c0f19103014a539408a85610ed2022c5c340d7851a182c01480a1234e138404786210c721b942d585af0be215843b087650e86035c9899477170d011614680450052028409bc60b0715035e01480a10c42023c0de813f039e078c09b4045851a00a405086210c16469c06b80330e56011443a81b510ed04ce1ce83b881c31cac372914928fe22da019c1430ab6316401984db0b51011601480a1011e0a3430586210c72035c0c0872b008a111456e80e1038a4eb43b08862824f1cac372914928fe40343a68f2281c3182c01480a1234e023c0e7813f03c6440c08a4045839e00a4050808f051a182c8d3862101ae01140c0817f06620a1c0da845509be0a041fa82550ee90116611804509e6440c2ce94e481af0a3401480a10c42182c31c80b9011e06f40e1813f0286035c98983f507f2038409393ad004604cc2f880ae81c30a741988dc70805035e01480a1051a06f409f86210c1618e405c808f039e078c06b80a501c22dd44e08445053a0cc414844038e561b948a4947f1f350ee66158fb90ea2403a1cec71b0e9230ac3ab8fba8717153c8d34365828646ac9e08c590aca07a40de9231018e23d2187c611019a008c23c81ec85e335dc76b81071bbd03863b2874301c10a4676882578e9a00020f5c52725cd016e002805b141d04dea3780d7014a2702099c6270a4502e609981750379023e178808f05260a3401480a10c42182c05c9031234e108c01480a102fe004c0e78445061e2702093c17f096e2e22047c423051a07ac395860b005202843108639205e02c405c817f00a2004c00888bb2062469c0938291061e153c07d84c5242612dc04788e70d161d942d583b704ae09744c086c7064204dc08cc11906a710343908b7f163e30041808894826f03ec09b8353064e11fc718435392d6187c35b8510826f2df409b8b1c86431cac4ae82351c450c3e3a192130a9d0a4614680290142182c2118455024a02e40098011234e22ec81881eb0a9e484c4738743076e27cc3f789e3081a4524148881b089a0be618e89d685231ff44a789ea851b05dc11841378636226a087c40d0b6103a6002805a8053001401493af052200a49d785b506c900a608793a101d204dc818828d233a00a445a80e905f22bd430e8b9917450be607489e2851b03a45cb4137851a04dc07486e5120a153c786428d821e40bc058802905b603a417c8b96826f03a45cb8137051a4f0405882f993c604665d18af5064e046209bc0e9021e04dc90689050dca00a4222860b15ba16349a6926f04b2185c09f809510ea071402384f304ca09dc18487611e461cdc5c6428d81d216d45d34137821e182c014858d22fe182c2118455205e073c3118089026e04849c485f71bf243da09bc1cf0846022422286230172004c861902f0526182c09b9101073a159c9e341fb8c4a21020bec3f9262505b65a486d717b104de05c902f11760314009821c823310b464640e981d24e8408740e9821e04dc0b681190c1645fc1468301278202c40f5840b2186050c1e3817d03f62bfc19383350e6e07bc40c8803072a16ec0af80e916210a3608793c12186050c014858d116a501493782590a9e46d430b804713ca161c23993b883f727ac4db89c70e6e10a48e784030ddd05f61e3861d02fa245c383881f02be0c9c3d5828c82fb10b44f589c71e4e4fbc377416d821e182c08c917f2782430c0a18137005216345d989f316921cdc0b68b0b116a501493782590dca2f642a791b50c2e011c36b89e50b0e3424791416d877a0cd423e81fa823304dc08c840d078e05b42da8bc514162c7c39b830e82db103430e85b502da2f1209bc10f241a043c014817d028604dc0f593c107ee0fe4190417d821e0be41fb83f90c4600a421e934d0c1616340e78ca704920f6476a83ad02fa159c3b084e50bed0be6087802905f2188c305858d2626115409f813304920f6476a856702d6440c8bf42f98c460be2190c43d04920f6482783ad20420714066876106a60c4217cc43d0c1616340e78423052602e481790312186115488080130ace05ac9709460821f00a49d28005021e1ec44f0410f80524e940028029021e23845f28a0f22f62d7c89491cf0e660c845e5815f1881043e1188005164a2f94216840d078e320c602402980520be408793af16c5043e17c93a105f21634087838b05f24ebc0148b9715ea18740718c810f961eac1dc90311c850ee69d78b9f07722cdc2d98ba287734ebc57a80e3205e02c4a28438b85f24ebc01489e286f300141484365800a30d45044319800a2f9217cc029000a2eac145c0050911030e8e8910907ea33f2014c02905f20aec9a680c305162dac5b98737081a0ee4187c429064e113440c8379239d0be600280c317050ad6818854e818700a4061858d021f473c0b8844724d2182c31281cf228633849e080ab0bee4e34087856681870a2c01480c3000a103422483472252473c5e58bb102be1cdc4278807103a16520bbc0050f61030e0618028810f131404340c3800a473c9348be502ee096c061428b93ae0a2c1188029269a473c4f5831d02be296a145c02904620aec4f94231800a283a0a2c00501ca038c5bd4029828a00a457389d70c3a10340759040828b0be4014840d04620c3c31181451036207c3f4886d0b6a2c7c8618ad905160ad458b865d08ea)) (q (ReplayFast.packedGroup 6 0x1cac38c40e181c210f42118293039e440419494610732084427e9163045a00b433b89fa821722446bd40e1800a0a841cc946101c2106c20f82cf05920ca41248123050209f408683d907da0edc20580b1026e042c3dd881b1822114c19389b70b96282c09fc5bf0b7a028209bc0b101be268c19387ac821b2ae418c91670086011c1ec812307f625e4124810d0702188c379821103fa04dc3038642826f14544ae872b027e398c7398d5d1cc239d4336869b1841043600291670086011c1ec83ed02461af497b854f0219048e051907a821b2e5c1758bd282174eec15f40e1865251841cc82490526028ca22945b22ce41ec152822b01af48a433b8280819b0a4c1d1885e818b03145f1826b000a2c2c0628be317ca15345ec8bdf021a16fc52f40c5800a2c2c4f98be5019a2f4c2a68bd917be1d04072861f16e6031409b911326a62ecc42387cf27f503160028b0b13e62f945ef80e50a9a2f64319810d14be035c55c80c516921b940b680bf1c3e11ec6ee40c5800a2c2c5ef874116e611145f289f30526108c8178455019603143ec8023096e03842188bb30e8625b42d740e18162187c0728cc5191a1f2c189878b112d035e0028be517be187c4f980e50a9a2f6430280bd01c2077c06b83e509ce042c662410d800a2f940dd810d0c0a2ae2086c00513e62f940dd8ab9017a0384408930d172e049457440cd819a174452f40cd819a13142a740cd800a050c5858141157204345f2862113e62f7c072861f024e048c88987f3019a04dc5d986f30e760d240be93fb0db60c4c3e387cb0f761e2c838822d0a922e5c16a85d50ef5048e0028b0b17ca050c5ef86b9021a131431081e30626048c0f48761158e156c2e38be083d3111414990f71e320c344f48544824700142228be50c421ba437d90f713ba048a0f1c00517ca27cc310812702fa1ba44ea90f717661cec2a294090db602c4194897682fb27cc30f80e5259e21ac81e90a727f6152c5d984ab0ae1050e58589f316e60c7c5ef910f0de218fc3e54141821a131415a410d800a27cc5f2814317c2043455c81bb0282297a086c00517ca2d244f980bb064a2f7c30f9409021a29e45d94143800a2f940a18a5f037605f455c41bb8c164154019417d969227cc301847d1111050e4f9814196920c945ef89f300fe233497e8bb30f5e27544388710827f055c4ae872b1cd900363a1800c826f00145f286e90099049e39f8d10824700145e98be50d72188478b85c7188a1afc333867b1a1e2f8208cc6210aad04563958f1081c31efc41e87ab0f72429c27d937d01ca187c1c986fb0a91035e00280bd17ca1bb49868be1024a181c9f140cd888a4be2030cecb00c2374a05cc08f00520f7c29f814101420cec9ca88bb037502d618988d705560ab46f240a58c1631b203dc005159101ce0028baa80e301cc9364045a7de0e52019c02901423f040228033051a00a405080710c16156c9e089211be224fa038c02901420a3430580330c4218e403881e900f623bc052858b04f2099c04680cd061e008c43a931301f602a40d983f512be0c22052c72b10ed01ee0f4860b037221d422a808d018e0fdc0914071851a00a4050860b0716011604c8032806b1d840458348806700a4050828d00660d9401a86210c16469c02280710cba03ec22280a512ba0c9c03d872b10ee0edc2298819207a02d457a8453103240f490e8ba2816b1c8458f921d18010296146802901421884305803500e203ec222865d00660d9439591a7023201ee9598c45233e2522038c02901420a340198136808b00a4050828d006618841b2872b011e4524022865d0b8e282a022c6e528fe3c82019c28d006a00a405086210aae182c07d8445039e00cc06b817f21ba53942b0859f0eea1bcc5c34033851a00d404793eb00520284310855722d621d430591a700661cac0e7804500e205fc0da90dd0be604ca038c28d006a023c9f58029014218842ab916b0c1633f420591a700661cac262819d03860edc038807b140a245c40c903d243a272c600407b8dca0bc41348d771d5e377c05a8f2080e31cac04786e512ba05b47904055888a27543a183b4808b0a3401a808f27d600a405086210aae45ac43a860b0c7203ec16e91a700661cac37284c5039e06748a4947f024e0384702900d1b821d840da90151d3a1a3c02a8c510f262b7c89887e709623d847fc807121ba47c201ac02901420a3402281e901720c3c0bf81c3076e18842ab83650e56182c31c865d234e023c01a85c504ca09dc03d91e3014a171c09f846b057a1d2408a81431efa13546cb411586a62e9a052c72b229227cc0528f7b09aa365201ac02901420a3402281e901720c3c0bf81c30c42155c1b2872b0c1618e432e91a7011e00d408a825d066201ec08c829f0287111430581cf0ec247c4188910302f904666bb84d91e35045639585c70232092c1408c23027e045423587530fd504fe395895d05790466395829d1dae1d4c76840358e56452401a41159dae02962e3846a808b0a3401480a10c16469c2a7828d0c1600a405091a70c42011404780330e56035c0c080a5076e09940da887508aa09dc05883f507f20c1c14e84030642046415e40a58052028402280d703020a34310860b234e13840478639038a04fc47a80a526260fe4057850324021af41a440a58dca) (q (ReplayFast.packedGroup 6 0x57c1db81b7053e09741f083df01ae169c87b9303056a46a4178c72b10c50ad68e5823081af0fcc27a8fc10c4e035c8d391a907e2182c58885a90e660ad45d68bcf155e1f545c742b5a0ca10b422787071032187c401839717690a7e3138239219a42b436a83e107be50741f983f101af0a7c06b8c9b05e10a96857826504c613d42428075074243e40af82a50c460ad40ca8b2107be1cc432e872b094615b45f742b584724944050917317720edc39b839717a6201c40e906529510a961d0823902be0edc15a82f10e6e0e5c40487cd054a34e415a83a105e2057c1db82390e6e0e5c40487cd054a0384074862b100e2074222848926b20a7a244c1d100ea0f8422f903914ca435a152cc7905491216132826307e511f65e68685006215e427f84a4840f182c43a845525a2019c1034311a39e01bc9344153828a0c440738152815b02b420444718e3610c64338508851306740eb812b08e1072e21881cb101a0a241474211888a0844597447b851a104c02d4287850e485c13e44798e422b1223ac1570e56001472d40b5816a37aa233c3e308cd11ae235863488e71a5c91e446b9a1e012ca4941378e56055c09b44678e56055c2a091491ccd113619387fe887b3e7c7d284cb1b35040e0c68102882f42743f89354880f108c66f4269825a09a205fc0bd017e2a5a169c22905a620d4594897486fb107c16a837d05a10f461e893728807287419f8a6087f71b74248919087e72c0c26c84cf1fc90fc62f292a286d70dac7d543ed8882260a1f3c3f525050eee1dd8eaf0ce23a921ddc6750ce63be20d1cb070356068c6af43b9880e1a0a1dac5e723ed0d664a391a6868b156c31084470cc641ac9778c6901f10a5e31183ff05260a5c4b792f8810725d404140f383f6501404980f285df156c2b1815885cb1ddc88940a588424c4c0529269069a473a161c3f107ce258417742bb832e41f212dc37f21b612ec1098007041108167fb86ff1fe50806a4c84d5099e3dc20f7cf6b099e13647c141e788de483c94441a182c607bc17288190bb6341a0c1c61f0e0d05be196830f065a0cbc0d0816f15ce060c0d2c6091195060e00a81a482df0cb40d0832f062611bc9d086e903062a744eb8b7d01d6187c0b741a58306119c5bc41a1865e0cb4595419f9ae637740808e1e832f191ca0341898c1217da0c1c9d7153a02ec5954139827239940cf8d9c827306940d08d5a803f1f8c58b4015857608c421c80150c52442400f841d0272248c0f38185183e4bbc97593fd147e0d6200fc439002a18a4884813912460d1415d88fb0656154400f8d1e8273005415d834501970c8437291c8803f00f401d94b2802b10e40508029030600548e7878527d100560c18439083a04e483f8293002a032c1028201056607fc00f41398272060c050802924d2473c03782f3040a065a09cc183087210743fc8139002b07b400a85e325dd04e612d8043031204e416141898312096e0c180a1005249642b7861118f90626050802900861ac48bb91ce8307473c934818904b602840148183108a0d4c15d884c802b079c0f690f90029081621c841d039e081421c841d0bc61f6492c43a3866a04ac1dd439d817a18142c2438b89d6010425343858b223c021b2c2bb03750c5e07184332792447c18b4005800a2b0a1a9c00507d9083e002820e869300141f94321800a2ffa188c00515c90c3e0028b82861300145c542f1800a2eda175c00517950b2e0028a748593001460542b5800a2fc2152c005161d0a7e0028bd08523001459a426b800a292a134c005174909560028a148483001453e4215800a2cf20fec00516bd07a60028ad6832700145ab417d800a2a920b6c0051809054e0028b1a82870014592410d800a2fd2070c00513f9035e0028b9a80d7105c48640559782199a007c00505420e04124839928c20ca407080cd00d613140a180d7021a054c42183ed001e0b5413f828113f648a433f84e909c601541d2817d227e00040c9858d0ada23b40b68c4721023ae202ac3f700aa078e2df80a082db3c1477785991ca5003e194806b02a6210c086839928c2035c12480e1028603341fb9483045a003c137816d16461cf4108416d92f20e940be83150aa218840b6863315f208420bec0f1042905b616e8f1f1cbe16246bd4153a8c2092419480e102a50436a30824906520384086815393d231d416a8271001d04361cc946106520384066824900d6050c06b810d08460a4c82b8843028344fc0a9410d81e20e142a840d7a8c20384194824900d6050c1cc80d701e2288206bc0e10652092416e83810282035c13d826f1e1637647548ecf1d7a4b943498b0d0481035e0a083d90492518419480e1019a106c14990570732035c11683f70de6084489f81fd164601bc0c98b4b235204320a1c22b012e035a0a0c24901c25184194814113d2003a0a0c2490652518413f822d001d01ae19480e128c2050c0709461065203340b68399049201ac16589fb050209fc1ec809a80d70384a30832904920b5411681410652038416a90e728c2153c0b68293073210f40be806b013505f697b84d70ed6347c4fa416d8a9e0e64a3080e1065208ac16a8249245219dc340867f25ee0a0401e8e5509a23aa45118f1081af035c16a41438d3e27a435f4137a29204da0a0c3d9001d04de2a08e76821b) (ReplayFast.packedGroup 6 0x4acc675826509b2038426b854305d20d4c1a58a730a36166c46742e99c560f7c3b08f7906161a5c02e82e90d821f943228b608a87168435186bf0c96199c2a1835307c20f643a28d0f0ef1150e201948a8a8302148f18f7e8a7f43043ca879321ca2b7c111805d1f3114e6051916311f603e2297c62127fd0ec632384be80df03ec07c806f201501e603c83b086d7001c253435586aa16441b545239ad2069c73f451d84c6099411b45158e5635da288c54d222900c69358ae10d4e00c2284c41b261d068e06c81a289f713ec78084c71de5140e2698ef089fb3bf42698f1e89f713342698eee89ef17944a39323129913d670c84c71c2d13ae3658cc489d33fac2638fd289cb181ca6744df8c420fc449683588263179c09842018c4208049aa44d59eea131c7c144c5899a3dc21c2c3851d09122e262848a810b135404244d389a6021226cc5c70109135e2dd8084899f133c04244cd899a0212265c4cb010913262648084898f131c04244d189b202120edc32903b50b9686c82e4898300540a140f387be03ca259c01502ed0036313800c821b31bc08643a3882a0e8a239c4490065017602e84728963167c32f438b8cf60e2a093c627024d076e22281da8897001c22544af81562212256d1c129160bea244c67b15f911f60098afa8403181c31086570ab6524c356858321b6001c23e41ef810a080487981ee88ff03ac23f4487a0620d4a242d1bd0ab62362241c5c9010911de2ad8373237a05d4287447580de4f1222fc293083610dc204444f8c120b54a5e8538887b1b5c9d1442b8ece17da20bc4f3046e1534260407f80fe0212201c51b27fd068e37281a3003e377212ec59d0b46147212ac25504b90fce0e2819906a50f4668e8396874325240424397810a1afc25d84d682fb06f40be43958d72021216bc1a705ae3a5a1abc43d01090bee17d84f701090cf63b881be85cb42bc9178306859712b404242b582da372c18742ad869211d2039c37900e50aa679a82a91bce0aac6ff42a985520ab479f42a587862aa2135cdcf004508f66f4912a84771e24430423789ea0fcc042421989ae0212109c4830109072e05588da821b427c01940e18ba2021604280e117a503be487823a81c3043415a82a501c22c44165810d04262aec11b841518a650fc09583c90bae18145f781d917d202c44ff806b169a106c1728b77086e0cac14988ad01de0b4410c91fb06660d5c3fd81cb177209ac11e862121b2105a172c9ff054a0b2c1098abb046e314c2e985d51622038c8cc87cb0f1637d45f54237973a038611b80e1089e29a211bc2e5046e0ada172c10d0eee2ee458880e127061e9c05042cb85960a943dc903d16222fac086861f13fe444462b8bb905ca2fca165c10d056b0ad43bb854f0c790ad6312865c854b0384534426b81c2417212dc0bd230d038607093a901c208dc23b872b118a3cba070c23701d2038211bc7770219084e10993a10219084e0428bd283ff156c9154085842610ac0428abb20ca07fc819845110361eec11b810d0cc22fa2042c10d010a53c49de9250810b112408681bb04b62c440ff90330796114c40c903d0426443c44980a113ee0f2c2298819207a10ac08680e3010a07cc5dc815f0e86195c227425b8806084e5bb81ff93fe084c0ff878f17d5084e588810d03fe0a8482c86230892084c55d80a50066501452380df08a6207c3d589ff190e19745f4421383fe0a8482c840f13fe02ec1098a6912120f2c40d881f0f5a1eec3d588eb0221062e0e8862327fe06140c5815115ed084e086934d17721c74a0241ff93fe07fc12d8abb1622112408681bb064e29a41e5821308a5096e0ff8b1113fe5374109c819207a48745f541ff93fe07441358abb169a096c0ff9067173907fe55d825b021a110c3128bb908520f044478819100607fc9ea91090142057c39b8395066637345ce41ff9576096c5dc8429078250ac4478819100604342218625054a02840938b9d23160ad40ff820904262fa215acb9d17d206b61498dcd067a06b2152cb9d1b9a0ccc6448a68853f110c8c58dcd199e12ba12dc443021a189412d934d27aa2ee488480a10f3e057c243425b864e417408684430c4a049c5348ca10fee18145f78be90ab616f412d85ab0b522ee40af857484d7043416d8b4c84d309a4808874d203509a63a98749202509764cc80bf1541095651c89da83471b9c4a989b082fb068c1a941318bda18e2002c00504aa09ac09882ca800b0014134817c846f14b44ff423382422c5210bc12507a1074e149841f0465035e25294b70945006615283a101ae074c131801883a7189c03a8d390daa047c0c84019853e0e8403a825d088a035c22f91b12192064400c918b03a6085c15a80d322fe347c30483530dca51fc58942178032108411b946f042d074e14f80d7074201d422f819103a6432486582a50c4e0974132930305fe43dc2d383f3072d117e14f83a1054a035c1329269260632542d383f309ea117c1bc80e088bf189c8d4865d06a6113e2e58bee872f1114204906108420a2c32e86e506a603645898d1f28fd0a7e06b82a50c4e0e8414f843b19ca09748b9839703a249a4118930305fe03a464a845f168d0e5e1d0843b19ca01d4865819103a60ad498182ff11161dca14fc0d707420f8a06bc2a50c4e09941d080750472))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc42648f0a81fb36ec2658fee81cf0eec07e80e709b229da073c3bb01fa0e540738a4d048218ac0e883530ab64ffc1a285bd0a02285c529849d082a0cd41de8d0f21761c6c217812508fa436c1ad85a90ffa1ccc43c875a81fb090408c835281cf0eec0738a350482029450b81d106a60ebc5298993034a297c1e082ed10361eec4dc806b14ee04942ad818b28260802073c9930482039c1d78a5306a6069452f83c1014a285c208844703a20c9c0d6943d103e21b407e8c9508d21ba45298a5f07821044a1e881f10da09041a9854d1f6a3e54381836f065209dc13a87531a66507480491b30fbd03f607e80e7075e294c1a98241034a297c1e080a5142e1044a1e881b0f76206440190a7035a153421486090c56111c399873f0e76151436d83fb092202c406480cf0a6629c40ef8209053e13e42e980df1bea29020d6c0e7075e294c1a98241034a297c1e080a5142e1044a1e881f10da20644018327085218ac1ca87030dd23254399873f14e2407c52081ad053d03f607383af14a60d4c12081a514be029450b862b01ba264c374888f064e207c4368251072a1c0a073c0e70b6a29ea073ca770482029450b844703a20d4c0e98a41132629c40738a7b0c360d9452f841101fa2064853831b04820d4c26b854d05ce072466442e7873e1b440eb835304820d9452f82e707a21efc3dd886d10361db43ac845285cf0d4c120848f0a9a18241b28a5f0be213fca4a941327e65044173870d0e463254526847d24da4bd41e3890b06523da2173c62b088e0d3c1738c45111a32521e8c48f0da2153420886090c5607442fb85110aba02c40ec81250b0e19fc1738c950f3a22343d286b300fa22843b643bb8142135c050862b04820d4c8d0839f8b6a29da1b2c2410eee0d921cbc41301d10e0e3048c0e861b0cac21b8293083624641868a5086cb2c241a9434b8a2e15ea18cc4cf098e3622181c4d509a6131217fc3f523fd0ba6306853485cb163c76642a986921a22144d3fd05110a6e11880fb02a63822143c8b913160c9451542859a921344700425389a635aa126cdfb09a63802117cbc1026508ae3a487511dd1080e0008751284d00a601480a083f73f547f684cb1b71072e05382a8831333bc844410786921452030c2990526034a02cc179269a18941b2805903a20c4c0fd829d0396111c93491cf1a7205c49fe9143147a338482b80ab020e06d40ad81b30c0e0a142fb8c450aba1d144168060820f01640fd829d02f20c4c1b281cb088e49a431281d1228628f467090570156062430385f70aba08aca11820304e24d9c1168107118e377a116d4011ae108ae02c81fb062605e414e818903a249a4312844719c202ac30385f70aba28f48a19057269a34e40e29021045a09cc9b38876831301640bc862503f60c4c14e844722864d3469c8189204208ac116c27f110e0b52115c05903f605e4189829d06ca072c0c49021038a473c4c482730b8213ea0c4d2690c4a111c67080ab06ca072c8e78989228605c40e894231a3e080c1168271297a13cc1e881890a9d080e223862528464d3469c828105aa19dc44392770aae3254a0b86de839718940e893d502f6080c9fe875f07ea0ffc11583df0396056c0de87552295072e303855b26aa072c2fb422ba7aa0ffc101817b0c4a45348a081c3004614e404c80ab20ae13dc300877083f7094c0bc405980b205e61928327063242c40fe40598626110c9ea817905260b940fd822b1192024ca0280f10c4a4424937934d03a208bc2ab849901e6305c126810702521cac1198f051bbe01641a680471cb60eec36c8ef88253181c0a384970b0604a42c3424d814235b42c78001282e46142828d77043e181c119422f8626110c9ea817905260b940fd822b01261894884934d182e08bc67790890e8a0a1c14087130e1a06d428e8ae1072e153c1c19446845f05e4221831327aa0a4c17281fb045623240498625221250149a68c9526064f2c1178281036a221c842924f0b0e511c2a784e904670c9c4ae4179862623540fd80930016110c9ea940524de4d34312836503a20c4c30b824d045e05e42ab8499095e03642128d1f106e18cc2fb823306060a6c64a821f271a1aec4f24179849a49bc22193d50c2e07ec0bc82e8849b110c9ea81fb280a4d340e8824d060a0bfc64a90e30e8a1e0c38a8b1485d3024c140822f184613ea0bcc4430c4a44249ea81fb280a4d340e88c450d7e192c6778679192a1e0c181817916290aa628d8504844736340428f7284173a8410582e904f6099429f8541073e133c0428f8b06963d1c7b886790d364b344938def1f0e199c3288c331f0a0aa433782230d8230843e887350ef90e7e29f84d91b02362c6cb839f0e9236246ca867b259a249c3338d471b2619442a18c331b21150e34e8065041619bc11186c10fa22b7c34a87350489150629f86a10a82362c263919f1b11150635084cf010a467c7b8453f9b1a133c7c0434b9f121d247c542e98d463a8413d826505d236048f18d89007219d46c692b31a9e1afc33b86791b2236543a48d971b320d2c3b08d928697082c34b805d0d821f743f2864525210ba6132808505d2478c7a242e98a82021435180e11d42082c8f18f73256638ac35f86670cee3dec3a48f7d05d237b43b0853e85d31a8c3338f7b0e923df435f86771eee) (ReplayFast.packedGroup 6 0x135c0508d0f0b3e0cf44c840b587ea4cf2030c6490146072c06482310d7a191c11c84bf005619ec33b8777007608c42a7860904ce09e40339269018a0c8c11980f700c211fa051c0a3047209e4015867d0cee19e410980b50eae23c2109c6bd019208e413c89e90a9e19ec33c8677134213644e240a38c8e1af411c84bf0cee19e40518ff9098e0a9a051c6bd0cee19ec01582390c8e12fc3ab8fa9098e3e8a030c4451ede0c1c11d81bb00c1019e01d80a300ce084a11cc0c9005619ec33c86bd0aa608e4a4592c31a1e070c14cc0e109b2264211cc6bd0cf60e82064c0c90d7a19ec323823904ce12fc75d84c71d7108e611c8d65010a3ae211cd1bf0741032635e802b0cf619e432380c904720dfc14c826b04f23e242638f7a853319ec323837f053209e43ab8232853319ec323837f074108e635e80c90cf6191c11c82991c2e02146a5429984f212fc07b42398d7a00ac33d867904720a643ab8ef9010a35da14ccd69010a3b7211cc6790cee1af42a982a324d2177c16b8631019208e42a7802b0cfa19ec3238279097e0c2c119802d0ec21da47b783071a520a641d581bb0126034c4b982ff89ae028216bc6bd0aa61ddc15140a38156028c29d42a38d7a154c2a78609299618e2135c26b1b4a131c6d7426b899e02147e442659a2a131c69042339eca131c7b340f79c56131c71640c9847203dc32386bd005619f4189827d097e19ec27a86bd005619f4189827d00ce19dc33d854f0aa61824119805901924e7c07082868467458c86e853a81931af42a9854f0c1219dc32489e9288e03240e5821384d6458a07bc23901ee0c9406f86470d7a00ac33e831304fa12fc33b8213046634cc01682ff117e0c9c5a442338cfa19ec37d8ffb1fc253ac7a04213847200ac33e831304fa1af42a986790456000406f83130eca1ddc934876120860c9c11a40f78c8e1af411c802b0cfa0c4c13e84bf0cf619dc1928ef51e0652ec756402b80561af433c86770cfa09ec1518213258608cc13280f70cca02146bf8d871ac2370401c856b091a209c56f805d003636fc79187611b85084e01586bd010a00ac1ba827b0cfa19e43328d6305ae35da07bc02b0d7a0214015821305464acc1ba827b0cfa19dc33c86651a9a354c16b8d548057084c15192b30cf6385c234845f06ea099433e867b0cee3bd47528eb9005652e437d87d11dee2b7c3b080f70eb911a613d867b1ad5117e33d8efc8547117c33d82a31ddd117e1ba86770cf609ec15184691b4219e46d2845f0df6368c3b087491b4d11a635e84ce88bf0a8c13d867b1b523f2c33b867b05463f7c151867d0cf63cf435e867b06ea0a8c22f802b29721f4456f8c3b1a7e0b746998fe088bf09947a7827b099e360a151c6bd010a0dd413d867d0cee19e433282a31afa36bc6d682d7807253b43eb882b0ad608cc24642a38d7a131a119c6bd251e084e33e827b0cf60bb4754837504ca09dc33b86790d7a199422182a304660b5c6d994b90ad61f5c415848d042608c437d8db525ee472a16bc0850547110c7e78d9f1ea252e415587d10fae2b7c3cb8d3f1fa24bdc71b875d05461a6c2418fd524420b5a221c4431b3e133c7e34443810a131c6d54437886e3f3a212cf5109963d4a1e8c3d11fa10dd633e86bd04ee082a165d1f1269500b617f802c846702146db422384664522109c50704ca09dc13d867d0cee1af42a78ea904260a844f4805f0fa22b7c1ba8223084a0b2c699802d08460bfca22916922c510968d3948a844719ec11143758d7a09ec13b821313d2141c2a786470c16181ca2290db08a61af4283854f0cf219ec13d864704ee27a4a2290db075e19f475482a100be1f4456f82650cee0b2c699802d083e0bfc8a4834304650b2e1658dab1b0a4a746da42cb89960f4469f8f52842719f4283854f1d52084c33d86770cf2191c1ba850b0a0e153c109947f0886109406c82cb0556114e6c684cb1f010b2e283947f0a9e2d645ad8d0f014200a4165835300fe36aa221c37f21b62adc6a843759f1e36cc21b948b06fe436c6878e39156e04141ba89c4886f3f9c2658db2884b35242658dfc84a72bf42bd80118c8e094c00890da88270e5478543d189963fa21ddcca9010a07221d7cfeb1b6e132c7e94079876601e21b7cb590dae2fe21add25326961dd218dc479154d0bd617a8da109a636f217ac08509a23f62056c0ad0bed0bb675494810072367a173c8d3032e1d1451d429f9fc637da129c64909361412104ca970dae2afa100cac5025604b65d3812d154d077e2668d6c83a73f5c0428dba8393094c6b841ad89fa18cc2818f0a829737542698dda81df04ac03940cf87c23b2a024c659260e4752002c62b088e00148a1828d26e208c47e080e700e60014315844725de49a429c803b019e011c8a18127239e0d3405184b303a20ab42ad80ef282a19a43338218800b08c40028176806f154c77040059f8208c4259862b088e07441458037000a18349ff8d3d0092154c47e8d1e806f473c0c293dd1f8249a411880e903a205bc23082dd006e052c08140499f8208c4259862b088e074416e828d02de01249ff90370009012627f82dd1f8208c4223816f206e0b740b788fb09264f7425981d1000a502ca0a82f50092117ca08892903f90016395800502ae0d2472d41a59312203c30b418b9dfe)) (q (ReplayFast.packedGroup 6 0x4161bc805b033a07c40bb80c7083a01d421d801d08aa07b402182ef0c4e073c2fb80a70a42032c18f830f064a04ec0b0824b02121d846fc810508ea1552084c91903f9041631387612379032e1548d670276058413d92d300da0d8440040c7a7420cbc063880502de13042198015049e0b7418980cb03e6057c11240cb80ea2272063c015065e093c0b782dd062601d41bc80c70f961eac08480b1292e4284a5989010195031e260816f08660054127805b03e6057c09c407da062003a03ad3a100ea00a412080a1002a01f40b2814280fb041400a80750052054c01080c7070201f49d0824100fe0c4c0b7832d0982093c219837902b202c4646818724ea45140654187a2f20d3496280771c22420c70c4159a966525c8bb4153a74200541218105902a031e9d0801500ea01f41bc80c7020a02841928291042a21bc0f440c7802a4e8403a802906f206541078241010221f203ed3a100ea00a400a807d07aa083c0ca88a51d0502061e483c3061101f6197828a80eb4e8403e841d002a01d40638153033a49ec1ea90b9033206bc0c7808106f20734671415380ea4e8403e825f0481031e03a93a100fa10740a9825f06a6428442880c712da205409c805a82a701d49d08015102a09940d78187031e21140a980cb86421b941278e1e80eb4e8400a807502b242c4065415980fa0d4c03f855102b2054c89f80fb20b64cd4195907f061a347c8b184b712bd054e2a8807d2396154419581531c3505662a88159049e0cb4432415986a601f468f946f156e06448b1826080eb4e8403e841d002a40c4850927510a2070414490c900ea01dc14682ef032609940ac93c3050234243264193883a0a2481881c124ea005414690c900ea42840588851274201f49da831302de050c2198192851b4e841bc428983820a341ed8288851b4e840d78240851710ec00e428983821074428927521424e8400a8265051109860d382608513031c0ac872b02c20a2c25b828885171954395415985de01f414582bd227e056489a85271e210a2e1a4940b051301fc120426588c6016a130ce09020a39f20d7c07d035e148a12fc02907ae47b2127c16f01c6050a112d1cf04620de439583491c464e1c112935b1089089637283211e4104e619784c102720904118816f08660c4c11290a10162064e64682dd056a064a112c6e506423a1c1754139846205bc26080e3065e473c23182dd08c2116c120837904860594050822516de275412783a7108a1b9419081391c3e0734480424382de0b7414d423f8d020ac2086c10d0132171211cc32705f108862688d8c821b04342a98220821b444c11081810c4218cc2e283d90a5234d49aa894d007a165c2f88771021a07ac27d81f587b200ac0fa422584be2dba110c41300a227520fac21303ea1afa109c02b211107ee69384d1184d074e9d7847283974d24015827e81fb00ac33540ef817e2d3c05d8abc8193037c0588dc68183280c4d180c1138d030e11880b10176428403d40ad8526247c183408fa75e023a051c28d07aa11ec118801500f644a41b280730c5640e48e783c904620a2c144807280cf02b4215406588320f6c51f822928e20db401640618c161894061405f8a2e012c2bd943280bb03bc03d40518d3e013601586be805b0cbc99f402b805a19ec35e8051237e099c33b843704c203f4026802b03f61d8437d83d11b6900ae01686790cf61af402891bf04ce0ebc015874b06ad0146026867d005a3aa4015867b0cee19e435e864700a23ebc7e790051eaa00e495f87d115be017c25f837f1b6638e48f2805d0ec23c8a02fc02b005a19dc0288faf0cf2401433e8ea90cf63f3c01c92bf0fa22b7c7aa86bd086e3f9c13c80651876084c8e280c880a30134016802b0cfa19ec33c86bd00be072c699876105ba01440308067014501867b48f9f1f4a09e4030406783a6088413c806703f61f441c4869b1a5908863a58f9483a73e4c13c83ae80a3072c69982dd009a1d8433e802d1d5200ac33d86790d7a191c33284bf2916436c96182ed0b1a01440e982210fba1f848728813044a08e47d98e931f6a1a6c384838f0e71088611f82430d363ed41c38e988397017c33e802d1d5200ac33d86790d7a191c3328221097e0dfc96182ed03960994151805d1c6638ec9548e0a854702146c2405d80ba02146da42659ea23f4402e8e3683971f74872822503961f748728225047202146cd423986a23c42110c67b0d7a084c13c844284273dcc2638f8083a73d347ac874b1eb5017e33286790cee19ec015802d0cfa3aa418982ab00be1f4456f86470d7a09f425f804d03a60b8437d8fe918763d5a0e9cd330ec20b7475e8c3b1fda3e943a58fea80bf017c11081cba9463e7a064c2dd1a66400a026c02d0cf61af402d804d04ce46fc06440fd88a63dca064c0fd1fad0136016802b0d7a0132051cf49084a09e46c2405f8072017c2ee92bf1f260aac80240679d520bb41d792bf06ad01862658d9a809b19f4754867b0cf2191c3328fd71eba3edc01c82250fa22b7c0268d3305ba30ec7f784bf03a5013602680dd200e03ec02e8e3e805b0a8c0648061138e1af433c86770cf619f401580c9047209e4133854f0462028c01d8649039618c43048647097e1a448188067005a34cc05a87750426233c89a914904c9084e11884d901c2) (q (ReplayFast.packedGroup 6 0xaca166c023124a246c198829d1a660aca0e0c1770382156c2a782898a2e0a22102c2050dfa1bec7f842b39f0e3e0c37c8f8481a7034c7d342ab9d823afc37c8ec285370a6c04c82ab26460acc04c84bf0406218c1ef93da858f02642a742b38132050c2ad82e10366220a155c29b013213ea14dc09900561afc351821304f600043a88ede84b70a34081854e81a7134c7ce40a781a6036405382b2847f13347ce42118d460132045d3ed011507fe0a082e703f6002449b41d5820607543c841cb84b620e441f903d0f8613aa024c143009106e60a1804d04260b7a0d6c41123e904d62ad82e081ff050c81640d5809a084c4974049828207fa00cc1ed0242040c00c81ad130a013406a83df009103560f68103035a0b8c0bb8019059e261402684f10b8a0db43728c7505460a6c07f81430386130c06a90f709e2070c2619095096e05dc14d80fb127204d4184882d284903560ba8143058e0d34021816b059a03540e5947127be42b20d6c1ed02ee006416782fb037206cc155923710ed006600c817703da040c1b64019803206b40df81ed020605dc11f82e3042213bc176875709d10b8e4c28099009908462d38132835b07b40818177047e026413d81ac803307b40818177037a00649718681042208dc2d382e302ee0db49148f3b1e650b8e0bb82f0842300640bb81ed19ba040c7a192e3038a0edc0de817b0546050c35984dd0b521b94399827706fa0f8468f88e513e64524205875b10fe208c48b89b6803307141db81bd003205ec0f681030bf205dc07f82fb0cee31d41b686e5130a1b7c35f890b07c209c42d286590b4e084479983f5084e256c05880fb239603ec4f9856d28f20b8c54d40498286098402486e4859f012c8754049813206d4155876103da05dc39589d50e761d9402489ab0086169418640498e5617a487582fb0b4a2e1c02482cf061b347c184d1491e210c1e067835a85f3033c3ba42ef828615e2176cf9f098e3e92117c6ad045d0b1632a855b03660b9a002c2c50009074e0e9800485d7537c002406180c200120d6c1ad000900c60188004825304a400242e789ca0012170d26b00090b76297800485b74e7c00242d787060012037c06f00090b2620b8004837706ec00241198232001215ec44f00090ad626f800485674994002413182620012158c34100090946128800481af035c00240ff81fe0012156c46b0009081e103800485570d6400242a9868a0012153c3fb00090a5e14b800485470fc4002429b876a0012148d32700090a36994800483cf079c00240a5814a0012079c0f30009018e0318004851745cc0024289919e0012132c65b000909862ab800484bf4a24002424fa13a001206dc0db0009092e46f80048493343c0024243a69e0012120d493000908c69988004844b402c0024219a97a001210ad4850009083e4e7800483fb4ebc00241eda34e00120f4d3a90009076e9898004839b4c5400241c1a70600120d7d17f0009064e99d8004830f21d40024179a4a200120bbd1a9000905b68d0800482c345bc0024159a2d200120a9c7310009051623780048287188400241418c0e001209dc777000904e62a68004824318f400241158c720012086c637000904263198004820f18c400241058c160012081c609000903a62668f0a81a313442698d88819f188c00240cb800a188c063c44501f9028ea1788a2811f0014211860b08aa001405181cf084602242228623011e092c194824905261f649c482b3019a43da051c005039e108c0448623011e09240ed80d1271243da047c005011e121c002808f00fa01ec1f183ab0146108c16d81cf0c4602242918121032a1fc469d90ca81470ca405140c39cfe164476f40a3800a108c14982db0c1607b4a079362810313cc10c407fa136122a03dd3a1000901d603a83191ee101d618c80851b1501ce6c684d10a7e522c7c64037800e496a002c005046100762688f82800b00141208177006e44a400e816f065a050c127810d01f61f0403a80a0803b05dc01b843507ae42c40748465003a07f49c082b4803b00dc1c0801c806f03a40398177010201ec05182eb066a118c1de929b006e01fc1c886270dea0b2447b847702ea167c287407f82ee42c405180e908c60bac03983bd006e026494d832d08b6028439b807f17ba0004306848f02861d8c3ce84f109e634f48a182e728d9028e0bb82eb02f201cc1de80ce810305dc063843b117901fe2da82c880eb18740bb90b102f210cc07181fd01863f7202ed1590899016e03f8110803b050c05182ea800b078c002801d028500160518177002a01cc1a3808100ba18a402d830f063e01d41328005253501d60ce8015087249a48848e4d27fa464a02dc17700b6005403983470c5210e40e882dd02de00142a88ecf064a07f420d808924d2442483f834302061fc429e864b245100760bb801d03e2275403a816f04ca03b403980e30792385203ac1f100ea03ec0a28b01061d01d61cb801d833a07c41bc8627003a01ec02e8073055a05b420a80e500ea032c2a9940b0e360ea417540cb995a395470d93ff08fa437203ac5510f8239549f58140803b0de400e86110c1e15441a48114803b06741bc81f102ee10ec063801d00ea10740e7805b0c4e07b422a804305de17dc0538521019604141a4872b020e3c8413d86ff1e35) (ReplayFast.packedGroup 6 0x4e4040802d005202a41eb8509261e07140e180d907f2012c0b9821d015e0cb407d40a98086005c040802d04be33bc16d856902c1005e0168029002e048406d84db017202a40be825f07ba00b485b80cf05221dba071c6590a3d02a622b845d07ae0f74158802d008606d403b84c3216a194ca1b840900de2e140cd811f05c24f6c134406f81520bcc03740b9802e00b48578043038a070c08b8077098642d405c819b042a08ba05cc435075a0fdc9874017805a42bc014804308c607140e1811700ee130c05c81030272056417d844b0336123c00b815a817300b423181c300ee42d432886530986071408b846108b642bc02180b905f6041c08480e3033607445c289630bee159c1448147260e51aa071c043002e10bc09940b988c6070c261804309b64002021c04304bd028e0fc804c8087010c032c13b1a31010e032912900860a2c1098139065a0cbc0b786e5005a00a406c80fb0142033c09d814505b607a414886e90e5e17e4071819f05290196016832d03cd010e14586a1233d00b60aa802d04b60132016c155005a050414481770ab6138427380a30c9a1c34124402d87c205540f581c302ea06040bf81c5023200b437280b900ca41fc197815b18fe4f2a016c15503d6070c0ba81c50232010c05c841b00ca2bb401640438086179416d4043851605540f581c302ea071408c814301da0364021910303fa05aa076c155051613843269397039a055414584e703d6046460f813b028a0b6c0f4846d0dd203b42fc816f01c6067c8a4901681c751fc104801f062e038c5ad8e230ad6385a0aac15505de07de13f84ab02860504144855b249a19540d981f685df055404c817b02ab0f840e181550102169c12f41558386071408b815505db050416d4155809604ec03d815482fb02640be4289a60a0bb45b6818b847e0bfa049c0930315035e0a083df01ae0526067811481af035c1768149028229540df827300d20dec0d48573051206ba06bc14905c2161c06b81350bd61c945b683df037e01a417780510d7e084c3288c9507da066a177cb6d029204d48e084fa85db153c0ef42e78a46038417384e30186195405042e782ee078a103c0cf04c100f6103803d11ba529c90342cb96f202f454e40c197f202f456040bf81820b2c05f80bb157d0b2e06080bf16a5004617d8011046d05462ad81b902a10ab62e987da84cf0f2c11a422786be055a03fc67500fe089a074c0e91dfd094e0a185ab249216b2068c0d10391080609a865511ba0202097c27904ce29ac185412d825a0d1c097820082a30bec09c81c8827b0cc414e808482270924391855b028204f40a4851302a2050c09c88fd0372020408983bb0bed044e27f8501005e12e401140d7828204f42af405f95c649a200dcd730036133c781402580be122200dc01b0902084417a401b81ae0e540128253055a46fc7af810319623ff428b82cb1e46006c98880a10b263a6a00dccb10b1a050c2fb859d1d360e3c00d87e10f6a044c3a48e71238e4032156c25301ae32c4a4590df000e50cc16e851702ed094e1ca82111fb1035e6588ef50c82050c12980d70012001c86d89670c8e12842bc82ac804b0e546d08dbd0cf61a8c173802509490b9e33d8cb12916437c00384a705ba145c6d942e38d0a20a42528009000e19044b382ee85bf168416586ad2696094c86d800701ad0b2e08185170595094e1299106859b12f425d864706d50b1608181ae857b1044383411b8ab6046a159cdfd098e37ea102c801040a133484640ada37e02b200ec2b3099e0072159cd8b099a363a0ffc4cd195507ee0a1814121dd062e0c58d7083db033c2bd418b899e3c0201bd345031607ec0f6854f05f601b401b418b83da153c0c541fb83da153c0c58019095907b62a78f4303bf05040d74021804244aa069c1ed01a5034625f84fa810b03447ba80851b1d07260e484d1010a3bca049c4d103bd00de04d809301c20d4a008c011006e437a008c2a30c82156c0a1814103f617dc00884a515fa001c0ff42a3a1e612844a084a30c8e009411b426d8286050447e41f98d3e1a84328864704b607e413c827704da0acc15180a1049e0af41d042a38386071408b81bb0a9e16341328107192a03f41f6840128e22c840ad834b074107e635082a30c9a07e215ed4330716012c0e241f980521a7c35086510c8e06bc13b827904da033c64a80fd07da05040e181c5056651c40fc42b3a10a29545e0425b8d42097a11fc27f0956050c081826102f6156c4908655058a093a0f5c4ed051505ee0f5813b02f507b60f684c71f4107b625584c9047d07ae12d812082f707ac13f84ab056609ec13380d5042606e4026806902ea05ec151869f012609e42a78001059a0af40f642cd8ea208ca15ec12701f50ace0f5827f095613ea0f6c92506160a720f5c27f0956050c020838b12824dbc08181ed022a07ac28b82b3059a1b8c13182750ec20af43b28fc1059f410c14e8800859b01045e6838b10ed0b160a188f50b3e0752159c9410537040c16d427f82860a6c0818115027609fa14dc29b0132024c25284a307620b1213fc08d053606a404c809303820e2c5e6827f04ea21da13fc1431f82024c046829b013206a40e0838b12824dbc2538647097e040c0f681eb0a2e26bc16680fb022a4b641598761060a1b8c13f42b3840a)))) (q (q (ReplayFast.packedGroup 6 0x8606791c109f603f42228447053a0cc4054808c8007033c00581b7089200849888025007e010400180c7000f0a7419880748007033c081867b2866518c0658699000e0a74198800325ae01ca020c653009900fe0109311012600960109311004a12c401f821309f500fe0678069020606a42fb85170219009603480212622009427d94d10082045404d4025801606dc4e38051064609e40aa80a904790086067800b036e11244e38323004200940bd806901364b44020803f12e60aec0db800b138e0c8c1818275238604ca01fc1b70016271c191844904261d0c181823b04ea034a012c0cf036e112400589c70646008408180250426167c07b8236804b00940288092804b033c0db800b138e0c8c22490f70662007403a804d25b21a9404b4021819e040c26180772586167486d9243024e27543ba8c950662100400981310bee145c042400b819e081c01080250422015400584c3262201dc2ce877502aa32541fa83ff0802004c0e492d9028e10fa009c17b219d002e0678055040e009401081b70892004c4ea800b097e01b4991817b17821dd404d920b047600fc0828f3b08cd002e0058207004a08440e44013840e06fa005c0250042081c1668021040e0094032821101fe3714009800b000e127c12981bd10c5004e1038025004246fc10884a70c8e12fc86d801301c24b64141899300c70f7c0ad4055840e009403280210ed2490c0038055094e34cc19480ac80ab0094354820704220342012c0cf0042081c012806301fa01541fe83f507fe313c8a480c309d209ac13c8273116202d2061c0cf02064b64a3183e70a4a0432031c20701260084103806329a2009443b4063840e13ea012c021040e009427d820700420094162821902fa09d40494025819e03f413d827104ee0fd41ff82d1016a518c29581168043033c103802101861214a4580fd07ea0ffc012827b04e209dc16880b50a5614c408b4025819e081c06180fd08020ffc1fa802100a232540aa804d090a522c0818151021a035c051842f00c6009403c83a080c7033c081810d0b0e018c4194151941a06dc224823b032a0d52061c0210186218a08ac0e90265030e10380210186283406780c30206043408a91c109f6145c2bc81a900d23a0208ac0cf020604340a884fb02d604520a8c0cf020604341ad81c9080204562b992d68187033c127847706e609b492181510eea10040e04021819e00843a181b7040e030c109871b0e66040c08a90310eca1d842a289bf09361a1c10091bf0bc24c8c1418281072a43141db83130eb61fbc9af4021819e081c061821302064d2c27d9183022a043414487610a2e32142bc802102d5030e10381cd0426030a0e6c20726960924021849b0a89030e06782c5040e040c08a8761190a07340498021819e06dc224826d141a13ec24d8525025e0fb4010823b018609d410241cd840e024c0fb81bf89ae28320dec5452719063e0c79210836f0a6c4f940f7810205ac96b404381ee010a0dac26d02a105b6067816c82b700cc0ad4129800e04a205cc0b9239d06ce0a08c3080ff136c1714039807201fa089c113026900a601487f48363005c5f041ad805206f208ec13b0239067e00b8bd8820b0414203403383fa005c019419b828216020c5c41f05a504b61f582c280c70504031411b8482092424b84db2326046a08fc11f068e04b4395801702ae1c8472d411f868e04b4395801702ae2fec56283c90c0a047c2188e6707aa2f1208fc347023d062601481c2830f1384108405d80ba06c20bec52511c5056e0de89ab02b5011e0238a2c8023153c0084097841609f2048c0970122008a0bac2ad0579046e08d94f482e7005c1b24143819e17da097c041266d03de0a18250811b13ec010808c807b00f406781050a9e043201ec07b206206ec1d0803d09f629ac13d821300a209e40978155053a08cc07b823b04ce0e320b3c1cf0a4e076c0c384210696059a0b7c70f0d0a17dc2bc869882d705bc266816a82df30a42678d1a82d713446124161922e10b48744155819e3ef20a4c4630229051e12e9310826308847c6411f802e01ec0ab831b025604ec72f411789e2110a083c32f048503b60d6907724c102a604c80a88173325493480dd096202ac0848fbe8153062c07480b90a9e02a2074c1b7005102e605c80a1047e3b3c276854e8173026426b40af85ca0002054cf8d0eb23da203cc1b3005100b617b8d39243500a604c8029095609fc8e04029805a473c00b8029020e04242a7823f014202a41c28e8109f61d84468852703fe01e40df826f04c609d416a8765059d02a6014854f047e023605082131d0101e628b85f706964e3a014c2b500f2084c0144079856a3a0405040438086019608181488087153c78a402d805a09fc14684ab13bd00b604c802d07b201e4016809903ea0f640df84fb238e21da016c0a1011a026406781150282040c4a0802d03120ecc27d402d84ca490c7404017802e0a2a014d1c101d1005e00b82db02060b1a00bc065005a005c2318029024100b600b8043005a070c988823700530a6c2a740178276010c00b823702720204014828907ba4e74971899f28e100a615880a9225208945c28439042a05c4037802927224ff2014c043002e08dc09c8081005a00a4254815b0c960714a1b92dc815304c40218017046e) (ReplayFast.packedGroup 6 0x477c0448bc302c63a3416088a681130d4c88980a102ca022474640c981f603947134089841e0e949bb402580fe097c20d8d370656033406a945b004a022203cc01300f2020e21680c317f101e600b8bde8027081c009800e8053040c0d7811305ba070428c86cf000e01e40da400f820606bc07084d709b2028406480070126149c28b800f05ba071c0418c1a801f040c0d780c9000e145c07a809314da0e5465782df001e218c014815a819308fc1368a6c80270a6c0f882130422000407084d709b21d44050824f0b5e2f6c536815f02fe06040098411014605d406481608117104403a402f8f760212011c11721be0bea004c24f0ab6050400484b7005e022c011405d808200cc058805d01ae064455b808f08fd017602080b128de035c194847e8007017400141358596000a067c0cf02cd04ce067816e818303040014131819e0522096c0cf03a9022e067808a824b072c0014115a6b2000a064c0c9000503be077800280b7016c00140fd819e03f202cc0590005044e067840280d701ac0014067819e019a088c43d000504362268002820b1e3c0014101819e0ee207fc39d000503de067829081eb033c4d740e5846a000a06bc7ad0005035650f800281a73f7400140cb87de000a063c8b30005030e2a38002817b0e4c00140bba856000a05bd263000502d66e380028167347c00140ad819e087a04dcc8d0005025e6628002812b033c5e3408d9112000a042c52d0005020e0f280028103033c9f6407f819e057203bc0b7000501d6820800280e702ec001406d81ca000a034c0bd0005018e088800280ab04040014045864a000a020c327000500fe18f8002804b1c54965401d819e02544f280b309620baa00dc0cf24d2111c02f902712c50066067808104c20b2457480e30e56258c2bc4011819e03f400e400f819e040c08680930392167496b400b819e111c130866901fa024a003c3a1030e0722001c00305da0474001807b0276005c09b400393e6002c001800f06a6001c2df8a0c801312d4351826d0021001e0678003001e0d4c004815301c2001c3a1818f049e438489040098012001e00389ea8013000c00780490ab605041a983cb13aa1d0c0fd8367088216f497086c9049e141400480190406000c501818725620a7a00cc0cf02be000c007835307960e6c033840b140e060c4db4007800e002e0058a0a800f006405080031406001c00d89c7134e0aa44d1401b800e001400c80a1003610a4001800f06a6280c4d1860504360efc4f1881b004a20ec09a848126d6281a003c0190142006c001800f06a60f2c5018007138e00fc4df927f10361eec41d89b71346058c15e860506e21764092850d090204d2003c4290006003c1a983cb2762206400389b6807f000c00c80a1039e0124001800f06a626dc01f901d1032001e81e8006807f108c11c86d3011d006e00d800314061b5c4e3800b00320284214800f06a6282c4f18af11346023c154823913ae06844db40258016282c001800f06a6280c092814f134617d41df401b8006280c0058019014210a400783530796282c0a0855b0036268c4ac80b1019e000c50186d7138e107c368822907720b6200dc00b186a282a00cc003001e16fc1a9400b8016003e00784290035003e0079129003227aa00dc01b001d00661e080190822003c8e792691f82057c5068737004a278c42785b5100e282c40e887b09ae275c0d2825901e212640944025801e3f04506873724d2037c8e7815f0782006420880f313ae009402288c2804b0f044eb8239025a1bc45034019889206ec4d1400f889206ec4d180031406269c4e38025136e003c01f80a10b2e27ac447881b0f760dc409283df0452252c639836906f600649a88985069e10140fd403f885a000c50189a7138e104448389eb01ea08e4228881b0f76085c1b8400f936e003c4eb833f140d003e4f189b712fa206c3dd943f1416000c5018371024a269c4e389e3078e000c007832913d611641e680a1048204d40fd8177230601fc9004025800602c45018055007e01040128958808311240dd89952252010202ac003089206ec06c8055083e516ca22806306720f4c59491650105018e031842d089206ec058804193360f040204063885a000c22481bb01b20154a2d94450162280c302837712b2515c18983b707821efc41e806303161b449be89e680c7000c0dd80d9062611641db841f28b6511419c8b29010501560018449037603640588a0300aa10b4031837712b20c741e083c713b2003c4e4406380aa10b422481bb016226641e3804080ab02c401f844903760104012c3c1004901060018a0312b2268a01fc429004b26dc00dd12913d5006620f83df04520dec15c836d05b1002e00185cb06a5001e8788a068007033c13081b70892002c0018019058a001c2ad82490372044c21780d0800f00840034019800600640e081be8033033c20080fd072a32ba003c0192916032c0034019819e020409e844506b5000e020800b037e06dc01f81d3004a000c06a8449003204f40e18127035a436c1ef876e803306dc00581bf138e00fc0e98041004a0c8c00180d508924b6402a801902623aa400d8331055e049c142947521b5015606781bf007e009400181030a2e26bc0318188808306fc012800301aa024a01fc0e1132500960df817b0531)) (q (ReplayFast.packedGroup 6 0x14007400980060054372890504aa3772002c00302762e1400a82d705b6048c0a0811f020e0474372890504aa381a001c005001a000c15481e280070014006813f000a03840b68005001a05040ce8003088e49a404a8963282e017a001c00501c200340ce800303be07440fd811b24d2038c4b14003801a07440028049003e0384001819d00120824772819d000a03840068013001203640e8804903f6111c02f9269239e258c05581850d9a05a4048802306ba0d7c027401f80060f2c152401381ee0012006c0071616001c0018a8b0796045440f886d000a0104070819d001a078c0b680070842108c1fa801f0dca1c0437482f90e860082006c005186a078c00383cb0082001407081cf022a207c43681410ab6004c3a189d5049e1ba435480810dee023c3808703003e1acc09c800d2001004e0028177033a0f8c1e580050082038409c8ecb05ce01740ed4005800e0014007c5cb163d001600780a5001e001439580250026018448283c90056067477485bf07c60634050402b920a1c840298b5a804b1cac8e78025002600143728f20804b00140ce822312ba0f2c08a881f10da004c38286e50e8e3b945b4800080430f8c7724013801e06740098179019e19a401e40138496003e001800e800b000c002800f8b962b12001c0e1002605b400385bf0142008420883cb022a206c3dd802503ba174c2ea81d900ee004c07080b7103a1edc3fe8819214e010400782a1033a2c5c4ab85bd00122fe45df8b9f0006043c1d1871f00aa44b42a487870dd50096070801302da001c095801301c200841e5811510361eec05b800f03ae067458b82bf0012078a009c02500420f2c08a881b0f7602dc02087ed17f616fc05080e100420f2c08a881f0f56010400780db0a8a0a9c0588012804b001c010804107961fb458f8115103e21b464a86e904ae1c0a010c0071616473c070803702da001c58581e3001e038401b85bd1766156c0eb819d17b200243028b9708e206ca004c447083e07440a0855b0b7a01240fd810100ce33c419d8021004a125c24a8023001100962ad82e10f460922011c1d103f6125c24a879b006a05a2010c1d1088e107c0a0806701ba475c970808106c600c2007c021001e2d24011816d01c1008e37281d701b201cc5ec8a431bb900860038021001e2c2c5f0860323a60232010c00f1691004e011805a801f0f2c08a881b0f76003c0358041103e1eac03981ab00c5003e003947b0796045440d87bb010a01043f6819d16b62b645a985bf01c2028424781390b7a5054a058b3f101634940078f9f00723aa2007c4290f3e0f1440d80b10ffa293c1744007800e00ac0ce806d03e2003c00980e10055004e09c81191c36028418a94cc801f003c09d802b002600845ec400f8056004c0f8800f018a3c52007c065028a1ba412f8733004200ac0ce800f03ae001c036802f011200945df8b79007e1f22017c021001e075c5a980bf008a001c007806d0c3e034c05e83e512fd00ae007800700da187c0458021005e00ec010802f033e0e5408181f1035e00ac07d844505fe03f411f81270392027c049402b800e01b470e8c5b042200ac05184d709ea21cc05a80a103820e2a017c17314bd0086007800700d2049401086fb017a026c3d483e5005d0086007800700da187c063935307ca211c3e78096802f03f418384fa801f003c003806d0c3e013400b8105085a010403a8a97013610340588933154d005e010800f002e010a026c021001e0134021800f009a005e00b8ab8809b003c003806d0c3e010403a83e927c22a72021c173142500ee103819e804303840f88007004203ec0f1800f00da008c01d813b04be051463b8d010b961b240fd8ac48077004c010800f000e2a643a08ab0804704640f1402183c6008409d80430276003c0128a9701b21b940888abe8043004c55c800f801e028401085bf014200cc1cf4021801e028401981e300420d4a007c023000e01ec019806d0c3e00ec1a99031001e297a01dc01300f600de2e58be0804701ec01981f100460d4c00980c502ed008e08c81cf005100860b684d68027001c036861f07960104457400f96a201d2003c007158200cc538801317be10b41e58115103240f400780eb004207ca007c01317be001c560803314e20f2c08a8819001e2d64149807d14c611145e1833306520a3a010c3cb034e0432007c0130542001c5ef8ac1081e010447f8033103e29c4436905f07960284070800f0066046461a836f0dca1c0477286e913aa0f8a006c55b0066502ca0a812d029a0034405400f800e2b04019800e8027001c03d8ac0800f001c1768007002e003e60085cb14e1001e003820701062f7a003c01303ae008c2a7800f28ea149c01092d1000d00862a78527000e08fc010400f8046153c01b803b09ae003c0508211047e375c2678d44807701cc0098b58806f0384011854f006e145c0098a31050e296403980ed187229b426b82dd14dd00de0118013000e0384518828700e6374413c814a804700dc00981d7009a01e429b9475014e00ec011407981b203bc1598211049901360d7810302820a8a01bc01300f206bc00980370a4a065c02680d080f3040c3724013802601e41a9807f079610b405d8bf880ff004c5ef81d7027600940f8801300f20d4c0eb82970192106c12f807f0d4e) (q (ReplayFast.packedGroup 5 0x41448003000a002409080990ec203cc0144005803e001c00980010512000c8e78171271a505c0098007003a03cc66140038026001c0008289239e05c422391d705f2003400e856700424bd2000c0010016000c2a780088007001c00f8cef230a49a406f91cf02be028400186a10e8a1c4c00d80110b6a00540658004803b003c00380130016008a00dc1df09ce066a008c013014216d40d840038006004200ac01f002a005c5558c41154500460038013002a49a406f80a10b6a06c400280cb158900160058bfa8007001c0078013003e002c00b80030132473c9348011005a505c67786df230a00943b080df02be05040d2801b003a13cc05686c504b207b4346809d038a0edc155820d045a015c002819f0d56035c08a80271032021c40187950f261dfc56f83370489001600b80070016005493480df0142001406b8115018204d440c861b03c100160038017000a49a406f802b01fe2e5a015c015000a2ae2008c01f0026002c003800f002e505c67786df004a1d840088141003602b435088008023004c00b800b000e02a4008866903dd00460098017004a004405487610053002c0078007062249a40d293fd01f202e44c74011803e001c009800f002e002c054941719de473c2238259034a006c008801d0d4202b40848ece804b007c003801723ae505ca068cc28047042400d81428043001c00f80130142135c8e7817124d20964078800119de4e341448128803f004c8948006802f004c02c8006802b00cc009400b802a003c00382c50272111c7e080170206145c09980fd001603a443b4015800e0b1409c84470cd203f427d812f0125004e003800301cd003e0e88007800a001c5858003000e003c0198a26801f001c5458013040e001c007844501fa0e5465784d909ae2c7c01480a0801f005407d804100120e5423f8e13001e387200ac003000e289a009c007162e269c06580c315b2037c12383990601003e0c380a2801b00240ac8099040e050493491cf062232540388171046e045c4c78047009602cc13b90208013104c1098051192a001c0ef84d9163d00160b98003800e001400180150282003a001c0030486001c00180130462001400481a2800b0014004c20701c1001600180130462003408f80050832106c06c8008800b007c001832f000a004c0cc80030462003408f80d907b6002200fc193000500560098005000604c40cc4013800604ec009819d002a03dc0ab401580f6000a009c00300f603dc0018419033a507c0098015262e0adc8644015833a507c0018419079e43240e88b85087249e403782268027042c002c005001b0bb40014005800e) (ReplayFast.packedGroup 2 0x40038fc10025000600580070026003c22392690622000439982f9001a49b42a78099000600644314003801e004c003801700160004399800d24d2111c17c854f0132017c8eb810902860c4493691cf02e2028405782fd04ee4bd41f9822b0aee159a000c013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34603 : (runProg 6 (evenMask 217) (s34603,get4 s34603 0) p34603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h56 h60 h62 h64 h72 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R Z7806 u40 40),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R (R Z4868 u72 72) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z7010 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1038 84),Z5060,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,(R (R Z4246 u62 62) u126 126),Z354,Z354⟩,⟨Z1187,Z5258,Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z6514,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z548,(R Z4734 u72 72),Z548,Z548⟩,⟨Z1360,(R (R Z5575 u62 62) u126 126),Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z6806,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3320,(R Z7652 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z905 u20 20),(R Z4929 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1532 93),Z5986,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z218,(R Z4016 u72 72),Z218,Z218⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨Z1759,(R (R Z6303 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u113 Z2603 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4364 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1215,Z5298,Z1215,Z1215⟩,⟨Z1960,Z6590,Z1960,Z1960⟩,⟨(R u60 Z2962 60),(R (R Z7480 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z568,(R Z4761 u72 72),Z568,Z568⟩,⟨Z1394,(R Z5627 u103 103),Z1394,Z1394⟩,⟨Z2232,Z6843,Z2232,Z2232⟩,⟨Z3378,Z7691,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),(R (R Z4977 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6055,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2490 49),(R Z7162 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,(R (R Z4114 u62 62) u126 126),Z267,Z267⟩,⟨Z1131,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1131,Z1131⟩,⟨Z1815,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,(R (R Z4508 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1994,Z6702,Z1994,Z1994⟩,⟨(R u127 Z3043 127),(R Z7563 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4804 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u60 Z1420 60),(R Z5682 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2253 44),Z6875,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3456,Z7730,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),(R Z5013 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1647,Z6118,Z1647,Z1647⟩,⟨(R u113 Z2519 113),Z7212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z306,Z4168,Z306,Z306⟩,⟨Z1155,(R Z5227 u103 103),Z1155,Z1155⟩,⟨Z1850,Z6430,Z1850,Z1850⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z515,(R Z4628 u103 103),Z515,Z515⟩,⟨Z1337,Z5514,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3242 127),Z7624,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z696,(R Z4833 u72 72),Z696,Z696⟩,⟨(R u84 Z1456 84),(R (R Z5736 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2312 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3503,(R Z7765 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7815 u40 40),(R u65 Z20 65)⟩,⟨Z776,(R Z4884 u72 72),Z776,Z776⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5841 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2357 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3976 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1042,Z5066,Z1042,Z1042⟩,⟨Z1735,(R (R Z6234 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4316,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1196,Z5263,Z1196,Z1196⟩,⟨Z1931,(R Z6531 u64 64),Z1931,Z1931⟩,⟨(R u49 Z2895 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,(R Z4739 u72 72),Z555,Z555⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨Z2187,Z6819,Z2187,Z2187⟩,⟨Z3333,Z7657,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),Z4953,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),Z6006,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z7107,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨Z1763,(R (R Z6310 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,(R Z4390 u103 103),Z466,Z466⟩,⟨(R u84 Z1228 84),Z5426,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1964,(R Z6614 u40 40),Z1964,Z1964⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z579,(R Z4771 u72 72),Z579,Z579⟩,⟨Z1406,(R (R Z5641 u62 62) u126 126),Z1406,Z1406⟩,⟨(R Z2236 u108 108),(R Z6847 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3393,Z7700,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R Z4983 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,(R Z6070 u40 40),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z4123,Z283,Z283⟩,⟨Z1138,(R (R Z5185 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1821,Z6366,Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z501,(R (R Z4548 u62 62) u126 126),Z501,Z501⟩,⟨Z1309,(R (R Z5462 u62 62) u126 126),Z1309,Z1309⟩,⟨(R Z2001 u40 40),(R Z6723 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7570 u40 40),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4813 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1429 60),(R (R Z5696 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2257 44),(R Z6893 u40 40),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3463,Z7738,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),(R (R Z5019 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1655 u80 80),Z6134,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R Z7247 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z316,Z4194,Z316,Z316⟩,⟨Z1167,Z5235,Z1167,Z1167⟩,⟨Z1857,(R Z6446 u64 64),Z1857,Z1857⟩,⟨Z2787,(R (R Z7441 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z524,Z4652,Z524,Z524⟩,⟨Z1345,Z5527,Z1345,Z1345⟩,⟨Z2136,(R (R Z6782 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u127 Z3246 127),(R Z7635 u40 40),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4842 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6956,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3528,(R Z7772 u40 40),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7841 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4908,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5935,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3990 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1057 29),Z5093,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1750,(R Z6262 u40 40),Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7344,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4334,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1200,(R (R Z5275 u62 62) u126 126),Z1200,Z1200⟩,⟨(R Z1947 u40 40),Z6550,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2928 113),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z559,(R Z4744 u72 72),Z559,Z559⟩,⟨Z1381,(R Z5600 u103 103),Z1381,Z1381⟩,⟨(R u44 Z2198 44),Z6824,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3341,(R Z7663 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),(R Z4958 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),Z6022,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,Z7115,Z2469,Z2469⟩⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,⟨Z1116,Z5139,Z1116,Z1116⟩,⟨Z1789,(R (R Z6330 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨(R (R Z1251 u72 72) u120 120),Z5434,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1969,Z6662,Z1969,Z1969⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4775 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1410,Z5658,Z1410,Z1410⟩,⟨(R Z2240 u108 108),(R Z6857 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3401,(R Z7708 u40 40),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u84 Z972 84),Z4997,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6090,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,⟨Z1142,Z5213,Z1142,Z1142⟩,⟨Z1828,Z6390,Z1828,Z1828⟩,⟨Z2734,(R (R Z7428 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z505,(R (R Z4583 u62 62) u126 126),Z505,Z505⟩,⟨Z1322,Z5474,Z1322,Z1322⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6740 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7589 u40 40),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4817 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1441 84),Z5712,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z6934 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3488,(R Z7744 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z5034 u62 62) u103 103) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6154,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z7278,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z4202,Z340,Z340⟩,⟨Z1173,Z5240,Z1173,Z1173⟩,⟨(R Z1866 u108 108),Z6470,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2797 56),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z539,(R (R Z4686 u62 62) u126 126),Z539,Z539⟩,⟨Z1352,Z5537,Z1352,Z1352⟩,⟨Z2156,(R (R Z6787 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7643,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z724,(R Z4852 u72 72),Z724,Z724⟩,⟨(R u29 Z1477 29),Z5774,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6974 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3538,Z7782,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7850 u64 64),(R u65 Z28 65)⟩,⟨Z883,Z4923,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5962,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3996 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1082 93),Z5104,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1754,(R Z6290 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2589 49),(R Z7375 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4344,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1205 56),(R Z5285 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1953,(R Z6570 u40 40),Z1953,Z1953⟩,⟨(R Z2942 u125 125),(R (R Z7475 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z563,(R Z4755 u72 72),Z563,Z563⟩,⟨Z1385,(R Z5609 u103 103),Z1385,Z1385⟩,⟨Z2209,(R Z6828 u64 64),Z2209,Z2209⟩,⟨Z3359,Z7678,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z4969,Z936,Z936⟩,⟨(R u93 Z1582 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7147 u40 40),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z259,(R Z4091 u103 103),Z259,Z259⟩,⟨Z1122,(R (R Z5146 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1811,(R (R Z6342 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7413 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z491,(R (R Z4463 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1281 93),Z5443,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z6682,Z1974,Z1974⟩,⟨(R Z3025 u63 63),Z7517,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z605,(R Z4799 u72 72),Z605,Z605⟩,⟨Z1414,(R (R Z5670 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u44 Z2249 44),(R Z6861 u40 40),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3451,Z7720,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),(R Z5004 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1639,Z6106,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4156,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1146,(R (R Z5220 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u44 Z1838 44),Z6410,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2759 u62 62),(R (R Z7432 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z509,(R (R Z4614 u62 62) u126 126),Z509,Z509⟩,⟨Z1329,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1329,Z1329⟩,⟨(R u45 Z2090 45),(R Z6756 u40 40),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7609 u40 40),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4826 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u84 Z1447 84),(R (R Z5723 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2303 45),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3496,Z7754,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z5042,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4218,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,(R Z5250 u103 103),Z1181,Z1181⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨(R u56 Z2841 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z544,(R (R Z4702 u62 62) u126 126),Z544,Z544⟩,⟨Z1356,(R (R Z5557 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2179,(R (R Z6791 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7648,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4861 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6987,Z2329,Z2329⟩,⟨Z3543,Z7788,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z7808 u40 40),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),(R (R (R Z4874 u62 62) u72 72) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z7011 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R u84 Z1039 84),Z5062,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,Z6198,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,(R (R Z4247 u62 62) u126 126),Z356,Z356⟩,⟨Z1190,Z5259,Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z6518,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z550,(R Z4736 u72 72),Z550,Z550⟩,⟨Z1362,(R (R Z5579 u62 62) u126 126),Z1362,Z1362⟩,⟨(R Z2184 u108 108),Z6808,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z4930,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),Z5990,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7079 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4018 u72 72) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z5120,Z1096,Z1096⟩,⟨Z1760,(R (R Z6305 u16 16) u80 80),Z1760,Z1760⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z4370,Z455,Z455⟩,⟨(R u56 Z1216 56),(R (R Z5301 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1961,Z6594,Z1961,Z1961⟩,⟨Z2982,(R (R Z7481 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4766 u62 62) u72 72) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1395,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1395,Z1395⟩,⟨Z2233,Z6844,Z2233,Z2233⟩,⟨Z3382,Z7692,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z4979,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1593 93),Z6058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R Z7171 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z270,(R (R Z4115 u62 62) u126 126),Z270,Z270⟩,⟨Z1133,Z5173,Z1133,Z1133⟩,⟨(R Z1817 u103 103),Z6354,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z498,Z4516,Z498,Z498⟩,⟨(R u93 Z1299 93),(R Z5456 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,(R Z6706 u64 64),Z1996,Z1996⟩,⟨(R u127 Z3044 127),(R Z7565 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4805 u72 72) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u60 Z1423 60),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6877 u64 64),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3458,(R Z7731 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),Z5014,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1650,Z6122,Z1650,Z1650⟩,⟨(R u113 Z2521 113),Z7224,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z308,(R (R Z4182 u62 62) u126 126),Z308,Z308⟩,⟨Z1158,Z5228,Z1158,Z1158⟩,⟨Z1851,Z6434,Z1851,Z1851⟩,⟨(R Z2783 u120 120),(R (R Z7438 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z518,(R (R (R Z4642 u62 62) u103 103) u126 126),Z518,Z518⟩,⟨Z1341,(R (R Z5519 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3243 127),(R Z7631 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z714,(R (R (R Z4836 u62 62) u72 72) u126 126),Z714,Z714⟩,⟨(R Z1462 u124 124),(R (R Z5741 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3505,(R Z7767 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R (R Z7816 u40 40) u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,(R (R Z5845 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z7060 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z167 u20 20),(R Z3980 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z5071 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z6242,Z1736,Z1736⟩,⟨Z2574,(R (R Z7305 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4318,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1197,(R (R Z5266 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1943,Z6534,Z1943,Z1943⟩,⟨Z2916,(R (R (R Z7462 u16 16) u40 40) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z556,(R Z4740 u72 72),Z556,Z556⟩,⟨Z1374,Z5593,Z1374,Z1374⟩,⟨(R Z2188 u108 108),Z6820,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3335,Z7658,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z4955,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),Z6010,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7108,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5131,Z1108,Z1108⟩,⟨Z1765,(R (R Z6314 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,(R (R Z4414 u62 62) u126 126),Z471,Z471⟩,⟨Z1229,(R (R Z5429 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1966,(R Z6618 u40 40),Z1966,Z1966⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4772 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1407,(R (R Z5645 u62 62) u126 126),Z1407,Z1407⟩,⟨(R Z2237 u108 108),(R Z6848 u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3395,Z7703,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),Z4986,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1627 u16 16),Z6078,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z4130,Z290,Z290⟩,⟨Z1139,Z5209,Z1139,Z1139⟩,⟨Z1822,Z6378,Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,(R Z4560 u103 103),Z502,Z502⟩,⟨Z1315,Z5464,Z1315,Z1315⟩,⟨(R Z2002 u40 40),(R (R Z6733 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z3056 60),(R Z7577 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4814 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1432 60),(R (R Z5700 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6902 u16 16) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3464,(R Z7740 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),(R (R Z5027 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1656 u80 80),(R Z6138 u40 40),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7249 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z4196,Z320,Z320⟩,⟨Z1169,Z5237,Z1169,Z1169⟩,⟨Z1860,Z6454,Z1860,Z1860⟩,⟨(R u56 Z2790 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z528,(R (R Z4666 u62 62) u126 126),Z528,Z528⟩,⟨Z1346,(R (R Z5530 u62 62) u126 126),Z1346,Z1346⟩,⟨(R u44 Z2150 44),(R (R Z6783 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3254 127),Z7637,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4847 u62 62) u72 72) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6971,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3531,(R Z7773 u40 40),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7842 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4910,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5939,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z7070 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z181 84),(R Z3991 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1070 93),(R Z5094 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z6270,Z1751,Z1751⟩,⟨(R u49 Z2579 49),(R Z7345 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,(R Z5277 u103 103),Z1201,Z1201⟩,⟨(R Z1948 u40 40),Z6554,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2933 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z560,(R (R (R Z4749 u62 62) u72 72) u126 126),Z560,Z560⟩,⟨Z1382,Z5601,Z1382,Z1382⟩,⟨(R u44 Z2199 44),Z6825,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3351,(R Z7664 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4959,Z926,Z926⟩,⟨(R u29 Z1567 29),Z6030,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2475,(R Z7120 u40 40),Z2475,Z2475⟩⟩,⟨⟨Z249,Z4075,Z249,Z249⟩,⟨Z1118,(R Z5140 u103 103),Z1118,Z1118⟩,⟨Z1791,(R (R Z6334 u16 16) u80 80),Z1791,Z1791⟩,⟨Z2628,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z486,(R Z4438 u103 103),Z486,Z486⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨Z1971,Z6666,Z1971,Z1971⟩,⟨Z2999,Z7501,Z2999,Z2999⟩⟩,⟨⟨Z593,(R (R Z4776 u72 72) u103 103),Z593,Z593⟩,⟨Z1411,(R (R Z5661 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2241,(R Z6858 u40 40),Z2241,Z2241⟩,⟨Z3410,(R Z7709 u40 40),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z5000 u62 62) u126 126),Z979,Z979⟩,⟨(R (R Z1631 u16 16) u64 64),Z6094,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4138,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1143,(R Z5214 u103 103),Z1143,Z1143⟩,⟨(R u44 Z1832 44),Z6394,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2744,(R (R Z7429 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z506,(R (R Z4584 u62 62) u126 126),Z506,Z506⟩,⟨Z1323,(R (R Z5479 u62 62) u126 126),Z1323,Z1323⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6743,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7597 u40 40),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4818 u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,(R (R Z5715 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3489,(R Z7745 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z5036,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6158,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z7284,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z4206,Z343,Z343⟩,⟨Z1177,Z5242,Z1177,Z1177⟩,⟨(R Z1868 u108 108),Z6474,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2828 127),(R (R Z7447 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z541,(R (R Z4687 u62 62) u126 126),Z541,Z541⟩,⟨Z1353,(R (R Z5540 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2170,(R (R Z6788 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7644 u40 40),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4857 u62 62) u72 72) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5777 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6979,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3539,Z7783,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7852 u64 64),(R u65 Z29 65)⟩,⟨Z900,Z4924,Z900,Z900⟩,⟨(R u93 Z1528 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4006 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1083 93),Z5108,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,(R (R Z6294 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z7383,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1209,(R Z5287 u103 103),Z1209,Z1209⟩,⟨Z1954,Z6578,Z1954,Z1954⟩,⟨Z2946,(R (R Z7476 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z564,(R Z4756 u72 72),Z564,Z564⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨Z2229,(R Z6831 u40 40),Z2229,Z2229⟩,⟨Z3366,Z7679,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,(R Z4971 u103 103),Z953,Z953⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6046,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2485 u80 80),(R Z7148 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z261,Z4095,Z261,Z261⟩,⟨Z1124,(R (R Z5155 u62 62) u126 126),Z1124,Z1124⟩,⟨(R Z1812 u103 103),(R (R Z6343 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u84 Z2664 84),(R (R Z7414 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z492,Z4492,Z492,Z492⟩,⟨(R u93 Z1286 93),Z5447,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z6686 u64 64),Z1975,Z1975⟩,⟨(R u127 Z3037 127),(R Z7521 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4800 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,(R Z5672 u103 103),Z1416,Z1416⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z6862 u40 40) u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3452,Z7721,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),Z5005,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1641,(R (R Z6110 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u113 Z2516 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z4162,Z298,Z298⟩,⟨Z1147,Z5223,Z1147,Z1147⟩,⟨Z1845,Z6414,Z1845,Z1845⟩,⟨Z2770,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z510,(R (R Z4615 u62 62) u126 126),Z510,Z510⟩,⟨Z1330,(R (R Z5492 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6759,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7610 u40 40),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4829 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u84 Z1450 84),(R Z5725 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3498,(R Z7758 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R u84 Z1035 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6182,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4222 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,Z5251,Z1183,Z1183⟩,⟨(R u45 Z1873 45),Z6494,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2844 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z545,(R (R Z4703 u62 62) u126 126),Z545,Z545⟩,⟨Z1357,(R Z5561 u103 103),Z1357,Z1357⟩,⟨Z2180,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2180,Z2180⟩,⟨Z3317,Z7649,Z3317,Z3317⟩⟩,⟨⟨Z750,(R Z4862 u72 72),Z750,Z750⟩,⟨(R u93 Z1487 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R Z6993 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3563,(R Z7793 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7809 u40 40),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4876 u72 72) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z7028,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1040 84),Z5064,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1729,(R Z6202 u40 40),Z1729,Z1729⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,(R (R Z4248 u62 62) u126 126),Z359,Z359⟩,⟨Z1193,(R Z5260 u103 103),Z1193,Z1193⟩,⟨(R Z1920 u103 103),Z6522,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z551,(R Z4737 u72 72),Z551,Z551⟩,⟨Z1365,Z5587,Z1365,Z1365⟩,⟨(R Z2185 u108 108),(R Z6810 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3327,Z7655,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R Z907 u20 20),Z4932,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1552 u126 126),Z5994,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2412 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4028 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,Z5122,Z1102,Z1102⟩,⟨Z1761,(R (R Z6306 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨(R u56 Z1217 56),(R (R Z5305 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1962,(R Z6598 u64 64),Z1962,Z1962⟩,⟨Z2992,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z573,(R Z4769 u72 72),Z573,Z573⟩,⟨Z1396,Z5633,Z1396,Z1396⟩,⟨Z2234,Z6845,Z2234,Z2234⟩,⟨Z3385,(R Z7697 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z4980,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6062,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),(R Z7172 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,(R (R Z4116 u62 62) u126 126),Z281,Z281⟩,⟨Z1135,(R (R Z5176 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4546 u62 62) u126 126),Z499,Z499⟩,⟨Z1304,Z5457,Z1304,Z1304⟩,⟨(R Z1999 u40 40),(R (R Z6716 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3049 u124 124),Z7568,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4806 u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1425,(R (R Z5691 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u44 Z2255 44),(R Z6882 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3460,(R Z7732 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z5015,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1653 u80 80),Z6126,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z7243,Z2522,Z2522⟩⟩,⟨⟨Z309,(R (R Z4183 u62 62) u126 126),Z309,Z309⟩,⟨Z1160,Z5230,Z1160,Z1160⟩,⟨Z1854,Z6438,Z1854,Z1854⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7439 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z519,(R (R (R Z4643 u62 62) u103 103) u126 126),Z519,Z519⟩,⟨Z1343,Z5523,Z1343,Z1343⟩,⟨(R u109 Z2128 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3244 127),Z7633,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z715,(R Z4838 u72 72),Z715,Z715⟩,⟨(R u29 Z1468 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6948,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,(R Z7770 u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7834,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z7067 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z175 84),(R Z3982 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1051 29),Z5089,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1737,Z6246,Z1737,Z1737⟩,⟨Z2575,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4326,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1198,(R Z5269 u103 103),Z1198,Z1198⟩,⟨(R Z1945 u40 40),(R Z6538 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2921 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R Z4741 u72 72),Z557,Z557⟩,⟨Z1377,(R (R Z5596 u62 62) u126 126),Z1377,Z1377⟩,⟨Z2189,(R Z6821 u40 40),Z2189,Z2189⟩,⟨Z3337,(R Z7661 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z922 84),Z4956,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1556 29),Z6014,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z7109,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R (R Z5136 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1770,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1770,Z1770⟩,⟨(R u113 Z2615 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,(R (R Z4416 u62 62) u126 126),Z472,Z472⟩,⟨(R u84 Z1232 84),Z5432,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1967,Z6654,Z1967,Z1967⟩,⟨(R Z2996 u124 124),(R (R Z7486 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4773 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,⟨(R Z2238 u108 108),Z6851,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3397,(R Z7706 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),(R (R Z4989 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1628 u64 64),Z6082,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z4132,Z291,Z291⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨(R u44 Z1826 44),Z6382,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2726 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z503,Z4564,Z503,Z503⟩,⟨Z1318,(R (R Z5471 u62 62) u126 126),Z1318,Z1318⟩,⟨Z2067,Z6734,Z2067,Z2067⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7580 u40 40),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4815 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1434 u20 20),(R Z5709 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z6932 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3465,(R Z7742 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),(R Z5029 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1657 u80 80),Z6146,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2528 49),Z7254,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z321,Z4198,Z321,Z321⟩,⟨Z1170,Z5238,Z1170,Z1170⟩,⟨Z1863,Z6458,Z1863,Z1863⟩,⟨(R u56 Z2791 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z531,(R (R Z4667 u62 62) u126 126),Z531,Z531⟩,⟨Z1347,Z5532,Z1347,Z1347⟩,⟨(R u44 Z2151 44),(R (R Z6784 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7638,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4850 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5769,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6972,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3534,(R Z7774 u40 40),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,Z7843,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4916,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5954,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z182,(R Z3992 u72 72),Z182,Z182⟩,⟨(R u93 Z1076 93),Z5095,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1752,Z6278,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z7351,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z429,(R Z4338 u103 103),Z429,Z429⟩,⟨Z1203,Z5278,Z1203,Z1203⟩,⟨(R Z1950 u40 40),Z6558,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z561,(R Z4751 u72 72),Z561,Z561⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨Z2204,Z6826,Z2204,Z2204⟩,⟨Z3352,(R Z7665 u40 40),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z4964 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1580 93),Z6034,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),(R Z7127 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z256,Z4079,Z256,Z256⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨Z1799,(R (R Z6338 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7411 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z488,Z4446,Z488,Z488⟩,⟨(R u29 Z1255 29),Z5438,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z6670 u64 64),Z1972,Z1972⟩,⟨(R u60 Z3003 60),Z7503,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z594,(R Z4777 u72 72),Z594,Z594⟩,⟨Z1412,(R Z5664 u103 103),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6859 u40 40),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3427,(R Z7710 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z5002,Z988,Z988⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6098 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4146,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1144,Z5215,Z1144,Z1144⟩,⟨(R u44 Z1833 44),Z6402,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2747 56),(R (R Z7430 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z507,Z4595,Z507,Z507⟩,⟨Z1327,(R Z5481 u103 103),Z1327,Z1327⟩,⟨(R (R Z2082 u72 72) u120 120),Z6745,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3067 60),(R Z7607 u40 40),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4820 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1444 84),(R Z5717 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,(R Z7746 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),Z5037,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6162,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z7290,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4210,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1178,(R (R Z5245 u62 62) u126 126),Z1178,Z1178⟩,⟨(R Z1869 u108 108),Z6475,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2831 127),(R (R Z7448 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z542,(R (R Z4688 u62 62) u126 126),Z542,Z542⟩,⟨Z1354,(R Z5543 u103 103),Z1354,Z1354⟩,⟨Z2171,(R (R Z6789 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7646,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4859 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z6981 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,(R Z7786 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z4927,Z901,Z901⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z194,(R Z4010 u72 72),Z194,Z194⟩,⟨(R u93 Z1088 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,(R (R Z6298 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z7389,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4362 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1210 56),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1956,Z6582,Z1956,Z1956⟩,⟨(R u60 Z2950 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z565,(R Z4757 u72 72),Z565,Z565⟩,⟨Z1390,(R (R Z5615 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2230,Z6834,Z2230,Z2230⟩,⟨Z3373,Z7688,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,Z4972,Z954,Z954⟩,⟨(R u93 Z1590 93),Z6050,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7149 u40 40),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z262,Z4096,Z262,Z262⟩,⟨Z1127,(R Z5157 u103 103),Z1127,Z1127⟩,⟨(R Z1813 u103 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u84 Z2670 84),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z495,(R (R Z4506 u62 62) u126 126),Z495,Z495⟩,⟨(R u93 Z1287 93),Z5449,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6690,Z1976,Z1976⟩,⟨(R u127 Z3038 127),(R Z7530 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4802 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u60 Z1417 60),Z5673,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2251 44),Z6869,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3454,(R Z7722 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),Z5007,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1643,(R (R Z6111 u16 16) u80 80),Z1643,Z1643⟩,⟨(R u113 Z2517 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4164,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨Z1847,(R Z6418 u40 40),Z1847,Z1847⟩,⟨Z2779,(R (R Z7434 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z511,(R (R Z4616 u62 62) u126 126),Z511,Z511⟩,⟨Z1335,(R (R Z5497 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6761,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7611 u40 40) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4830 u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1451,(R Z5727 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2307 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3500,Z7760,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u84 Z1036 84),(R (R Z5049 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4224 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1184,Z5253,Z1184,Z1184⟩,⟨(R u45 Z1886 45),Z6498,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2847 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z546,(R (R Z4704 u62 62) u126 126),Z546,Z546⟩,⟨Z1358,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1358,Z1358⟩,⟨Z2181,Z6797,Z2181,Z2181⟩,⟨Z3318,Z7650,Z3318,Z3318⟩⟩,⟨⟨Z767,(R Z4863 u72 72),Z767,Z767⟩,⟨(R u93 Z1489 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z7001 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3564,(R Z7803 u40 40),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7814 u40 40) u64 64),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R (R (R Z4881 u62 62) u72 72) u103 103) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),Z5838,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z7030 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1041 84),(R Z5065 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1734,Z6218,Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z4314,Z365,Z365⟩,⟨Z1195,Z5261,Z1195,Z1195⟩,⟨Z1924,(R Z6529 u64 64),Z1924,Z1924⟩,⟨Z2893,(R (R Z7459 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z554,(R Z4738 u72 72),Z554,Z554⟩,⟨Z1368,Z5589,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6813,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3328,Z7656,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R (R Z4935 u62 62) u126 126),Z908,Z908⟩,⟨Z1553,(R Z5998 u40 40),Z1553,Z1553⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,(R (R Z5125 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1762,(R (R Z6307 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z460,Z4388,Z460,Z460⟩,⟨(R u56 Z1221 56),Z5420,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1963,(R Z6606 u40 40),Z1963,Z1963⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7483 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4770 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1402,(R (R Z5636 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2235,Z6846,Z2235,Z2235⟩,⟨Z3392,Z7699,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,Z4981,Z962,Z962⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6066,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z4122,Z282,Z282⟩,⟨Z1137,(R (R Z5181 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u44 Z1820 44),Z6362,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2714 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z500,(R (R Z4547 u62 62) u126 126),Z500,Z500⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R Z2000 u40 40),Z6719,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u60 Z3054 60),Z7569,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z618,(R (R (R Z4811 u62 62) u72 72) u126 126),Z618,Z618⟩,⟨(R u60 Z1426 60),Z5693,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z6886 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3462,(R Z7733 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z5016,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1654,Z6130,Z1654,Z1654⟩,⟨(R u49 Z2523 49),Z7245,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z310,(R (R Z4184 u62 62) u126 126),Z310,Z310⟩,⟨Z1165,(R (R Z5233 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1856,Z6442,Z1856,Z1856⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7440 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z522,(R (R (R Z4644 u62 62) u103 103) u126 126),Z522,Z522⟩,⟨Z1344,Z5525,Z1344,Z1344⟩,⟨Z2133,(R (R Z6781 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u127 Z3245 127),Z7634,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4841 u72 72) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),Z5754,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6950,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3527,(R Z7771 u40 40),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7840,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5907,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z176,(R Z3984 u72 72),Z176,Z176⟩,⟨(R u29 Z1056 29),Z5091,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1749,Z6258,Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z7335 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4332,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1199,Z5272,Z1199,Z1199⟩,⟨(R Z1946 u40 40),Z6546,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2927 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R (R Z4743 u72 72) u103 103),Z558,Z558⟩,⟨Z1380,Z5598,Z1380,Z1380⟩,⟨(R u44 Z2197 44),Z6823,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3339,(R Z7662 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z923 84),Z4957,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z6018,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7110 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z244,Z4062,Z244,Z244⟩,⟨Z1114,Z5138,Z1114,Z1114⟩,⟨Z1788,(R (R Z6326 u16 16) u80 80),Z1788,Z1788⟩,⟨(R u113 Z2616 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,Z4421,Z475,Z475⟩,⟨(R u84 Z1238 84),Z5433,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1968,Z6658,Z1968,Z1968⟩,⟨(R Z2997 u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4774 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1409,Z5654,Z1409,Z1409⟩,⟨(R Z2239 u108 108),Z6853,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3399,(R Z7707 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨(R u84 Z970 84),Z4991,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6086,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z4134,Z292,Z292⟩,⟨Z1141,Z5212,Z1141,Z1141⟩,⟨(R u44 Z1827 44),Z6386,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2731 u125 125),(R (R (R Z7426 u16 16) u40 40) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z504,(R (R Z4582 u62 62) u126 126),Z504,Z504⟩,⟨Z1321,(R Z5473 u103 103),Z1321,Z1321⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6736,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3061 60),Z7588,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4816 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z5710,Z1440,Z1440⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6933 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3467,(R Z7743 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),(R Z5030 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1658 u80 80),Z6150,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2529 49),(R Z7257 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z323,Z4200,Z323,Z323⟩,⟨Z1172,(R Z5239 u103 103),Z1172,Z1172⟩,⟨(R Z1865 u108 108),(R Z6462 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2793 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z536,(R (R Z4668 u62 62) u126 126),Z536,Z536⟩,⟨Z1349,(R Z5534 u103 103),Z1349,Z1349⟩,⟨(R u44 Z2152 44),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7642 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z722,(R (R Z4851 u72 72) u103 103),Z722,Z722⟩,⟨(R u29 Z1476 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6973,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3536,(R (R Z7775 u40 40) u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7847 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4919 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5958,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3994 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1077 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1753,Z6282,Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R Z7354 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4340 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1204,(R (R Z5283 u62 62) u126 126),Z1204,Z1204⟩,⟨Z1951,Z6562,Z1951,Z1951⟩,⟨(R u113 Z2939 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z562,(R Z4753 u72 72),Z562,Z562⟩,⟨Z1384,(R (R Z5606 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2207,Z6827,Z2207,Z2207⟩,⟨Z3357,(R (R Z7666 u40 40) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z4966,Z934,Z934⟩,⟨(R u93 Z1581 93),Z6038,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7129 u40 40),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z258,Z4084,Z258,Z258⟩,⟨Z1121,Z5143,Z1121,Z1121⟩,⟨Z1800,(R (R Z6341 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7412 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z489,(R (R Z4462 u62 62) u126 126),Z489,Z489⟩,⟨(R u29 Z1266 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,Z6674,Z1973,Z1973⟩,⟨(R u60 Z3009 60),Z7509,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,(R (R (R Z4782 u62 62) u72 72) u126 126),Z599,Z599⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6860 u40 40),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3434,(R (R Z7711 u40 40) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z5003,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1637,Z6102,Z1637,Z1637⟩,⟨(R u113 Z2514 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4150,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1145,Z5217,Z1145,Z1145⟩,⟨Z1834,Z6403,Z1834,Z1834⟩,⟨(R u56 Z2750 56),(R (R Z7431 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z508,(R (R Z4613 u62 62) u126 126),Z508,Z508⟩,⟨Z1328,(R Z5483 u103 103),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7608 u40 40),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z671,(R (R (R Z4824 u62 62) u72 72) u126 126),Z671,Z671⟩,⟨Z1445,Z5718,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3495,(R (R Z7747 u40 40) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1033 84),(R (R Z5040 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6166 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7291 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4216,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1180,Z5249,Z1180,Z1180⟩,⟨(R Z1870 u108 108),Z6478,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7449 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z543,(R (R Z4701 u62 62) u126 126),Z543,Z543⟩,⟨Z1355,(R (R Z5549 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2172,(R (R Z6790 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u127 Z3300 127),Z7647,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4860 u72 72) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5789 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6984 u40 40),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3542,Z7787,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z904 u20 20),Z4928,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1531 93),Z5978,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1757,(R (R Z6302 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u113 Z2602 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4363 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1211 56),(R (R Z5296 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1957,Z6586,Z1957,Z1957⟩,⟨(R u60 Z2961 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z567,(R (R Z4760 u72 72) u103 103),Z567,Z567⟩,⟨Z1393,(R (R Z5623 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2231,(R Z6840 u40 40),Z2231,Z2231⟩,⟨Z3375,(R Z7689 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z4974,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1591 93),Z6054,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7151 u40 40) u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z263,Z4100,Z263,Z263⟩,⟨Z1128,(R (R Z5163 u62 62) u126 126),Z1128,Z1128⟩,⟨(R Z1814 u103 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7417 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z496,(R (R Z4507 u62 62) u126 126),Z496,Z496⟩,⟨(R u93 Z1292 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1989,Z6694,Z1989,Z1989⟩,⟨(R u127 Z3042 127),Z7534,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4803 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1419,(R (R Z5678 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6874,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3455,Z7724,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),(R (R Z5010 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1645,Z6114,Z1645,Z1645⟩,⟨(R u113 Z2518 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z4166,Z300,Z300⟩,⟨Z1154,Z5225,Z1154,Z1154⟩,⟨Z1848,Z6426,Z1848,Z1848⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7435 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R Z4627 u103 103),Z512,Z512⟩,⟨Z1336,(R (R Z5501 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u109 Z2116 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7618,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4831 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u84 Z1453 84),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2309 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3501,(R Z7762 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u84 Z1037 84),Z5058,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6190,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4232,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,(R (R Z5256 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R Z6502 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2853 56),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z547,(R Z4733 u72 72),Z547,Z547⟩,⟨Z1359,(R (R Z5570 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2182,Z6801,Z2182,Z2182⟩,⟨Z3319,(R Z7651 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z768,(R (R (R Z4866 u62 62) u72 72) u126 126),Z768,Z768⟩,⟨(R u93 Z1490 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z7004,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3566,(R Z7804 u40 40),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34603 ok34603)
