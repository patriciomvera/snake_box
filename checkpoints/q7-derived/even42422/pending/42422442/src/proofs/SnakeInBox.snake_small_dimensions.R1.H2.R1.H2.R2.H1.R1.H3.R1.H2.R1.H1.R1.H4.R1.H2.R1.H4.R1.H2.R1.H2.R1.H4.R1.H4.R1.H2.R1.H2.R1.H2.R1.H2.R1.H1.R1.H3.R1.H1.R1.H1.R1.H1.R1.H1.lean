import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s23208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568469331996) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 1107993268728021060) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 140749836845104) (lf 1728595) (lf 1728595)) (lf 206716105818168)) (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 828737101985349640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1024093) (lf 1044942872669454404) (lf 1024093) (lf 1024093)) (lf 3244303)) (node (node (lf 9731948684) (lf 9297969755648862617644) (lf 9731948684) (lf 9731948684)) (node (lf 417835) (lf 118756651696140) (lf 417835) (lf 417835)) (node (lf 6912794663) (lf 9076897090125446414440) (lf 6912794663) (lf 6912794663)) (lf 3539285)) (node (node (lf 119307280490633) (lf 1130511268005314572) (lf 119307280490633) (lf 119307280490633)) (node (lf 5167947781) (lf 882787995034877974) (lf 5167947781) (lf 5167947781)) (lf 1974385) (lf 131951059927056))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 138004682096720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672326) (lf 130849266335792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141304224653501)) (node (node (lf 112709673787525) (lf 138551351017536) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857884217955877012) (lf 8560172030501967134728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843423) (lf 9076897070334237114436) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 3557007381) (lf 9372080995515052818484) (lf 3557007381) (lf 3557007381)) (node (lf 9224227824150015983770) (lf 1098956382188994574) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449976939) (lf 3285391)) (node (node (lf 846763051944411276) (lf 1130537656821645332) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7046995977) (lf 9076861016248450646038) (lf 7046995977) (lf 7046995977)) (lf 141303419363565) (lf 8855211853688846254096))) (node (node (node (lf 4764803079) (lf 1409068) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 140754334580840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034163352) (lf 1108019656671526960) (lf 15034163352) (lf 15034163352)) (lf 141304359002353)) (node (node (lf 1215997189231337478) (lf 95669054717996) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 135801968320663) (lf 1107960283043332104) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 1108015258624950342) (lf 876647) (lf 876647)) (lf 3211569)) (node (node (lf 47832447000599) (lf 9298167925027583557696) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 9076861011850404134926) (lf 12685058205) (lf 12685058205)) (lf 139104396091621) (lf 3391869)) (node (node (lf 1297089471120080912) (lf 137999849930790) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 100344827885064449117683724) (lf 140748494782500) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389566517) (lf 9298023783451228373008))) (node (node (node (lf 9739988966106397196292) (lf 117659287601196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 9002650693891923230728) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 1071957873766563896) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 44531361898505) (lf 112163071557696) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288719541) (lf 738667309400621068) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443580645) (lf 1108015258624950352) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 1677910037) (lf 137997836664840) (lf 1677910037) (lf 1677910037)) (node (lf 17114325175) (lf 1107966880113016852) (lf 17114325175) (lf 17114325175)) (lf 13503521126143666995246) (lf 6346364587667236257808)) (node (node (lf 10847144912193109417990) (lf 138001057890360) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14899822734) (lf 882796791798988838) (lf 14899822734) (lf 14899822734)) (lf 69826975031351) (lf 117657945423896)))) (node (node (node (node (lf 1138821) (lf 105563585773596) (lf 1138821) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 16844980294) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16309182611) (lf 1098986069003108400) (lf 16309182611) (lf 16309182611)) (lf 1040507)) (node (node (lf 42334217707533) (lf 138550545711156) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 118756382998536) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 140750642348100) (lf 8389369885) (lf 8389369885)) (lf 3195157)) (node (node (lf 10134659219) (lf 9298077842039919706156) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 1107962482066587660) (lf 1548459) (lf 1548459)) (lf 16577847527) (lf 3359067)) (node (node (lf 972861642219094152) (lf 1130531059214909452) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15302434948) (lf 9076680872263355498518) (lf 15302434948) (lf 15302434948)) (lf 62129856913489) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 9297933718055750565916) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 138004280311912) (lf 61026184060967) (lf 61026184060967)) (node (lf 122610110881943) (lf 127557845188656) (lf 122610110881943) (lf 122610110881943)) (lf 9445872513899808129212)) (node (node (lf 95118293049477) (lf 131955086458956) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 1153029265873731592) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089183) (lf 127550328799302) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 99516339626131) (lf 7896125297933001785398) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389140541) (lf 882783597659455502) (lf 8389140541) (lf 8389140541)) (lf 16040943819) (lf 3457393)) (node (node (lf 8117414155484147122316) (lf 1130537656955863062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758980235) (lf 118758262046756) (lf 13758980235) (lf 13758980235)) (lf 140753663541484) (lf 8855220860888101011472))) (node (node (node (lf 2617434119) (lf 1572928) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688749) (lf 1130538762775740532) (lf 62125695688749) (lf 62125695688749)) (node (lf 761883) (lf 8707746009480191049784) (lf 761883) (lf 761883)) (lf 141304358904001)) (node (node (lf 9731956871) (lf 123156845821996) (lf 9731956871) (lf 9731956871)) (node (lf 9076626847213796245654) (lf 8707908112678497615880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990885) (lf 140753863868486) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 118207768879251) (lf 9371954907919625748556) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091037) (lf 738671707447132180) (lf 16980091037) (lf 16980091037)) (lf 139104396091565) (lf 3506557)) (node (node (lf 1315106070263537668) (lf 107762541953072) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 112713566560397) (lf 1071946878650286116) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493) (lf 9371864802941729341456))) (node (node (node (lf 684626317392527492) (lf 139649520484396) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388627) (lf 666607517010395144) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 1044953873154637880) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 1140957193) (lf 138551351017536) (lf 1140957193) (lf 1140957193)) (node (lf 105565532897460) (lf 882782497342357516) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906676933) (lf 1108019656671526992) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 3825410071) (lf 1044920334828765192) (lf 3825410071) (lf 3825410071)) (node (lf 4362543153) (lf 1107966880113098772) (lf 4362543153) (lf 4362543153)) (lf 140203907735783) (lf 85771570872336)) (node (node (lf 126455515504774) (lf 1130537659237564472) (lf 126455515504774) (lf 126455515504774)) (node (lf 130856783528078) (lf 1044926379994955814) (lf 130856783528078) (lf 130856783528078)) (lf 140204310192311) (lf 139648178307096)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 129752774836294) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531274456344330260) (lf 14496088112) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 2056427)) (node (node (lf 81000834017453136398098436) (lf 117659958689846) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973625493) (lf 7231952413996934955016) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353229) (lf 8707908145663846449220) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 14161207443) (lf 9371954891426951331886) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 9076861010750892507148) (lf 1564843) (lf 1564843)) (lf 1908841) (lf 3375457)) (node (node (lf 237595) (lf 1062934733740933134) (lf 237595) (lf 237595)) (node (lf 5436399685) (lf 140747555258390) (lf 5436399685) (lf 5436399685)) (lf 62129722695729) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 7084369465202851627036) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 17181638683) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 1062977062656868400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902398014)) (node (node (lf 7526974222789667537028) (lf 138552827412566) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93694038668630720082395158) (lf 1062924286098456584) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 141302345490649) (lf 17180524614) (lf 141302345490649) (lf 141302345490649)) (lf 3326247)) (node (node (lf 99516339626117) (lf 8855401025763917086774) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 1098956382189174798) (lf 4094009373) (lf 4094009373)) (lf 68727060930637) (lf 3375481)) (node (node (lf 4362313745) (lf 90170356006948) (lf 4362313745) (lf 4362313745)) (node (lf 44535388921925) (lf 882795691616272420) (lf 44535388921925) (lf 44535388921925)) (lf 16443662547) (lf 7527082309176361648144))) (node (node (node (lf 10134560903) (lf 1966192) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605713) (lf 630578717843881992) (lf 35737416605713) (lf 35737416605713)) (node (lf 679963) (lf 101160439038008) (lf 679963) (lf 679963)) (lf 141304224555201)) (node (node (lf 783705509597364358) (lf 123156980039726) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737953558581) (lf 9076861008551869251592) (lf 35737953558581) (lf 35737953558581)) (node (lf 133056612319460) (lf 17181638736) (lf 133056612319460) (lf 133056612319460)) (lf 3359035)) (node (node (lf 118209782145171) (lf 9372081019704308629600) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523358271) (lf 972878684514353172) (lf 8523358271) (lf 8523358271)) (lf 9298240007368016167116) (lf 3408255)) (node (node (lf 125356406571173) (lf 10402529328) (lf 125356406571173) (lf 125356406571173)) (node (lf 990904631520952460) (lf 1044953871812460580) (lf 990904631520952460) (lf 990904631520952460)) (lf 134706416615604) (lf 85772107743256))) (node (node (node (lf 83572548509828) (lf 112161863598126) (lf 83572548509828) (lf 83572548509828)) (node (lf 1482805) (lf 6789077433839769534472) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 107757508804676) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 5435957261) (lf 139652339056726) (lf 5435957261) (lf 5435957261)) (node (lf 105565532881048) (lf 828739302619283468) (lf 105565532881048) (lf 105565532881048)) (node (lf 15369543845) (lf 1108013066178445416) (lf 15369543845) (lf 15369543845)) (lf 3490125)) (node (node (lf 3825410057) (lf 1130537656016338952) (lf 3825410057) (lf 3825410057)) (node (lf 106115624304824) (lf 9076861015148939018260) (lf 106115624304824) (lf 106115624304824)) (lf 140203907735727) (lf 1179664)) (node (node (lf 7181033515) (lf 138001863196740) (lf 7181033515) (lf 7181033515)) (node (lf 62128917192781) (lf 140748629082150) (lf 62128917192781) (lf 62128917192781)) (lf 1112522164304265398) (lf 131951596797976)))) (node (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 16846094416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 135247849635888) (lf 1761367) (lf 1761367)) (lf 14020088513050675216444)) (node (node (lf 95118293049483) (lf 112163071557696) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 8560117987306438590472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338135) (lf 9003074065242245660740) (lf 6510338135) (lf 6510338135)) (lf 3211553)) (node (node (lf 15944596496403) (lf 9298023803242437673012) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466523) (lf 738668409583337486) (lf 1466523) (lf 1466523)) (lf 131957033582820) (lf 3490145)) (node (node (lf 1269899) (lf 1130511268542185492) (lf 1269899) (lf 1269899)) (node (lf 5436399625) (lf 140751985098774) (lf 5436399625) (lf 5436399625)) (lf 13577312605488510795824) (lf 6420241635954756255760))) (node (node (node (lf 13221798021) (lf 9298077833243826683932) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 1099005862830047336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709622509721) (lf 1071986461069115440) (lf 123709622509721) (lf 123709622509721)) (lf 9445881521099734106334)) (node (node (lf 7527046286980976582788) (lf 139653010145376) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101717107859607) (lf 118756383260680) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564942040) (lf 1062977062656868422) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506477)) (node (node (lf 810731505810817156) (lf 7896125303430559924288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559213) (lf 1044953870336065550) (lf 12953559213) (lf 12953559213)) (lf 110016382146554406048989228) (lf 3539321)) (node (node (lf 6509764625) (lf 1130537657895387172) (lf 6509764625) (lf 6509764625)) (node (lf 59928820162573) (lf 9002893903664964468772) (lf 59928820162573) (lf 59928820162573)) (lf 16309182643) (lf 9371765723749927010320))) (node (node (node (lf 11208417415) (lf 98967589650476) (lf 11208417415) (lf 11208417415)) (node (lf 11216124826914795126800) (lf 8559919828922833928200) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1810643) (lf 1107986671322316856) (lf 1810643) (lf 1810643)) (lf 1157564759124213952)) (node (node (lf 26939175854093) (lf 138550545711156) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543157) (lf 639588118269378572) (lf 4362543157) (lf 4362543157)) (node (lf 7315693605) (lf 1108013059601662032) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 963870386017198226) (lf 85221278351368) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953575607) (lf 9002893894868871446548) (lf 12953575607) (lf 12953575607)) (lf 9298226494919463764140) (lf 3539327)) (node (node (lf 1324087980348203014) (lf 138004279394352) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1062970472097415308) (lf 9076843009546522525732) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8523800663) (lf 98966247473176))) (node (node (node (lf 13624254603) (lf 138550143057966) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 738665110377365512) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321741) (lf 1098986069003124804) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 44533509398537) (lf 8855220876281263800364) (lf 44533509398537) (lf 44533509398537)) (node (lf 499739) (lf 1153029266142167052) (lf 499739) (lf 499739)) (node (lf 7986864231) (lf 140753864687732) (lf 7986864231) (lf 7986864231)) (lf 3391829)) (node (node (lf 101715094462601) (lf 698139315498287116) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922744) (lf 738672807629848598) (lf 140750441922744) (lf 140750441922744)) (lf 17114718439) (lf 100065222246416)) (node (node (lf 11745452171) (lf 1044942876092203076) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 101160438923312) (lf 6510223377) (lf 6510223377)) (lf 7986913337) (lf 9371756720948718764056))))) (node (node (node (node (node (lf 155659) (lf 95667980976156) (lf 155659) (lf 155659)) (node (lf 59926672416781) (lf 140750642962500) (lf 59926672416781) (lf 59926672416781)) (node (lf 712787) (lf 107756837699632) (lf 712787) (lf 712787)) (lf 206716105719864)) (node (node (lf 42333143932939) (lf 117659824472116) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973740197) (lf 882780298319101960) (lf 101716973740197) (lf 101716973740197)) (node (lf 761885) (lf 1062957271447371844) (lf 761885) (lf 761885)) (lf 3260687)) (node (node (lf 9731948680) (lf 8855301941074556616748) (lf 9731948680) (lf 9731948680)) (node (lf 94905178124558540946620442) (lf 1044912086343876620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16040927463) (lf 1153056760107286632) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 119309428007061) (lf 85221546967052) (lf 119309428007061) (lf 119309428007061)) (node (lf 15302492357) (lf 882787995705966614) (lf 15302492357) (lf 15302492357)) (lf 62129856946281) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 134150821412944) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248672278) (lf 134148203872304) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131228)) (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424645268) (lf 8707745983091911983112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114603743) (lf 1153055658179723332) (lf 17114603743) (lf 17114603743)) (lf 3309861)) (node (node (lf 83417800140907063963435012) (lf 7527136373262611120182) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362575925) (lf 140747018207246) (lf 4362575925) (lf 4362575925)) (lf 16040960235) (lf 3342703)) (node (node (lf 990878240020267148) (lf 1130511268676403222) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047094281) (lf 747687703466000420) (lf 7047094281) (lf 7047094281)) (lf 141303419363561) (lf 9297933711458680799248))) (node (node (node (lf 1543626759) (lf 1425454) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1099008059235991579) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778333) (lf 882806686732550200) (lf 778333) (lf 778333)) (lf 141304359002337)) (node (node (lf 96216999387275) (lf 98967589650476) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010591510958326464662) (lf 140746615816200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1594336947366314084) (lf 140753326932038) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309873)) (node (node (lf 10256632912558071889926) (lf 9371954901322555981888) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16980091061) (lf 9076897040647423164430) (lf 16980091061) (lf 16980091061)) (lf 132507057823949) (lf 3416479)) (node (node (lf 1297089473536000016) (lf 137999850012710) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 100344827939109294114947084) (lf 118758262308900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958517) (lf 9371810759746200797200))) (node (node (node (lf 84122371432583) (lf 123156845821996) (lf 84122371432583) (lf 84122371432583)) (node (lf 12282405043) (lf 1152999579059339272) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 1098979471933440056) (lf 1827019) (lf 1827019)) (lf 3318163)) (node (node (lf 3288473615) (lf 117660629778496) (lf 3288473615) (lf 3288473615)) (node (lf 101717107974297) (lf 738667310071709708) (lf 101717107974297) (lf 101717107974297)) (node (lf 15638241477) (lf 140753326932048) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 13745439023113) (lf 85221278613512) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 140747421040660) (lf 17114325167) (lf 17114325167)) (lf 140203907735787) (lf 6420151563962208682000)) (node (node (lf 100617059360903) (lf 101160438923291) (lf 100617059360903) (lf 100617059360903)) (node (lf 15973564558) (lf 8560172046994641551398) (lf 15973564558) (lf 15973564558)) (lf 140204310421719) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 112160655638556) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 16846094406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 133055269986450) (lf 1107993268392067120) (lf 133055269986450) (lf 133055269986450)) (lf 2072827)) (node (node (lf 42334217805837) (lf 139650057355316) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 1044909887320358920) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101305037) (lf 1044953873959944260) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 12013707411) (lf 9371864818334892130348) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 140746884251660) (lf 1548443) (lf 1548443)) (lf 16040911015) (lf 3391835)) (node (node (lf 972878684850667668) (lf 1062934733606715404) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125358017388676) (lf 1153029266813255702) (lf 125358017388676) (lf 125358017388676)) (lf 62129856913457) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 9371720694350722990108) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 129756868476955) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415255) (lf 129756868476976) (lf 135804250415255) (lf 135804250415255)) (lf 9335178535360133824700)) (node (node (lf 112710479093893) (lf 138552156323916) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 74772159971336) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843297) (lf 129749620490310) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 86321931657349) (lf 9298077847537477845046) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094074925) (lf 8560172033800502018062) (lf 4094074925) (lf 4094074925)) (lf 16040943787) (lf 3482023)) (node (node (lf 1946361873) (lf 140754333909014) (lf 1946361873) (lf 1946361873)) (node (lf 1925323) (lf 1098968476816900132) (lf 1925323) (lf 1925323)) (lf 140753663541480) (lf 9297942718657935556624))) (node (node (node (lf 4764917767) (lf 1671244) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622097) (lf 140754334679156) (lf 35737416622097) (lf 35737416622097)) (node (lf 778323) (lf 9002893914660080746552) (lf 778323) (lf 778323)) (lf 141304358772929)) (node (node (lf 11745239183) (lf 131952938975276) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 9003056017858387312648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 140753998102598) (lf 1925351) (lf 1925351)) (lf 3522869)) (node (node (lf 100615582834823) (lf 9371954913417183887446) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564735) (lf 738671708118220820) (lf 1564735) (lf 1564735)) (lf 132507057627309) (lf 3539325)) (node (node (lf 99517413499013) (lf 138001863180336) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 1098968476817162276) (lf 121509793800333) (lf 121509793800333)) (lf 138554908754148) (lf 9371954874934276915216))) (node (node (node (lf 79174032212100) (lf 98967723868206) (lf 79174032212100) (lf 79174032212100)) (node (lf 16308953267) (lf 972858892499451912) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 1098997068683182136) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 26939175837705) (lf 123158993305676) (lf 26939175837705) (lf 26939175837705)) (node (lf 864792845495992472) (lf 76971183046668) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15906676901) (lf 140753863868496) (lf 15906676901) (lf 15906676901)) (lf 3391821)) (node (node (lf 31337759301641) (lf 1130531058946473992) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568176) (lf 140747421122580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175194343) (lf 7084252365015470014480)) (node (node (lf 126456052375686) (lf 1130538758749208632) (lf 126456052375686) (lf 126456052375686)) (node (lf 6510223437) (lf 1107976775717666854) (lf 6510223437) (lf 6510223437)) (lf 1144050111280365782) (lf 98966247473176)))) (node (node (node (node (lf 80273610948740) (lf 138548935098396) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739125925) (lf 134150821412934) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531287651155066900) (lf 127550328717360) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 2072701)) (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025317) (lf 828737102924939272) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832738461) (lf 9003056050843736145988) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 14161436819) (lf 7527091336166825705524) (lf 14161436819) (lf 14161436819)) (node (lf 1564827) (lf 9076897039547911536652) (lf 1564827) (lf 1564827)) (lf 860263) (lf 3408225)) (node (node (lf 221203) (lf 1130493676355878932) (lf 221203) (lf 221203)) (node (lf 7047012421) (lf 1044917583902015510) (lf 7047012421) (lf 7047012421)) (lf 62129722499121) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 7527136358968959959068) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 17181925592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108004270019068054) (lf 1071984262045827120) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14093884496544365527102)) (node (node (lf 7527046280383705464964) (lf 139652339056726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 1098953083654291464) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345474265) (lf 127557845188678) (lf 141302345474265) (lf 141302345474265)) (lf 3391789)) (node (node (lf 6641530511650192507012) (lf 9371954895824997842998) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107757) (lf 140747018387470) (lf 8389107757) (lf 8389107757)) (lf 68727060930605) (lf 3408249)) (node (node (lf 6509797393) (lf 137999715794980) (lf 6509797393) (lf 6509797393)) (node (lf 59928551710789) (lf 882795692287361060) (lf 59928551710789) (lf 59928551710789)) (lf 16443662515) (lf 8855247882485865283600))) (node (node (node (lf 11208302727) (lf 2064508) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 6789032397843495747592) (lf 62126769446957) (lf 62126769446957)) (node (lf 614427) (lf 1044936275599605816) (lf 614427) (lf 614427)) (lf 141303419248833)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 9076897037348888281096) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 1062977062656868432) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 118209782145159) (lf 698134917183275016) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 882786895523250196) (lf 4228309039) (lf 4228309039)) (lf 9298240007368016167084) (lf 3441023)) (node (node (lf 125355869642884) (lf 16844980272) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062962225558880396) (lf 1062968270321975332) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 138554908639412) (lf 1245208))) (node (node (node (lf 1006739467) (lf 117659421818926) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 675614716265152520) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956932425629850) (lf 118760409710660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529)) (node (node (lf 44533509398541) (lf 138553498501216) (lf 44533509398541) (lf 44533509398541)) (node (lf 516157) (lf 8707691942095406694412) (lf 516157) (lf 516157)) (node (lf 9003074085041038983332) (lf 140753059381352) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539277)) (node (node (lf 84122774184073) (lf 140747891343368) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 1153055654958497812) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175194287) (lf 94567664025616)) (node (node (lf 11745468587) (lf 107762542051396) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395921) (lf 1098997067475222566) (lf 53331750395921) (lf 53331750395921)) (lf 1144050110474928310) (lf 138548666662936)))) (node (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 127553751547984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 47834326425623) (lf 17180442672) (lf 47834326425623) (lf 47834326425623)) (lf 14020088513050138345532)) (node (node (lf 112710479093899) (lf 117660629778496) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 882780298453483528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8523620447) (lf 9076861041537218084932) (lf 8523620447) (lf 8523620447)) (lf 3277089)) (node (node (lf 1946361877) (lf 9371864822732938641460) (lf 1946361877) (lf 1946361877)) (node (lf 2056371) (lf 972867688995258382) (lf 2056371) (lf 2056371)) (lf 15638249700) (lf 3514795)) (node (node (lf 1286173) (lf 85222083919892) (lf 1286173) (lf 1286173)) (node (lf 7047012361) (lf 9003056025554968707094) (lf 7047012361) (lf 7047012361)) (lf 13577312605488242360368) (lf 6641602564839673528336))) (node (node (node (lf 1105927) (lf 9371864809538799108124) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 1130537662458789992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034163414) (lf 1099008059235991600) (lf 15034163414) (lf 15034163414)) (lf 9445881521099733975230)) (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1044909887320621064) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668572) (lf 1099005860212703302) (lf 140752589668572) (lf 140752589668572)) (lf 3522861)) (node (node (lf 810733704834072708) (lf 8855355995265201438784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559197) (lf 1098997065864609806) (lf 12953559197) (lf 12953559197)) (lf 139104396091627) (lf 3187075)) (node (node (lf 6510092313) (lf 140748495478820) (lf 6510092313) (lf 6510092313)) (node (lf 59928551661581) (lf 90165322760228) (lf 59928551661581) (lf 59928551661581)) (lf 9224480056519836713138) (lf 7527136352371890192400))) (node (node (node (lf 747680011046158471) (lf 100067101294636) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11216124835161333678096) (lf 639585917098639368) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1810635) (lf 140749836959800) (lf 1810635) (lf 1810635)) (lf 9482770506746634698944)) (node (node (lf 44531361898509) (lf 105565330604086) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 675616915288408076) (lf 3825639449) (lf 3825639449)) (node (lf 7852564517) (lf 140753058463824) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 963870386017198214) (lf 882790748243132424) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953575599) (lf 1153029266679037972) (lf 12953575599) (lf 12953575599)) (lf 9298240007367613317292) (lf 5756068777307456864272)) (node (node (lf 1324114369164197927) (lf 129752774836272) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 16040681615) (lf 9076861023945032040484) (lf 16040681615) (lf 16040681615)) (lf 8523800631) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 139649654702126) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 738665111048454152) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 1107993268392083524) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 5436219409) (lf 7084360466799689891884) (lf 5436219409) (lf 5436219409)) (node (lf 516147) (lf 76971183226892) (lf 516147) (lf 516147)) (node (lf 7449927719) (lf 140753998905462) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 119307280507017) (lf 738675560435449868) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441906360) (lf 82468070096918) (lf 140750441906360) (lf 140750441906360)) (lf 16040911023) (lf 105562780467216)) (node (node (lf 1053937981860438154) (lf 1130531062973005892) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7583965201) (lf 1044936275599491120) (lf 7583965201) (lf 7583965201)) (lf 7986815033) (lf 9298023787849274884120))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98966515908636) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 140754334285892) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 107757508788272) (lf 16309215443) (lf 16309215443)) (lf 206715971502136)) (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 74771488702472) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369933) (lf 1098986069003206724) (lf 8389369933) (lf 8389369933)) (lf 3293455)) (node (node (lf 9731932296) (lf 9298023798844391161900) (lf 9731932296) (lf 9731932296)) (node (lf 1564861) (lf 1062926485121794060) (lf 1564861) (lf 1564861)) (node (lf 16577798375) (lf 9076897092324469669996) (lf 16577798375) (lf 16577798375)) (lf 3408215)) (node (node (lf 119309428007049) (lf 85221547048972) (lf 119309428007049) (lf 119309428007049)) (node (lf 13691822212) (lf 972885281718435862) (lf 13691822212) (lf 13691822212)) (lf 62129856946257) (lf 139647641436176))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 17181139024) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 135247849717808) (lf 135804250415315) (lf 135804250415315)) (lf 9445872513900345131196)) (node (node (lf 112710479126669) (lf 117661435084876) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 9002893888271801679880) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1153056757691367492) (lf 1827031) (lf 1827031)) (lf 3326245)) (node (node (lf 86321931657363) (lf 7896071254737473241142) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362575917) (lf 972878684111699982) (lf 4362575917) (lf 4362575917)) (lf 15906726091) (lf 3375473)) (node (node (lf 990895282651873428) (lf 137998776188950) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663051) (lf 972868789983297572) (lf 1663051) (lf 1663051)) (lf 141303419347177) (lf 9371720687753653223440))) (node (node (node (lf 2617368583) (lf 1474612) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1108015261108060268) (lf 35737416622125) (lf 35737416622125)) (node (lf 761939) (lf 882806687403638840) (lf 761939) (lf 761939)) (lf 141304359002305)) (node (node (lf 9731956875) (lf 105564659515436) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 1044953869933412360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 140753461166150) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 84023517546404981246148614) (lf 9298239982621621616704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 6789077440436839301140) (lf 12684992669) (lf 12684992669)) (lf 132507057823917) (lf 3441021)) (node (node (lf 1351717) (lf 138003206160422) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 1044925280483409956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389566517) (lf 8855355968876922372112))) (node (node (node (lf 84122371432581) (lf 131952938975276) (lf 84122371432581) (lf 84122371432581)) (node (lf 12148170899) (lf 6789068426640514777096) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 1107986671322398776) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 5435957263) (lf 123158187999296) (lf 5435957263) (lf 5435957263)) (node (lf 106115288719513) (lf 972867688861040652) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638241445) (lf 1108016358136594512) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 31337759301653) (lf 137997836746760) (lf 31337759301653) (lf 31337759301653)) (node (lf 1144019871287656622) (lf 1044916484390387732) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16175194347) (lf 6641512492847125954576)) (node (node (lf 100067236438150) (lf 138003206307896) (lf 100067236438150) (lf 100067236438150)) (node (lf 130856783528078) (lf 9076680881059448520742) (lf 130856783528078) (lf 130856783528078)) (lf 135805995245751) (lf 131951596797976)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 127553751547974) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7852302357) (lf 140750642249776) (lf 7852302357) (lf 7852302357)) (lf 2089211)) (node (node (lf 81000833945388945089052676) (lf 105565330604086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 1098953083654111240) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980386013) (lf 1098997069488488516) (lf 16980386013) (lf 16980386013)) (lf 3277079)) (node (node (lf 14161191059) (lf 9371954890327439704108) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 1062968268711362572) (lf 2056381) (lf 2056381)) (lf 16577781927) (lf 3490139)) (node (node (lf 972878684850667656) (lf 1098963530625744908) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 6912925767) (lf 82468741365782) (lf 6912925767) (lf 6912925767)) (lf 62129856716849) (lf 112159850332176))) (node (node (node (lf 13221568645) (lf 6715398554930970476572) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 129756868862060) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568621101266) (lf 135254426697776) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2089087)) (node (node (lf 112711552966797) (lf 139651667968076) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 118756383178760) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338129) (lf 134148203872326) (lf 6510338129) (lf 6510338129)) (lf 3260711)) (node (node (lf 99516339658901) (lf 9371864823832450269238) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 1153029266276384782) (lf 4094074909) (lf 4094074909)) (lf 9224444023324234301610) (lf 3506545)) (node (node (lf 4362313753) (lf 90170355744804) (lf 4362313753) (lf 4362313753)) (node (lf 1663115) (lf 828752496758816804) (lf 1663115) (lf 1663115)) (lf 140753663525096) (lf 6715425569931664982032))) (node (node (node (lf 4765048839) (lf 1753174) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446959) (lf 140754334695542) (lf 62126769446959) (lf 62126769446959)) (node (lf 778315) (lf 9076680890955053170744) (lf 778315) (lf 778315)) (lf 141304224686305)) (node (node (lf 11745222795) (lf 138550008840236) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 9076842994153359736840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 127557845188688) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 118207768879239) (lf 9372026971011221946454) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592311) (lf 1098959680723877908) (lf 4362592311) (lf 4362592311)) (lf 139104127590573) (lf 3359103)) (node (node (lf 125906229502117) (lf 10402447408) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 1107975676206120996) (lf 130305886822541) (lf 130305886822541)) (lf 1135041812513980596) (lf 9298239956233342550032))) (node (node (node (lf 83572078723204) (lf 100067235512366) (lf 83572078723204) (lf 83572078723204)) (node (lf 16308920467) (lf 8559955857719852957704) (lf 16308920467) (lf 16308920467)) (node (lf 1728667) (lf 1108004267937939512) (lf 1728667) (lf 1728667)) (lf 3514795)) (node (node (lf 44531361882121) (lf 131955086458956) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717040857240) (lf 118756651433996) (lf 101717040857240) (lf 101717040857240)) (node (lf 16443547845) (lf 140753998102608) (lf 16443547845) (lf 16443547845)) (lf 3440973)) (node (node (lf 1677893641) (lf 1062934733338279944) (lf 1677893641) (lf 1677893641)) (node (lf 141300197744825) (lf 9003056024455457079316) (lf 141300197744825) (lf 141300197744825)) (lf 132507192058031) (lf 9297861653864642740240)) (node (node (lf 1035927981531652230) (lf 140754334187576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583965261) (lf 140748629000230) (lf 7583965261) (lf 7583965261)) (lf 1144050111280365750) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 17181139014) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650483863572) (lf 129749620408368) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 14020088513050675347548)) (node (node (lf 95117487743115) (lf 138550679928886) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 828737103596027912) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 9076843027138708570180) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 7527136372163099492404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 7231862345302922264590) (lf 2056383) (lf 2056383)) (lf 925801) (lf 3440993)) (node (node (lf 1286299) (lf 1130504671472320532) (lf 1286299) (lf 1286299)) (node (lf 4765294601) (lf 140747555340310) (lf 4765294601) (lf 4765294601)) (lf 62129454063665) (lf 138548129792016))) (node (node (node (lf 11074183301) (lf 9298023790048298139676) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 1062977065811017832) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568621101206) (lf 1099005860212703280) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 141304358953199)) (node (node (lf 7527046286980976582794) (lf 131956428636256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957911) (lf 1107960283043250184) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564942040) (lf 134154915053638) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440941)) (node (node (lf 702645114753925252) (lf 9372026953419035902006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8389107741) (lf 1044913185855504398) (lf 8389107741) (lf 8389107741)) (lf 62129722466349) (lf 3424633)) (node (node (lf 6510092317) (lf 1130531060825522212) (lf 6510092317) (lf 6510092317)) (node (lf 59928820162629) (lf 972885282657959972) (lf 59928820162629) (lf 59928820162629)) (lf 16577880275) (lf 9297969740255699828752))) (node (node (node (lf 10134610055) (lf 2080894) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672337) (lf 630578719320277000) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584825608356753915930) (lf 1062950674377523256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157564759124345056)) (node (node (lf 9346855575561) (lf 105565196386356) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 6051171644292049518604) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 1071984262045827152) (lf 7047258149) (lf 7047258149)) (lf 3522875)) (node (node (lf 819738705199775878) (lf 698136016694919176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341879) (lf 882786896194338836) (lf 8523341879) (lf 8523341879)) (lf 8855504637150434525356) (lf 3473791)) (node (node (lf 125356406513796) (lf 16846094384) (lf 125356406513796) (lf 125356406513796)) (node (lf 1062970472097464460) (lf 1071975469576732708) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023543) (lf 94568200896536))) (node (node (node (lf 9597722763) (lf 123156980039726) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 9002686722688942260232) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 1044942872669372484) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (node (lf 499763) (lf 882782498147827724) (lf 499763) (lf 499763)) (node (lf 1892455) (lf 1108015265201700972) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 101715094462613) (lf 140754333794312) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 7231862349700968775702) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17114718443) (lf 95667175669776)) (node (node (lf 11611234443) (lf 138001863278660) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418129) (lf 140751985229862) (lf 62127843418129) (lf 62127843418129)) (lf 9372058511608756486326) (lf 139648178307096)))) (node (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 138004279394384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 127550328799280) (lf 52232641372183) (lf 52232641372183)) (lf 114852565098911132447113276)) (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424759956) (lf 882780299124572168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523604055) (lf 1153051260133146692) (lf 8523604055) (lf 8523604055)) (lf 3178789)) (node (node (lf 3556974613) (lf 9298122882434240004148) (lf 3556974613) (lf 3556974613)) (node (lf 1400987) (lf 78070694674446) (lf 1400987) (lf 1400987)) (lf 16108036326) (lf 3342691)) (node (node (lf 1946329101) (lf 1130531059751780372) (lf 1946329101) (lf 1946329101)) (node (lf 7047094341) (lf 9076843001849941131286) (lf 7047094341) (lf 7047094341)) (lf 13577312604388730732592) (lf 7084324422609508073488))) (node (node (node (lf 1543577607) (lf 9298239962830412316700) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 1108013062084804712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159866687640) (lf 1108015258624950320) (lf 123159866687640) (lf 123159866687640)) (lf 9445881521099197104318)) (node (node (lf 9961448974183116652550) (lf 139654083887216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 1062924286098538504) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668568) (lf 1108013059601662022) (lf 140752589668568) (lf 140752589668568)) (lf 3457327)) (node (node (lf 810733705035423876) (lf 9298077853035035983936) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16980123837) (lf 1108004265119367182) (lf 16980123837) (lf 16980123837)) (lf 132507057873069) (lf 3219847)) (node (node (lf 6510092305) (lf 140754334023716) (lf 6510092305) (lf 6510092305)) (node (lf 100344827939109294114947140) (lf 118758262226980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007157) (lf 8265006115321614434320))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333661712) (lf 639585919246123016) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2056413) (lf 1044936275599687736) (lf 2056413) (lf 2056413)) (lf 1157564758318907584)) (node (node (lf 1140973577) (lf 117659958689846) (lf 1140973577) (lf 1140973577)) (node (lf 4362543129) (lf 972859992279531532) (lf 4362543129) (lf 4362543129)) (node (lf 6778560549) (lf 1071986461069115472) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 963870385950048390) (lf 1130511267736879112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 81369229738004) (lf 17114341567) (lf 17114341567)) (lf 1957999) (lf 83572547584016)) (node (node (lf 1324114368627269638) (lf 17181138992) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16040845455) (lf 828753595599355942) (lf 16040845455) (lf 16040845455)) (lf 7986798647) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 100067638165556) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 747672310303211528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321693) (lf 140750642266180) (lf 6510321693) (lf 6510321693)) (lf 3162383)) (node (node (lf 79724190736521) (lf 7527082324569524437036) (lf 79724190736521) (lf 79724190736521)) (node (lf 516139) (lf 1044912086343794700) (lf 516139) (lf 516139)) (node (lf 7986798663) (lf 8781713156148537688168) (lf 7986798663) (lf 7986798663)) (lf 3473749)) (node (node (lf 119309428007063) (lf 85221546786828) (lf 119309428007063) (lf 119309428007063)) (node (lf 1613893) (lf 118757322522646) (lf 1613893) (lf 1613893)) (lf 17114718383) (lf 112159850332176)) (node (node (lf 1417261) (lf 1062957274601717828) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 1062950674377408560) (lf 62128917192721) (lf 62128917192721)) (lf 7852597305) (lf 9372080980121890029592))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 10402529350) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134419) (lf 1044942872669356080) (lf 14430134419) (lf 14430134419)) (lf 1024123)) (node (node (lf 42333143965709) (lf 131953475846196) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 74772159791112) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241755165) (lf 1107993268392165444) (lf 6241755165) (lf 6241755165)) (lf 3326223)) (node (node (lf 1543675923) (lf 8855355984270085161004) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 1098955282677628940) (lf 1548467) (lf 1548467)) (lf 15638257831) (lf 3424599)) (node (node (lf 828746454143238280) (lf 1044920335097200652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125358017388676) (lf 8560172038198548529174) (lf 125358017388676) (lf 125358017388676)) (lf 62129856946225) (lf 94567664025616))) (node (node (node (lf 9463472261) (lf 6641602571436743295004) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 17181925456) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 17180524592) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345000124)) (node (node (lf 112711552868493) (lf 123158993305676) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796951) (lf 9076680864566774104072) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114587351) (lf 14496170054) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 99516071190675) (lf 9371810780636921724982) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362575901) (lf 882783596988366862) (lf 4362575901) (lf 4362575901)) (lf 15906726059) (lf 3408241)) (node (node (lf 990895282651873420) (lf 138003206029334) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1679563) (lf 90165322580004) (lf 1679563) (lf 1679563)) (lf 132507124990184) (lf 7084333429808762830864))) (node (node (node (lf 4764852231) (lf 1490998) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365777) (lf 1130538762238869612) (lf 26941189365777) (lf 26941189365777)) (node (lf 761931) (lf 8560172056890246201400) (lf 761931) (lf 761931)) (lf 141304358904033)) (node (node (lf 96216999387271) (lf 112161729380396) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925142) (lf 140751984984072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1108019656671526982) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 100615582834835) (lf 9372081002112122585152) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 7231862348601457147924) (lf 16980091053) (lf 16980091053)) (lf 139104396091597) (lf 3473789)) (node (node (lf 1315106069726666756) (lf 140754334040102) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 100344827939109294114897932) (lf 1062939679261327396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104664576181) (lf 9298077826646756917264))) (node (node (node (lf 684626317392527492) (lf 138550008840236) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16308936883) (lf 666607516339306504) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 140749837041720) (lf 1826971) (lf 1826971)) (lf 3416479)) (node (node (lf 44533509398543) (lf 131954281152576) (lf 44533509398543) (lf 44533509398543)) (node (lf 106115288703129) (lf 828739301008605196) (lf 106115288703129) (lf 106115288703129)) (node (lf 16443613413) (lf 140753461166160) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 1677910025) (lf 138003205914632) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 1098959680724140052) (lf 1581121) (lf 1581121)) (lf 132507192090799) (lf 85771570872336)) (node (node (lf 126456052433063) (lf 1130531062167699512) (lf 126456052433063) (lf 126456052433063)) (node (lf 15973728398) (lf 1153029267886997542) (lf 15973728398) (lf 15973728398)) (lf 140204310323415) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 138004279394374) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1531287651155066948) (lf 5369282608) (lf 1531287651155066948) (lf 1531287651155066948)) (lf 2056435)) (node (node (lf 81000834017453136398098442) (lf 112162400469046) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103916265447573) (lf 140746615554056) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101304989) (lf 140751985475652) (lf 15101304989) (lf 15101304989)) (lf 3391773)) (node (node (lf 12013723795) (lf 8855301942174068244526) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 1098997065730392076) (lf 1564851) (lf 1564851)) (lf 1108016365787996326) (lf 3318163)) (node (node (lf 972878684850651272) (lf 85221681004558) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1468229559387742214) (lf 1044917583901933590) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 62129722695761) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 7527082315773431414812) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 138005219836022) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 999917878962176150) (lf 17181638704) (lf 999917878962176150) (lf 999917878962176150)) (lf 14093884496544902529118)) (node (node (lf 6346382602072256233604) (lf 131955757547606) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 1044909887320539144) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348688) (lf 135247849717830) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309863)) (node (node (lf 99516071190661) (lf 8265105215404137693238) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 1044913185855422478) (lf 8389107765) (lf 8389107765)) (lf 1941613) (lf 3252619)) (node (node (lf 6509797401) (lf 1130504672546062372) (lf 6509797401) (lf 6509797401)) (node (lf 1679437) (lf 972878685588095012) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 7084360451406527102992))) (node (node (node (lf 9597689991) (lf 1835104) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688721) (lf 5239505895649074839560) (lf 62125695688721) (lf 62125695688721)) (node (lf 680011) (lf 1153029269094957112) (lf 680011) (lf 680011)) (lf 141304224686273)) (node (node (lf 11745222791) (lf 105564793733166) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1153049057083326472) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 134154915053648) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 118209782161559) (lf 9372026976508780085344) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592303) (lf 828743700665794580) (lf 4362592303) (lf 4362592303)) (lf 139104127393965) (lf 3383707)) (node (node (lf 98967590576260) (lf 16844898352) (lf 98967590576260) (lf 98967590576260)) (node (lf 1062970472097464516) (lf 140748494864420) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 138554908754100) (lf 85772107743256))) (node (node (node (lf 83572548509830) (lf 105564793733166) (lf 83572548509830) (lf 83572548509830)) (node (lf 1089971177462849682) (lf 9002677715489687502856) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 2056395) (lf 9076861034940148318264) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 3288473613) (lf 131955757547606) (lf 3288473613) (lf 3288473613)) (node (lf 105565532897432) (lf 7231952416195958210572) (lf 105565532897432) (lf 105565532897432)) (node (lf 16443547813) (lf 1099005866923688040) (lf 16443547813) (lf 16443547813)) (lf 3457357)) (node (node (lf 3825410069) (lf 1071941932593037320) (lf 3825410069) (lf 3825410069)) (node (lf 141300197728441) (lf 9076843000750429503508) (lf 141300197728441) (lf 141300197728441)) (lf 17114734831) (lf 9371648630159615164432)) (node (node (lf 3154485291) (lf 107762541969476) (lf 3154485291) (lf 3154485291)) (node (lf 5436448785) (lf 1044926379995037734) (lf 5436448785) (lf 5436448785)) (lf 1144050111280234678) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 17181925446) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287651154952212) (lf 134148203790384) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 14020088513050675347516)) (node (node (lf 112709673787531) (lf 139650191573046) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322458773) (lf 972878683709046792) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232406172) (lf 1153049061109858372) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3178785)) (node (node (lf 1220629) (lf 8855301945472603127860) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 738668408912248846) (lf 1466539) (lf 1466539)) (lf 131957033582820) (lf 3473761)) (node (node (lf 1269907) (lf 882790749048438804) (lf 1269907) (lf 1269907)) (node (lf 7047094343) (lf 1108004265656238102) (lf 7047094343) (lf 7047094343)) (lf 13577312605488510992432) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 9371810766343270563868) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1130533264412213352) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 1108013059601662000) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204310388927)) (node (node (lf 7527046286980775231620) (lf 138553498501216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 140746615734280) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958095064) (lf 17181638726) (lf 123709958095064) (lf 123709958095064)) (lf 3457325)) (node (node (lf 810733705035423890) (lf 9372080996614564446262) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953559221) (lf 140747018469390) (lf 12953559221) (lf 12953559221)) (lf 68726792233005) (lf 3449251)) (node (node (lf 4362280977) (lf 1062939682415673380) (lf 4362280977) (lf 4362280977)) (node (lf 44535388872717) (lf 8560172045895129923620) (lf 44535388872717) (lf 44535388872717)) (lf 16577880243) (lf 9371756716550672252944))) (node (node (node (lf 11208351879) (lf 95669054717996) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446929) (lf 630578719991365640) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827037) (lf 1098979471933358136) (lf 1827037) (lf 1827037)) (lf 1157564759124345024)) (node (node (lf 1140973581) (lf 131953475846196) (lf 1140973581) (lf 1140973581)) (node (lf 3825655833) (lf 639588116121894924) (lf 3825655833) (lf 3825655833)) (node (lf 7315693637) (lf 1099005860212703312) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 963853893275631750) (lf 747682759421771784) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 8560172037099036901396) (lf 8523341871) (lf 8523341871)) (lf 9298240007368015970476) (lf 3506559)) (node (node (lf 1026919682631049348) (lf 127553751547952) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854107422429315212) (lf 140751985213476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896951) (lf 95667712540696))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 1153003977105915912) (lf 64325255864357) (lf 64325255864357)) (node (lf 794717) (lf 1062957271447289924) (lf 794717) (lf 794717)) (lf 3178765)) (node (node (lf 5435957257) (lf 7084333445201925619756) (lf 5435957257) (lf 5435957257)) (node (lf 499755) (lf 9002893890470824935436) (lf 499755) (lf 499755)) (node (lf 7047274567) (lf 1108019663248212084) (lf 7047274567) (lf 7047274567)) (lf 3375445)) (node (node (lf 119307280507029) (lf 698136016963354636) (lf 119307280507029) (lf 119307280507029)) (node (lf 140750441922748) (lf 738672806958759958) (lf 140750441922748) (lf 140750441922748)) (lf 16040943791) (lf 98965710602256)) (node (node (lf 15772000427) (lf 138003206406212) (lf 15772000427) (lf 15772000427)) (node (lf 7584096337) (lf 9076861025044543668262) (lf 7584096337) (lf 7584096337)) (lf 7986913385) (lf 7084333434206809341976)))) (node (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 129752774836304) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 129749620490288) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719085)) (node (node (lf 95117487743109) (lf 131954281152576) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002839869819446395028) (lf 972885280778911752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321431) (lf 9076870048736472842308) (lf 15101321431) (lf 15101321431)) (lf 3195173)) (node (node (lf 29139004465157) (lf 9298167918430513791028) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056363) (lf 118756785651726) (lf 2056363) (lf 2056363)) (lf 16108036324) (lf 3195245)) (node (node (lf 85837127663780156267462668) (lf 1062934734143586324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5436383241) (lf 1153049058022850582) (lf 5436383241) (lf 5436383241)) (lf 132507192107241) (lf 7527046280379342618640))) (node (node (node (lf 2617319431) (lf 9372080982320913285148) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1130538761970434152) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564376728) (lf 1108016358136594480) (lf 14564376728) (lf 14564376728)) (lf 9408965512754617893054)) (node (node (lf 1215980696489771014) (lf 139654889193596) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135802505322663) (lf 1098953083654373384) (lf 135802505322663) (lf 135802505322663)) (node (lf 140752589652184) (lf 140753058463814) (lf 140752589652184) (lf 140752589652184)) (lf 3178801)) (node (node (lf 1237015) (lf 9371909865326282195008) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 140751985033230) (lf 12685058221) (lf 12685058221)) (lf 139104127639725) (lf 3375485)) (node (node (lf 1297071878934036496) (lf 1130511269750145062) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 100344237589254090412032012) (lf 1044925280483328036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1024117) (lf 8855301925681393827856))) (node (node (node (lf 1677860873) (lf 112161729380396) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 972855593964519432) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 1062950674377605176) (lf 1810587) (lf 1810587)) (lf 1157563658807279808)) (node (node (lf 26939175854089) (lf 131953610063926) (lf 26939175854089) (lf 26939175854089)) (node (lf 11511056563710617616408) (lf 7231862344203410636812) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15906709733) (lf 1099008059235991632) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 1253401) (lf 85221278531592) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1044916484390305812) (lf 12819292335) (lf 12819292335)) (lf 69826572574767) (lf 83572547584016)) (node (node (lf 1324114369164140550) (lf 1130511270958104632) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15973728458) (lf 882796791127900198) (lf 15973728458) (lf 15973728458)) (lf 7986667575) (lf 112160387203096))) (node (node (node (lf 7453250302387237781643) (lf 105565196386356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 8560036922513145774088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761933) (lf 118760409792580) (lf 761933) (lf 761933)) (lf 3211535)) (node (node (lf 79724123619464) (lf 8855247897879028072492) (lf 79724123619464) (lf 79724123619464)) (node (lf 516123) (lf 140746884169740) (lf 516123) (lf 516123)) (node (lf 7986798631) (lf 9076861061328427384936) (lf 7986798631) (lf 7986798631)) (lf 3490133)) (node (node (lf 101715094446217) (lf 882790748511567884) (lf 101715094446217) (lf 101715094446217)) (node (lf 630853) (lf 828744799506333718) (lf 630853) (lf 630853)) (lf 9372026984762366017710) (lf 123154966773776)) (node (node (lf 26941055082509) (lf 1107993268392067099) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755344) (lf 1098979471933243440) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 206716105818216) (lf 1277980))))))
set_option maxRecDepth 524288 in
private def p23208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x389472782589ccb2de45a58107175a29ec0b581450832061c21f4e6386ba19241bb4e618996146272fc5af0bd538c627184e11c622eca72ece3109c216bc2e885cb0be2098c1a182989c370aa470d4e5b8302395a72cc17300d9395e01480669cab0a946fc4e53809a386a728c161169536362d18d8c9c9f080c5e34e4d8b3e2f1a725c16f169539262fc8bca9c8f17e45e64e458452390e0ee825b1b5336a43534e4186b20b0c18383709c2b38545e44e3f8a0e388a71ec73b0d15378e0198de2851f0a3c71dc285064138e61d383e49c6f148429c4e35880e10c215ac2b5064138ce1e583c908e538c62068bca9c5f12346c542bf9c4a2f1a15ec2bd057e0c82716c4df0a31370e27f8dc29c570aec0f54e29886a1542713c5af0c3e172a712c5a5179d388e271851a9c4313fc15781de9c3f0da416f4e1d806e0e2270dc50103bd35c62838d709c33141c16081ea8033005400c8bb31c2f138c1c44e158b462f3a709c22703b938460038d1a9c1f0a5409c4e0d88c60f3a705c4cf0afd10a6214842708e5382603a80129c0f08a40ee4e058aa610d626785ca886710cc23084349c0713b46cf4e018e1e19d26ffc17b0597014403642c985920c3c1654dfd804e03f46104dfb89c2146a6fcc00b000e0552151c10702ca0aa40ef81450d5a1c84346429f85460c1c14f4df7894212ea6fac4a90ade18e26adc3631ab5056e0ad8919066623ea0adc32906460c94480415982b6003c0ac45d38062073a2e7c3a707c1156e2e984c90b9d155e2ad84c70aad37ce246864d097537c630384850112111c29b820b1bdf1d1c35bc72b0d6d37b61f383df00fa034235dc6e30d7537ae291857e967301d40574b2596722c926f4c10902ad2cee26284c70afd2ce659c85fd167504ce14581329b97042409c4dc79b8e372c56c80ef1639379e03a80d09bcb12942394c2180ea02ca2f9c60d0c1619622f7c5ef099a17ca2c1cc1f1842160c60e4de3879a0e2a6f0c7e5037222d26efc48b1b15377640881ab0fc9376e1ad83c69bb3115c6e94dd7894212dc6e9c45b07bd12fe6bf8dd2897b12fc22b84bc8eb3123c6c546d58eb20c0c37186d49bab13b41c54dd38fc606ac4074dd19ba2374c0de87dc9ba71f8c6e8c1b9036e22726e7c5ed0bd60b0421741a7832a069a6e6cdcd036e06c43e74dcd8fba06ac4044dcb81c6035c5754dc980ea02c26e3c0e501e203ec56b4dc583ea004a6e1c2ab03bd37061ad83709b7f03240814cf799ee17f46364dbd805a0e2a6ddc263064136e607b80e9160535f60bd8d7c98d317e46344db7806e04d253fc50b09a11b9e3738aaf009a29fa373c03f00822fa2331c6af0cc61b9c1c74db582ce0abc03081df1a2e19c26d9c111084e102a6d8c4a107c136be285805303d136b6036806f009e04026d5c5c30b7e1ed234fc69f0e7a19ca6d4c73b0d7d1d363a6874f0ded369e1d1839712c136960f98238934327a413a89a09b47103c6d0c7450df71cdc37d4d9f805a0e226cec4d10c1e16d42394d9b8192004a6ccc19d003602426cbc34f06d51cd63a286010cd319a439a4d9588f61852372c73b0dc9185e30386169b2703a407b80f515d52d160b6816702e22d126c8c04f07c1185630386149b1f181c19786169b1b140c28b45b18b96183c2d84d8b894212da2d8c5b108e536260f9807b01a102e60848134816b02d400480b89b0f183425385e90c75361630485d90c5d111e19985370c3504f6291813c878f07cc11f43c18782111c1e34d8388ee12ba6c0c35d0c7935fe0dc81b30f9d18a62488628827b182c31386290b5e139c2684137826e002c09e437b80560de6277829303a901c61bd830506f101be038800700dd35f6028806e9af700dc1c24d799a1e1c426bbc3630c7d35d627183829ae713540e34d71857207aa6b7c50703d135b613583209ad7098c1624d69806e04e259ecb3d167217ec592463f8c1a18fa6b3c03900251a2639e86889acb13c401c83869ac71cf434f46a582160c82332c6650d4901fe0cc807e9ac3122c6afc3a707a1357608481548d27123c3494d4d832a35326adc60d095215f431e4d5986760dda33dc72f0cf5355e19e83769a9706546a54d558b5e172a365c48b07a119be33786ca9aa7182c31447038e9e1c0a359c7430d65354668887129a9f1c0c3a7873e8e0f19a43834d47832a351a6a6c4931a970cec0d34d09892634226a4c6c70e6e1a426a3c4950692069a6a2c5c1065e1862392c7250b31350e36387370e8935060f9823a8e83141428b451f898a17b228ec51d098a147a394c66d0e91199e3a085330cce1c9c2ce47258e9a1d3c392466b8cd61ca269fcd0f0e7d34f619c83709a6b0cb469a4d3b85ce3432121c317048534e60f9821e9a6f182c1a3854f0c5534763038d1c9a6b181c24485c10c311a3e3a1868e9a67349c1b546c58e861b12698c4030825108e20184229a5f14cc1054d2d84c634ae0f9833f064134a630382d90b820dac30b8d279a221b6a692c40b08e5348e1a08d21825a069268fc1a703460d0409c4d1d8912186268dc4ed0711346634e8d178e761a9a68ac75906d61b8633786e08d7b1cac35e4d138212004a688c7430e81343e3a7874c9a1b0cdc1b84d0b867e086a36cc74d0e9e1b62684c195015a1a4e1a281a68cdb19b434941a5832a0692683c3ab07bd) (q (ReplayFast.packedGroup 6 0x7a23a1cbbd07222ed239ec4a10b9d1cee6c584a117451cde2868dce8e5700f46da43e3808a0f8a390c1951a3d1a1e28486868e3b0ccc6f8471b866634ba38cc1831c1d04ce08581328e1f17dc63444478c0e111a386c49d1b091c2e27185168c3b181c30e419f8322067a318c6090c6118be304862e8dc7181c6a246198c0e186230dc6070c3518ce30486328d2b1b8c34a46d38e361b4a384c71b0e311bfe38d86fe8de31c6c37846858e1e1a12377c72b0ddd1b1e39b86c68cc31d0c33043038e860c0a375c7430dd511563a784548d9b1d3c366469b8e421a6a33cc73d0cf1001639d800489871c7426144558e121152369c70d08a91986385845486071b4c18140058cc200125e6c61f09ce38125e5c4cf0aa52f260c2806e978f18346fa46298c1618a25e2c35b1a792f0e3068d808d2706543494115832e04522ddc60f0b7518e630686388c77183431d463d8c1a18f20d0c1950341068e0ca81a2835306540d4452d8c2214b2313c60b0c4d189630586248c47182c311462b8c1618aa5ddc3351a3908b6254822c976701646b84bad86c2361a5bcc4911a6d088e18b83110589087610e8309044526ce22d83e49363045c0c544d7844e135c0ee452181c61dc215fc0cb0201006615f8019177614841c98bc30fee2eca36bc5230aa114862908b791ca20afc014852102be2eec00c89b313620e4c5e18bb31c062f2c36b8384974f115c5d1c45b07c12d2e2748de296330d7c69646d7887e110424585f7093e2f34212814284bb014c12e46b18dae1ac2571c3a907a90ace15983208a43148415f8bc3030a1f4a53dc3a707a918d628486348fef00b46ff472f8a46341a290cbad00322eec15f83931766380c29047238b22239a38fc469086d1be615c80591ab91b3e15d86ad8a1a079a355c3a707bd1a9e389868d8e861be2343ce0b0bd51a061a183208c6b18d42f5467d89ce389a338c0cd002515860be843e8a4317f45e543e780f211ca15fca7b17760e6c00c425d8a1a38aa116c57d1aed05160bf825c807717c4264851a8033006401d8bbb178a0afc53d805100a6013c5bc8ba3163214041f385030a0a2f245e6822d083e0abc0a243e7974e0afc53d83e7178a2eec5e1818500de034c28d84df178e147400c804f1632014c5d1803b07c6385226bc6ab0e5e1a0406043e3844e14041f187230dae1a1c06043e79776006415f8a7b00a62e8c280805116f200ec5e28bad1c361ac436b86e907ce141470c43e7803200ec5dd82bf14f601445bc805317462eb45d38e1b0d621b5c391804f1632089c2808bc50a3a146c26f8bc71c2a0f8e29085870ac10afe00c8bbb072a2ecc5e284e3000e0e220f0c73d0e3d051633181e082870e9c239410f87c6118c1f340199776043c00c8bc2820f1cec33e4019978a2e9c00c81850a3a0a8c03685811696002c016802717662b8c0a184f50a0e140c2828ba317922f341148107009a2de40a281e10d521cf438f82bf0406135c1dd8e36828b0a940aa41078096041c157841f03c21ab4390868d02c205120a1cbc51c62146a00ccba7178a29ec020839500322ecc12d8b4b028613d4283850317462f2411481dd0d4e1cec33880f50d1705b40304143828629ea16fcda904b1043e5e1810f17750a8e0c0825d805201b212dc4e31c3905ae019838882872f141ca8e231765043e5e2810f09c22f2c0a1816b0d1629ec5d68e251c8d043e0b5868b14f6050c0bd8ba3175a2e9c280804d178a096c58c822703ba1ac435386d70e761ba435f825d0546145c282838f083205640ab810f058a0d641af83690fee37a4725425d81a60364034802715c5096e0b5868b14f6050c0bd89b31362096c0848029002601f46f48429179e12cc220425b82d61a2c53d814302f62e8c5d68ba7009a2f145a58e25179a0aac6e186b10d4e1b5c39d86e90d7e1b3c72480d304ba145c1b4816f099a140c16f8bc90bf209c41148bcf1796173412d861f0b0e2f1a724c06900161404026815708320e3a712c17b085610fa70fc64702cb128c25d414382d62e8c5d68ba7009a2f145bc82a91c361a9c39d86cf02ca138470f8bca8007000c0a14e1f82d20da42e182de82cb05ac5d1804d175a2de470d86b10dae1ba428081651c332f34368c41f071d05960b58ba3009a2eb45d38b791c361a9c39d86bf178a141428b81651632089c07182a38b020da412d4165978a141428b816b174601345d68ba716f2386c353873b0d9e1afc154868b14f6097472d8b4b02ca0a8c5d98e03179609e470f42a396f22eb40b5868b14f62f145d18ba7009a386c353873b0d7e141428b825d1cb60a8a12ec58101a603f4571836904b6097411482031c9a2f22151cbc50a0a05ac5d1804d175a2de42808b4b0546106472e468b97462eb45d3804d178a0e545d9851d09c6160428d85030a0a2f245e682291b861a9c39d86bf07120da4019825b01d62b8a0b5cbc50a0e2f0c0b580410096011c53d8b79163205ec0f480cb00dd05ae5e28bad02d61a2c5e686d109c23922368cbc50a0e146a361c74f0da20c0a345ce19178919d60af843e82d72e9c5e2850702d6146c34580290ce91a2e5e2806d030219d67188b4a82d72de45e28507175a29ec1ca801902d62ecc27185170b0203d403086750ce21c3c39d86c30d160e2470e803315c6399415281ed044a) (ReplayFast.packedGroup 6 0xb0c162814f0d0d39f63928599089a39f43934eab8936393a6e2c34501460684092812b00c637147554ed788061764209874d0c613a261a38e88936304fc4d84ed5891612da766c09f1d993b4e0f980cb0afa0d8c11f4ed18e9e0b22767c55f0c653b3604a80129d97031403f4ec988aa1bec1d8c3b1081d3b1e27483889d8b34cc30c4ec38cde1c02760c2610b8a3a9275fc4810c02392430c4693891e1a4c0d2802f013204940094ea5865e3a92744c48d1d113af628581e69d77123c0d24eb98ae20d8c11d8057047d3abe1a28eae9d6f078c06382389d6b1a543804eb38dc21ce2744c64d1d113ac62ec86309d5f123c7184eab81463aaa756c55b18693aae0d0821f043204ac7534ea984323a9e27581d49d4b09fc3638ea38e8a1862750c35d06723a7e32283769d3b04b414e4e9b8672399a74cc0a31a8d3a5e2e186009d2b12346fb4e93893e10e425c4e9188b2362a6c2cd8507a93a3e21c8d8a9d1b157c3924e2589923892745c4a1097139ee2478e7a9d1315246a94e878e921c242574e859cd6393a741ce4f0b7e1d446888d949d03152c73fc0a7043d26a624086e28e4b1c94319497192e2059c4d44e7d8dd60f0a73dc6531bed39e619e8e669cef350c13f4e758ea234443714e7385420c5c10d4e7186ba192c1bb4e6f890216fc30c4e6d8b7e2eea735c6011cd319a43a94e6786b60dda732c35b047d397624780be9ca317843184e4f86aa176c3184e4d865611fc0458e4b8242067a724c6690e89391e27781d09c7f34d42e08e3d8e8a19a43024e378e8e1bbc1e14e318146069a0fbc21903ee1542715c0371a89389e27385cd1c4b133c2a84d0d86b20b846864e1b806a073a6a5c48f1a95381e24781a69beb0d6417283749bd3137400e4dad82e637a2689c4e51a0b00ac0e94cff805e04e267ac0551a25077628081dc8d0317442e582630d013386085826e998314ac19041ed80ae07b23a7c0570e9d326e26785d089e313c401c81d298df00c40e94c3d89b609ec030869f039116ce2d9826e97ef07a458c81ea87970f2c5edc03307092e8626a801c96e30d6469d452b8a5607ea263c4cf098e17425a0c035052e3852588c4f100720e22568c0371a3513ee27d8e06948b09dc5224a4789c2145a522c4db03911a0e13182c6817b02f45688cc10732338205eccc10d06009c67a80bd18de061452285010cee2fda522c683004e33d405e8c6f030a30f45e480d301fa01b45a0805309ae2fda40dc18500d91a0e6708cf5017a31bc0c28683005a36b2341cc9b072233020e0c3b707a6231a05ecb1119fe338467a881b1682386c1678c3d148e291408080271bfe2e840e081810d062dc45fb80bd0a0e2f6c6fd8275053e2112588cdf51037013c40d802701fa01aa40dcb11009e33d461e82a316e2206c0ce8bdb043a07fc13a881711860d040d0481b96222dc40ce8cff059e33d45238a45005602f42728e1903aa074c5fb8ba105920cfc15481a1103533fe67f8ce10bfa3414701839d1935387602780fd02f601a270dce1b19fe13dc6604e1b9c3a386c5fb4e1d99ea13d40298e3f19360a8c6fd8b71081a341270dc5011981007600e81ff038d008e0118275039138660158dfe9c2b13bc0ea4e0584c60d7c163443188ae10c26bbc1490229041e0288d76817b00ac0298e04808713940e940038086041c71e8003017937d66fa8b409c1f00ac10e4e058a0e13940f581e903aa2c640e94df58a4230f26f8c4f103a9378e19c83711b9f0c4410f4dc3805a0e126dac02b039d36a602980669b0f019c00480d09b0304b41a0849303490f66078878c87a70f4c22d83d883db08dc28581ec8e9f08dc3a74d71881216dc08a4d6985ca0dc25eac1091ad12f461318298977b14340f44bb5822a004a5d8c46708e20f825d2c4cb0aa12dde295807703f5030602180c096eb140c26f8b498b3e14625a3c36106412c6e2468622962f16d431a4b1589160f3a570c5af0c692b7e0168ad589c60e1a3a1c573021d07060b487d28037006c21f81c08d37118c25d468381ce135a33cc4c51b3d070600d80190cf2070458d46798e8600b433bc05300d90f8e282851a8383006c00c8bd100de034c3a184e3175204045a58bbd174a2f4c1f18bd50a06146a05fc33b0349023603c80b08037006400d8743176a043c5d3843b0a3a12842d184ba803f141472f401b803e006c01383850b9e128421d407384d2045200fc01b004e006470b8bd080372c5c6b88d81030200640af8ad5162a2dd4021801f07222b7c5a380730036067405f867f0d0619e434d808d07d6070200fc04317622b845a4801f076e01cc0468677020e02fa5bacb7707222dd26c2c463096d360600c8d710e852d26570819d169135c60168ba707120e145d7c4e914f52c5e0288baf005a002c00c874302f6055a58acb1707222c525dacd71177e0e745d84baf976a01440368dff02f22eba6bbc17900d9135e02284d69ae30e5c1c88bb69a8b13a41c34d3788c211a41f04d2f9a3e1472696c0930025347e32980709a3b123c0d14ad581ca03c456a4bd1977a0e5c5e84bb580a20064035806d1bfe034c0808bb5021e142c0f581470e86004c04b8384976b2ed400c4c698b4614725e7c5810a392ed63a18b4b16362e945de8ba917a6011c2808369044e164c7214ba39b1612844d9474f8a16))) (q (ReplayFast.packedGroup 6 0x184002898b063a0c2c10d825b01fa03a212dc471032a117c0cc80b5015e00cc1e7406180c203a6465896c80c30184002898b00620c2c18c8a11072e0e4451a89fd145a13940218adf04b638440ea80a717920a72030c005131600c47b24005800a25b403083a31469018607489fd08e2117c040806081d300141cf896c800b03a44c880810009232e1cc8a108f7b231c042881e800b013c002469d832a1ef40ca869c9183122419a861a8f7b1d9c0da877e8d472e84290cf6d04b113ee00a89590a42255402b86a306160c7427d821f12da254c10187bd1182254c4b6820308e2117c4b183d50b260ee448348c18b4625ca3dec95712b20c74189896f0476230227dc8cb0d450b7e11482df09f51a8e4af8969072e258a290c0bb12b203fc29040e981762ec206bc0150d4625f407480d712b2013c4c746a381ea03bc0718953009e25da34ecf5d0f790f5e1cb839d13dd00561eb80150d4623f4506839d0d3a27ba1ebc0150d463da41eb869d072e256e1c889f88f531da43c6808b0f0d1a760cb81990d390f5e00284df07ae2d2234ec02d002500563518197033200540158012802b26143518015063a0c2c10c801903fe3d940ca80290d3a266a351c6a30f5223f600288cb88e2119c5ba83de8f5325a450d839914191e76185831306e11e663cc87a10f3a09243df47a1848a09343d047998f321ea412987a6904f137c73085548d471a8c4b1839712bd1e7e4b1839d12b51a8e1d1839b140d1a7e2e6868b899e1562339c52314fd04660cb81950269005600a89d71eca19cc08c89588ce700b44e4839d13a1198e0e58218802b00141eb84df002a14621ebc47108ce140c1ef41c189961562041c6631ca500562d289dc800b3d940028015139200b44ac808313ae04661d189d0810711c422f806187aa35d202ec69f00c10056002897d13b63d9400a8205135a00ac4ac83951399005622f847106fa0f5c002897d13b60c2c18e821f1ecd00160028f6500ba25b4015830b063a087c00a89fd131625ec0e08a1e80bb00147b2801513fa0e7c50f40159316005401c802d006e25ec4db896d133e03ac02e801514220104345405d8ce6358c0e384d308e2117c1ea8382800b0c2c18e821f1eca3da4002805d040611c422f808307aa258c1dc80f30231020e02e8203032a00b40148083132e1a760ce88168107117c238802d07ae3daa02ec953005a00a44bf805d130e140c6fd8979131a25fa02ec39d130900160028983000a0e644c24005800a284c238845f07aa03ac101805d06160c7410f8118800b11c422f83d5000a03ac101805d06160c7410f8083023304143cf408387720e6c50d400581d6080c7b48f65002a0c2c18e821f08e2065422f83191196071426c801d0d3a1a8c70089bb07aa280c0208061072a0e644f98a23006e0a844cd827b104e23f404181190009280e4dd85031406168c50a4a138772281a501c45f061618ac101831d043e284c238845f0e160f5c4f783bb0b7e24224ddc4e11b1a28941cc8a149197080c7b4830b063a087c50189bb0b46232c2c9801894073da4185831d043e11c40cb845f0332359c27283d70406231c6c683bb14052636206898c9edb358c3604f6b84063d9a7b4c47108ce0f7a7b3c3bb118d230611488c092f73d9c4bd898a9ecf07fc10189b69ecb065c0cc801292f708044bd4f5b837a3d6a7b1cd47005e3ce22e4c1f9047d15062a0853b09a1171e2e385c909a13d8626684c50ba11c7e1d383cf041f13b45688389015606a2104c20f05ee08221f4c4a50e3e0fa27afc49b11453d763bd8f5b836620227accc8115760e546544f5787220e7c5494f55873e0e745674f5399122aa41d18c969ea303240874f4f8692189a71bc4851c6e3bd2779c4951de53ce624a8f389a870c941228f4e8503350c1404eed88f21bfc7764f3f892a3cfa120c4a507d108f6120831104793c761a08f1c888f11e474384469e9f07bc1054f4d8c8e3d0e2b88f429e97123c7474f4989ca075a7a3c6311cd23a5e16c8e969e8b17642114f4386c618f2382c7051a2239b27a0c48f1a453cfe0968f389e7b02946a34f3b891a128c32184ba9e730d240d24ee1891a3b8279bc081022e347279ac0a503453cce1ae864b1e4d3cc632984bc9e2b123478a4f2f88f61b8a38ec1ef048e1c72796c02900d53cae19e86511be93ca619e8d529e4f0cdc17383749e4b015c0f24f23849207bc29a808b04153b7e76f87449e430d7432283749e3f1bac34683c3089e104a78ec12d03411c961f887249e3713ac0e94f1986b634ea34ac3311c9a171434a874b1de93c5e32886271aa6326e2738c9b0aa93c563288d529c1713347054f13890a186a788c48f02c93c3e1248e8c99c316dc6704f0d891a19446fb4f0b8e6a2eea784c6011cd218c20b2c64b02c93bfe0408efe9e0f13ac0e84f05891e37da394cef50e52067a781c48b1c3d3c061e1844d095d3bfe08b81a084fb0984169827c9dfb0cec1ba4efb89de13ac3154ef9814a353277bc1ef0492082a77ac537090a1872779c3491aa53bc624284469ddf0e9c1e74eed8e12105c1da84ae9dd70dac774c2fb04fd3b9e2b980cb07c93b962df86009dc7127c25d4ee18c9a37da39cc66f0e713b7e37d84129d970eb47654edd8a8a14f42684edb80ca0412758c49d1d6135a61ac8d689db3) (q (ReplayFast.packedGroup 6 0x284402c81869ff7124c0958ffa9fff22740d8880e9ffb34544be4d279a4e365a734ce690c0529fe1a28a7e9e0f049479c4e479c8e3c1c3124ff18a663fc213fc32304fd3fee05581a29ff30ca430d4c21806630827d8cfb11ed13fde2018ff586fe103a7f9c11d1a613fc62e086169fdf3ce47b181389fdb0d1c1904feb8bbe18027f4c5b9080e09ba7f3c3470a9e38545bc4fe58a92385431249b388ae26ca7f1c35f1a81102620485ba9fc3102408a4fdf966e309c06f8ac28163004400580b09fbb1714240811d1d493f6e32a8e9a93fb0cbc4fe4d49824235227ecc02701613f5e262857e9fab09a41634fd39a1e3ac27e8c5e904593f3e3a88eb09f9b16f43154e3186c238c27e5c1210b8609fa7c8c4910a8e0e9c7c84fc9860e0b1a7e3c403082108d62d78f610bd9036e11a80da86030c0413982069f8b13ac7df4fc384d20c827e0c4e503a93efe01581d49f7b34fc7584df1807237c22e6c4e10b990dce1ad83729a93352413f40678016003c0334fbb89123a9270ac21f0436252e0188e14926700c401782988a570d0c2958374925f252c49789329297176c2ef894a9f730d6c4aa4fb78bb639aa7dac32504153ece359820a826b001c09a4fb1801a001c0594faf8af600ac14c4fad825a31bc78e4fab89ca138414f4fa9899e132c2f84fa78a1a17c273ec33304aa14cc38d8def0c2d15ee14c8f9d03a515de2bb857b09a1287e3078a1e83d707ac11f4a5b89523e6c1ef845b075a28b2295ce7d1309036e03d852a81ab036c52d80d501c22baa7d2c5af0a3e172a7d1c40708e53e86044853508fe0fd27cfc29d1f3a16c2637cf9d18de0a627cec29909de0a727cdc4a90ade1aaa7ccc6eb0d1a0efc227840e8c3b0ccc1058def0c393e5e1998e6e9f2b00a409a4f938922151c3154f8986ba3e227c8ca7b079e2ce60198b389f1f0d743248f269f1b379c0038b3884630d5c2af823093e714542ce4991866626446f789f29f1719b43ab4f898c9236b27c3c44b0d1a104a7b8c5031ee139f614a8f3887eb0fd412783570abe39f27c2cde7000e37227c1c4951e720a543154f81809e014c11c41eb8af607ac11c4289862e0a2410d4f7f8bb61802503c60b067e281c10d845f052618aa7a7c33f03963d3a7bec64f00e1146628285190bd93dee0968186925f17644974f798afa08b4286823a9eef0e4c5554f7584c60b0a7b9c3f507852c7619f81310152068256bc73f1a1e25f252dca5b15ae03b458e40db94b6294406d8a8682ab01440aa4f718a0a18fa7b7cd891bce087a7b6c4a507bd3dae18b82189ed3009c0344d87809e361a7b3c5050bd9384e2ae8e128b3714542cd4f5d86ae3ac228cc4c90a313d3e01382189e430d741ba4f1580a62ef2789c23f0472142c787c05303d53bd624e89c89d9f15bc2d543e980b20fa275fc0ad1d3b124c53d4e838d5a079402c84329cc30c5c1504e5186521862718c5e90c7d0bde2a5821c845f0bdc1174e298a2a1812709c5d50c7d36b62b78dac8c53151c3144e11895215bc1ef4e01809e01540c443c186fe0f024dbc30f136d3716027806a94ff02b453f4dad895218f2338c0cf0ce134ae0cb82651a55359e0e5812f053d34a62df8ebe99ef071414c42219bce001c61041cd867e15140e6822098d7172c14e4c3d825204c40094bc98b960a7a5d8c34f10e92ebe18b830905352e860938012969309940094a7f892606a211dc23b146a08fa12dc45f08e2096c1ea4a2d834a28b40d34a3580ae07aa516c02f016528961a08a23834e06940178c20943f099c1904a15899213142f849f993f20a82503c33f140d284e0e6821c8b6b16d42684a1180a60792506c1cb0439281e10d828385060c824f9c53713e5280e35b8d4293fb14c478949f9862e08824f9c089041527be2b2856b09a127761a081a48adb07cc10d45678ace15b426849db86ae3c3a4ebc9771b8900860108c3c87cb12841f249d188ee104a4e6c49b1d05083e276820e93930d5c7674979874e25e24ddc49908451e8612587a0936f0d0474e49ad808a384a4bec35512f912d625084b4933f122c53d469d89561a720eec04d03b9266e19e8f208df305d437c499780a236b24c8c3331de9263e1a28e30931b0ca4694428b99ee17dc2fd8c6a82170a2c085498b89da13ea4c3c33d1e29261624a8f4e930735945a5821892ff069c7b180b292fb1274728497b89460d8431d420f8706124c1074979975e0f42349c3450d2525de0518f1c92df197c6ad44b5891612d21f2c3e508b612d24adc24d1b2d25563278d5691fb0ca473748cb806e3b1a3cfc493034d1cae58883d28b6714bc2d4410b821616ca10ac4eb042a074a27dc0370715119e2738e2887af013c47e400592aa001423383d709f62d2c3cf43d788ce0014395801516960f5c503839313e5119e4ad895512d2001423884671b2200545a588ca92b7256c28e496d804a13740e3495b800a167c7b4495592aa3da24acc1b50f9d25560028b7512a9255e2d28bcc80471374011495592aa0e6c1cc8a1a92ab28341d18a06920f00c44834119806e04624a9c4e90705232e4658a1a82e705cc033490789d6085c0e9469d832a3d6c34e48fd81fa0052465c95b14191cae23884671b2113fe27f872a81d334640e34061863a0c2c0ca8199016202d4018821a800b287c238846707c2) (ReplayFast.packedGroup 6 0x41564e1804d141127a62fb89e8945f17ec517496d8a0226b468c896c8c4f0cf431341c78402071a572c20115c91b4619d81a08097012c3685051891637da826c33906ed252e80e884e85270a4c4a54e5980a200a472c504784ea09dc5b950399b8a043a034c04f00d1406e00c8c63169f09ec5a74f9f836620423e2c3f907d61f1209ac00f0269233629a88cc8c4f19443134f83891212bc6a88bba9ca30cf4328837687671cd472842f98b7e121430384030932360c38887130d1a344420786190c2a0be41d984549edf19ac38b4edf84a60daa614c33d0c9e18a2168c2d106d5281e16c8d148af718240f786d5139108864d485c51dbd084650382110956296c32c8221185215ea204c26d08113d1e18e80050a5e0c2c10f4f17891a3c5a76bc4a507c13afe24e8ed69c770d447a34c29812612541a08103019241a2108ca070422088477c8c290b4612ac098844106d930a60828093020603246ec84cc974320540d787e8940f0844499c7d30acb06bc3ff44cd987a2772189c29b15a20a62143c3330c3108461108a5b095613342d085730ad6159418982e705c619641438103019203141b28a070b8e041481c82111ce50a1e26685a109560c4c52d82e70cb215cc61480db050e40ca2bdc1050441125e18282c6862730a426683dd07b6088406280c90b4212ac2bd831312ee40ca189c33f12ee193c69d8de3061e0c4c053849720723e7a2bdcc29044203140648a5b095615ec19b8d3b020a0c3c4998ba118dd35de446897d114530a6081822094af3d744214a4f824e35da266c4ab14b613342bdc6591e7e40ca266c337044204141738371061e24cc08180c9062201d468684cd074e3a047b6903920a9133619b8221020a0b9c1b8830f1266133409689770af5133619b8221020a0b9c1b8830f1266040c06480750c9e02dc266821720720a62266c4cd0b4e416c28d4a25908e3aac42a44cd899a40e463549f9893612644594221a00a413c1108ba71a45037e24d878481b3035406f80d901ce295a38fc5a3021d03ce07c80f3149d16c64fc838486db419454f906715890886110901b0b4616841b6904f1d7e3dbc614436da03608842d0833f0aca15ac52d84ab20560db432c4285892a18aa110c28520360f741ed85730b42296c38f83370c9e34341b8830f062608848279047092613c414d84ed0b6108861108a5120991c7e52d84ab205619641a1871f20b90db624a9050850b406c06d85730b423e0c19b82e706da289412d875f0956124c0d2828508820c8450c89670732282a512c2210ebe065451281a108ba38ea7c1d01b0b42296c255865906863e0c815504988ca11bc1ef4f7b96ca06745814f6f867e0b9c5e28de31ede3e1402a8f7a985312ac2208c2920921dc2834cc3d03490a1e1718365050d41968328c8b072a32ca833c393155941961cd83a118e540a642490290ee1418e01983d483f70d0461e8b4903f535de2038d76a037401480d904fa09e1dc2830cf25177a1a0a143c3430c16065424a8321050e18aa82fc14f1ee9406e6ec8d229f2708040ff8b048ebf35fc3af4f91a0361dca38fc34309223e447c985470e3d417624a8d4700ea25fa21ac4e7086a156282dc4e109ca0a6a3afc769035e1d7a82cc5bf0f2904c60988384a0af0d0c7c149f9807227e225fc4bf0ee1294e5298a8101e62a52144c33f051141562bd818704ca0572829c34320a3171c315504f83661ffa826c78d0f131e1c3cb8795208a1e22802c7711b2706e43e94131868204c401981a094a340146c980f101f62942825c491079d34961328d248d1713243454d258636099c692504981f603d455c504789260f3a822c5371399410e0438800a0830284009503f89d634126bbc2651aed070626281c0a07b11ec23c87c681a3002400380d0a0770cfc14e4a5b94b61924819d03310913f860a38fe0a07300bc5d05037994e33341cd8ab8a06b22640da880a9ce70cfc7395033836a1ffa4acc9590fba06bc404495983762562818c029174201b2817c265054120a642482d5108d0c9e1938325065220a2146c02b1b890a0e1468282968f18341318b468fdb1fb416a87ee93f30cfc019803713f140b61328127022940ae7ad877b036a1d9a814c25110812ea623d84791155233e5d488cea04f11ec23c893c94b7296c2b7810ea0332d2419048cf919e40644625025899a13142e54e118a963afa690c3411a42374e22d8e1094b7192452d901d0682028c06480c51ba5408e3b888490496210a3cfc0a50f3d408680b88488c3b07bc2df85370c39407e1a08dd3987a06825d4cba910ae092c3b94ba9848a09443ba4aed95da08145d44a5b8ade12a452d80c9018a30f46e989dca03b21240de8770985330a4544839b1821296e1a0856f14b5406e7788782a033091c3c54dd181460412683c4ab1ba240643ae41fb8352004c22c811480f701ec68381faa03306ec3bd50179086091442045af853a16bc635cf9d18d5405624c84209c6f14dc1998e36a0270ccc6945011801e001c09d49f387da27ca68ac3511a2a3ac2807c21f006a3a9a806c2e500e1402e2ea8401086d3eee2e08fbaa013052c0f182c8923f16fc2e1891e998300441348cc0a00f02a409581a0a00b364c52b80ef150d400e008800f01a116d62da8472a00316dc1374e4b865a120c725405983ca)))) (q (q (ReplayFast.packedGroup 6 0x9e447885110c2200b40298315063601b4029817b08c907ae0ea81eb05bd15867de88fc83d71584083827903aa1444308802d149207ac11b8ec70b4d07ae18a830d06e217cc2888611005a014c18a831b03d61fdc03682c708724192278c403044312041104465977a0b1c0f2427984f20754083860f08ca18342358737145d09e60ea86a9020e13c472c8315061a0dc413c89e506d2275213cc1cf06360c3414c827911a913c618a831b0586211c4f289c50552269a13cc2790c16156a0eac4f103a909ee16e8d2884f3073c13d89af137209e44c9427b934209dc13d899491bb22ac199885e9187014c15143138a0e3c3a0eac10703aa073c4f3830d0636237418988c291bb073c4da827704ea28ec568899c918727640e789b511ba230c10081ff13122d2c51b431fa0d6218a0f5c053063e0c540f546a992ce0e8c50c41078d5223c40168ec711e211bc2328d910d5223c4016846f08ba0c6c2358107028a01ac08a8385168a0f52478c4f105be28744b58399141d23760e7831f061a08645a58df08d5313c4308d05b03a917360278de689e31584278851c8107140402680828ac3158451986111482285c50484e308ca183423583e3149a1aa44d58437083e23c22b0c6111482285c2b085050b99158650b846508d61584216843714121aa63fb89750732289a2b0ca170c2229043548a4d0ac20c5418d85db11ba0b3428385cd9c4628222b0ca330ac21732354c6111482285c2e684190d52293420f8a330ac226aa354c60f0c1a14142f54611942e0e5c51345cd8b9a27b430889eb149a17e48398a4a8c2327b4305860d148217f482e8fa51495173650b86a90c22183c2e68a410a0e281426845cd8b9a0e6c4ba46a9854a27b40e789bd0b9a25d400b83150c1a0c6c4e382c50586285c72986a91ac629145258a3320e210ac0e4801f09aa2902502c5cd09c63d9a2e6c9ed140a17340e7830d0c160c6c8398a4b053616fc46c50738c1e182c83945cd839e26f4307860b04e209dc2e68a4aa0e713842e55071839e26f4305827104ee156c5254a059482285c8388e0307262812838ca4113da17f45254173805205ca820c4c50bd5232e1ea88cb1abd1ca619a808b0e5134b618b830905311a8e0ff86a2968b025c8204a71813a34b2532cb4514ca058453847efa0de1fbc16c87eaa0df0b6c16e88d49033047440c506d89d619ca835c801035e1f52702c2e31c0941a61bf8c849c77176471d46ed8df61bb2833c5bf09023afa830c3f720bf27dc4e45055894618e2746c24f06ae3a32341c3590d05412624d89c8a06b0d6c6a04fd7814608627e4c9f71d553ede3228bc28d070b843414f9d9d5635e66bc8d828af70d5c2bd4f839d0e1b8a7bbc5c11f0508f6065823c9eeb0d647e48d689eab0cec6b44f35840a07fc60f49db8a6a276a6f8c31f1be12a6e1cb83a315353ca62408403023a0882762c2e517893a062ec85fe9ce30b9c0384d578c8a355a727c3391ce137c60e7821a9b4f3d547a94da58caa399a699c33b06e11f161fb87c4953b0e6c54e423f86c608fa637cd831aa223f2616ca5b1b59151e2a38ef29823120c5bec5c31a6125fe24a83491de618a44bf4625868e1524312497f8a9225fa58fc64f0a923ca211fc571047d15b62a4856c83530d240d44a8989263cd2157c2af18b1297e2df8a2986523b12510c32f1a6626a2508c26305c20d641614a0b8542060c14d4a09940a0e4451349fb9a2226a24fbcd79095d0ade15b8c1093eb0d6c6d249f186d2300a4f0c20112d9277e19c8e6293a707fc586404b89fa012a4e7cfb71c9d272e250847293870e847bb49c185c6417a348c5bf1f0514e634886fb08210ade616841f16f90ace15b82b2899713142658554898326b4260853883b70aac11481da9033206408d87ea937f014c0a249a58676399a4d1c9a301ea038c52f49a3963e0374544461b866614cc23d861a8a4306b43e944db89b607fc290801c9333145442841c789b2071a4c0c3eb20692586819884e92bb148c7eb85508c4f1234313483186d223820b9c05102e513c62d1904883d707ac50843cf80ce04e20e7c1cf079e3594278883107320e544fa483192ca0e444ae44f1839e0f3c6b2896113e20e7c50443cf962211bc22e83d1120e0f3a16fcda712ca0e6c50441cf839e013c232846f07c1075650789fb072228720e7c02b00da0c3418d81cf09e2419c6f841cf805601ac505801100da0c3418d89f7054606140ea8ecd18de073a0eac02b00da11bc18f806b141627dc0c282a31bfe416c06986110c1e0c3418a845d0c160c6c03f83d101860dc40ea90611eea3ebc7ce81fd043e13442a8858105be20c41c889c113c2273c4d282a906d2236a418c30d062a0dc422e81a5130226fc4e5899913be268c0ce8369055220c216fca1d13a6270c82a850305be2882505c02b063611ac009906909e300ac035831f061a27dc2788d651d0214745058a29072e28624fbc9f714160e4450c41d5863e0c340e781d509d6087a834cdff05460452833ce030546061414e50658c1e183428685ea9ecf28141ca897494930c3418a860b0c1a0dc432b49eb8c1e18347b349e993d227ac2fe8a4893d317ec4f44fffa0563ffc3bf47e392b21f8c44e81ad101d41764f685fb1499416e82d8397073a27c282dca09072627d2517ca2f13c9) (q (ReplayFast.packedGroup 6 0x21fc3888d231a1e11747558b19111905260a480129cff0fc423c85bf0a6236543a287470e921bec3778709095e113422583c31dfe274251ac5bf10e30b5c4e7422184421dc237ec5c30b5f3aac2ed82d31cd5088680e8221200a2c741a28d231e7e04b41738a4f1e3a116422b80990026053421b85af061e34ea110c1b9203a342425586fd0fae1f7c1f982210fce2c7c7508de11f3a1fa2110cd0903721f7c3ec84790dc61d2438487470dde0fcc0dc84ab1b061134225849b04421fa47c481171bc21b440408e7e8dfb40746848a351ee2351c58f8ea101321bf443888ad1152126c7a1cf4320911bf61f98f39024a004c0a681171ece1bf4445886b1f3b126c6bccd7920911bf623c83f31a8e020479c81170b863e4c37e868d0dde1c4c6c1844d06fe0efa7c9c47906fe105a7c5ceed0ead3d9e1f988bd10ee221c1ab84a51ecd3dc64298d091096211423b83f31ee13de67aa888e9ee70fcc4458f718b861b8c354874508961bec7fa4f678936360c2e187110e26343c3468631201627427a9c44b044119961768d32898719942614f4d80e212840c184b89e870ff46bc4f35801e001c09c43cf80520f3a4bfc64d12fd2ce659c8eee9e2f170c30242f58d660bd2787c5c3023a27424a6c0890a6a082a29fc54d0a7e1342492c93f0bb62492498c94d0bb624c2775cf8b0c6127a60f989e8857b0af42db8fa69dbf11346c14bcb89922f2a75fc05102b9389e7138e149d3b156c6114e8d868a401a6f7c5c511051c6e6f7871a9c3b126c7ce49b587e614c44da4d3f9a7e26a26edc6491e8527a62be89e9206935b61b18c2c9ac338744594a35825602a436840af815e14f21b9c5730b520dcc2d5460f8c1e35b229ec99f1d8e35821b9c52f000a137c19c837303e6376c81a853d0a0e28d4268860f056539fe2988f729cef192c8284e75874e39a62ae83de9cb70d846d6c6471b59145e26f85169ca72f6c6bd8d1c9c7b0df42074e2185b628ba13cca1f04f138762ed88909be316fc71e8e6c9b4f0b645104d5786ba355a58fc495163d368e7378d979a7e3aaa2bcc3470af1356e3258d5a9b23194c4d2420981020822568c3610bd218fa2b1c4ed0705118e2b184628c7f12a431f420f86922b441078d91035102ae04d80ab00252b4601b8ad11d8e0a126c8cb4b050916ee24a85ba9b0b0d743248d588c7f18ec31f856f0cbd02ee05d89949a4f3bc41228d268b7712a42dd4d71828e052c5384d258bb234924c5c4a9027907ae1a4849503d606a401b898b071613a41424d399b9e4132692c2db0c01345628a85fe8ddb16fc2434411877e1bb420844b9891a194425c45179ee2145a660c0331a3528a62e08245069e28a2330c6611f9d30462df8da2918314c44604bf58c9612f2222c3371b75105620a8445082d286650c880497e715243208ef28c57123431547299f261ca25eac12514e12ef60168e1696a30c9476f4b4188f639d47554aeb891e387a09ec35d067a124409e4ad9868a069a121c30f0485076625086aa808b089c02281d88b6b03f47b44049809238821eec5230a120f742da4a97974e37da53fc3410f3d08c60f7823094d73d4c6d38cdb07422b0a526c0a51d39292e2ae8f6c94931d143a586c70dc23baa4c6c2d9065226346c782fb1ced291e248862a948b16ac29185ac948317647348eb09477072c5a44a3797e6187c5fa44678c3e119a519cf61148d120e2418121082528be23d85c10e6a1b8a142c3490509188e27084df0c45289e17285ee943326a44094a17832e3b347a34a0f887206046b885ea9413045c0cf45218ffe148442443c786be07cc11c81e30c160d1c1e38ecd032e3f0a1e3c3470c160d7c0f98f471ada0f1a394cf3515d5121e2438728940f048460849c3873a270a231c64108c50dce19c837281b30d8c06c4a0589ca3efa4f6c33d1e2d27ae0cb8cc093d30d8c7bc45b192a616c24f3c3191a490c061958ff085eb0bd41804283839e0a0a4f2c4a70b770cf41ae813c84d709ac2dd413d8c8a04f47db49d996f2153c0568a7f16820872314c6410c5115e6321857893ab0d1c2a78e7e85ef029c17b49c78c163fb24e2c363064126f61a28fd693730b5468a456d868e15b24dac49b1d1926be6d9847293570cfc14c49a789463d324d0c4810b7e0eca4cec49b0c6506a624a81a882e305c454b816f14d505c60b8816d16a120ae3a3874b0d6e1b847da82fd06d514ee2458d848a5b0c1416144638a7620ac31e845708c6354c184852c90570c141888d5308b614b2079c0990152004a06cc5710c7d035606a80d901e629740758ad8810f0224043882a932b12942e7499384c60b8c14e4989877e113c208497586fe11fc20b49678646281a478c2451b2d1cde2e18ebe8d5326a46a88d828cf311fc22ac3b108a904f609e863a8c73170c20946118bce178c26843c783e60f1c11c8d3920da08622f8c4a30c960d7431d45ed894e18e22bcc4a3091a18ec09e863c83bf170416c83b281d315e42ba84d0807f005c01f80e903bd13e603a802f19e90c6e02780fd1cb504f6284813d1aa50c5624584ba85bf051c0a58b4483b713e40ed42798be22d1c2f541eb80662d2c1c584ed0c5507560bb8bd4820f041c0ea827903d60c6c16f85110c22380c30783150c1a1fdc16189e90cf217b22f9c0271c3907ae0f5810703aa) (ReplayFast.packedGroup 6 0xf408280291eda372c2ae82cd0baa1fe424d83570c661d443f389fb0fb11fe63fe8a2f0ff107ee3ed8d971cd904a60eb8565119a088405186d111ee2c7409481050202055402780c503f523de110844105da0c4469948cd8442028c19c83591a1a23341b8462f893627dc31748f1902a201c409849b146923363688105106b3cd40a244418676028c4de900f0da1036e4c28495094a356405f835900e23d8c22082950272372c11a8e3480f7036c03d482b8622255240cc49513c90a3e5bb828e8fd7022482147d191763bc443247a58fca39fc3f347a1835e204238bc54514251bce128886c8db306bc40946a58a62233232cc7d102421faa043c0870ede022c3d2461187ee22a20ebc84903ae06ec3ef45e38b461a92115c2551299075e1d7822a8353075c06981a88b6b164c30843738ca60dca118c249046111161ac8444895b013c2da40d781a6035a141cbc503e60d6c7a383390505118e192882a8483057c40c422b909206ec11584ad0482341c4ac87d70fce178c1a787e908c6157431987511a2223f2231c10f1ea2376406284cd131e1962120c22b109206ec2568d0712b21f5c24a834904823ce474c8d47069e1fa408b87d501020c9415881ef048a1f6c23187510eae1acc105852f1f9a3bb2367c34f06a221ea366c34f10ed1a0625289ce8cbb14c47fc4527966e2fc41138c26898f182c32e8ef3130a139c2aa84cf0a4e1a02115c22b0376341c4ac87df0fae131c3f385e30fd2126c63745e38fce12ac56887db05aa178c3ea8345131e39fc6e987e4898f1f7c23c87d71a8e3a643ea82410fd2126c1a782b1098e1f6a158c2d51d561b6435d42418fae0ac43ed8e990faa09140f783251a8e02043ef824105aa190435d87e50db614d47d946bb864a23c232cc7d50fb20b642f1c3291a4d16ce0808105019201b22cccecd020108ae255822b12b216648138ad11ebe196443788991142228c1ab8447095e217438887130aea343c688889f0c6616fc2ae85b31b29166611589591a0e351c1588f5f10de2264451847906ae131e25787111a1e118e25286330c6215742ea8f5114e20544203843685633a646a383490c1612940ca83611c6227ac5bb8b471fdd08ae36788a30956341c23187dd0fc6409c446886f11420d4c16b8607098e197c2b78a5b05d621fc49d8c6113c61704130832f0e7e3a9436186cd02c208ac15844c791322284263889f0a6215d42ab8ce28aeb0d1473f44c78ade3d4463382eb021e376406284cc88c71b3c68384ab0fc612546a38e9910de226445180810126217423c82410c82227c29a824908c612bc22683c30de61bac35d87271dee1664195855d10fe3d4426644638e261c5c375866b078616641d28a4a8483351c0498e99092a3bcc4c284e708c615541d58575098e1334064824088c72f1c2f184628d9f0c9c23c8898864f2234128c49b1f91075e0eb890f04aa23da0ebc24f048e240a0d4c2570f42094447c403583ae00d401881a882b70c9c41a815a857300ac15c4519851633ba15cc0291a5a3d3a0b1c42d029e146201ec1e5094a1b3c15c8436804300f40b180208aff35944c1821a8a47148c281859f0afd183e27382a081cf0d6430740e19fbe038407c80e714c509de13b8b4e963317ec2fe8ce881af001406b852f00c10a0e14182189237115c706451f8992147a2f2c8791e5e21aa135c4050bca09aa356c91b0bb6244a236c4c5174911ae236846a8d4b2cec6c645838b061844669858b19b918462c3859119a90fa60cb86a483ef07dc10e41e59e4a3af40f286ad07d117b67638d5e88d711ac7f4832088df11bc7b6446388c6184426885690bd920d6197832d1069248e1bf8922951f27bc35545b1870613b42d841cd9cc20732070cc27164603845474ad98bf233b254ec1971f4503a61d383df12f203a24e2c60d03e627123e2c7c519a127a61a281a4939f34dc21b493b90fe1b8c45049198b8616fc48c48db87fa0fcc49d47b9975e0862337c2d711b510c622c84308bcf101421b445d9eb2270c54e8c70829305340a44433868a11642038ad9034a02a409c42218442413a11dcec513d108868028221095608ec22e8e9b1d8a10cc2f345d18efa1e0473f878288bb174411d8345044207cc68481950ef61df43c083f11cfe1e0c79c8d471e7e045c040877705b2170c22e878506c63e4c4e3870104be19bc13f45d1847608842e88e9b1d8a1ee4219cec51e322f141ad81f3032a3ce44e381750306338421947b98956179e4f486548ba306f411d8345044207cc6848195113e22641fe8e7f11423ce46a38f3f022e020443f85c308ba228c1b189c7045a3f44670445d88ee12ac316849b0cba360c77987130a5e3c7a11dc45d203a2c7c3c18221203a3c64762845d163e08ec5e282cf08ee17443dc87b71b56098475281170ae6179a2e8c221203a3c64762845d0ba1179e6ec80be8ba31ddc5a087788adb0fac6c1445d844208ec684845d178a3c647628b1f059e11dc2b688ab112a22fc1f98e1c8adb34242b68f73115915b624d8d090b7e273c43e888f07e61aa222ec1bd068a088411d81f31a12065444c847707e63d7c45184af08ba1c444508d0f1e7e15b42a48eab050a2234277835f0c1e174211dc1f3094e0d8c2b880d91c62179c11d445d837a342444c83f308ee065424d86a9095e))) (q (ReplayFast.packedGroup 6 0x11fc69847178d1a281a386ce0b08151b4e758874d1f8d198e75785208cc317044c68f3708c5183e2df8d308c0711fc39b403b8a0a00ea2a0c5411aa5162e30484030cc10a261448e148427084c696456583ee0c5c307452b8bbe28ba284c11b023a20ba209c20b1095073619f81cc87631cfc7648744835306a43cc432790ee094c42b420b8376082a170c2e117a1082e0dc85091092082c31984ab06ba104c1938565087a14ac19b849908f23e242ab858b0c060fc43e888bb0e8a1d243038537080616fc37d8a2b07621b4a301c44710a5162e4338e7f10c90c9e10585650b7618cc105841309323e242c5832707e2221c79488ba864f126423c84af088e1c4c444868d064d162e23c886710b2180c432441386ba1bc46c2833b0826162c295c6450a55104e43086f11b0a22bc29a83f10b7622c477887450e921bec3848479095e189422580810da2045c6f784128aeb05043bc45098cc61c343bd89591d3222842848575113d142631989591d322c7405188a111361c5c1c58509111a05640a0889b095610f417c8add076e2e12386c66312b21dec3198e9910fe226c79488a08cc7082c4ef89331d420ce44298e7f10a1180e1f88e8713f9162e4578e7f116108fe30683631a5607cc19f823f1d72030c50b8ecd0cc64062284c20b06c230b2193c5c31fe509e62848278841706ec10542b5862e0c2414e420ba00a215442482b50416126c23c8633064e0fc425787111a1e1fd2193c8df115e25f42f0814105fb1d4c38389ba8417159415a863309560c9c19d849b08f221441f8884d095e1c4438987151a1e1acc33490491086399c68686551a8e21040408535108a0cac2ec8eb10e1a0b6c30182fd0b16082a193c3591d320c9a15ac84912660cec31984ab0e5a11047dc8dc1059e21343fe85ef02b210f415a88bf112a17640a08b96856b0ad444b87f310d10ad615a85d920251ff67dc88531a1a0cec6e082cf0ffa21c62ec88548ffb1104710901310b11cb6396884c8fe7177c809472d89561cb42f781590fe6225c0a085df0ff310f45cb47f3893211e433287570e121e261f584ae8ccb25f4332472d86b234344aa872d117e3ca4445472d86b234cc1678d0d0e5a1d443a9868d0cd21e2444484031e1d1e262ec8ee48e5b1cb47ae88788e5b17647ae8e2110d51bc60d7880c8d03177c44b46659eba21b2319c03d1095174629a8944807b00f43e943c789563f6a193c6551ab100f6193803d078e129c0dc8d070ebe376c19d88190ba10fa6432853711750f1e1e383270c6608840dc877307e21d7c06f8d070f0a11e401e8251088e1de43c18d471ec602cc0fc83e8878f0f1c1938221007a341c19d8573021e376451144c786be36ea1e3c75f064f06ec1e3866508f200f4378889f07e20c9c39688a2878f06ec26386810cca00f425587890de20f1a3c4c47909561bc444f865f07e22eb47af84ae898f06ec38986810cca131c2c08d11007a12ac3c483c711411e26778857510b9131e332803d088a227a063c0c3018e004a1e3c35f032a032c7e883c7098d1a064ac8665807a0d6c2b28d330de21a043c48d471032020433290570a5e1fcc1f886250eae28923faceab108d1fce40c847911be22f43f8c3eb04a11e262b286f1007a0d6c6ac84ab0caa1cb62be872c8ccb00f42b286f10d020d6c3324681807a0d6c6ac84791a1a1e247b18f391032372c065810f0d0215742ea885107e218bc42a4789807a12ac7e886548de3111401e444183e61bc4220472d8196043a378c0a305051ae606583c6888b032c3a1429387e2111a0ebc1010206009c05b403d909600f40eb829313ca125449943c18662022c29a83c08527075c01e8293088a24ca2a4c55b187511166c287f30a921fc2149c03d03ae06bc14989e5092a1ffa149c29310a50f061f886250d723bda149c1d7007a159419d8e7f1b0a2142094c3331b45036e3be81b90fbd00f6425829310f60a4c09482930fae00f41498877035e200c06d8e9910ae14d46a3808107e2126c23c84af0e261bac1e040db852600f443b83f1093621e406d844710ad036e14981d7035e036c4014293852611143f44633895617966f08780852700f422281b90f0a0a4c0eb85e5007a22f41498e9910d2092429a8d4701020fc4312872d13e5189623c87090de23c022f2c8bf117a152619d8e7e888b126c23c846f007a21421f4cf390c160cec0ca8359088a0fa47f74293807a0a4c3f4849b08f21f94237c3f120bd0a4e0d78479102220541f89049093627da094c7d703721dd201ec03d1085036e24d8879131e116c2df887110da0d646868d330bca21ac167873f1fba343c17d8a4b0c6500f60eb803d0c9e12ac06d893280f7193c19e86250a92087c149821a807b04a43fa812900f600f43fc412980f600f40dc878910aa01ec0eb8129007a11ba03dc03d03ae01ec49947f98fe61fe43ea446f90a60d5c24d84a5056a3bc439f8d0f0c6618c42ae85d51ea23db46ec8469086e357405f42b5893628d442d407b90a621541ab849b06760d641b88195094a2104778873f1a1e18cc318855d0baa11bc7b6810f00f611a415a84368ff341143ed4129835e23c201ec1d7025224cc01e822101461b4408b87e70fd21f6c2df849b1d563e2c4e6403d8442028c368898f08b6116419c83591a1a0dc422082cf062e) (q (ReplayFast.packedGroup 6 0xcdc4218123139e39c45b88371069605341d7803d05ce02ec19b8127033e064c3d08866832718240c883af007a0b9c23c833703de022c19881bf03263bc20dfc3f51129067e0c888bf10d2181c0f7808b0b7e083408b8486824f049c40a4123875e00f47c782e708f20cdc42182210532048c1e888010c0e0d5c36f819103660cd43b98f9103de022c0c9c19f0e91048e14c8221075e00f47c784791086199c091877307e609440e2885a8247210c1d7803d1f1e088414c866706ae182478e8081025a066c173815f08f20cdc1b381ef0db23bc438e8537041a1d143a381bf08a611440c986fb0dde16fc34c83c513a21a241c081228db30ebc01e8f8f0442199c23c878307e609440e288948ccf22fc3c2871d10d10a661d7803d1e7e413a06fc3f304a1016e02d88f101bd067e3368a090419037e1d7803d05ce12ac333405b81be0ebc01e82e7066e067c6b4807100b60dc20cfc3af007a0b9c4cd80bb0db20a6424d819f10ca0fc46bc419f875e00f4173899b01761b6414c8357093611e419b872501160cc41fa8893029e284c34181170baa3bac0cf43f588f21fc214cc8bd078221a206fc3af007a0b9c1108299097e037c4cd83d10dbe23040d987470ee61adc4dd40df897e0fc436c81b301be1dcc4ed8784853308841d7803d08f23cfc78e808111e20a6445d88bf0f061a941fa48f1875e157401e420d9de20ccc29b820c900320540d98784829b293c108806500c605323d0c3350e37368c42d41279002204c094880680b70c3c188812713ca016c10f46df8ece200438e88128db3200440a881106ae1c9214cc2990ee609243c042998e3a21944da8868838b0cdc1ac814f1bea27043418f1504210526081810100c62d1205dca4f025a3c74049809d14e2052403181868073068442180bb038a212c1738a4f066e0a6417384ab0aba00e4333c65500e100e619b82e70c1600e22aec35d1a75081e333861a838b088417383370aba1df442f81b3048e07bc4058f3f025a3c7445588dd010239bc124874711521adc7c78207115a07146d18bd1111d15766c0904e897f3e7c3c043d18f0606cc40943bf80ca23c214cce7106e20c44108806500c6004c5a28eca80730e9c5278491132a03240628b45002604bc1e880650072061c0c78299063210a2147c4f9031907ee04082488177068442180bb051e18cc6148ef906ea0cdc7318ba11a1a0efc0fd87ce877f126c0d78a35100d0dd636c87e6851f18cc6148337108612ac11084bf046235340ca8493034a0a3c1b58357094a0e9c1ef855d133a1d446888f97077d0a3e19b860d06ba19242538bc3051e0dd205dc0bb0c66187677c8932834f1e843f240bb8ebe088431983370956124c05d81a7010208c42f28249077f1f540dc8772849307bc124871b0c3508c63f381b90f0502ee110863310320dac1df878120921d5435e8773017608c21dfc49b09563d0c6f0436b8f0a06e43f4420d8e7e1d1c36186b704be33dc10641a1814621320a6c05b13d5028e4248ad1108606f41b58a4d175212ac4b08633068204b40d083bf029a028c110414d868204b40d08081069e293c30e8a7100c605340c382cf2042297a30ec8cf0c3a1dca1dfc341025a0684527877d11fa25dc538874b10be018c0a686e1030e0b3c35d436b949a2ea41a78633149e22ac0da81bd10261e0c1a0812d034225dc0408a7110ce018c0a68325048a061c1f5837f059e0dac36d86df0dd61c2476f83be949b40cc79f86328bdb124c52680a50bd92b462558ad112c12b7620987e095a329fc6838d81205529ae5278f1d013a29c41c280630a3a29aa531c0c507c1263e4c7824d048a21924c7c89f049221723abc6250ead098e1318341025a3c746b8898e949711ec30d83f71d0d28ae69d830f05ce0cdc7d64a25900606cc3ba4a1384c6053c4c74a0d8956280e53f87e28b730fc4128426f8b7209ba47fc24f048e23fa492c5d912491c96124872493fb0b5c7bf49379fa61c42395c5df126d178616a85e08c5f176431747258936157c29a872485ef029c2a5872b05ed17862ef89a085fb178417e897c8cbb3a1c32e49fb80ca05fc5da428193521714090828088172f2c20549f3828e3f52465c49311950576005800702b91a7e273869e821304246db49eb83ea004a4f2c09f1419278e23282c28537067c08b818b8876062a0f2c4a5029210da02dca4f00b6018c766405b812a293c0a481e500b63b32093c3470c3e359c14d829d042e049c0fa801300c6032407f49bd997a20ae64a839119b101ee3278071105601ea39cc93b0e723c5a2c5c0a70a9e26f21d2c49d08063ac42c58751074a1a3471e904a939f193c738423d8ae608f22e4c0c30b9114b6183852c937b124453d49bb86623c8a4c7cfaf030d26365038ec31275260e1b3896092b712a4065895a919702941d388ca92b715f471c40358692125477d803492ab17647358f5c929b0d447fe493b865a3f2a487c32d1c96170c6a449039c963ad450348f98e2e1cca47bc6fb140d23c6031801280b7032402d48cd8dc20b645a8485785b2256a097c127025e004a417c4951a463bcc64d898483eb07d476547fd893a17642118d4f1cdd1c1624e85d90e0a108a3faca071d6a39322b0c3510ac11fce7668e0f02091d3629b874d1de11e6629b8ef101161d3650187468e5b) (ReplayFast.packedGroup 6 0xebc2ab847905261f4445d88af0e7e1d1429b84470df6181c2df840314861152149c29310a5079e06c83af077a034c051833d06063ee43278e631ad201c472385ef059e108479c81eb1de626140c1817f02ea16f47b08c8f17ae33ec5638b9903ce009427f8a368843028c42285c30d12170c34c881512aa200a181c3bd01b2028c1818d4701023ce408b85bb13f2211442883c388f214d41f884af0e261bac34683c3089e18e214dc68f1c9a1ffa06cc3bd0146036477c829b084236147aa865f9102184645588ad1682223a210c29b077a036477c80a3110222ac45284990c221aa214dc3bd01b216ec14d8ef9115a170c2d78f788537028c1de8ef9110103661de80a30cbe0c0c09f829b08ee0364806864913f221342e18121140e100c27886f70d1a22fc38187130e6617646c18421072e17fa14dc82101460ef432f8303027e100c24c85c308ee0ef40518a1910261d147c181a10df619a4403840f201a19241ce8e81102904fe23b88050662220c25588890bea1d143a486fb0cd219b4307819d0db221f4172900d0536192409f870511151b662df8da31fd6222c167864900e10c0e051865f06061ffc42681210d4f13c442940d982421a9c45880d911211a9e09080bb09e2225232fc65f077a0cf43ff86a705ca266c6e0884d140e1bdc6878a5710a907161ad80cb03891a9e42686998176211a344c8910b5e22ca181c88311120c0c44346818b8611e43038f2f07621aa22e8c37f1f31098e23c85d110fe226c44f83f104c5199e2e18ff68bdb0fcc3bd45d18932226a2b6c5370ba10ef642085ed0ada3bc43a487090e8e1bbc29b83bc8adb199c42943bd87d611e41bf856d089a0ef2333d0330bda351c79c8081022e104623c83eb06fe199c38984af089a112c20846678dd61a344c4465f814621122f6c5ed109519765ea8f388cb71264131c263095d0d361b0863e85a30d34168462996fa222a312cf391a8e2f5430ec0631b7d186e1a486288beb39bc44445eda03a17b481944178b8a26a46d084168bdb3fec2f645e799a632041dd8b028bcb1b8c44a452b910e222c8248842876711f423c880a864f263c193434190fe06d440242b1810e1f22153c3570e6d098e3538b7c83f7170c0fd421181160984169890e83f70b4c7f541a185a614aa06cc2d31d8102ee13082d31319028e23b805b0146341c05184870146016c50640a3842202ec15382b11a46115c1318d811e7e016c05188991156223c16a85bf076617542ef80d90341028e02d82a71e7e36041588211095604c41bf80a30876296c64740a383f6028a108c0bb054e3c7415882631b023cfc10843038932292a108c55701020d0402d82110606226445588dd111e22a41298e6f05aa14cc23143038956197c04083031de214dc3a4862507e207ec44f874d10850c0e45d85e70a6a338a158c3030bca0a9c78e80811a46116c22b80bb04c6360479f805b05620ccc2fa88ad1b46223a2fac05b04e23bc439f8d0f1dce210c01c874d1aed0ac645f889511420ac47738842860702ec15382631e7e016c42e886706520c0a2f2c05b054e3cfc255865b0176098c6c0834114d627e41088381095e17942f385f51132158445645f587e214dc46f89cd1179179e45d83f11155179644d88af114a064c45842118422219a228c451114516762ec868088a7126c7af8451836a205218fc1b5113d0a9e02d9032834f22840da8812831722640de877c8177016c80e4097812e1dbc0da87c2812f06cc0de883680b709c40c5814d066e0a9c68680bb1f72398c2298ef90c66016c20980968177062c19b82a70b3a114405d8ef908261e943ef40bb8b3a1144138818b029a0a9c255831f034e0dd42f280bb0932256c20982930fbd1796138814d12b618ca2cec2710316053419b82a71cce12ac32a84531e7a121e20987d288a7062c49942a7a00a062e515818b0c260cdc1538f8f1ad2049c19a8423908e368c42a43038e3621a2153c851031621041388f190072210c30d82490e8a1bec3ff819d0c1d08464328e7f10bd062e0c58f3f10a5062e42082e7066e09c42558f19108600e40f784190932108c4e78f8f00e2204c45f8d6903220cc430485d906ae3d742f788950ea21d4c18187071e8a04fc153818b18da0604108442388461144429442396e209c478c80390806126420c88430956114c45e88930bb219941ab82510ea61c1c2119015027e062c08b83910da5114e1388f19108600e424c906110a90a1e39a8286878b0f146c1445184e2266c32282e71cf205321e2cf6f0b39062e173818a87031c443898d0f1a220e04778888f114a25f44564381912a22fc4be88b08533018c5a48fae84c70b8c131420d9cda2022105c7eb0f7907ee2558d6d12dd07e62f385ca818717ec66d4097812e1fa456b87da812f1f7c3f38ef10fa901fe0fc80c30752025c03f41c59e26040a0dfc3991965053601c814d1085067e24c83fd13ee3bd20c9c3f10cb905363e9814d03263434209814d0c3a10642f78159037212ac1b587790bb205043fc4193829a0cdc731814d0372104c4c5861d095617943af82311a1235340fd8772829b06ec2558d071406082c44c4143899213142fa41238c1a12a40a140bb8de21f8202dcef915b900e601c884c807b165c70985fe80730684421803900b60ebc01e8f8f05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c12483531f12214c684833902790d4e03d904e849303647c483530fae03641a087e70faa1f943ae82490e3a02046a680da86a7036449943419df207c2121c09104850cb628382c8840f41341888206863f0ff41f988a88347174c70d81a285ef1dd40de886e85271e7c3f14283860e125a130c5d90bbe249a0fac12106fe14e4726405b84c207d40f8807b037606bc141847b00b63be453f887e80b707c403d84ab0fc6201402d814c85070a0c77c8f3d04f90a0e255837518521f8a0fac1f51e52098213ec1bb114109be79e81f083eb07c403d826f04c206ec0f881f51e7a2282137cef918520dd202dc05b014e0a0a130c07b0fa508363eb87dd05b228a20fac07b12b107c603d8486834f0204481411f8e2e1d4203dc07b01b23b4c03d81a706ba34ec42280d906720d741b882cf1aae277c1e0820d023e145471f8d5710a5047e1e0832d01b20ce41ae8371059e355c13789df032207d4449826106a622ec30385c11a6a28bc7dd873f0e8a175c2ee811f0d861b1c33481f104fa18146b984d5098508361e088770a2a38fc43c41e38cd238a20d3c3c1036a212203dc07b078203640f181a7041a09bc78c88bd112e0a4c445420d85ee069e06c81e300f612ac0d383391b4a03640f989d51e3209bc24d83c108fa08341fb8251095e223c43e87130d1a0f0a106c89307ea22a20d3c49b03c601ec1e0847d063e0fdc25787131a220d040cd81b5041a069a1a0c3c108fa094406c83c1036a1ae4446431f863e0f020f1c1e310a90a4e28a82d303cf098439c41e3852601ec06c826f078211f425581e3068219540f3807105ce221a1a0c3c108fa03640f1889307ea162c454429385ee01ec14983c085ef0f040cd8450852711f40da889f052621ba03dc44500f6036417b83c501b20bdc42580d907820bdc1a0826f08fa21541f5884309360fd41ab84af082221f21a0c84308fa066c229845113020d042578357082324dc01c43c581b20f041e2826f0c22036413783c108fa21541f5849b07ea12bc6a885e4878b06d40cd88a108a626047bb407b878206d406c847d03360bdc222807b08a621bc44c8451130212bc38887131a1e1a347ae803906820f0e09085c312e90f0606c87ff13ae37421dec83b0b1620fa1c0c0951b350cc645088991cfe227a0c9c48503250c8e316892485030cb414043039266213a144c31705110b46240860e8123419404842bd86460b4214dc32310ad0a3e19d8dc0850b03244ca426f867235a20fac1fd01b10536138814c807309c401c4113822609ba04ac09503e908d60af84128423129421b4207868e3f92074c4a901d1024618b82bc811f0c8c52440018122000404742038e5200620f3c8bd117612ac32a900d1682224a0f1c49b07ee41843794127824e370206cc841014603642ad821107f20ef410181e3040e170c0f3864919d5079e2e181e7022e02fc3688493010208d4226849b117e38dc456423588ee12bc35487130ba222aa0f3c1e710a5081e44483331cde1d243848d8309363e2444541e381b2078c10841e79ea61aa20f2c4770cb5078e1fc899910a2214c12a820681b30ef41018f39022e351c040841101b230a442540d9877a080c79c8117014608441fc847701b2079c0f18855093612bc38981e50d1a2df442641e588ee3ce408b8d470102104442585c30e261c5434686690c72100479c81251a8e3d8c1fc809b01560794128899910a2211c2ff829305ca1754804884283cb22f428a81e483c73ce408b8d470102104409283f908ee221c445888104aa145424d829304a202ac1e284af108621f4297871503c60b940a582850cd20b242de85d51a2907962ff85d503c9084606c877083cf12ac40c843b03cd080e06c904e83cf19144c587c482eb05d4576820315c905d65e989d3185504fe3bb81b3100904a6147818e824f0c2409f40d981b20ef47c48127077a04a477c833b027b214473f884a8253049c05188451e5e1d1437d85c110a21ffc525844b0905049e09e885281b30ef406c8f55027a028c09481750605036609e83bd01b2049c172814f06b235a418382c70baa11dc051884510a6170479788550e8a126c33487ff0d2217fc090839d082d049e09e812682eb0cac21141278146049c094833108460c0a09ec0d9077a034c051833d027a30a47dc864f1cc635a40388e4703ce3ce40f58ef3130a060c0bf81750b7a08d45cc8e83146e323c5eb8ac719f6009427f41e7908a079c10885c30b5e211a0f3c8ad0dfa223a09fc0cb1cc904f61de813d1df23ce46a3811701021044425413d81b20ef4051813f094e0d744cd8645027a18ec1678e790baa079c42585c30c020a6c39941e7900a221c44083c1108504fe23b83bd067a028c09f838103ce084424d85c30b5e201c449812101160f0a108c8150422225a1c0c47705ca370442a884310a20a4e24d906083cf028c1de8477027e211c2e182d304c216bc45688150922048449d890f0d92020437f841506fa357a09fc33d110e222c0f3813f10f9079e24d82e51b824184421413f87ee094206cc3bd0526079c06c8479075e028c09f8d851eaa27e41c08788860722fc37e889482532224445812910f904fe09f83031f1227e4778873f1a1e1a54406881508063ac417f86808607204c3fa88b08527079c06c829309322132149c0a30ab6) (q (ReplayFast.packedGroup 6 0x157c31783f10efa2de42a785bd0749024601a807b01b2066c1388091012e3a6c76280a30c9e0f42051c0d903e600e425586551fce06cc03d847d033600e43c28779097e16e43be4097806a01ec0cd902a812300d4048807b01b2066c1e88a2501be00e40d9807b0f0a066c25f90490ea21a3406c8221140e1e3a048c0d900f600d40d987a7033600e404b82210f1e047c7ae4035806a24cc01a809106824012048c0351a0e016e0f888cb151100d601a805b012201ec06c803901463c64762813f102a2d0440340a380f6289401c80a3102a0d5c06c83390442213423d8d690b7e3d7440389550eaa094417e8da305521af407d80e5045d028e03d876681230364684805b067200d430980390122370478c8f55059e028c06d83f30cbd036e06c807b0442342406d884c8147036478c8d0900f604b43be807b01b20884426849908f603cc3bb84031352028c39f82ff1fa504b603d80d90442213419c8dc1059e3d5478c8d0901b7126423d8039095e1c4c38a8d110cd226a417c86ad1dc9024602d803501b60fe406c8d0900f60884426849908f600e404888ad095e1c447aa812c81b70364684807b0efa036c02d80d9006a01ec3098221109a11ec20180f3108604f43a8868d1a2205342de8dab05ce26dc69d414d881e0ed430a413d80f603641108f5d109904b6687866481e701ec09640db81b2342403d80350442213424c847b007212bc3888d0f10860be47ae87c88123036403d822105f2213202dc07b006a024403d80d90442213424c847b00723424079889901b60fcc02d40f380f60364110884d1a12036c0a6849908f6226417b83f306ae08ec257887f0e22348c687845708b639a44ce40db80f61dea051c607135217141d840919eb61daa02dc23b095e02443888d0f1aed00d609e803501a6016c05183d1027a00d402d80a31afe016c06c80db01bf193c0c940db806a04f402d8f5b014706e405187e70146036468488a11eaa11dc45580df1129028e0dc80d30956351c24a83490102028c0798c291f72193c58f81af1de6288c426843d0a5e2cfc06d87d71eba03943ab40f381a6341c051cf39022e034c06c8f3f1a122c7c110884d113221fc1f981e480b700d409e80a303721f9c06980d9044211dc42688a100b622ec0cf8878814700d409e80a301e635fc06980d9097e0ff40c58a251d8a07cc78c88071fce0ecc128418b87fa034c06c8221101a157c23b862e81e7028c01a813d1b263ce46a380d9024a03cc0c5835b03e62f147c08183019e268a0c5cf3903423cfc08b80d301b20884426849b00720c7c23b84af0e22343c0f2852a814700d4069902b0146034c68340a39e72045c06980d91e7e342406c822104c6226201ac13d031600d4106813d031600d40518c290c9e08d40f8875b01b2064e4e78206814704f40c581cf006b00d405183410f05028e0c980358c1212ac1378231163e30a47dc864f0146036401a8235035e26143b187650ec221342de843d06ae0cac0f7895517ae28c47ae82730da908fe69287310e66343c3628ee90c6108c6137877a841b1db403d8374831704f40c5876900f624ca0e7c4ab0ed601ec3f1418b8316073c1a0823106821f3424d81a100b640f43e3846f0f55073e0c581938f8201ec106418b84de1dc209ec039027a062c40a81b9007222fc01c814d163e03643f4418b807222fc01c8815027a034c01c818b109a06bc0d0836a831704f40dc8039032604f40dc80390fd23ce408b8f3f0072062a0c9c1a10fd1062e18f81e51115053601c88a2827b00e4096814d027a04b20a6c947068220fa09ec07b007209bc5d0412d80721e12056c3a71bc902460f98345032a3d5443f812d05c62f440e784c680b703641e380398c1a04f40c580ad01460cfc01c8363047e07cc34e822101220c8201cc0ad029a04f4255818b0072016c6908ffe831702b409e84ab031601ec50181f0831702b4051813d095608847ff8d07109a342479f8249093206f40c5878303261e02124c4ab1ffe028c6838f3f1a120cfc19840ad849201ec056827d03761f6213ec0ad027a21fa124c0ad027a21fc121c1bd0eed08b6338822d0afa090a11dc4990d51083613e87fa8343342406c40ad827a068403d84ab015a1f8a0d0c0ad027a40aa056c1a104de04f468380d9044221346a380ad17e60d2424a81a5022e08340de818b0f020fc40f2420d83420d2424a81a5022e351c09e8d0701b208845f980ad109a22640f288db07e21efa0d7c633044203620d0c1af034238842ea823502be04f42558d0705260c1431f41af834204f413e41a1827a06bc0d0820d1a1207c4683420d827a25620d0c13d00f606bc110820d109a08ec138832f049206f423d81df0342175409e84ab069a1de2124cd0900f60884426849908f6246430c87490e1212bc2f68898847704f403d902a81230d8c2b88d41012208b2106c7e7041a01ec0de8782841b04f445041af81b21f9c0d781f112b604f423d80d9041a1f520d7c0d91a0e04f609e81af12b607c20d7c1af02be40120d7c13d0fa608ec06c413d827a12ac0d7807b0b760c0a0d7c13d0b76413a09ec1af027a08d41248ef90ffd06be0d7813c8493092409e815f029a06e43bb4249827a09241a982350926065479787450df6048c2008f0e86a71e0c0dc813c849304f40af875e827b) (ReplayFast.packedGroup 6 0x3ce04b8f3b0f29037e04b803901b710640ca83450d263a344e2800f045902fe16985c3093a3a12051c035119100e601c80971e8221ac04b8039017e028c72e81171e223d04096888a814700e404b8f411112025c05180bf812e3d0401c80db01be03cc309811f065202fc125888b137221f205fc0971e8200e43db87ad017e0b543cd82451299047e04b8039032103ce07980df812e123c7a080391e76037c4448191027e0534781818b060a04f206dc0971e8200e406d811f03221584445411f81b603ce04b8039023e06440c98097091e3d0401c8419032a222442c888b0c163ce40928ee101e6221c7d088808327025c01c848f068a069408b8d09069e3d04440888b08fe0dfc36941919e8221fa08fc0971e8200e43bb40db812e3d0401c836101be047c06d813f029a3c0c0c5c24b0946216444385330a2a0fec60f851718390536440871d10b104fe2478345027b069408b807711f9036e08f80df012e3d0479d8039027a24547818d0911fe036c48b413d9e8204f438e88fa827b12147a08f3b091e0d140d28919022e387c69889170df614c43a28614823f025c7a08f3b0072222206fc09709463d0479d80390f6a1ebc19480bf0f36037c3d88f031ff61ecc29985150a7a09140408d430d661c9c73a859681bf025c7a080390f6a0ca405f879b090a1d3477880810e8a347437d81171b5634c205fc0971e8200e43da848f068a34240d287b11b56045c242861900ef3684168405b806a221201cc0bf007201dc02d86cf1b4e092c08f40bf80ee00e403dc10b0f0901de03b8aeb00ee123c01c805b05b2170403d88fd0d9a026e0f1874480f70b641b384f11442045c4f481a880ef00d401c805b176221d43bf824b1b4d00e603d80391cf601da03dc03900ee016c3bd886f0b8201ec467885d03de264444c8f0311460d5c69f8eb080f7016c04d803980ee00e401a827100b6037c309891f10ea1dfc431824703de2644453849300f602fa06fc0350c2610644ef891f0ab63d542f780df18821dfc07180ef01ea2d0c58985cd15a5037e01a892e80ef016c04b807701be21ba03bc09700ee037c02d412d86ae419a06fc07b1cb901de03b809700b6227c04d885d03de093c2e089911cfa22640408ffb0a79026e2478089868a069403dc11709e101de04b805b0ef61dd43c08f110f0a127469f89c880b7016c43c8089012d016e03b805b00f6026c06f824b12ce2bac45f40df8f06026e03d80899dc201da03dc035116e01dc02d809b0496259c01a88b917e6186c3208863114e261477980890b7a14bc6a186b50df601ec79c407781be01dc43c40df80b601dc45d82d905361b7433485c31c5101de02d807701be3cec08fc10b10f501de02d80770217127471d407780b6025c79c8125022e3d8c24a819500ee092c085898505b2300438c8c2e8217182c13884190c8622f414d86db0d1a18a423f80f3115901de79d878480b7016c06c807681bf00d446840d99cf6025a04dc0350f2101de02d80770136037c08588d300ee0d5c02d809b01be042c24980bf022e35340408d09093a1e0c45d80d910cd042e24980bf024a18b420c81950c1603ca06fc05b013601dc01a88d1006a0d5c24980bf022e35340408d09093a1dfc45a886301b3093c4e485c30e6e0cac3a8895508920bd42bd409b80b6026c051887900ee016c04d80a31cba045c1ab86031155028e32880d8813700d403b88f3006a21d401a8f39022e0d5c30188a680b701dc20c805b013600e4450864d0a8d026e249862d032a00e48288657020e3c1c079405b84e2026c05187c1006a250449e8e5307de016a051cee10071026e03b82710072026c49e862d1ca60dfc32b855b1232328a04dcf39022e2264437847f054d01de03b809b01be23d424980bf024a10640ca860b185203cc05140df8676037c1ae8e9e813700d403b8271013625043e089471e0634244a281a901b70fec48c8e9c813700d403b849308320654305834901b6250c7038f39013604944bf8035128603ce1d384a108e6039638683de81b700d479d88e481b33ce40928f63130a1254745871900e1025e01a884e80f7045c3964077806a01ec04b80d900ee3e2406d4077867606543058d471e723d8c32780b3130a37d403b810b06420d7473d80a281b300d406c803501ca3b844a140e595d600e204bc035012e277c58f80db9cf6254204bc035012e03664a08aeb128d025e01a8e8917e6250a03dc07b01b2036c04b40df806a3c4445b40db84e23ce408b80db13da00d43e5894f12922444486847f065607bc11586b50df62df206dc645105d036603d81a904e203642ab893d120a15b448c854881b3228c01c8643105d01ee03d80971e723a8405186511e99028e01a88b8812f024478888f4812300d4479407b914200d444e8f3b1145016e48c855b20d100e64728035806a06d40dd80390f9e016c8028039806a06f403d80d904421e3c01c8785012215843c14091806a01ec0de80d906ce12ac7ff80390f0a08843c784991e7e38ec12140358122028c01a4091812e036419c8d69006a06cc03d8091066a00e43c28da30ef1024601a80910147066c4994091806a06cc06c807b0122036c04b8e9b1d8a3c643da8fb90145036e0d9807b01b208843c7847d0336064401c84ab10863ffc1e8813f0f0a0d5c1738f7d097e))) (q (ReplayFast.packedGroup 6 0x16e02d8d0d057606ec167819901fe016c2ea81cf102e049c2e08f0a839f068407f81270b820b3c0cc805b0baa3c2c1438485103d028e09380a30343025c065873c8147016c68680a3178a0aec0dd40a381fe17040cc80a31b1e1d2433687ff10963934420419981fe0d6c02d85d51a660b3c093832f1a51049e093809680b7016c04b407b80f6247202dc05b024f0d6c7288852823730c42c28c3280ff123404b405b8332049c686805b00fe066c17281370342184c2ad811b16e5068668686130249066602d82e50fa5049e02d807f024e0b940cd8302824f016c03f86531a1a184c2ad819b05ca04dc24482cf044a034c09388d70b821b8c3a4866d050204847258b4d0d4637c2093cd0d0c26156c0cd82e5026e0b3c3e985bf1be2046c5b38595169901fe3ff809700fe194c4288ef90882028c07f85c1065e025c03f86530c26016c77c84410aae0b3c68686170e8a19a42ad86051876165466f40ff9a1a211203fc9a50ffd016e093822304660d7c6998dc1060e0c2c18682c5058e08dc02d807f03320c0c16f89f3077e03fa0ccc101168a0444048c48b074e272a02dc35f1b820c1c16282370672024402d413f839e0662051c5330a62231a048c35f1a66128408081d700f20f8202dcdc1067a0ce4686835f1a660244051813f00b61a540d0423386be3ada111c2330445098e2d0855683bf07f40ef82b084bf097c415839704c30e4c643425f995e096e63d839d1979095e6ec8df684ab311462883951529094e2a18a8e84a30cfc128821c83970cfc4f281cb04a3159410c424f869615e4367424d8a520f52125c397158906fe1d181be848f0bc4123424985ba19ba123c7ef14c908b6116845d13862a6a121c1ad101a290440a423b8b3a358211cc3ed046b20440d6889e8463312462f83b715e508be44c81ad101508b622e822d073e0e44557422d95420e6463a422b9d8e0e1468d8a468443116c34d420d807a2462104c4311d1d081e22c846103f712dc04b411d823a235a09cc407027107d624f8439097107c60198ad483df0c8c130893e83d330fc2c98ce483cf046c37641e589162ce44cf41e389163bba0efc087010a20ea0e7c6a510be14cc455419987d222a20cbc2410cb1018600a8199032e004c018831d0616001429780610436096a0d1c2910345070e27184e90b5906f68128dfa837707cc06589f504720d7c17441b98b6a160c2c6859519f906d60838a9c83670c1c7b541af82f227ea0d4c06303d1069e053854b07a500d601a81c2834300d4475419f806a0ffa0c9c785102a06c4451419180ea03f47ec411f91d206b4409410b89be1b5a079c3051b9d037607980dc8137123c4ee403d909a260c085811f032200f416c809b1e76049447c8e288137042c08f8191007a0b6479d8a19024a026a01ec4a304a60c9479d8889024a17d428a85330bc21d143a3887d0cd219ac1b0803c8323042c08f884505b20644503898d0e020bec466419184a6259c412411f8216064c08f819f0342064479d88ba8343128c4d386471c3e3c0c6f98475034222ac20181f483430b6437181df0e9617542ef86e112f61aec436419f833e068479d883c8343128c6f98812833f064c41182d9134e191c70f84750dc6077c3a585d50bbe1b844bd86bb1059047e0858193033e047c0d08ee1117d06864b382451dc2111443c419f8216064c0c885611029064e0c9819f1e7622220cfc805110e269c781886b0f3222020c9c19311123b844434193900a222c30983511d621d4468881251775042e42681930216214a0c9c8450ffe064669a88f70e8904fe01a880e8217053409f810b0322062c44541918216220c443862d068e17642c5819103e61ae42bf85ef0a3a14544de419186a23ac43aa866b10d62204126855f07da166a085c10b031622f4459819110f620940d382be8323184c14d86db0d1a281c1de847f0ccd062e01a8f3b109d042e16c810b115e14540c886b90315064628a82d910e63c5c759829a831720340f38890827f216401a884f027e3cec434413f90c2127409f414d806a3b84427413f9c76218209ec13d0a31037654680dd164104f62de870f051633c2096c039109a3d2c4a5412b95022fe40768ae6824b16fc2e188d881e703d40718a6081bf2b2c65d839919ad036e04b80bf891e023e01c8e8f109900e601c80899e82025a01cc039108901ee2ec8920807301ec01c80970112397408b86a681133974092812b06b619443138efd0e3212f203dc84900f600e404b810b134e215203dc0bf0112023c06f807b01b6095c08f40df91be1de40798896817f023c0448261114602fc44640db83f63acc15e40898112023c06f88fd1c92036a044c097011e037c309855b0cae2464197848f0112228c3bd889f10ba176427884811cde09542998287022e1d1c8238d1d0d6e082208fc10b1179037e424808f012e037c814896710a9037e01c835f091e06541a281f31a12069408b80de81e7095c4b340df85b2170c06d87330d8a1a3413f8b7d04be11fc4e388aa81b721c474b408f81e6037c04780970072036c42882d904ae21042998661060103ce47380df0b82023c04b8f3b091e00e42ad80db118a095418087450cd2068c2788bab04ea38a206fc0971e76214a047c09701be1e2c07987810ee60b642e0830104a614cc2318f37011d) (q (ReplayFast.packedGroup 6 0x3eac28d429b97b6370c082427b865209ea140c48f012d063662e8c45072631420c4cac3072a32c2057c011001602ba09dcd5f12f2367c082412981a640a207ac27516cd03be1bf883281af16fc47440bf8a3e146a007c00f012e093c39d400f801e02fc07d80ef01ea025c12780d309423cc46ef80d70a3a26645818e01032237247c28129016a02c44b5818902ba0d6c17383391b12066423590010859003e069824f012e02fc007813b01f603bc580413b805e377c6e4400f801e03ec07180f501a63cb452e400f817e038c04b824f001e001c0c6813b05ce3ccc68f80710ca2147459e8fa51649063605f824f009e01540c682e7202102fe04b80d3017d093e04b80d30872093c01cc0391099093e07d80ef01c6093c14081851a3e147421c80d3030a01c4426864b1a3e05ec14d82a713322cd2153c0271b890a6e5818adb15f60e4c20f8af51612028c6cf428181f6038c07a824f0536194c1408a510b5a0a665a5822c850329741408298853703ec07a851d13322aea14cc0d301a2385c5288f851f1a122c2a58eee852f2a9c1c88ab48523321c6578395158109765598391157d093e127825c835f06bc1488898811b12842e7808d1b610a562ef85d912690a4e326809682cf059c3e9429186ce202c09687d3036e1df2145cabb077229620f3c7830efa1d9c0f387728513025c3298a96850f123c01c8e9310990a063298df70ae6376203bc0771cdd09fe19a8333102d09f660888fc82ff10e401e417984e6025c0bc827d03ea0b9c0bf8e5d059e14543ff88451c7e214a139c27310a109f60bc82730a3a025c1728185109a09f43258a2713321674678427d830a09e625e809684e705e404b81851e6109b613c863c84c7127c748842e835f1df40d8889882f306bc0bc825f8ee2097642481b10ffd05e613681af012e061413981791c5e08346e1855b196a333c1c88c8c847b0e5c1c98c8484131284531417984e6025c0bc823d05d217a4104423d84da025c0bf8065070a09cc0bc81851d1e12f47488209091a097c12e855b05d2195c1df826b047a031404a89b31b6a178c4f7826309e5087e19f821e84e7025c0bc81851b163a4481683bf018a2e9a136c097030a377a12fd02d00e60ba20d7c097025a05fc24781a5060e34740c280931d2206ba0ebc311060a075a0c7c0a307c5021e043818e84b30cfc3dc420988720822129c4a504a509561368fe0821305dc084410b8b3e042a127c0d30259090e6f98096846305ec50742278c8e415210cc48f1a3a00a439042178302061414c421189c613ea0f0cbf917fa163c5fd41df931e0c9c43741b980aa10da0d6c20109b2089c12c86c10d7e078468b84c0833307cc19c835b064104ae83382d10b7e120417986fb1d45046e0dc85830236160c2c4858f187103ae09580eb14a5063e0ef890a82e31fbc178806f049504ce6e681ad0ef5048640e812111a904be0c781710fa501b6005800f00d903ce04b865100e1014e04b8053013e3c3476d866280a7014c08080971d2a3a2403f828b00a6041428e8d8b030a05ec747812f01e6187c79d8381019603247a382551e1a025475783470c1604cc1b285ef04be07bc01e82b5203104ce04b84a11d120d1c4c9826900e63f147f08469043214fc1ef83110a163b62097c09700a6041403f8d8b03020a2a079c09700a601fc12a8f0d0b163a241a3862b043e0c5c4258105043a362c1bd851d01e6032c064812f046237fc23282c3105104be09785e702660eec602859110a104ce1bf8af4825f0fb41dc83b515d22bbc1b488e680a7014c07e8255012e3a24137405380a6025c1a382170c56025403f8d8b02060a2c1df817b051234dc08a4053812e01fc78680531d5e362c08181810a41014e04b8347042e18ac12a80951d12032407e822d00a604bc51940538422025c03f8347042e354c321862b04aa03f40648a170c160e04086822d003e1444250847307b613e406580531e1a3abc3e98137052a0b24124827d012e01fc1a38d530c863c34757819903de093c1214053812e0d1c10b862b04aa12847578e8900fe182c02980c9070203f450b810d08e60eac116850704e6171c09b40538422025c03f8347042e18ac7578d8b020606040298997026e04cc14a82971a160c440f98464842309fc03f80971d1e085c12a84a11d5e182c1c084f901fa043454e8211075604dc116850520a509fe04b80951d5e01fc04b8e8f020604dc09a9030842f025c040821704fe0a04143428b812e0a1e78686628503095404b8f0d012a162c7578e8900fe0d1c74782731d2a187430f8013205e00f443f8809120604842e1893907da2d9a13fc0971d122142139c2731b1509f612a80971e1a3abc744807f1b1608d43e98273830209be28e822c84ab162c12a854d071509561a380970b16375431540f989d2367a075c0f901d62bc2124c2490fd9092e12a823f9eae2a441cc8c428387070c1c4423785b6176424e823e84470d5411142338afa07620f2c1e50e79088e16b85db13fa3c2439984431f0d082e67c8cf30bee33ea0f4c20b0f5106b60d6876683af3aa407941cf866e0b820e2c5c311ad03fe0f980fe835f018c0d741bfa06e06fc1258aac837717643954199817a07a42c385851849049e1ad8377061203fe02d81c481471324820405b812e016c0518d1f10a1) (ReplayFast.packedGroup 6 0x2f8a0efc0d303be0e5c1ce8b81164e300c0b480c118861a144df86af0a2626b45ef41df81a6032c21e8b29170631c40b484f709ae31144df8be08197303c1c98c04818b08b406280cb1bfa0b6c10b87d3046a08e428a81de842f0d5c032821702fe0b520efc1df1839038e221810f18d202a4223843d165214543c980e3180910f61bf843c888f2cd4640837f0f1a038c60e4443815210ec28e822d009e01bc796828d06ae00e40c28467053e110c092823d99ae08f46564443850a097a130ccaf04c23362220c42d08ce014c4cc843119ad10f628a88ec87db170c834411d823a0fb4284443b887614744a984168877254c2d28416857f0afc29042db86ee0b6a11cc239045d10e64f88c4288672d741c98b54885f0c5c6a2442d8b4a14721fec5a50e810e062d2827885fb37641c0420785fa081c54f83911559064e2ec81928767140c0ec420785fa0e641cf8c7282c70d5c1b0820707fa058c21741db86ae0c9a011c0231a32076a13bc25f0826266207ac29f0249003613b80f48013002400640bf829e0d5c1b0820704f210b4282851d06a602fa195c4e71aa90c36219835707660d1c195807f04f20c3420b443387660d1c4a9835704f20ecc1a3807f06da0c362d2830c886316fc429442186aa1082211c65d1a8d10861f4829b068b0d1420bc41718fe31cc1cb8c8a882f105c65383931999105e1c8839d196503b60ce80ee812f03b404b431d863a025a181c303012d078e0f1809686130c2404b44159636025a168c2d1012d05fe0bf8096850f0a1c04b40af815e025a046c08d012d082610480968827347c04b42338466025a10cc219012d07960f2809688232c5404b4227844e025a207ce77012d100e6d880968123024404b425784ae025a200cee3012d07d60fa80968443088404b409b8136025a1ffce5b012d0ff65fa809687f7394c04b437386e6025a1fccdad012d0fde6ad809687eb14f404b43f39e62025a1f8caeb012d07660ec809687d71cf404b43e99daa025a118c231012d0f9629d809687ab269c04b43d18be2025a1e3d051012d0c5618a8096878b393c04b43c39cba025a1e0c3e5012d0ef625a809687673a3c04b43b19e56025a1d5c987012d05960b28096874b387c04b43a19c0e025a1cacd4b012d0e06745809686f727b404b43779d5e025a1bacd2f012d0dae5d1809686cf347404b43638d96025a1b0c49f012d0d76258809686af10e404b43558942025a1a9c647012d0d462518096869f194c04b434d8c96025a1a5c4bb012d0d262598096868f122c04b4345812e12f46348dd68683132c029846c849b025c285848b0ce6093426841b5812e0e9c0da833d812e122c36583d5062e3b1a193cddf012d04ee04b848b0e7a03f409d42c7864e0b1c560839d15990b1e1d082c6864f325455383a3190d0bee1cb839b15810b3618b822c8567267c04b41a59d76025a04cc1a501320d140f9855b1a1215fc134c12504b9069604b8eaf01b60d1424783cf034907ae5c38c95083e31d2073cb83171a0e4c5c94099812e3abc06d809913b207ac0b840a985f60c9c3c64099812e0d140f981951cba352c1ad8e9b013202a41a080e705663f8c4fa8cf507b60cf431a82cd04d219c2159c0971b220d141ad8e511a1207cc1a08e271a9602a45e28eaf01b61f4c72e81951b520acc37c812512e10d0604b8bc51d5e036c176433d812e3abc06d848f032a127c219810708e50c362368e2c829318740a480c5077e0c3214cc5ad0532041219bcc250722302a19ace17062f00b418b43339d4e3f042d643319e0a025a197c141112e04ac44a408f812e034c247805f011e1f4a11bc84510a6215419785c1046d0cb624a82851bee025a142c651012d06d624583a709420a140da8b44865713a46de4329870608b2193c3ed05f61e4a131c12d04bd053e04b8439029e098a192c51b07c60cb202ec2d300b90c76326831c86472adc65882d3074632fc70b831780660412076cab7087232c41d182d3062e32fc70b80331db600cc57f80ed074632fc271878f0646146c1d18cbf0a0a140c66582270bb21e5a191c70b0a06076218bcab707460c5c169432186fe1eea18fc21d0f0d022e3e3876d01161e8a18ec48d0a8104ce09987d2862f35d465f406b86d2316a006c00d00d50c46627836918190c365a281048613192c79043058ee2025c7a082f98fa606dc42442f585ea0be216bc2f105ad0c0e2458ae286030dfc47642ff85fe0c0465c839119a50c061ce839319550bfe6488c77072e320a17dc3fb07de23b20e3cc85160e0eec10288c683130bec602405d8312322200bc01700ba071a17ecc7f15720e5465342f985f2320a17dca87072a303a17cccab072a2af217bccc70722328217ac2f507220e6455142f598ee0e7c55842f394aa0ee455842e194da0e5c53342d785c20b5c1cf839d15310b866228a950742317211ac23505b7351c2ab42d795220e8c623407791c6207448188d4806b238c09080768007000c34b803485ab207446a88e3118a1fd447042d385a60e441cc8aa885a72adc1cf8c7c84bb09746568abf072a3212168c1771ae23472163c39f19b10b160978d7b06d90afe3ac8096857b3eac14f90250a35097612e8c7907322a9212ec39f04b9088e2df8222852b0a54498426d84da18ea145c28b15910ac61828d6a854f)))) (q (q (ReplayFast.packedGroup 6 0xa4c0ad803511d100860c2810501420e246608e17030605f41ab82e3142a008411d8f9b10a100860698217173a2dbc6808acd00422f62001c37d04ce078c1bf8267073a0e441be800305fe08b460981850b26314c476836908262382001c37f04ce0e7c1c88003020a031c0c18a6700a60df40188379081a0972029c0c703060e44133837f00060e7c1be81d7118e014c12c81bd1ce5031e1c8826706fe000c134837d03c2164c4768413073e20c4549406b98d20b4a001c18502f60dd40018b7b10622dfa001c18506ea06041ab8271099213142708fab04f609f40c283750a3a01940bd818100c60d5c001818f06a6062c1f8820d00d6305a001c15f01a60b241418d6f034a0c74112835f007a083400189f3018e2cc213ec91312460b642e18c5684f70a941898a1504f509c60c283750a3a05ec1ab851b07c60c942818507044e16a4149827104f709ec15682a917d509ee1578bdc84e3248c49689290ac224aa134c16b182a061462a83751061099e134839f07220df4138825d04ce1034533426784d20df4138825d04ce0e7c1c8818315260df411684df078e0ff42fc81f884e309a41be822d04ce04140538957078d09a609d82678012099c1ce8391197d01ae03588e084cf00245ba825684b308b41c8824506450946140834a848b0cd428e82930ab609a20f0c1e107220e7c54241e195060e6460141b582d6163c2c98a8b0732304a08dc1e1179e08b45e7811b03c216040da8357020a0a6c18b8081079602941c4817f00ee05940d08b3a836b10fc0da829a83c308f40f08bcf05fd07860f0823d8276370a11cc1b5087d07865e781e10b26163c12241e183c2156c5e780cb0b22049411c41e1875608f41ab85810a3a078211ec3ab0b0210fc03181810846147401e8999047a164c122c0e30722304a11ec12116c9078617887ef03c216442c98c5c847330d42c98cd68423208c48188ee82d708440b582f4842308445588abd072e2b22108c21107460e6465c421199a60e6c655412f842204ba0b5c4e30706138c0b582b2818303041cb839d16a508d61708a6884630e5c63d422996c20e5c5b4421785f62ad41d18cae84270a440fcc297073e0e6463d40cb819630720fbc55b038a03220efc39b072e29a20eeccc705f634020ebca851562080453c41cb997e0e8c55b41c999a22b1c1cc8cb682e72e2c1c88b9482db1fbc16b409f8a3a002408d88508017002c3f94009801210b404f8d45087637fc116409f80fa002421d835d02da0a1428e809f1afa08b4274872f0aa1027e03e816d050a14742ab8339085e072404f8029005607dc0e584e7024a03220b6c07d001210ec0b6817b12a609ba0b6c16d02e6072621682cc82e705b403e81731c5609ba0b9c07d08760d240998f3913d2155a0b6c02702d901f6004834f0b4a16840088953045a014403e81731ed20d9c099407d92a608b408780fd00fa05b600580958432148203ec953059608b2012c43b087e00462d28009087605ec4a9822c801310ec01285a5052616844a980110fa60c34022807d030a0254004411d835e41641f7837f049e301207fc039032500260c08185007200247ec80c901fe0a3407a40ff9b8e416204ac55b086a0ae481c407d804a254c2d2822c808b10ec00887d3004a0c344a985a105260d4c2d2834f020e08b40c2818100ca0114064807d12320a7c10a8993053a17bc13380fe80fb018c0c08185061a14bc002829306a60d741a480950bde028c08e85eb0462133c34583bf0b3201f46ce411d838214341bb852d132600f204ac181030a168414985a506ba0d2404a812501ff0194031829f207e085476e8c6b1326143c1878a3b0b92016204ac063061a1a2c2048377077e166401e807d13ce40ea022c06303020614297800505260d4c1a784e70cfa156c21a90250b96084c5fb833f143e0b2422283648023254c01285a1052616941a7843b06ba0d240228095002223a42df80c909ce19f40fc40c9847a024e049839d072232ea049cc79072e324a008c22d02be3d440648011045e047c23f837f04f6402c13e40118022024c10c40e3980a301c1cb8c02819311141ef8469086e175419582dd134222ac08f887906fe0ddc2668867024a091460440c588662d9205bc397170d026e11484da812b19d421d4045804a0d3c0af85a512a610ec1a485a105260114116802900d2043a022c15f0266057c04d836713d21a7c7d88125008a2d9c5ac839f14dd01160b6816114e900964a989990876038c01280531c4a02541bb842d008a02dc080810f1a6e020406287d304720d3407f895c818b08b41ab8181077e40b431a807302fe26f403b834d047502de21d835d0e5e038c01280530aa2139c2758377085a08b407e80b70fa601940c2818104b205fc0eb81251a7a04845b640b781c610ec216822d01fa0324022835d0e5e0094029855109d60ddc05b8251023a03065ab839116bd02de151822c808b038c22080258876038c216822d0682034c1ae872f0aae15540c582850c42134c27580c50806040408783ad004e02dc6f58f390c4a08943e981df004a2cd45c98ca902d2030462e8685137e1abc0ee8bee804b085c1c88b8f177e2cbc609816901820094629867f0d0a26fc6b186af17d207240228271054a0baa10bcc75170e2cac0b480c1188e1a144df86af03ba) (q (ReplayFast.packedGroup 6 0x6f472f80530076169c1308369002a07ba021c29f056a087c0e98043014600ec13080c58bf20322052c3670536000c1ab855b007a08346428b6701da2c1a050c13b0041027681683be8043041404e80a501420d1c08383570b02054c588833503860f2406281d706ba18740a48f6508e604340a18187004200f40904153813a08b40a8c3c7028f31a40ec409d853608b404e825d029a06f204ec1470b7a0a6c1ab822d00d60414001805d05260d3c2d2820d02d60ddc04e8f49003208042df88c707da24020a3c29b00ba0a6c116835306ae063c10985f904960b8c11d40e7996232fc1ce8c7c816727a40598366816f328c664839119d502ae07380b701562e02006c00d20350456238845f1c2e418c6ba410982e62e4205bc39d07222e3a055c0b701cd02560ec83eb006e1d3c1614037812a04540a3836102a6054401b80ab0502041c1fd815d06cd02ae04a87f7028e04540a98151006e050c1ab80f51622097c0e78196806f35ec08481d5006e30f40558154828708d40a18b5f07322d920a3c0df087d038e5ed83cb06aa0fac02a815c81bf025408a814701ea1fdc0be80391622038c1d881cf0ab6037a0aec03307920e247b284c9135d0556763830282970d541ef414782ee10fa0a1c23503be0e8c5ae40df84ee049406f4119842e336456683991979045608a80950232050c1ab8df88287045404a815d02330e1476382b2822b03d404a87f716220f2c0198b4b17b633041e48389099236cc0838119022a38cc1a8835d0286056420a817d02ee0a7c092823b03b904565888319032a0c2c0ac822b141605f408a411996220d5c2148319032a0c2c08c822b05420bb408ac12504ee28e207ac0950fee0414062c033071213246d98bdb0206041c02a8f6501210256116817b059600ac72c806d02aa031403682cb004e0252062c0c10fa60f0c0e782408183030406240f3820e0242078c12519ad038e01c825e81770e5c0788a54814f15cc0684077814e072c03b8399159d029e66d8cb107362b0a03bc397039500ee01d818c80e731f41cb8c9680d707840c440538196038c1c8839d182501362928558807705fc1c8839d18a500d614e829f067e344a008c8c30a0e0a9a001c357000600d40088053066a01cc209806b03020c4c01d804d00ee029c6348310814f089c11d407780ee140c108404d866a3134026836918150136209858101a601dc27a85030a0a327c63d8be5009a391460540778a3637ec27280771f56051a035c03500e6104c1ab8053066a00440f0823f06d201ac01d81f880d701ac10840738a3a014e008803506ae014c0c0806500e62c4414d8d1b1d8e367c544829f142a00f408d80a711ae237c47780bb1045029e54484131f3604840f7822916dd01ce01a807308260044001835701c6052c05383531d9d029e2f781ef014d01ce1ab8003006a0044029818102f601cc071817f05fe164c079818b03ee157441440f38bde0a54053c231192901ce0398101120e0454053817f105201c40798bcd01ea032208ac0090442100a039c0fd00e600244cc8c9680e70d8c071817f018211a41d4814b077e04548168307061e3f141b8899901022eda029c22d06ae004402983171d8e06d2029c10302be034c14c83530bde004c58883171d8e169c0b581ed0476085c5ec86e7186e005c56640138bde014a008c013006a06ec001822504b208b40c0817b01c605fc060814b0022116422d807304120efa008c35704b208b40bd818106aa01940318259020e090c1a581a70022169c00a80fd04ce095469b8f6507ce0efa133c5670c6a36bc16440158696040400a83db0e9e11cc58b82c8834f104c0d38d0504ce0d8c23483a900e60efa133c06301fa2d1400d82551792020212cc3170711089600981bb006a0d5c112810502060a641a980a3045a0a6c27482df1da2169a112c013037600d40018357030205ec11e80c101c6052c0bf8225072e17ec63e8c7b048b0d4c05142258826089427385a70b5a2b840f588e2844b13242098c93044a13ac2d385ad0c6a0a4c1418993123108965db829f010105fe62383971885052e21c8369072e311a009c0350376104c0018357066a004c0c0817b064a13847d584e500ee051c0bf81a507e2063c141414792322d645dc8c4b010309d446a407780fe0a4c3114013866a00d40dd841303c208fc1b48013064a137c270825d01ae0a4c20a4013866a0d5c0f08035047e0da4082810300ea02040dd841302ee052c1688147002600c403b8bd106860af20ddc51d006a06ec6b4835900b60c1c112822d00c605ec4f1422580e20d346b4835705360c5c1c480a3050605ec16f8104837706ec18b8ec7047a06d20ddc0350006038c4cc8c4706d2212201ac1bb006a0a6c0c2826e836b06d442842118baa089c0f741bb830a00d414d8357045a084417182d305260d4c0de85ef04ba07e42df81bb1161084601a829b030a091416940c7853609ba01ac185020a02040c183571512028401a82e7018e0f3408d81d70422235a0ebc34f0385031e01a818506ae103c51382e5018e056e1a783c6818f1474029c23b058d00d60c281050142029c01a8b111e36078a01ac185020a00d45a5826f006a06140828b4b00a6167c0ec4053830a08b201ac185020a0284053818315120d5c0f18e17036a008401e88510532) (ReplayFast.packedGroup 6 0x5941e2855303a20d1c05480b500f5016e172806307a208ec006851d02f2046202cc063001a01641728179018e14742078a270476046202cc05b00e20d34007800300c6003428e80f500b239042f7823b0a3a266466c4059830e004c02c8f151ee9016e038800f00c600340c081770206147402d874f03b2027a02dc071069a390411d85ef023100e60078063001a00e41e18ef90302031a009c00f00260f0c0c1828e80270d6c0068013050a3a6c79383c706f5004e030810700b6004c1ad8063001a0f1c69d807d06de02040f281e303e62c4410d40818a5e00140488113033202bc205407d978a1e7405781e508160242030cd69001e0194172801306b60c1c04a405b8342004e0078063001a004c001805b024e3c641a680090ab617bc08d8295038a33a2009c00d01520fdc00980b500f9004e006806306722f1476281f30afe05e428e8012801f10843b88327001e018203ec55703d204fc582400f80c601f4210817900e221341a68039016202d419c8d690bde003c75f82b680c301f40bc8071050a00340048de300c204fc586406180c601f4210817900e221341a6828500720184043827f025626c43fe407d80ca06fa03dca5104061e1a035c0b514a10196006851c80c700340b1806300ca0d5c20b406583b6370a031c0630ee20d5c210406383ea018c17382e5001e0194756800d1331019603182e703ea0492031c357064e0d5c1624061811601843f580851071018604587eb1211010e202843e807b133404c4035884e055a016c3050265009621f8420803f338c66183911939006e1e980250031005678a822c801b0054006801f0b0209e41398207037e16941f28a511aca10840ba831e802b00d401e800d0036005456f812e802b06fc016838709da005409e403d801a00f4210802d1b8a0faa01ec00d037e0ecc7114035801a0d12012c1c719bd00861a785aa803f003400f8417064e2f6a00fc01f004e385c01083470702246c0fd4021803e009c00d842100720644046401f803e06fc0a38278803f081c0f881be80370d841ab83e900360fec00d856306ae35d400f835308420e141ea80d104160fe431b83c0803f006c1c185631aea053c1ab851f041604f41a7801f0b620ba200fc14f00360e0c28f8357084207a400d85631aea0d5c105834f05262f6c2108b0f20b206bc1f787eb1601006e1ab80bf082d005605183ff142900361ab800d109a005400d83471f360f1c0a881d9069e08b42d08a7b01fe00cc08c80a30711006e1ab800d029a213400a801b1aea01ac1278021069e0d4c07f8213003e416412e4021802a006c6ba805c80370054006822d0706254c2b18d7b17b605ac00d8021072e0e8c05d82f30f1900860b5802105160f6452c402181ee0e643c683b915f9006e00a822d162205341ab800d0072006400d8abb19ae3dec5818db9040a36ac0e68816803700541ab802107362afc2fb801b00ed008600a8357195a17dc04b801b848a046200ac01b002a0d24006802101f20fac53d81d9009e15cc6f34021801a005400d8021004a0d4c1ab8185082605ec0a8884d01fe00f2012c34906a6041c1ab80a31b3e0fac1d38eef03b2013c03083dc8043006c00a8353029a06140c08357004a028c6cf8d5502a20082012c01b002a0d4c1ab800d030a104c42680ff18ca00947018bbd008500961ab8185082621341a980ff02a2098200dc01506a600340c284130036009401a40439632336201acdc3030a0d5c42680ff18ca321c612824f06d20c82012c01b1b8600541a9814d06ae06140c080a31aaa0094010c0c1007603242fe840d1901006e6e1801506a605340c2841306ae003400d80a31aaa0084012c35706a6063a00dc357002a00340128353029a0614209884d02f6006c2de80ff1b8600d405e403d84b60e5c1c881ea806b00d463d8c1918b20ed407d83690f7500d61cb8391066e17fc4ff8b89140203ec3988733083a106c3c6868d0cf1006e1ab8dc300360bdc07f884c8037370c08e4015802a00340c2841300360d5c1e38dc3109a03fc0d7837f1949006e00a814d001a0f1c00d4021812641641f781ae80370d5c0518d551b3e0614209811d016d00562b78256801b05341ab8021001a028414d81850826000c00a801b008600d40c78c6715b202da01ac03b019217f466d401b802a0d5c010800d01420a6c0328063030205ec0c28003074a116422f902d003600d40de803d007500d61a882b500f600d4183830f04d901ee2d685ab148a01f410a84eb0ad2134413085b7053900f60de84ef1aaa030c130401b853e0af42d684351d9a06cc4d54015801a028414d8021030a104c032818100060d5c2ad8333018a006400a83f1041a00f45b3808118c500560c78ced0ab603b4633400d81420a6c010818508260604001835705260d4c00a80fd014a156c0628a05021a006c006807b01da16fc63140ed8bf2308c0768b66818b104c062410d940a063c00d8c65184a2da4076c369010103162ad8053007603241b48918814b008400a80a106a60a4c14d81850826018c0c08043014a10c406440a5853e00d468982651d9901f6062803a808705ec0c2800306ae40940de8e5f00a600ec130836903de38140d482c8802b028403e835d06920d4c149829b00420614209806500c606040bd810700060d5c0528043204a))) (q (ReplayFast.packedGroup 6 0xd3c00b4025800200340b880010059008e0008021003600440068023004a00b40b64025806e008400687d31af616c4123402380220db41c2800101a20daa00fc011098a15ac194800106aa14141ef810f1bda11a406881b915aa013200ec56b069e16a40ec81c08037006c0ad8011029a006c00080d9016a00343e98a5103cd006e006801980020be43b8401586aa1a2c26f872f09a1004e2ad906f024a2ffa008c001001a361c0088403075a0d542e78ba7002600047ec8027060a0f3c0594013800200340088067043200040068132802300040068d870511002e1f9800d057d00260198e088003002428e80190002002c07e871e8017002428e801900020d3c2d2801500da004c12181bd002204042d9821907a6013c015800b0fa608bc03d837f1932006c1dc8af68033002428e80110032168c02e40198206041403a80090026147412181bd0022097400a82571bb23d443e9834f00f613340924009802a1f4c2108019006e0044055816102d210840008349002a01b401f801100a6030401d80291f2a1c6441a8a7f06ee068c064800905fe415c279813f069e169c17780d704d6159c80b4019845a0046008829a802700541b080248023108400a8238800309e400a8025002600640008391002a10ac008801d0cee2fb200ec01308560044000801907220df40738e1917820d841288ccb003a160460d801501a6008c662859f003e0ed40d6807d16650046009801906fa00041c8802700222bfc031807680470e440098e1917820df4028881b0172016c0118b62803b0e441be851d01cd0066000801900ca01ca00cc0650026000400c807d01a631f45968047179e067c37a86e50a3a011420c842b071e13f465240198026000400a83af15be31f421f84190856329400c805b002219dc5f382ab0105006600a8013075e2b7c63e843f0832014440d8bb317ce39540414001800201946444001802632c4613801501a60df40008393075e336c70c8019087e007458583bb003e100403f810b19ce0164633851d176606f42c08bf1013602da02cc013002a10fc1b0825108561f4c008816f01722daa00ec015002610fc1b082510fa60144013881b0172319c0b78b6a8003309c009805101a6386400c800118ce206c0a2802716d601c45854001802632c41c98cdb1c32006426e837d184e00540698001161603f40138b370cee10fc1b480470a4e2fc41b0850112da278418a8e4303fa007c2c088268003309c009801501a607fc00e86a10cf6000421f819b033a10ac02c8b6a80fb004c2f98015087e088408383d708520a043e9842b00fa0e4457f807702de004405c8b6280fb004c2f98015087e088419e8dc3020e0f5c214828115f2004c028807d033a207a03bc0d306fa09e4009805b0722014470c814518362d8c5e0807183fe37a4350867b1b31018e6588aff076e31f202dcc5b0722313a009c013002a009400a806300b60d8412880710fa6108400a816101022d8a038c01500e2018c02d87d302c205a403b4081826a0a8a03dc5bf023d01de210807b009e01f41c88b6b005201da03ec2a316b501ee5d3840080ef0d841288421002a2dac6338135103501c6031801300cb01941b083151b85019601f84208027004c037806380c6144403b406380ca2b3c0318ac31aea0b4a031c065159e07244b98ac3020e0b4c271806280cb072402d800302cd018e00181d90122147402189ee80c3003c3e9405b972a0f1c02d8a7707460e7c5cf8d751715016e5c88109072e2b7c5cf405981720046167802b0052000c03880f504921fbc00882b117a1013601f8206808b0034012403f800610fa01cc0d9016a0dcc7c2401786aa003c2d582fd0b52043c0a584df08d2013421f83e303720dcc6f640158842000e006851d001a266400a80030071005600a801719520d5c426838d157608b45888bdb12a60e0c00c8b0302d6134c102804519b22854152803f17de0aec00b822d07060d5c0228cd9142a254c0b58b1100322f6c5818205157632a4426838d09a60a9401f8bef058235ec0c34045845a005c2b18cd719520d5c426841f172605f42fc8c5c802f0d5c50e8a1b0122076400b8041962e0f1a00bcca902be005455d822d00822c4400c80451576034c0828c1d1696005c0b54045802a0d5c007812d008a213200ac17b002901161f58a1d195208b408c8193083e08cc5c980d101c60fd200ac0150073003c13140158026108409d8045001a003c0c2851d047a0d740c08003019600ec17f83690e463204180811b011203bc7bd80fd07c234dc1d6809c8027004c2108003001a14744cc8cda8027003c143825e801f018402d8059001a003c1a8834d0aba0c242ad812506720d2c1a380a90aae04fc66f400f80c60184426800f001a00e400980650a3a266406f86830ab604945cd841f1975004e030800f00c6028c6aa800d0a3a004c343803900b2266406f81d901520e0c07880151421019601c835900b601640098063001a27cc28e899900f900e601c805900ca016c13b406580c617bc02c823b0026003403d900300ca01f651f8a3d00fa02a466c407d86aa02441d380e480f7003428e80630bde08ec66c8059001a0fac054406180b6016401c806504ee018c6ab83b1047617bc1428d0280b7016c0bc82e505ce016401c8063001a289c7d48a151aae) (q (ReplayFast.packedGroup 5 0x1c6868003000e002c142834d022e003c42a88130446201a001c0030002005c09880130459000e000800700160d34686800300190006003815f0042007c140819506760e540178139020e005403c800100060062000c0070672002c142801702be156c092813700120264000801a8043002c4268007050a0d3408b8236803f057c09b400b8662002a00ec00f0ffd002e00e801700262b3c28a800a802f057c00b400d84760032005c15f0015001e0038848803b017c011401b81ba008a000c001200500660008a2c8017002c6ee8022802b0d54239400f8356008a003c1b7004500160d880228007008c0838195074e0c9c00d8ed700060054007808f07860e5418d80048007000401f83a700060d1c00c8ed7080a08cc0748d87000e379a007c3550016000401f8003068e0d2c32b820f1ec601a4007401b868e02b200cc3470245005600180428027002c28e40118002036a004c1a519fe0e82002c011001203cc002895f0a5e0e5c0f1811512d100260048327000f0e9c1aa83e1019e001c20281d90006003c1c483c700320d3c1a68b3a801310140078001080e10141a383a703b20d541f0800912f20fd42bb80d080230c9c4b28963012200440018111074e0d541f0805500690046539801100262b04555841f1099004e4b289630122004402081d8802325944b18091074e00442128f6d037e31a41de4011958225944b18091080a0d541d38347153a29cc7b683e11556012c37486b1009229f402b800f001225e4126400f874e104411682530a390036006800100c2058442681410aea06ac403832d065d003600781590bde10fc5cb400b80220d542b986ab002215cc08780010022002c1b9800d019a033c0998011050200f2005c001001a00442b9800b004204cc00080110026033c06685730016008400680150036407c1b38e57000200343e9906f01d61dc200dc0010026002c00684ad184208b200ac2810022004c06780cd0ae6002c010800d099a0bc2009c7430021002e0088573021e002c0088573019a033c00a814d0046006c12b80010252003400b87d30692294400984cd0169006e0008023002a004406780cd001a002c00b857305e2095c1a484cd00d5005e000806e802b00447dc834f002215cc2d4801d00290046008800d003638441e3834f0a41004600d80170ade007c1a78339004a148c0088d390002036401c80310119004600080250022006c00f834f002e15bc291821d007203843b840258002006c00f834f0b5a151400b8011045a2d2c1c580a701aa008e0008770803f000400687d3029a04cc18282f12046004a00bc001003e008c711814d004a) (ReplayFast.packedGroup 1 0x31092000400280110fa5001600287fe80070184000c00700020f0c00e40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23208 : (runProg 6 (evenMask 217) (s23208,get4 s23208 0) p23208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h99 h100 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u36 := (R (R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84) u100 100)
  have u42 := (R (R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84) u106 106)
  have u44 := (R u60 (R u42 (R u36 Z2256 36) 42) 60)
  have good : Claims4 f s23208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5058 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z6563,Z1108,Z1108⟩,⟨Z2083,(R (R Z7642 u64 64) u88 88),Z2083,Z2083⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z247,(R (R Z5238 u15 15) u79 79),Z247,Z247⟩,⟨Z1333,(R Z6818 u88 88),Z1333,Z1333⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7742 u104 104),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3385⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5441,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1477 29),(R (R Z7009 u44 44) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2591 49),Z7840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩,⟨⟨Z606,Z6064,Z606,Z606⟩,⟨(R u42 Z1730 42),(R Z7353 u99 99),(R u42 Z1730 42),(R u42 Z1730 42)⟩,Z2840,(R (R Z4780 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5082 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R Z6616 u104 104),Z1146,Z1146⟩,⟨(R Z2210 u44 44),(R (R Z7663 u88 88) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3199⟩,⟨⟨Z286,(R (R Z5266 u15 15) u79 79),Z286,Z286⟩,⟨Z1358,Z6842,Z1358,Z1358⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7766,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3491⟩,⟨⟨(R u42 Z478 42),Z5652,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u93 Z1499 93),(R Z7115 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2682 49),Z3823⟩,⟨⟨(R Z718 u80 80),Z6224,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u36 Z1834 36),Z7390,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2868,Z4809⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R Z6672 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z7685 u88 88),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,Z3292⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z5313 u20 20) u84 84),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1406,(R Z6861 u104 104),Z1406,Z1406⟩,⟨(R u49 Z2495 49),(R Z7789 u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3546⟩,⟨⟨Z522,Z5745,Z522,Z522⟩,⟨(R u93 Z1532 93),Z7165,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2771,Z3874⟩,⟨⟨(R u16 (R Z799 u15 15) 16),(R Z6416 u99 99),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨Z1947,(R (R Z7538 u64 64) u99 99),Z1947,Z1947⟩,(R u60 Z2959 60),Z4857⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5216 u15 15) u79 79),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1255 29),Z6745,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),(R Z7708 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨Z360,(R (R Z5364 u20 20) u84 84),Z360,Z360⟩,⟨Z1440,(R Z6950 u99 99),Z1440,Z1440⟩,⟨(R u113 Z2550 113),(R Z7810 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨(R u16 Z566 16),(R Z5996 u99 99),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1592 93),(R Z7263 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2810 u39 39),Z4736⟩,⟨⟨(R Z962 u17 17),(R Z6500 u99 99),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z7589 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,Z3018,(R (R Z4931 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5062 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,(R (R Z6572 u99 99) u104 104),Z1118,Z1118⟩,⟨(R u109 Z2128 109),(R Z7649 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z263,(R (R Z5245 u15 15) u79 79),Z263,Z263⟩,⟨Z1342,(R (R Z6822 u44 44) u88 88),Z1342,Z1342⟩,⟨(R u45 Z2339 45),(R (R Z7747 u64 64) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3413⟩,⟨⟨(R u65 Z434 65),Z5479,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z7014 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2612 113),Z3733⟩,⟨⟨(R Z613 u80 80),Z6080,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z7360,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,Z2846,(R (R Z4787 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,(R Z6632 u44 44),Z1155,Z1155⟩,⟨Z2222,(R (R Z7667 u44 44) u88 88),Z2222,Z2222⟩,Z3208⟩,⟨⟨Z290,(R (R Z5281 u15 15) u79 79),Z290,Z290⟩,⟨Z1368,(R Z6847 u64 64),Z1368,Z1368⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7770 u99 99) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3500⟩,⟨⟨Z491,Z5674,Z491,Z491⟩,⟨(R u29 Z1504 29),(R Z7129 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2719 113),Z3829⟩,⟨⟨Z722,Z6284,Z722,Z722⟩,⟨(R u109 Z1906 109),(R (R Z7505 u44 44) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2890 u88 88) u104 104),Z4822⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1205,Z6704,Z1205,Z1205⟩,⟨(R u45 Z2301 45),Z7692,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3299⟩,⟨⟨(R u103 Z333 103),(R (R Z5322 u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1410,Z6869,Z1410,Z1410⟩,⟨(R u113 Z2508 113),(R (R Z7795 u64 64) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩,⟨⟨Z542,Z5810,Z542,Z542⟩,⟨(R u93 Z1536 93),(R Z7206 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2775,Z3878⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6454 u88 88),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1957,(R Z7542 u104 104),Z1957,Z1957⟩,Z2990,Z4875⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5221 u15 15) u79 79),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1292 93),(R Z6756 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),(R Z7712 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨(R u16 Z364 16),(R (R Z5371 u20 20) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6972 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2554 113),(R Z7815 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩,⟨⟨(R u16 Z571 16),Z6006,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u16 Z1623 16),(R Z7270 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2818,(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6524,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z7599 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z3044,(R (R Z4936 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5069 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z6582 u99 99),Z1127,Z1127⟩,⟨(R (R u42 Z2158 42) u44 44),(R (R (R Z7653 u44 44) u88 88) u99 99),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z273,(R (R Z5252 u15 15) u79 79),Z273,Z273⟩,⟨Z1347,Z6829,Z1347,Z1347⟩,⟨(R u109 Z2363 109),Z7754,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3454⟩,⟨⟨(R u65 Z447 65),Z5580,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z7029,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2628,Z3758⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6150,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u36 Z1819 36),(R (R Z7369 u64 64) u99 99),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2853,(R (R Z4794 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5127,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R Z6649 u44 44) u64 64),Z1172,Z1172⟩,⟨Z2238,(R Z7673 u88 88),Z2238,Z2238⟩,(R Z3234 u64 64)⟩,⟨⟨Z295,(R (R Z5301 u15 15) u79 79),Z295,Z295⟩,⟨Z1381,(R Z6851 u99 99),Z1381,Z1381⟩,⟨Z2467,(R (R (R Z7775 u64 64) u99 99) u104 104),Z2467,Z2467⟩,Z3506⟩,⟨⟨Z502,Z5694,Z502,Z502⟩,⟨(R u29 Z1508 29),(R Z7142 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2748,Z3858⟩,⟨⟨(R u16 Z791 16),(R Z6370 u104 104),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1925,(R Z7522 u99 99),Z1925,Z1925⟩,(R u113 Z2927 113),Z4829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1215,(R Z6719 u88 88),Z1215,Z1215⟩,⟨(R u45 Z2308 45),(R (R Z7697 u99 99) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3306⟩,⟨⟨(R Z347 u79 79),(R (R Z5335 u20 20) u84 84),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1414,Z6876,Z1414,Z1414⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3589⟩,⟨⟨Z554,Z5868,Z554,Z554⟩,⟨(R u29 Z1557 29),(R Z7241 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2781,Z3882⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6462 u88 88) u104 104),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1972 u104 104),(R Z7546 u44 44),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2996 u106 106) u124 124),(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5226 u15 15) u79 79),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1307,Z6768,Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R (R Z7733 u99 99) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u16 Z368 16),(R (R Z5407 u20 20) u84 84),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6984 u104 104),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2558 113),(R Z7821 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3677⟩,⟨⟨(R u16 Z582 16),Z6020,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7285,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2822,(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84)⟩,⟨⟨(R u29 Z1057 29),(R Z6536 u99 99),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2044,(R (R Z7611 u64 64) u104 104),Z2044,Z2044⟩,(R Z3049 u124 124),(R (R Z4948 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5075 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R (R Z6604 u44 44) u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,(R (R Z7658 u88 88) u99 99),Z2189,Z2189⟩,(R Z3181 u64 64)⟩,⟨⟨Z281,(R (R Z5259 u15 15) u79 79),Z281,Z281⟩,⟨Z1354,Z6833,Z1354,Z1354⟩,⟨(R u45 Z2383 45),Z7760,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3470⟩,⟨⟨Z460,Z5606,Z460,Z460⟩,⟨(R u93 Z1494 93),(R Z7087 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2676 u84 84) u124 124),Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6196,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u36 Z1825 36),(R (R Z7382 u44 44) u64 64),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2864 u64 64),Z4799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5163,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z6662,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2275,(R Z7678 u88 88),Z2275,Z2275⟩,Z3258⟩,⟨⟨Z299,(R (R Z5306 u15 15) u79 79),Z299,Z299⟩,⟨Z1394,(R (R Z6856 u44 44) u104 104),Z1394,Z1394⟩,⟨(R Z2484 u80 80),(R Z7782 u99 99),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3533⟩,⟨⟨(R Z509 u106 106),Z5719,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1528 93),(R Z7152 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2757,Z3864⟩,⟨⟨(R u16 Z795 16),Z6392,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1940,Z7528,Z1940,Z1940⟩,(R u113 Z2939 113),Z4848⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5209 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1224 u20 20),Z6725,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2314 109),(R Z7703 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3313 u124 124)⟩,⟨⟨Z356,(R (R Z5350 u20 20) u84 84),Z356,Z356⟩,⟨(R u60 Z1426 60),(R Z6893 u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2529 49),(R Z7806 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨(R Z561 u79 79),(R Z5982 u88 88),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1580 93),Z7254,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2785,Z3886⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6472 u88 88),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1976 u104 104),Z7555,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u60 Z3005 60),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5233 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R Z6797 u99 99),Z1323,Z1323⟩,⟨(R u45 Z2331 45),(R Z7738 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨Z372,Z5427,Z372,Z372⟩,⟨(R u29 Z1471 29),(R Z7000 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2586 49),(R (R Z7831 u44 44) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩,⟨⟨Z599,Z6034,Z599,Z599⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7312 u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u103 Z2830 103),(R (R Z4772 u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z6546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z2048 36),(R (R Z7635 u88 88) u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u60 Z3056 60),Z4990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5059 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1111,(R Z6566 u64 64),Z1111,Z1111⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7643 u88 88) u99 99),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z256,(R (R Z5241 u15 15) u79 79),Z256,Z256⟩,⟨Z1335,(R Z6819 u88 88),Z1335,Z1335⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z7743 u104 104),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3386⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5460,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1483 29),(R Z7010 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2602 113),(R Z7842 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨Z607,(R Z6066 u99 99),Z607,Z607⟩,⟨(R (R (R Z1759 u97 97) u100 100) u106 106),(R Z7354 u104 104),(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R (R Z1759 u97 97) u100 100) u106 106)⟩,Z2841,(R (R Z4782 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5084 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R Z6618 u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z7664 u88 88) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3205⟩,⟨⟨Z287,(R (R Z5267 u15 15) u79 79),Z287,Z287⟩,⟨Z1359,Z6843,Z1359,Z1359⟩,⟨(R u109 Z2411 109),(R Z7767 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3495⟩,⟨⟨Z480,Z5654,Z480,Z480⟩,⟨(R u29 Z1501 29),(R (R Z7117 u64 64) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2708 113),Z3825⟩,⟨⟨(R Z719 u80 80),Z6256,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 Z1837 36),(R Z7493 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2871,Z4811⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z6677,Z1200,Z1200⟩,⟨(R u45 Z2297 45),(R Z7688 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3293⟩,⟨⟨Z329,(R (R Z5314 u20 20) u84 84),Z329,Z329⟩,⟨Z1407,(R (R Z6862 u64 64) u104 104),Z1407,Z1407⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7790 u64 64) u99 99),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3550⟩,⟨⟨(R Z533 u15 15),Z5746,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1533 93),Z7170,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2772,Z3875⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z6420 u104 104),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨Z1948,(R (R Z7539 u44 44) u104 104),Z1948,Z1948⟩,(R u60 (R u42 Z2962 42) 60),Z4858⟩⟩,⟨⟨⟨Z172,(R (R Z5217 u15 15) u79 79),Z172,Z172⟩,⟨(R u93 Z1281 93),(R Z6747 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),(R Z7709 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3326⟩,⟨⟨(R u16 Z361 16),(R (R Z5367 u20 20) u84 84),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1442,(R Z6951 u104 104),Z1442,Z1442⟩,⟨(R u113 Z2551 113),(R (R Z7811 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨Z567,(R Z5998 u104 104),Z567,Z567⟩,⟨(R u93 Z1594 93),(R (R Z7264 u64 64) u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2815,Z4737⟩,⟨⟨Z979,(R Z6501 u104 104),Z979,Z979⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z7591,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,Z3037,(R (R Z4932 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5064 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R (R Z6576 u44 44) u99 99),Z1119,Z1119⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7650 u88 88),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z267,(R (R Z5246 u15 15) u79 79),Z267,Z267⟩,⟨Z1343,(R Z6823 u88 88),Z1343,Z1343⟩,⟨(R u109 Z2357 109),(R Z7748 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3422⟩,⟨⟨(R u65 Z440 65),Z5480,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),(R (R Z7015 u64 64) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2614 113),Z3735⟩,⟨⟨(R Z614 u80 80),Z6082,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7361 u64 64),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2847,(R (R Z4788 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5101,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R Z6633 u44 44),Z1161,Z1161⟩,⟨Z2225,(R (R Z7668 u44 44) u88 88),Z2225,Z2225⟩,Z3209⟩,⟨⟨Z291,(R (R Z5283 u15 15) u79 79),Z291,Z291⟩,⟨Z1369,(R (R Z6848 u99 99) u104 104),Z1369,Z1369⟩,⟨Z2435,(R (R Z7771 u99 99) u104 104),Z2435,Z2435⟩,Z3501⟩,⟨⟨Z496,Z5678,Z496,Z496⟩,⟨(R u29 Z1505 29),Z7131,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2720 113),Z3830⟩,⟨⟨(R u16 Z788 16),(R Z6292 u64 64),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7509 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2891 u88 88) u104 104),Z4824⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1209,(R Z6708 u64 64),Z1209,Z1209⟩,⟨(R u45 Z2302 45),Z7694,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3300⟩,⟨⟨(R u103 Z336 103),(R (R Z5323 u20 20) u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1411,Z6871,Z1411,Z1411⟩,⟨(R u113 Z2511 113),(R (R Z7796 u64 64) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3570⟩,⟨⟨Z546,Z5856,Z546,Z546⟩,⟨Z1553,(R Z7207 u104 104),Z1553,Z1553⟩,Z2776,Z3879⟩,⟨⟨Z926,(R Z6456 u88 88),Z926,Z926⟩,⟨Z1968,(R Z7543 u104 104),Z1968,Z1968⟩,(R (R Z2993 u106 106) u124 124),Z4897⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5222 u15 15) u79 79),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1293 93),(R Z6757 u44 44),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),(R Z7715 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3335⟩,⟨⟨Z365,(R (R Z5385 u20 20) u84 84),Z365,Z365⟩,⟨(R Z1462 u124 124),(R (R Z6974 u88 88) u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2555 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩,⟨⟨Z573,Z6008,Z573,Z573⟩,⟨(R Z1628 u64 64),(R (R Z7271 u64 64) u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u103 Z2819 103),Z4757⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6528,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u36 Z2041 36),(R Z7603 u99 99),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R Z3046 u124 124),(R (R Z4939 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5071 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1128,(R Z6590 u99 99),Z1128,Z1128⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R Z7654 u88 88) u99 99),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,Z3158⟩,⟨⟨Z275,(R (R Z5254 u15 15) u79 79),Z275,Z275⟩,⟨Z1348,(R Z6830 u99 99),Z1348,Z1348⟩,⟨(R u109 Z2364 109),Z7756,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨(R u65 Z452 65),Z5589,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1491 93),Z7034,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u60 (R u36 Z2636 36) 60),Z3759⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6180,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u36 Z1821 36),(R Z7371 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2856,(R (R Z4795 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5139,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z6652 u44 44) u64 64),Z1187,Z1187⟩,⟨(R Z2239 u99 99),(R Z7674 u88 88),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R Z3235 u64 64)⟩,⟨⟨Z296,(R (R Z5302 u15 15) u79 79),Z296,Z296⟩,⟨Z1388,(R Z6853 u99 99),Z1388,Z1388⟩,⟨Z2473,(R (R Z7776 u44 44) u99 99),Z2473,Z2473⟩,Z3528⟩,⟨⟨Z506,Z5701,Z506,Z506⟩,⟨(R u29 Z1509 29),(R (R Z7144 u64 64) u99 99),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2749,Z3859⟩,⟨⟨(R u16 Z792 16),(R Z6372 u104 104),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1930,(R Z7523 u104 104),Z1930,Z1930⟩,(R u113 Z2928 113),Z4834⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,Z6720,Z1216,Z1216⟩,⟨(R u45 Z2310 45),(R Z7699 u99 99),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3310⟩,⟨⟨Z353,(R (R Z5338 u20 20) u84 84),Z353,Z353⟩,⟨(R u60 Z1417 60),Z6881,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2522,(R Z7803 u104 104),Z2522,Z2522⟩,Z3591⟩,⟨⟨Z558,Z5954,Z558,Z558⟩,⟨(R u29 Z1564 29),(R Z7248 u99 99),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2782,Z3883⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6464 u88 88) u104 104),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1973 u104 104),(R Z7547 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2998 u106 106) u124 124),(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5229 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R Z6771 u104 104),Z1309,Z1309⟩,⟨(R u109 Z2328 109),(R (R Z7734 u44 44) u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨Z369,(R (R Z5410 u20 20) u84 84),Z369,Z369⟩,⟨(R u29 Z1468 29),Z6987,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2574,(R (R Z7822 u44 44) u64 64),Z2574,Z2574⟩,Z3679⟩,⟨⟨Z593,(R Z6026 u64 64),Z593,Z593⟩,⟨(R Z1654 u88 88),(R Z7291 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u103 Z2823 103),(R (R Z4769 u15 15) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R Z6538 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2045,(R Z7615 u44 44),Z2045,Z2045⟩,(R Z3050 u124 124),(R (R Z4950 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5076 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R Z6606 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2204,(R (R (R Z7659 u64 64) u88 88) u99 99),Z2204,Z2204⟩,(R Z3182 u64 64)⟩,⟨⟨Z282,(R (R Z5262 u15 15) u79 79),Z282,Z282⟩,⟨Z1355,(R Z6839 u99 99),Z1355,Z1355⟩,⟨(R u45 Z2385 45),Z7761,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3472⟩,⟨⟨(R u42 Z472 42),Z5624,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u93 Z1495 93),(R Z7088 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z2678 u84 84) u100 100) u124 124),Z3763⟩,⟨⟨Z671,(R Z6202 u104 104),Z671,Z671⟩,⟨(R u36 Z1828 36),Z7385,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2865 u64 64),Z4800⟩⟩,⟨⟨⟨Z88,Z5164,Z88,Z88⟩,⟨(R Z1196 u88 88),Z6664,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z7679 u88 88),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3260⟩,⟨⟨Z300,(R (R Z5308 u15 15) u79 79),Z300,Z300⟩,⟨Z1395,(R Z6857 u104 104),Z1395,Z1395⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7784 u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3534⟩,⟨⟨(R Z510 u106 106),Z5721,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1529 93),(R Z7155 u44 44),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2762,Z3866⟩,⟨⟨(R u16 Z796 16),(R Z6398 u64 64),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1943,(R (R Z7531 u99 99) u104 104),Z1943,Z1943⟩,Z2942,Z4850⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5210 u15 15) u79 79),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1226 u20 20),(R Z6736 u88 88),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2315 109),(R (R Z7704 u64 64) u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3314⟩,⟨⟨Z357,(R (R Z5352 u20 20) u84 84),Z357,Z357⟩,⟨(R u60 Z1429 60),(R Z6924 u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2531 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩,⟨⟨(R Z563 u79 79),Z5990,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1581 93),(R Z7256 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2786,Z4733⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6474 u88 88),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u103 Z2019 103),Z7559,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3006 60),(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5234 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R Z6798 u104 104),Z1327,Z1327⟩,⟨(R u45 Z2332 45),(R Z7739 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨(R u16 Z373 16),Z5432,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1473 29),(R (R Z7001 u99 99) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2588 49),(R (R Z7832 u44 44) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩,⟨⟨Z600,Z6046,Z600,Z600⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7334 u88 88) u99 99),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u103 Z2832 103),(R (R Z4773 u15 15) u79 79)⟩,⟨⟨(R Z1091 u81 81),Z6548,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u36 Z2049 36),(R Z7637 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u60 Z3061 60),Z5010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5060 u15 15) u79 79),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1114,(R Z6568 u64 64),Z1114,Z1114⟩,⟨(R u109 Z2121 109),(R (R Z7644 u88 88) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z261,(R (R Z5242 u15 15) u79 79),Z261,Z261⟩,⟨Z1336,(R (R Z6820 u88 88) u99 99),Z1336,Z1336⟩,⟨(R u45 Z2337 45),(R Z7745 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3388⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5462,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R Z7011 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2603 113),Z7846,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3718⟩,⟨⟨Z611,(R Z6070 u104 104),Z611,Z611⟩,⟨(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z7355 u44 44),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z1760 u97 97) u100 100) u106 106)⟩,Z2843,(R (R Z4783 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5087 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z6626 u64 64) u104 104),Z1148,Z1148⟩,⟨Z2218,(R (R Z7665 u88 88) u104 104),Z2218,Z2218⟩,Z3206⟩,⟨⟨Z288,(R (R Z5279 u15 15) u79 79),Z288,Z288⟩,⟨Z1360,Z6845,Z1360,Z1360⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7768 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3496⟩,⟨⟨Z486,Z5657,Z486,Z486⟩,⟨(R u29 Z1502 29),(R Z7121 u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2713 113),Z3826⟩,⟨⟨(R Z720 u80 80),(R Z6260 u99 99),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1871,(R Z7494 u44 44),Z1871,Z1871⟩,Z2877,Z4812⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z6682,Z1203,Z1203⟩,⟨(R u45 Z2298 45),(R Z7689 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3294⟩,⟨⟨(R u103 Z330 103),(R (R Z5316 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1408,(R Z6863 u44 44),Z1408,Z1408⟩,⟨(R u113 Z2506 113),(R (R Z7793 u64 64) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩,⟨⟨Z536,Z5748,Z536,Z536⟩,⟨(R u93 Z1534 93),Z7177,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2773,Z3876⟩,⟨⟨Z883,(R Z6424 u44 44),Z883,Z883⟩,⟨Z1949,(R Z7540 u104 104),Z1949,Z1949⟩,(R u42 Z2965 42),Z4872⟩⟩,⟨⟨⟨Z178,(R (R Z5218 u15 15) u79 79),Z178,Z178⟩,⟨(R u93 Z1286 93),Z6753,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),(R Z7710 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨(R u16 Z362 16),(R (R Z5368 u20 20) u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1445,(R Z6952 u44 44),Z1445,Z1445⟩,⟨(R u113 Z2552 113),(R Z7813 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩,⟨⟨Z568,(R Z6000 u104 104),Z568,Z568⟩,⟨(R Z1604 u79 79),(R Z7266 u104 104),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u103 Z2816 103),Z4738⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6508 u44 44),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7595,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3041,(R (R Z4933 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5067 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1120,(R Z6578 u99 99),Z1120,Z1120⟩,⟨(R u42 Z2156 42),(R (R Z7651 u64 64) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z269,(R (R Z5247 u15 15) u79 79),Z269,Z269⟩,⟨Z1344,(R Z6826 u88 88),Z1344,Z1344⟩,⟨(R u109 Z2358 109),(R Z7751 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3427⟩,⟨⟨(R u65 Z441 65),Z5502,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),(R Z7017 u44 44),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2616 113),Z3739⟩,⟨⟨(R Z616 u80 80),Z6090,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u36 Z1773 36),(R (R Z7362 u99 99) u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2850,(R (R Z4790 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5103,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R Z6634 u44 44),Z1167,Z1167⟩,⟨(R Z2236 u99 99),(R (R Z7671 u44 44) u88 88),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3211⟩,⟨⟨Z293,(R (R Z5284 u15 15) u79 79),Z293,Z293⟩,⟨Z1370,(R (R Z6849 u44 44) u99 99),Z1370,Z1370⟩,⟨(R u16 Z2444 16),(R (R Z7773 u99 99) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3503⟩,⟨⟨Z497,Z5679,Z497,Z497⟩,⟨(R u29 Z1506 29),(R Z7136 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2731,Z3831⟩,⟨⟨(R u16 Z789 16),(R Z6354 u88 88),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7514 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2892 u88 88) u104 104),Z4826⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1210,(R Z6712 u64 64),Z1210,Z1210⟩,⟨(R u45 Z2303 45),Z7695,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3304⟩,⟨⟨(R u103 Z342 103),(R (R Z5325 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1412,Z6872,Z1412,Z1412⟩,⟨(R u113 Z2512 113),(R (R Z7797 u44 44) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨Z547,Z5859,Z547,Z547⟩,⟨(R u29 Z1554 29),(R Z7235 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2778,Z3880⟩,⟨⟨Z927,(R (R Z6458 u88 88) u99 99),Z927,Z927⟩,⟨Z1969,(R Z7544 u104 104),Z1969,Z1969⟩,(R Z2994 u124 124),Z4899⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5223 u15 15) u79 79),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1299 93),Z6758,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2324 109),(R Z7716 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3337⟩,⟨⟨Z366,(R (R Z5386 u20 20) u84 84),Z366,Z366⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6975 u44 44) u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2556 113),(R (R Z7817 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3674⟩,⟨⟨(R u16 Z576 16),Z6010,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1639,Z7280,Z1639,Z1639⟩,Z2820,Z4766⟩,⟨⟨(R Z988 u81 81),(R Z6532 u64 64),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u36 Z2042 36),(R (R Z7604 u64 64) u99 99),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z3047 u124 124),(R (R Z4940 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5072 u15 15) u79 79),Z35,Z35⟩,⟨Z1139,(R (R Z6598 u64 64) u99 99),Z1139,Z1139⟩,⟨(R (R u42 Z2160 42) u44 44),(R (R Z7655 u88 88) u99 99),(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,(R Z3179 u64 64)⟩,⟨⟨Z276,(R (R Z5256 u15 15) u79 79),Z276,Z276⟩,⟨Z1349,(R Z6831 u104 104),Z1349,Z1349⟩,⟨(R u109 Z2365 109),Z7757,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3458⟩,⟨⟨Z455,Z5599,Z455,Z455⟩,⟨(R u93 Z1492 93),Z7085,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u60 (R u36 Z2645 36) 60),Z3760⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6192,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u36 Z1822 36),(R (R Z7376 u64 64) u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2859,(R (R Z4797 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5146,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,Z6654,Z1190,Z1190⟩,⟨(R Z2240 u99 99),(R Z7675 u88 88),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3242⟩,⟨⟨Z297,(R (R Z5303 u15 15) u79 79),Z297,Z297⟩,⟨Z1389,(R Z6854 u99 99),Z1389,Z1389⟩,⟨(R Z2482 u104 104),(R (R Z7779 u44 44) u99 99),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3530⟩,⟨⟨(R Z507 u106 106),Z5704,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1510 29),(R Z7146 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2750,Z3860⟩,⟨⟨(R u16 Z793 16),Z6380,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1936,(R Z7524 u44 44),Z1936,Z1936⟩,(R u113 Z2933 113),Z4836⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1217,(R Z6722 u99 99),Z1217,Z1217⟩,⟨(R u45 Z2312 45),(R Z7700 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3311 u124 124)⟩,⟨⟨Z354,(R (R Z5341 u20 20) u84 84),Z354,Z354⟩,⟨(R u60 Z1420 60),Z6887,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2526 49),(R Z7804 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3596⟩,⟨⟨(R Z559 u79 79),Z5958,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1566 29),(R Z7249 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2783,Z3884⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z6468 u44 44) u88 88),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1974 u104 104),(R Z7548 u44 44),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2999,(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5230 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z6776,Z1321,Z1321⟩,⟨Z2329,(R Z7735 u99 99),Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u16 Z370 16),(R (R Z5417 u20 20) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1469 29),(R Z6993 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2575,(R Z7825 u44 44),Z2575,Z2575⟩,Z3689⟩,⟨⟨Z594,(R Z6028 u64 64),Z594,Z594⟩,⟨(R Z1655 u80 80),Z7310,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u103 Z2827 103),(R (R Z4770 u15 15) u79 79)⟩,⟨⟨(R u93 Z1076 93),(R Z6540 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2046,(R (R Z7617 u44 44) u64 64),Z2046,Z2046⟩,Z3051,(R (R Z4951 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5077 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),(R Z6608 u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2207,(R (R Z7661 u88 88) u104 104),Z2207,Z2207⟩,Z3183⟩,⟨⟨Z284,(R (R Z5263 u15 15) u79 79),Z284,Z284⟩,⟨Z1356,(R Z6840 u104 104),Z1356,Z1356⟩,⟨(R u45 Z2394 45),(R Z7762 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3488⟩,⟨⟨(R u42 Z475 42),Z5641,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u93 Z1496 93),(R (R Z7110 u88 88) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2679 u84 84) u100 100) u124 124),Z3774⟩,⟨⟨(R u16 Z682 16),Z6212,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u36 Z1830 36),Z7386,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2866 u64 64),Z4802⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5188,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z6666,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7680 u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3261⟩,⟨⟨(R Z321 u15 15),(R (R Z5309 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1401,(R Z6858 u104 104),Z1401,Z1401⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7785 u99 99),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3540⟩,⟨⟨(R Z511 u106 106),Z5723,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1530 93),(R Z7156 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2764,Z3868⟩,⟨⟨(R u16 Z797 16),(R Z6400 u64 64),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1945,(R (R Z7532 u44 44) u99 99),Z1945,Z1945⟩,Z2946,Z4854⟩⟩,⟨⟨⟨Z141,(R (R Z5211 u15 15) u79 79),Z141,Z141⟩,⟨(R Z1227 u20 20),(R Z6740 u104 104),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2316 109),(R Z7706 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z358 16),(R (R Z5357 u20 20) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u60 Z1432 60),(R Z6925 u44 44),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2532 49),(R Z7808 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩,⟨⟨(R Z564 u79 79),Z5992,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1583 93),(R (R Z7257 u99 99) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2787,(R (R Z4734 u15 15) u79 79)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6490 u64 64) u88 88),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u103 Z2023 103),(R Z7579 u99 99),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z3008 60),(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5235 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R Z6810 u104 104),Z1329,Z1329⟩,⟨(R u45 Z2333 45),(R (R Z7740 u64 64) u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3382⟩,⟨⟨Z380,Z5434,Z380,Z380⟩,⟨(R u29 Z1474 29),(R Z7003 u99 99),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2589 49),Z7833,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3712⟩,⟨⟨Z601,(R Z6054 u88 88),Z601,Z601⟩,⟨Z1712,(R (R Z7336 u44 44) u88 88),Z1712,Z1712⟩,(R u103 Z2833 103),(R (R Z4775 u15 15) u79 79)⟩,⟨⟨Z1095,Z6550,Z1095,Z1095⟩,⟨Z2050,(R Z7638 u88 88),Z2050,Z2050⟩,(R u60 Z3067 60),Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5061 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,(R (R Z6570 u99 99) u104 104),Z1116,Z1116⟩,⟨(R u109 Z2122 109),(R Z7646 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z262,(R (R Z5243 u15 15) u79 79),Z262,Z262⟩,⟨Z1337,(R (R Z6821 u88 88) u104 104),Z1337,Z1337⟩,⟨(R u45 Z2338 45),(R Z7746 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3390⟩,⟨⟨(R u1 Z408 1),Z5477,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R Z7013 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2605 113),Z3719⟩,⟨⟨(R Z612 u80 80),Z6078,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1761 u97 97) u100 100),Z7356,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2844,(R (R Z4784 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5089,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R (R Z6628 u64 64) u104 104),Z1154,Z1154⟩,⟨Z2219,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2219,Z2219⟩,Z3207⟩,⟨⟨Z289,(R (R Z5280 u15 15) u79 79),Z289,Z289⟩,⟨Z1363,Z6846,Z1363,Z1363⟩,⟨(R u109 Z2420 109),(R (R (R Z7769 u44 44) u99 99) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3498⟩,⟨⟨Z488,Z5662,Z488,Z488⟩,⟨(R u29 Z1503 29),(R Z7128 u99 99),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2714 113),Z3827⟩,⟨⟨(R Z721 u80 80),(R Z6268 u44 44),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7504 u88 88) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2889 u88 88) u104 104),Z4815⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1204,Z6684,Z1204,Z1204⟩,⟨(R u45 Z2299 45),Z7691,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3298⟩,⟨⟨Z332,(R (R Z5318 u20 20) u84 84),Z332,Z332⟩,⟨Z1409,(R (R Z6868 u44 44) u64 64),Z1409,Z1409⟩,⟨(R u113 Z2507 113),(R Z7794 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩,⟨⟨Z541,Z5752,Z541,Z541⟩,⟨(R u93 Z1535 93),Z7205,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2774,Z3877⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6448 u64 64),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1950,(R Z7541 u104 104),Z1950,Z1950⟩,Z2979,Z4874⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5220 u15 15) u79 79),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1287 93),(R Z6755 u99 99),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R (R Z7711 u64 64) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3331⟩,⟨⟨Z363,(R (R Z5369 u20 20) u84 84),Z363,Z363⟩,⟨Z1451,(R Z6971 u88 88),Z1451,Z1451⟩,⟨(R u113 Z2553 113),(R (R Z7814 u64 64) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨(R u16 Z570 16),(R Z6004 u44 44),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1606,(R Z7269 u104 104),Z1606,Z1606⟩,Z2817,(R (R Z4751 u15 15) u79 79)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6512,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z7596 u64 64),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,Z3042,(R (R Z4935 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5068 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R Z6580 u99 99),Z1121,Z1121⟩,⟨(R (R u42 Z2157 42) u44 44),(R (R (R Z7652 u88 88) u99 99) u104 104),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z271,(R (R Z5249 u15 15) u79 79),Z271,Z271⟩,⟨Z1345,(R (R Z6828 u64 64) u88 88),Z1345,Z1345⟩,⟨(R u109 Z2359 109),(R (R Z7753 u44 44) u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),Z5538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),(R Z7019 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2626 u99 99),Z3756⟩,⟨⟨(R Z617 u80 80),(R Z6122 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7364 u99 99),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2852,(R (R Z4793 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5118,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1169,(R Z6648 u44 44),Z1169,Z1169⟩,⟨(R Z2237 u99 99),(R (R (R Z7672 u44 44) u64 64) u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R Z3232 u64 64)⟩,⟨⟨Z294,(R (R Z5299 u15 15) u79 79),Z294,Z294⟩,⟨Z1380,(R Z6850 u99 99),Z1380,Z1380⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7774 u99 99) u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3505⟩,⟨⟨Z499,Z5693,Z499,Z499⟩,⟨(R u29 Z1507 29),(R Z7139 u99 99),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2734,Z3854⟩,⟨⟨(R u16 Z790 16),Z6360,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1924,(R Z7515 u44 44),Z1924,Z1924⟩,(R u113 Z2921 113),Z4827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1211,Z6713,Z1211,Z1211⟩,⟨(R u45 Z2306 45),(R Z7696 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3305⟩,⟨⟨(R u103 Z345 103),(R (R Z5329 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1413,(R Z6873 u64 64),Z1413,Z1413⟩,⟨(R u113 Z2515 113),(R (R Z7800 u44 44) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨Z548,Z5865,Z548,Z548⟩,⟨(R u29 Z1555 29),(R Z7240 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2780,Z3881⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6460 u88 88) u99 99),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1971 u104 104),(R (R Z7545 u64 64) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2995 u106 106) u124 124),(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5224 u15 15) u79 79),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1304 u81 81),Z6761,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2325 109),Z7725,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨(R u16 Z367 16),(R (R Z5404 u20 20) u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6982,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2557 113),(R Z7820 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3675⟩,⟨⟨(R u16 Z577 16),Z6014,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1645,Z7281,Z1645,Z1645⟩,(R u103 Z2821 103),Z4767⟩,⟨⟨(R u29 Z1044 29),(R Z6534 u99 99),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z2043 36),(R Z7606 u104 104),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R Z3048 u124 124),(R (R Z4941 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5073 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R (R Z6600 u64 64) u99 99),Z1140,Z1140⟩,⟨(R (R u42 Z2162 42) u44 44),(R (R Z7657 u88 88) u99 99),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,(R Z3180 u64 64)⟩,⟨⟨Z277,(R (R Z5257 u15 15) u79 79),Z277,Z277⟩,⟨Z1353,(R Z6832 u44 44),Z1353,Z1353⟩,⟨(R Z2381 u106 106),(R Z7758 u64 64),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3469⟩,⟨⟨Z459,Z5604,Z459,Z459⟩,⟨(R u93 Z1493 93),(R Z7086 u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2675 u100 100) u124 124),Z3761⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6194,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u36 Z1824 36),(R Z7381 u44 44),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2862 u64 64),(R (R Z4798 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5147,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6656,Z1193,Z1193⟩,⟨(R Z2241 u99 99),(R Z7676 u88 88),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3255⟩,⟨⟨Z298,(R (R Z5305 u15 15) u79 79),Z298,Z298⟩,⟨Z1391,(R (R Z6855 u64 64) u99 99),Z1391,Z1391⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7781 u44 44) u64 64) u99 99),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3531⟩,⟨⟨(R Z508 u106 106),Z5707,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1527 93),(R (R Z7151 u64 64) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2754,Z3861⟩,⟨⟨(R u16 Z794 16),Z6382,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1937,Z7525,Z1937,Z1937⟩,(R u113 Z2934 113),Z4837⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5208 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1221,(R Z6723 u104 104),Z1221,Z1221⟩,⟨(R u109 Z2313 109),(R Z7702 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u16 Z355 16),(R (R Z5348 u20 20) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u60 Z1423 60),(R Z6889 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2528 49),(R Z7805 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨(R Z560 u79 79),Z5978,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1568 29),Z7251,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2784,Z3885⟩,⟨⟨(R Z934 u81 81),(R Z6470 u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1975,(R (R Z7551 u44 44) u64 64),Z1975,Z1975⟩,(R u60 Z3003 60),(R (R Z4923 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5231 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R Z6778 u64 64),Z1322,Z1322⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7736 u99 99),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3372⟩,⟨⟨(R u16 Z371 16),Z5420,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1470 29),Z6998,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2578 49),(R Z7830 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩,⟨⟨Z595,Z6030,Z595,Z595⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7311 u99 99),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u103 Z2829 103),(R (R Z4771 u15 15) u79 79)⟩,⟨⟨(R u93 Z1077 93),(R Z6544 u44 44),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z2047 36),Z7625,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u60 Z3054 60),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5079 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),(R Z6610 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,(R (R Z7662 u88 88) u104 104),Z2209,Z2209⟩,Z3195⟩,⟨⟨Z285,(R (R Z5264 u15 15) u79 79),Z285,Z285⟩,⟨Z1357,(R Z6841 u44 44),Z1357,Z1357⟩,⟨(R u109 Z2409 109),Z7764,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3489⟩,⟨⟨Z476,Z5645,Z476,Z476⟩,⟨(R u93 Z1497 93),(R (R Z7111 u44 44) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2680 u84 84) u100 100) u124 124),Z3811⟩,⟨⟨Z696,Z6214,Z696,Z696⟩,⟨(R u36 Z1831 36),(R Z7387 u64 64),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2867,Z4804⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5192,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z6668,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z7683 u88 88),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,Z3263⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z5312 u15 15) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1404,(R Z6860 u104 104),Z1404,Z1404⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7786 u64 64) u99 99),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3545⟩,⟨⟨Z512,Z5742,Z512,Z512⟩,⟨(R u93 Z1531 93),(R (R Z7157 u44 44) u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2769,Z3873⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z6412,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1946,(R Z7533 u99 99),Z1946,Z1946⟩,(R u60 (R u42 Z2958 42) 60),Z4855⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5213 u15 15) u79 79),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1254,(R Z6741 u44 44),Z1254,Z1254⟩,⟨(R u109 Z2317 109),(R Z7707 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3316 u124 124)⟩,⟨⟨Z359,(R (R Z5359 u20 20) u84 84),Z359,Z359⟩,⟨(R Z1434 u20 20),Z6949,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2549 113),(R Z7809 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨Z565,(R Z5994 u99 99),Z565,Z565⟩,⟨(R u93 Z1590 93),(R Z7259 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2796,(R (R Z4735 u20 20) u84 84)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6496,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z7588 u99 99),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,(R u60 Z3009 60),(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨Z244,(R (R Z5236 u15 15) u79 79),Z244,Z244⟩,⟨Z1330,Z6812,Z1330,Z1330⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7741 u44 44) u104 104),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3384⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5439,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1475 29),(R (R Z7008 u64 64) u99 99),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2590 49),Z7835,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3713⟩,⟨⟨Z605,Z6062,Z605,Z605⟩,⟨(R u42 (R u36 Z1723 36) 42),(R Z7344 u99 99),(R u42 (R u36 Z1723 36) 42),(R u42 (R u36 Z1723 36) 42)⟩,Z2835,(R (R Z4779 u15 15) u79 79)⟩,⟨⟨Z1107,Z6561,Z1107,Z1107⟩,⟨(R Z2054 u39 39),(R Z7640 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23208 ok23208)
