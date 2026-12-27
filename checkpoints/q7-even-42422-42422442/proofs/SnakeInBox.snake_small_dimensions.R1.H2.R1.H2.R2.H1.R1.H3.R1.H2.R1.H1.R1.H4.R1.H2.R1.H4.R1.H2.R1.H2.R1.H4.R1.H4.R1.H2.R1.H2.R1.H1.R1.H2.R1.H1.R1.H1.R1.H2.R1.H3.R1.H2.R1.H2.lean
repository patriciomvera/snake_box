import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s27355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940039198) (lf 1108004263508508720) (lf 57349)) (node (lf 128105521160359) (lf 963857187447881758) (lf 128105521160359) (lf 128105521160359)) (node (lf 129757137707210) (lf 137998641790996) (lf 129757137707210) (lf 129757137707210)) (node (lf 13503516619794991923246) (lf 8781325797102559870990) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 5235081283) (lf 1099005860212703300) (lf 81000833945388945089052676)) (node (lf 16308920467) (lf 8264952087519248678956) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 137999849914406) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852565098911132447113276) (lf 1062930883168206868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822230220957683957892) (lf 95667175669776) (lf 1153051262549065832) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 12080234548) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 17181925444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440961) (lf 1153049058022850582) (lf 3440961) (lf 3440961))) (node (node (lf 4362330129) (lf 8265006121918684200988) (lf 4362330129) (lf 4362330129)) (node (lf 11806208975238779568176) (lf 123159664394326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1044916484389896204) (lf 1990851) (lf 1990851)) (node (lf 3416479) (lf 8560118003799113007142) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 878307491996762156) (lf 1062950674377506872) (lf 1597579)) (node (lf 59926403964965) (lf 7527046293573482151976) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 85222217875478) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753462198480) (lf 1098956382188994574) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96217938927759) (lf 13691805772) (lf 8707836089169320017990) (lf 96217938927759)) (node (lf 134702591025301) (lf 112161729380396) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 138001057775664) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 9003074038853966594068) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 116557896908816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 12214452278) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1044949469739221019) (lf 16980353237) (lf 16980353237)) (node (lf 3457357) (lf 1044925280483147812) (lf 3457357) (lf 3457357))) (node (node (lf 1400995) (lf 9298122869240100470812) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 10402430988) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1098968476816801804) (lf 15906676901) (lf 15906676901)) (node (lf 878307490117713936) (lf 8781541983078813581350) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 2617368583) (lf 95668451000366) (lf 8707908139066776682552) (lf 2617368583)) (node (lf 61026184060967) (lf 7084369471799921393704) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 140754333909014) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 9076861011850404134926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3288473613) (lf 15033172035) (lf 8707836094666878156880) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 100067235512366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 138005219033136) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 747680004737122326) (lf 3424537) (lf 3424537))) (node (node (lf 237595) (lf 6346436651858344083484) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 117660629778496) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1062977065811017832) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 140748494766116) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 774706002561171486) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 17181138956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1044936275599491084) (lf 15638257863) (lf 15638257863)) (node (lf 878301993364799516) (lf 891813885987192880) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 11342585989) (lf 12215148598) (lf 140750776483908) (lf 11342585989)) (node (lf 35737416622125) (lf 8265096200508301541416) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400518164) (lf 972867689868099620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815033) (lf 828743699055116308) (lf 7986815033) (lf 7986815033))) (node (node (lf 3556941843) (lf 6420178585559972954128) (lf 1153056758496673872) (lf 3556941843)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 140754334187576) (lf 680011) (lf 680011)) (node (lf 3178801) (lf 1098960780235669526) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 9297933718055750565916) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 16912449608) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 140754334679156) (lf 843877) (lf 843877)) (node (lf 3342697) (lf 8560262117887677497380) (lf 3342697) (lf 3342697))) (node (node (lf 8486322021408760414342) (lf 7084369466302363254814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 1044920335231418382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1044949469739221004) (lf 7449976939) (lf 7449976939)) (node (lf 10940022812) (lf 1044943972181000240) (lf 10940022812) (lf 10940022812))))) (node (node (node (node (lf 155659) (lf 878296496611885096) (lf 1108013059601662000) (lf 155659)) (node (lf 15637749925) (lf 9298113863140357341214) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 891797948303196180) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960233) (lf 738668408778031118) (lf 16040960233) (lf 16040960233))) (node (node (lf 1171471) (lf 589891) (lf 1108015258624950340) (lf 1171471)) (node (lf 64325255864341) (lf 8264961094718503436332) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 1130517866820010022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345000124) (lf 7674737328758622568468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838725143) (lf 98965710602256) (lf 1153056760375722092) (lf 5838725143)) (node (lf 864792845495992488) (lf 9298167918430513791028) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 1130522267014070342) (lf 8389402717) (lf 8389402717)) (node (lf 3227973) (lf 6789149506826970382372) (lf 3227973) (lf 3227973))) (node (node (lf 532509) (lf 954848888547246108) (lf 532509) (lf 532509)) (node (lf 1153027620231151800) (lf 85221680726028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 738672804676943884) (lf 7315726437) (lf 7315726437)) (node (lf 3539325) (lf 1153022670817132582) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1089541) (lf 94568939372588) (lf 7969885253729721565240) (lf 1089541)) (node (lf 59926672416781) (lf 6715398561528040243240) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 137998776172566) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 1044913185855406094) (lf 7986913395) (lf 7986913395))) (node (node (lf 711647915559436422) (lf 963886881576763476) (lf 1153040265150922822) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 138001997414448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 1153055654958497812) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 6198817663272125448220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1130533262801600592) (lf 16980353181) (lf 16980353181)) (node (lf 3457359) (lf 1107975676205858852) (lf 3457359) (lf 3457359))) (node (node (lf 88255274414894044227608610) (lf 6346436652957855711262) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 114359611817996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1062940778772611084) (lf 7449944167) (lf 7449944167)) (node (lf 1134996725959720976) (lf 8707800042780114944038) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 1153051259327840312) (lf 4765048839)) (node (lf 61026049777679) (lf 7527136365566029725736) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 137999715532836) (lf 14430134419) (lf 14430134419)) (node (lf 65427854778423) (lf 6125057704176870785044) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14026940559) (lf 16913031292) (lf 1153040265822011472) (lf 14026940559)) (node (lf 101717107859607) (lf 7896071250339426730030) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 138001057873976) (lf 6510288969) (lf 6510288969)) (node (lf 3440927) (lf 828744798566744086) (lf 3440927) (lf 3440927))) (node (node (lf 1302683) (lf 756690504137375772) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 112155421147208) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 1099005862830047336) (lf 141302345490649) (lf 141302345490649)) (node (lf 3318163) (lf 8707755005684329529380) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 94568603549726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1130493675953225742) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 114354578554892) (lf 16040911015) (lf 16040911015)) (node (lf 918823944650850332) (lf 1098979471933243440) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 11275387012) (lf 918841539252813888) (lf 1071971067906097220) (lf 11275387012)) (node (lf 91880723694654925561987088) (lf 138549740404776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 1130533259848810532) (lf 121510599237781) (lf 121510599237781)) (node (lf 7047159865) (lf 1098959680723877908) (lf 7047159865) (lf 7047159865))) (node (node (lf 46732801187861) (lf 92368640737296) (lf 9076843038133824847960) (lf 46732801187861)) (node (lf 4362543159) (lf 8264961099116549947444) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 138002668585028) (lf 1810635) (lf 1810635)) (node (lf 3391797) (lf 8560181045397803286550) (lf 3391797) (lf 3391797))) (node (node (lf 855771350710796430) (lf 95667980976156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 117661435084876) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 78068546912268) (lf 1892581) (lf 1892581)) (node (lf 3309933) (lf 8707908128071660404772) (lf 3309933) (lf 3309933))) (node (node (lf 31338833174565) (lf 864777995108745246) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1130533258372415502) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1044953867785797644) (lf 16040943819) (lf 16040943819)) (node (lf 774708756708950046) (lf 1107994367903711280) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 1204357) (lf 107213658636328) (lf 140753326932016) (lf 1204357)) (node (lf 3154485291) (lf 117658348077086) (lf 3154485291) (lf 3154485291)) (node (lf 100948774286038799349235726) (lf 1130531059751780372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927441) (lf 8560027918612425900046) (lf 16040927441) (lf 16040927441))) (node (node (lf 43433863667727) (lf 954875276826345539) (lf 7969930297422576746566) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 8265006130714777223212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 1062940781927301158) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249050817) (lf 8560226080294565445652) (lf 17249050817) (lf 17249050817))) (node (node (lf 100615985488019) (lf 918813493921644560) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532881064) (lf 8265006136212335362102) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369933) (lf 1130533262130511942) (lf 8389369933) (lf 8389369933)) (node (lf 3211591) (lf 8560036937906308562980) (lf 3211591) (lf 3211591))) (node (node (lf 6510092317) (lf 9298077833243826683932) (lf 6510092317) (lf 6510092317)) (node (lf 140750441906360) (lf 90170355646476) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1044917583901540364) (lf 7315693605) (lf 7315693605)) (node (lf 878287698908119056) (lf 1044926379994939430) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 2483200005) (lf 1008913530458210348) (lf 7969930289725995352120) (lf 2483200005)) (node (lf 103365704237220) (lf 783718699374067752) (lf 103365704237220) (lf 103365704237220)) (node (lf 12396644407632368042000) (lf 1130522263792844822) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 8560181040999756775438) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 14228414548) (lf 9076843028238220197958) (lf 783713206178758790)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 138003205521456) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 738672806824542230) (lf 3195149) (lf 3195149))) (node (node (lf 466967) (lf 7084261378811794538524) (lf 466967) (lf 466967)) (node (lf 2056371) (lf 8265060184905422045248) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 1130537660848177232) (lf 6510338127) (lf 6510338127)) (node (lf 3424597) (lf 7969822192339821985828) (lf 3424597) (lf 3424597))) (node (node (lf 99517413531813) (lf 7527028273677414498334) (lf 99517413531813) (lf 99517413531813)) (node (lf 43435608825863) (lf 138004279394316) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986864231) (lf 108856349163532) (lf 7986864231) (lf 7986864231)) (node (lf 878288799225069596) (lf 9076770953051996094502) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 1630343) (lf 98966985834548) (lf 1153056756886061112) (lf 1630343)) (node (lf 131403384938639) (lf 105564391079976) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 891802890870751259) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805928259766) (lf 7674584206371291693076) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3422724115) (lf 6420169578360718196752) (lf 9076843033735778336848) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8265060175009817395246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 1130522266074546232) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 828744799372115990) (lf 3309861) (lf 3309861))) (node (node (lf 1946329101) (lf 92369446043676) (lf 1946329101) (lf 1946329101)) (node (lf 12953559213) (lf 639048) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 1071986464089030764) (lf 141302345474257) (lf 141302345474257)) (node (lf 3514795) (lf 1153030367264423972) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 95668115193886) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852101) (lf 137998239137806) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 134148203773964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 107212853329948) (lf 114354578554928) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 11476787339) (lf 1008913531800387648) (lf 1044953867785797700) (lf 11476787339)) (node (lf 11215908654132681310224) (lf 8264925065921484406828) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098997070630109332) (lf 1130538757407031332) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2072827) (lf 7674674278363839266836) (lf 2072827) (lf 2072827))) (node (node (lf 99516339626117) (lf 774698305577123856) (lf 9076870059731589120088) (lf 99516339626117)) (node (lf 4362543157) (lf 9298023803242437673012) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 138004279394372) (lf 1827019) (lf 1827019)) (node (lf 3506487) (lf 8560226081394077073430) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140077751713934) (lf 9297969746852769595420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 14227767374) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1044913185854963724) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1153055656032239652) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999399) (lf 9298023791147809767454) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 140747018035214) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 140753058463756) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 86866250981406) (lf 1062963868517138480) (lf 86866250981406) (lf 86866250981406))))) (node (node (node (node (lf 1204359) (lf 878297596391964716) (lf 891813885987291192) (lf 1204359)) (node (lf 11745452171) (lf 6420241649148895789096) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 1130538756333289492) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248919761) (lf 7969741115451901263886) (lf 17248919761) (lf 17248919761))) (node (node (lf 87420906365067) (lf 1135019264605519939) (lf 9002947965552190685254) (lf 87420906365067)) (node (lf 103916265447589) (lf 11543314476) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1130537658029604902) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 9002983966861419020308) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 9664266256) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 8265060179407863906358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 1130538759688732742) (lf 15101305037) (lf 15101305037)) (node (lf 3408201) (lf 90164517273636) (lf 3408201) (lf 3408201))) (node (node (lf 303139) (lf 10469621788) (lf 303139) (lf 303139)) (node (lf 680003) (lf 10402267148) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 891802890870751244) (lf 15906709733) (lf 15906709733)) (node (lf 878296495001272336) (lf 7674737338654227218470) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 1351813) (lf 13087637548) (lf 1153035866164822072) (lf 1351813)) (node (lf 1062952877763674276) (lf 810740296735686696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206673) (lf 1130533258909286422) (lf 15101206673) (lf 15101206673)) (node (lf 68727329169461) (lf 8560262105793049591822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 14362001475) (lf 1153052359779008582) (lf 44531361898509)) (node (lf 65424633159703) (lf 819750794525327406) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 138004547862576) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535))) (node (node (lf 729109) (lf 7895918118056491204636) (lf 729109) (lf 729109)) (node (lf 9224227824150015983770) (lf 8265096213702441074752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 140754334384208) (lf 6375989279) (lf 6375989279)) (node (lf 3408215) (lf 936838887815807012) (lf 3408215) (lf 3408215))) (node (node (lf 6641602578041397330052) (lf 6420241643651337650206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 138004682096652) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 134148203610124) (lf 7986798631) (lf 7986798631)) (node (lf 783715955829489692) (lf 9076861025044543668262) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 11208417415) (lf 1008905283517022260) (lf 1062958370958917700) (lf 11208417415)) (node (lf 1071961176664260750) (lf 11274879016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 936838887815544859) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 1153011674492731412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013723795) (lf 7822122127965194256400) (lf 9076861048134287851600) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 11677581358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163412) (lf 1098979471933243419) (lf 15034163412) (lf 15034163412)) (node (lf 3227943) (lf 891795194289618966) (lf 3227943) (lf 3227943))) (node (node (lf 103364630364308) (lf 774704902646890524) (lf 103364630364308) (lf 103364630364308)) (node (lf 12685058205) (lf 14227767368) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 1130538762238869612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178857) (lf 8781587017975575740452) (lf 3178857) (lf 3178857))) (node (node (lf 127005875364007) (lf 7896017198347805163550) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095364) (lf 891797947900542990) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638257833) (lf 1044943972181000204) (lf 15638257833) (lf 15638257833)) (node (lf 1008913529384468508) (lf 130849266237488) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 42333143965709) (lf 12885450816) (lf 1108004263508508740) (lf 42333143965709)) (node (lf 12282405043) (lf 810742495758942252) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 137999849750566) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675347548) (lf 1153022669609173012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 810733704834072708) (lf 7084333429808762830864) (lf 1153056759033544792) (lf 810733704834072708)) (node (lf 466997) (lf 1135006070465953844) (lf 466997) (lf 466997)) (node (lf 2056403) (lf 138004682096708) (lf 2056403) (lf 2056403)) (node (lf 3522875) (lf 9076770944255903072278) (lf 3522875) (lf 3522875))) (node (node (lf 6509813789) (lf 7527136358968959959068) (lf 6509813789) (lf 6509813789)) (node (lf 12819292319) (lf 117661971955796) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 747678904554258444) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1044926379994775590) (lf 3187075) (lf 3187075))) (node (node (lf 57728186064937) (lf 7822338308443889827870) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939107644646129676) (lf 1130493676355878932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 6051198666989325418510) (lf 16980484269) (lf 16980484269)) (node (lf 1008913529518686238) (lf 1044953867785797680) (lf 1008913529518686238) (lf 1008913529518686238)))))) (node (node (node (node (node (lf 90117) (lf 10603749406) (lf 140751984590896) (lf 90117)) (node (lf 15637749927) (lf 1008893184392675358) (lf 15637749927) (lf 15637749927)) (node (lf 129757137731789) (lf 1130504671472320532) (lf 129757137731789) (lf 129757137731789)) (node (lf 16040943791) (lf 6125057700878335901710) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017446539126980612) (lf 123156241842248) (lf 1108013059601662020) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 891803996086911014) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224719085) (lf 1071938082557165588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 954862087519248516) (lf 810727102596153360) (lf 1153056760107286632) (lf 954862087519248516)) (node (lf 101717107974313) (lf 8265096207105371308084) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 936857584546742342) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 9076861016248450646038) (lf 3547567) (lf 3547567))) (node (node (lf 6509813777) (lf 105563585773596) (lf 6509813777) (lf 6509813777)) (node (lf 141300197744825) (lf 138552827412566) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 1062930883167813644) (lf 1990819) (lf 1990819)) (node (lf 3441021) (lf 8707691956389057855526) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335443) (lf 107213927022636) (lf 1107986671322300472) (lf 1335443)) (node (lf 33538393350181) (lf 774711500119310376) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395977) (lf 137998776008726) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462165712) (lf 140747018207246) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 96217938911371) (lf 138551552344142) (lf 8781623065464292442182) (lf 96217938911371)) (node (lf 134702322458773) (lf 1008900880974069804) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 10402431024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 9076861015148939018260) (lf 3293443) (lf 3293443))) (node (node (lf 963870386419851410) (lf 117657408552976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 8265096208204882935862) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1044949473161969744) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 1062939679261065252) (lf 3490125) (lf 3490125))) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 42336097181701) (lf 16844881932) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 140748494503948) (lf 16443547813) (lf 16443547813)) (node (lf 918813493921603600) (lf 1153030367398641702) (lf 918813493921603600) (lf 918813493921603600)))) (node (node (node (lf 4764852231) (lf 107214061289518) (lf 1153049060304551992) (lf 4764852231)) (node (lf 61026184060943) (lf 7896026211044618059816) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 1135041811574325428) (lf 1153052356020912142) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5435957261) (lf 15033983072) (lf 8781623070961850581072) (lf 5435957261)) (node (lf 101717107957927) (lf 864786790799114286) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 17181138992) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 6789149499130388987926) (lf 3473693) (lf 3473693))) (node (node (lf 253979) (lf 6420223628153316507676) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 9298167925027583557696) (lf 8389140541) (lf 8389140541)) (node (lf 6510288977) (lf 1130533264412213352) (lf 6510288977) (lf 6510288977)) (node (lf 3391835) (lf 7674737337554715590692) (lf 3391835) (lf 3391835))) (node (node (lf 30239724216359) (lf 7895981169550786134046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 17181925388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1062950674377408524) (lf 15638257831) (lf 15638257831)) (node (lf 878307490923020316) (lf 936849882931986480) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 92368641507460) (lf 13087719478) (lf 972891874627551300) (lf 92368641507460)) (node (lf 35737416622121) (lf 9298113868637915480104) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704738771155) (lf 1044925283906158628) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986683961) (lf 891794094777827348) (lf 7986683961) (lf 7986683961))) (node (node (lf 3557007381) (lf 7526983229984559317008) (lf 8707908156658962727000) (lf 3557007381)) (node (lf 3825655861) (lf 138550143057966) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 108862053597252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211569) (lf 1107967979624628246) (lf 3211569) (lf 3211569))) (node (node (lf 2080563215) (lf 94568469331996) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 1008918473160114252) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 140754334695542) (lf 876647) (lf 876647)) (node (lf 3178861) (lf 8707836070477622345764) (lf 3178861) (lf 3178861))) (node (node (lf 8486322024707295297670) (lf 8264961087021922041886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1062963868517138444) (lf 16040960235) (lf 16040960235)) (node (lf 10469531676) (lf 1062958370958917680) (lf 10469531676) (lf 10469531676))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783718705078321192) (lf 140753058463792) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 116558836432926) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784527) (lf 1130512368053829652) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248936173) (lf 7305649321597894688782) (lf 17248936173) (lf 17248936173))) (node (node (lf 25840603766799) (lf 1597512) (lf 140753326932036) (lf 25840603766799)) (node (lf 64324987297813) (lf 7527136367765052981292) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1130522264866586662) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513899808129212) (lf 8560181044298291658772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838659591) (lf 819734301850910736) (lf 1153056760509939822) (lf 5838659591)) (node (lf 105565532897460) (lf 123157382692916) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 1044943975603830854) (lf 6241820749) (lf 6241820749)) (node (lf 3293509) (lf 7305658340891777351716) (lf 3293509) (lf 3293509))) (node (node (lf 794653) (lf 1008892084880998428) (lf 794653) (lf 794653)) (node (lf 1153027620231151800) (lf 85222083428364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 82467935666188) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 891803990382641190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 107213927071788) (lf 8560181064089500958776) (lf 1409392645)) (node (lf 59926403915789) (lf 7084333443002902364200) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396576851988690042896) (lf 891797948437413910) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577896691) (lf 1062927584633323534) (lf 16577896691) (lf 16577896691))) (node (node (lf 783705509597364358) (lf 1008922877850550356) (lf 8707908146763358076998) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 114359611818032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))) (node (node (lf 188437) (lf 6346391615862070296604) (lf 188437) (lf 188437)) (node (lf 2056383) (lf 105558351347776) (lf 2056383) (lf 2056383)) (node (lf 9298167940976408625308) (lf 1071971070926241872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3178833) (lf 140748494602276) (lf 3178833) (lf 3178833))) (node (node (lf 88255274378863047984037892) (lf 6420223629252828135454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 138002668584972) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 140748628738060) (lf 7986815079) (lf 7986815079)) (node (lf 10939924496) (lf 1153035864956862502) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 1171591) (lf 11677491246) (lf 9003083065844430651448) (lf 1171591)) (node (lf 96218744414351) (lf 7822284270745919422504) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1130504672546062372) (lf 16309182611) (lf 16309182611)) (node (lf 135805995245751) (lf 738671705970737172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13959831694) (lf 5829873768000938803216) (lf 8707908152260916215888) (lf 13959831694)) (node (lf 135802102669479) (lf 8265006131814288850990) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1130512370469748792) (lf 6510288969) (lf 6510288969)) (node (lf 3178789) (lf 1044917583901753366) (lf 3178789) (lf 3178789))) (node (node (lf 1269907) (lf 7527028272577902870556) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 13690830920) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 1130537662458789992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375457) (lf 8781541981979301953572) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120682653817520134) (lf 7084333437505344225310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 747682759824424974) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 118753161936908) (lf 16577781959) (lf 16577781959)) (node (lf 918820090991370268) (lf 1107986671322202160) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 11275468934) (lf 107215269249088) (lf 1098992666072973380) (lf 11275468934)) (node (lf 11215908654132681343016) (lf 783720897994670124) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704738771093) (lf 1071946881670430756) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862694456) (lf 140747420860436) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 99516339626131) (lf 6420241635954756255760) (lf 1153049062452035672) (lf 99516339626131)) (node (lf 3825655849) (lf 864790089333997620) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 138003205521476) (lf 2056413) (lf 2056413)) (node (lf 3424565) (lf 8707754997987748134934) (lf 3424565) (lf 3424565))) (node (node (lf 999886538786652302) (lf 810733699665920028) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 9298167931624653324364) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 78069889089548) (lf 1925349) (lf 1925349)) (node (lf 3211631) (lf 9003056033251550101540) (lf 3211631) (lf 3211631))) (node (node (lf 57727112241189) (lf 7822284265248361283614) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 1071941932995690510) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1062968266563715084) (lf 16040943787) (lf 16040943787)) (node (lf 878296495940796446) (lf 140750776483888) (lf 878296495940796446) (lf 878296495940796446))))) (node (node (node (node (lf 1335429) (lf 1134999476013858856) (lf 1108016358136594480) (lf 1335429)) (node (lf 11745468587) (lf 9298167906335885885470) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1062934734143586324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936145) (lf 8707601871202370748430) (lf 17248936145) (lf 17248936145))) (node (node (lf 81604190059559036492267526) (lf 954875284275494988) (lf 8560226107782356140102) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 105564659515436) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 1130533259983028262) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224555201) (lf 9002947938064399990804) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118208171532435) (lf 79170072281104) (lf 118208171532435) (lf 118208171532435)) (node (lf 499739) (lf 105565330604086) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 1071965573368102982) (lf 6241755165) (lf 6241755165)) (node (lf 3227975) (lf 9002758795676143108132) (lf 3227975) (lf 3227975))) (node (node (lf 532497) (lf 112160655638556) (lf 532497) (lf 532497)) (node (lf 565315) (lf 137999715434508) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 90163174998028) (lf 7852564549) (lf 7852564549)) (node (lf 878288798419763216) (lf 1062940778772856870) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 4630683653) (lf 1135001675037114412) (lf 8560226100085774745656) (lf 4630683653)) (node (lf 1062952877763674276) (lf 8264925063722461151272) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206733) (lf 1044920335768289302) (lf 15101206733) (lf 15101206733)) (node (lf 8389566549) (lf 8707754993589701623822) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 14227767363) (lf 1153049061244076102) (lf 1187857)) (node (lf 65424767508519) (lf 8264952088618760306734) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 127553751547952) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 729111) (lf 7526983236581629083676) (lf 729111) (lf 729111)) (node (lf 1400987) (lf 9298077853035035983936) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1107999867945271376) (lf 6510338079) (lf 6510338079)) (node (lf 3473749) (lf 8560118002699601379364) (lf 3473749) (lf 3473749))) (node (node (lf 99517145063557) (lf 756691604051656734) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 129752774836236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 114354578391052) (lf 7449927751) (lf 7449927751)) (node (lf 878294296783290396) (lf 1153040263003439142) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 10134610055) (lf 918833290969448500) (lf 936857579513495620) (lf 10134610055)) (node (lf 855780147877691534) (lf 918826688061177896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 891802896575283236) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928128694) (lf 7969732111551181389844) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5570207763) (lf 6641530507245635469328) (lf 1153049061915164752) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 954858784151945262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687700) (lf 1044936279022436408) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326245) (lf 7674674279463350894614) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 6420241642551826022428) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 963886874261880904) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 1130534364192292972) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162467) (lf 7969930278730879074340) (lf 3162467) (lf 3162467))) (node (node (lf 127005338443943) (lf 7084360459103108497438) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 1130504671069667342) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 17180426252) (lf 1908841) (lf 1908841)) (node (lf 954848888547205148) (lf 118753161936944) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 13624270987) (lf 1135012670153392192) (lf 1062968266563715140) (lf 13624270987)) (node (lf 11215908654132547092496) (lf 9297942734051098345516) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1098999269653364884) (lf 140748495478820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 8560117993903508357140) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670533) (lf 7527046280379342618640) (lf 1153052360986968152) (lf 117108525670533)) (node (lf 4362543157) (lf 105565196386356) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 129752774836292) (lf 2056415) (lf 2056415)) (node (lf 3359035) (lf 9002947939163911618582) (lf 3359035) (lf 3359035))) (node (node (lf 253981) (lf 98966515908636) (lf 253981) (lf 253981)) (node (lf 12953575599) (lf 14362001486) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1062927584632881164) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 828753594659766310) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061861) (lf 105563719991326) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947140) (lf 140754333843470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 1108015258624950284) (lf 15906726061) (lf 15906726061)) (node (lf 918841536971112478) (lf 1098992666072973360) (lf 918841536971112478) (lf 918841536971112478))))) (node (node (node (node (lf 1335431) (lf 810742501865848876) (lf 936849882932084792) (lf 1335431)) (node (lf 15772016811) (lf 6715389554328785485864) (lf 15772016811) (lf 15772016811)) (node (lf 44535523155985) (lf 140754333892628) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248886993) (lf 1153012773601722382) (lf 17248886993) (lf 17248886993))) (node (node (lf 96216999387275) (lf 1135019269370642508) (lf 9076734941847163109446) (lf 96216999387275)) (node (lf 103916265447573) (lf 918828887218683948) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 1130538757541249062) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 8707908119275567382548) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 112159850332176) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9298077847537477845046) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 140754334302278) (lf 16980386013) (lf 16980386013)) (node (lf 3457353) (lf 891802890870849572) (lf 3457353) (lf 3457353))) (node (node (lf 319523) (lf 8265096193911231774748) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 16844718092) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 936838887815544844) (lf 16443580645) (lf 16443580645)) (node (lf 783715955024183312) (lf 7969885243834116915238) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 11074183301) (lf 107214061240366) (lf 8560262128882793775160) (lf 11074183301)) (node (lf 129754989961380) (lf 7822230227550390878248) (lf 129754989961380) (lf 129754989961380)) (node (lf 123159329734800) (lf 1071941933532561430) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041812513980628) (lf 8781623034677966864398) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3288473615) (lf 14362894422) (lf 1153055658313941062) (lf 3288473615)) (node (lf 93694038668630720082395158) (lf 819750794927980590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729175) (lf 130852286480432) (lf 729175) (lf 729175)) (node (lf 3244303) (lf 8707601875600417259542) (lf 3244303) (lf 3244303))) (node (node (lf 729145) (lf 8264852999531353325596) (lf 729145) (lf 729145)) (node (lf 1548349) (lf 9298113881832055013440) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1130531064315183192) (lf 15101321431) (lf 15101321431)) (node (lf 3424599) (lf 972867685371641892) (lf 3424599) (lf 3424599))) (node (node (lf 8412490009117514285188) (lf 6641602572536254922782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121538) (lf 134150821412876) (lf 126458200121538) (lf 126458200121538)) (node (lf 6912794663) (lf 17180262412) (lf 6912794663) (lf 6912794663)) (node (lf 878297595318222876) (lf 1153052357631524902) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 13355901063) (lf 1135006073083625524) (lf 1071965570347876420) (lf 13355901063)) (node (lf 1071961176664227982) (lf 8265060171711282511912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 936838892849070116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913385) (lf 747678905225494548) (lf 7986913385) (lf 7986913385))) (node (node (lf 14161207443) (lf 8264843985735028801552) (lf 1153051260938453072) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8265096203806836424750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1130537659237564472) (lf 761939) (lf 761939)) (node (lf 3309863) (lf 936831191234412566) (lf 3309863) (lf 3309863))) (node (node (lf 120956816408724) (lf 7527046286976412385308) (lf 120956816408724) (lf 120956816408724)) (node (lf 16980091061) (lf 1008923970718318664) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 140754334613612) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211625) (lf 9002947946860493013028) (lf 3211625) (lf 3211625))) (node (node (lf 6715398561535624495238) (lf 8264952079822667284510) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1130512367651176462) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 1062958370958917644) (lf 15638241449) (lf 15638241449)) (node (lf 1134996726765027356) (lf 17180426288) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 42334217707533) (lf 13087801408) (lf 140751984590916) (lf 42334217707533)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 828753601303609382) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 891794094777991188) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 954848892909928580) (lf 783705504831881232) (lf 8781713156148537688168) (lf 954848892909928580)) (node (lf 4362543145) (lf 12080185396) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 138005084799044) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 864776895597117468) (lf 253969) (lf 253969)) (node (lf 12819226783) (lf 9298167936022699835476) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 81368424022028) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1107976775717486630) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335525) (lf 7896125284738862252062) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472298815690) (lf 747682760227078164) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906480301) (lf 6051207674188580175886) (lf 15906480301) (lf 15906480301)) (node (lf 1134996726899245086) (lf 1062968266563715120) (lf 1134996726899245086) (lf 1134996726899245086)))))) (node (node (node (node (node (lf 155653) (lf 13087522846) (lf 1062977062656868400) (lf 155653)) (node (lf 12416524453) (lf 1134993975838097438) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 85222083821588) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 738668407435853838) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098442) (lf 138551552344136) (lf 140753058463812) (lf 81000834017453136398098442)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1130512369261789222) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719069) (lf 1098959680724041748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 7822230214356251344912) (lf 9076870070726705397868) (lf 1237015)) (node (lf 106115288719529) (lf 116560312827956) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 1130517868967493702) (lf 6510321749) (lf 6510321749)) (node (lf 3178821) (lf 1153056754604359702) (lf 3178821) (lf 3178821))) (node (node (lf 6510092319) (lf 918820090991411228) (lf 6510092319) (lf 6510092319)) (node (lf 141300197728441) (lf 138553498501216) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 1098959680723648524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473789) (lf 9002839861568947552294) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597587) (lf 918828892922937388) (lf 140749836943416) (lf 1597587)) (node (lf 26941055082509) (lf 8264916056523206393896) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388905489) (lf 828744803063103510) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753327947984) (lf 891790796243107854) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 96217938911367) (lf 639043) (lf 9002983994349209714758) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 11543363628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 16844881968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 1153051256911921172) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 123154966773776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 8265105215404137693238) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130531063778312272) (lf 16980353229) (lf 16980353229)) (node (lf 3359055) (lf 1071946878650023972) (lf 3359055) (lf 3359055))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 108862053597196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008067021611172) (lf 91262686642188) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 918841536031588368) (lf 7969930279830390702118) (lf 918841536031588368) (lf 918841536031588368)))) (node (node (node (lf 2617434119) (lf 954870335063883822) (lf 9003074058645175894072) (lf 2617434119)) (node (lf 25841409253391) (lf 8264961092519480180776) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1153056754067488782) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 16912769148) (lf 9002983999846767853648) (lf 44533509398541)) (node (lf 101717107957911) (lf 7527136368864564609070) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 17181925424) (lf 5973385289) (lf 5973385289)) (node (lf 3490077) (lf 8560036930209727168534) (lf 3490077) (lf 3490077))) (node (node (lf 221195) (lf 6641584557038233780252) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 123158187999296) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1071984265065775208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440987) (lf 7969885242734605287460) (lf 3440987) (lf 3440987))) (node (node (lf 88858040197222780681601030) (lf 8264916051025648255006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 698140415144149006) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 140749836845068) (lf 16577847527) (lf 16577847527)) (node (lf 89620667236380) (lf 1044936275599491120) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 9664774276) (lf 107215269199936) (lf 1044949469739221060) (lf 9664774276)) (node (lf 35737416605737) (lf 117659019165736) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 1130531060825522212) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852597337) (lf 936830091722620948) (lf 7852597337) (lf 7852597337))) (node (node (lf 5704491029) (lf 86871082516496) (lf 8781695132953935151192) (lf 5704491029)) (node (lf 35737953558569) (lf 7084369478396991160372) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 138001997414468) (lf 1827037) (lf 1827037)) (node (lf 3244337) (lf 140747555242006) (lf 3244337) (lf 3244337))) (node (node (lf 86441664369572064459407374) (lf 783712101901647900) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 13690847308) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 738668406630367244) (lf 843843) (lf 843843)) (node (lf 3195245) (lf 9002983975657512042532) (lf 3195245) (lf 3195245))) (node (node (lf 1384489) (lf 100066161770526) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1062927584632987662) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 1098992666072973324) (lf 15906726091) (lf 15906726091)) (node (lf 13087506460) (lf 1071965570347876400) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 1106053) (lf 878297596123529256) (lf 1099008059235991600) (lf 1106053)) (node (lf 1044936279962468516) (lf 8265105202209998159902) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806735) (lf 936833944576983060) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960209) (lf 7674584203072756809742) (lf 16040960209) (lf 16040960209))) (node (node (lf 43432789811215) (lf 112155421147203) (lf 140753863868484) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 864785691690139692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415315) (lf 1044926383417786406) (lf 135804250415315) (lf 135804250415315)) (node (lf 9335178535360133824700) (lf 8707754996888236507156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838921751) (lf 864770298124697616) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857256) (lf 138550545711156) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369941) (lf 1130531063107223622) (lf 8389369941) (lf 8389369941)) (node (lf 3342661) (lf 7674593222366639472676) (lf 3342661) (lf 3342661))) (node (node (lf 4362313745) (lf 10469572636) (lf 4362313745) (lf 4362313745)) (node (lf 140750441922748) (lf 137998641561612) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 891795194289242124) (lf 7047258149) (lf 7047258149)) (node (lf 734172510832263184) (lf 936839987327434790) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 2483134469) (lf 954870334929666092) (lf 8707755016679445807160) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 783718698971414568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632502292496) (lf 1130512368188047382) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577880275) (lf 140747018371086) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908618) (lf 1135023665269669972) (lf 8781695123058330501190) (lf 783713206245908618)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 138002668585008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 738672805482364950) (lf 3547567) (lf 3547567))) (node (node (lf 3825393685) (lf 6420178592157042720796) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 12885491776) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1130534362313244752) (lf 1826911) (lf 1826911)) (node (lf 3244369) (lf 7305739405685070168100) (lf 3244369) (lf 3244369))) (node (node (lf 88255274414891845003001860) (lf 6715371534432717832222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 118757658394636) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 101158828245004) (lf 7047274567) (lf 7047274567)) (node (lf 9664225296) (lf 8560262118987189125158) (lf 9664225296) (lf 9664225296)))) (node (node (node (lf 1237127) (lf 864790095440904244) (lf 1153052358839484472) (lf 1237127)) (node (lf 131403384971407) (lf 8265006128515753967656) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 90170355908644) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 6789140490831622602772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1204243) (lf 6198808649475800924176) (lf 8781695128555888640080) (lf 1204243)) (node (lf 135802102669463) (lf 105564793733166) (lf 135802102669463) (lf 135802102669463)) (node (lf 794713) (lf 936849887965347896) (lf 794713) (lf 794713)) (node (lf 3195173) (lf 1071939182068629526) (lf 3195173) (lf 3195173))) (node (node (lf 1269899) (lf 7822176177757792567324) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 117653516173384) (lf 8389107741) (lf 8389107741)) (node (lf 123709890961617) (lf 1130538761970434152) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408225) (lf 9002902910864219226148) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120685952352403462) (lf 783713201815928862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1130494775464869902) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 127550328700940) (lf 16577781927) (lf 16577781927)) (node (lf 918841536836894748) (lf 140749836845104) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 11275468932) (lf 954870336271843392) (lf 1107999865461932100) (lf 11275468932)) (node (lf 11215841098488869093392) (lf 7527055302971760164908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269854716114) (lf 1130534359360454692) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1693417238545760312) (lf 828743699860488212) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117108525670547) (lf 6641602564839673528336) (lf 9076861052532334362712) (lf 117108525670547)) (node (lf 3825655849) (lf 7822284277342989189172) (lf 3825655849) (lf 3825655849)) (node (lf 1810587) (lf 127550328700955) (lf 1810587) (lf 1810587)) (node (lf 3522869) (lf 9076689879462610255894) (lf 3522869) (lf 3522869))) (node (node (lf 999903581552459926) (lf 7822230220953321111580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 123158993305676) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 891790796242665484) (lf 1990885) (lf 1990885)) (node (lf 3244399) (lf 1153049058962374692) (lf 3244399) (lf 3244399))) (node (node (lf 31339370061863) (lf 7896071241543333707806) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388872717) (lf 1130534357884059662) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1108004263508508684) (lf 1941613) (lf 1941613)) (node (lf 810737553727979550) (lf 972891874627551280) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 140753461166128) (lf 1597573)) (node (lf 11611234443) (lf 123155906297886) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 1071941933398343700) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 8781388847497343172622) (lf 17248919785) (lf 17248919785))) (node (node (lf 81605370723237347941498886) (lf 1008918477656555596) (lf 8707800060372300988486) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 918828887084433452) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1071947981182058534) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248821441) (lf 1153035863748902932) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782145171) (lf 954842291477479440) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 100060793208886) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1130534361642156102) (lf 8389369885) (lf 8389369885)) (node (lf 3293511) (lf 1153012775078117412) (lf 3293511) (lf 3293511))) (node (node (lf 794641) (lf 963856087936253980) (lf 794641) (lf 794641)) (node (lf 581699) (lf 91269867290636) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 828752495148040204) (lf 7852564517) (lf 7852564517)) (node (lf 756694357259911184) (lf 1098969576328691750) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 8707800052675719594040) (lf 4630814725)) (node (lf 129753983303844) (lf 6715425583125804515368) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556881) (lf 1130531059885998102) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 1153030365788028942) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 14228676692) (lf 9076861042636729712710) (lf 1140973581)) (node (lf 65424767508503) (lf 98967723868206) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 138004279394352) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 7674584207470803320854) (lf 3293453) (lf 3293453))) (node (node (lf 5973155863) (lf 711654508266242076) (lf 5973155863) (lf 5973155863)) (node (lf 2056363) (lf 112163071557696) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1130538760359821392) (lf 6376054863) (lf 6376054863)) (node (lf 3539285) (lf 8707691955289546227748) (lf 3539285) (lf 3539285))) (node (node (lf 125906229469349) (lf 8264898036627138740254) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 138004547862540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 118753161773068) (lf 7449927719) (lf 7449927719)) (node (lf 774708756574732316) (lf 8707908129171172032550) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 11208351879) (lf 98966985883700) (lf 972886377069330500) (lf 11208351879)) (node (lf 1071961176664260774) (lf 92364211814440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 891802894427799588) (lf 51132995510293) (lf 51132995510293)) (node (lf 1112522164304265398) (lf 8707601874500905631764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659219) (lf 7084252365015470014480) (lf 8781713142954398154832) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 963865983540903982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376788) (lf 1130531062167699512) (lf 14564376788) (lf 14564376788)) (node (lf 3162407) (lf 9076626829067826954262) (lf 3162407) (lf 3162407))) (node (node (lf 51129237020685) (lf 6641602571436743295004) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 1008922871206674504) (lf 16980123837) (lf 16980123837)) (node (lf 9445746397716005191888) (lf 1130537662727225452) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195235) (lf 8560226089090658467876) (lf 3195235) (lf 3195235))) (node (node (lf 100616656707719) (lf 810734799580200990) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745221) (lf 85221681168398) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 936857579513495564) (lf 7047028777) (lf 7047028777)) (node (lf 954870333855924252) (lf 127550328700976) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 909820593553129611) (lf 1135014321366990912) (lf 1071975465952673860) (lf 909820593553129611)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716052) (lf 140754334023716) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2056427) (lf 8707691946493453205524) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 774698305979777040) (lf 9076897081329353392216) (lf 117110136348821)) (node (lf 3825639465) (lf 98961281581108) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 138004547862596) (lf 1826971) (lf 1826971)) (node (lf 3440955) (lf 9076734915458884042774) (lf 3440955) (lf 3440955))) (node (node (lf 2080612369) (lf 100066027552796) (lf 2080612369) (lf 2080612369)) (node (lf 12953575583) (lf 15033172046) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1071934784021839884) (lf 1990887) (lf 1990887)) (node (lf 3424633) (lf 936839987327270950) (lf 3424633) (lf 3424633))) (node (node (lf 57727649128485) (lf 86866653675550) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 698140415546802196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 140753326931980) (lf 15906676909) (lf 15906676909)) (node (lf 107212987547678) (lf 1107999865461932080) (lf 107212987547678) (lf 107212987547678))))) (node (node (node (node (lf 1597575) (lf 819749701120606252) (lf 972878680487919672) (lf 1597575)) (node (lf 8633859947400709554314) (lf 7084324435803647606824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 738675561106538518) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753462198504) (lf 936826793187737614) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 87420906365063) (lf 13691543628) (lf 1153035867104346182) (lf 87420906365063)) (node (lf 101716973625493) (lf 7822338316140471222316) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 140754334040102) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 9003056024455457079316) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 9664315408) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 112162400469046) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 972891879123910736) (lf 15101304989) (lf 15101304989)) (node (lf 3391821) (lf 936838887815643172) (lf 3391821) (lf 3391821))) (node (node (lf 1351843) (lf 9298113862040845713436) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 101165472088076) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 972867685371379724) (lf 15638241445) (lf 15638241445)) (node (lf 878297594512916496) (lf 8560181054193896308774) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1105927) (lf 918829992434565166) (lf 9076770962947600744504) (lf 1105927)) (node (lf 1433647) (lf 8264952085320225423400) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 9076770939857856561166) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5435957263) (lf 1135030262339436640) (lf 1153056757825585222) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 7896026214343152943150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 138004682096688) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 9002749780780306956310) (lf 3293455) (lf 3293455))) (node (node (lf 1261056277933637652) (lf 9297870667660967264284) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362575925) (lf 116561118134336) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1130538760896692312) (lf 15101321375) (lf 15101321375)) (node (lf 3473751) (lf 1044925280483311652) (lf 3473751) (lf 3473751))) (node (node (lf 8412526037914533249156) (lf 7084324430306089467934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117661100425350) (lf 138005084798988) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040927463) (lf 101159633616908) (lf 16040927463) (lf 16040927463)) (node (lf 810737553593761820) (lf 1153055656166457382) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 1098987168514752580) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1008898681950814248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 936838890701586468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913337) (lf 6789149498030877360148) (lf 7986913337) (lf 7986913337))) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 1153052360450097232) (lf 7748434236364146507923)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1130538758749208632) (lf 761883) (lf 761883)) (node (lf 3326247) (lf 1044917583901917206) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873428) (lf 7895981168451274506268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 14362001480) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1130538762373087342) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3228009) (lf 9076734923155465437220) (lf 3228009) (lf 3228009))) (node (node (lf 8486322024707362447522) (lf 9297969747952281223198) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5302231115) (lf 936833944174329870) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542568) (lf 140750776483852) (lf 128108541542568) (lf 128108541542568)) (node (lf 1134992876326379548) (lf 936857579513495600) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 42334217805837) (lf 112155286896707) (lf 1062977062656868420) (lf 42334217805837)) (node (lf 12282388627) (lf 810742496161595436) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1130504672680280102) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050675216444) (lf 936830091722784788) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 954862087519248530) (lf 7527055287578597376016) (lf 9003074085033454960744) (lf 954862087519248530)) (node (lf 532537) (lf 8265060178308352278580) (lf 532537) (lf 532537)) (node (lf 2056395) (lf 138005219033156) (lf 2056395) (lf 2056395)) (node (lf 3375425) (lf 8781695096670051434518) (lf 3375425) (lf 3375425))) (node (node (lf 532511) (lf 7822284264148849655836) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 891794094777597964) (lf 1925315) (lf 1925315)) (node (lf 3375485) (lf 140748628820006) (lf 3375485) (lf 3375485))) (node (node (lf 11342766245) (lf 8265060166213724373022) (lf 11342766245) (lf 11342766245)) (node (lf 120960239378634) (lf 1130494775867523092) (lf 120960239378634) (lf 120960239378634)) (node (lf 9298226494919463764140) (lf 6124994650483552600078) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 1134993975838007326) (lf 1071975465952673840) (lf 1134993975838007326) (lf 1134993975838007326)))))) (node (node (node (node (node (lf 90119) (lf 774711505823563816) (lf 1099005860212703280) (lf 90119)) (node (lf 128105521160357) (lf 10603839518) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806791) (lf 137998641954836) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 6789140487533087719438) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81000834017453136398098436) (lf 1335368) (lf 1099008059235991620) (lf 81000834017453136398098436)) (node (lf 64325255864357) (lf 7527091331768779194412) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 936839992360697894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104127525053) (lf 140747421024276) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3691241495) (lf 9297969740255699828752) (lf 9076897092324469669996) (lf 3691241495)) (node (lf 106115288703145) (lf 117659824472116) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 972886381565771846) (lf 6510321741) (lf 6510321741)) (node (lf 3195205) (lf 747687701318516772) (lf 3195205) (lf 3195205))) (node (node (lf 237585) (lf 85767142047772) (lf 237585) (lf 237585)) (node (lf 106115624304824) (lf 129752774959212) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 140747420631052) (lf 1876069) (lf 1876069)) (node (lf 3506557) (lf 9076626837863919976486) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7158066364012550996100) (lf 918841537910636588) (lf 7674737348549831868472) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 94569274638376) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395921) (lf 85222218039318) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 972855590743736334) (lf 1990771) (lf 1990771))) (node (node (lf 6420178585566483398790) (lf 1597518) (lf 9076770970644182138950) (lf 6420178585566483398790)) (node (lf 9002857885867424759972) (lf 8265096202707324796972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 108862053597232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 1153052356423565332) (lf 3449251) (lf 3449251))) (node (node (lf 963870386419851398) (lf 138548129792016) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1062963871671484496) (lf 14832738461) (lf 14832738461)) (node (lf 3408207) (lf 1098968476816900132) (lf 3408207) (lf 3408207))) (node (node (lf 29140078370853) (lf 138548935098396) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 138001997414412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 891803990382395404) (lf 1892455) (lf 1892455)) (node (lf 107212048023568) (lf 8560226090190170095654) (lf 107212048023568) (lf 107212048023568)))) (node (node (node (lf 4764917767) (lf 1135014320159031342) (lf 9076861034940148318264) (lf 4764917767)) (node (lf 34637770711055) (lf 100066832859176) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309215443) (lf 90170355744804) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 8559964871516177481748) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 16912449603) (lf 9076770976141740277840) (lf 5436219409)) (node (lf 105015777091751) (lf 864786791201767470) (lf 105015777091751) (lf 105015777091751)) (node (lf 729173) (lf 101165472186424) (lf 729173) (lf 729173)) (node (lf 3359007) (lf 8781397859094644441110) (lf 3359007) (lf 3359007))) (node (node (lf 1286299) (lf 7084306414808068325404) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 138551351017536) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 1130534363923857512) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490139) (lf 8560181053094384680996) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952419553314) (lf 9297933719155262193694) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964805) (lf 738675560569667598) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 108856349327372) (lf 16040911047) (lf 16040911047)) (node (lf 85766739353628) (lf 1062950674377408560) (lf 85766739353628) (lf 85766739353628)))) (node (node (node (lf 92368641507460) (lf 918839888039215168) (lf 1062963868517138500) (lf 92368641507460)) (node (lf 35737416605713) (lf 123156577386536) (lf 35737416605713) (lf 35737416605713)) (node (lf 134705007239381) (lf 1062939682415673380) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852597305) (lf 1044916484390125588) (lf 7852597305) (lf 7852597305))) (node (node (lf 5704687637) (lf 6715371526736136437776) (lf 9003056061838852423768) (lf 5704687637)) (node (lf 4362543159) (lf 819754093060210740) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 114359611818052) (lf 1810643) (lf 1810643)) (node (lf 3309873) (lf 7674737329858134196246) (lf 3309873) (lf 3309873))) (node (node (lf 105014031999119) (lf 8264925057125391384604) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 747675606019325964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244397) (lf 1153040262869221412) (lf 3244397) (lf 3244397))) (node (node (lf 26940786663461) (lf 7527136360068471586846) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 1062934733740933134) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 140751447654412) (lf 15906726059) (lf 15906726059)) (node (lf 878294296917508126) (lf 1098987168514752560) (lf 878294296917508126) (lf 878294296917508126))))) (node (node (node (node (lf 1138821) (lf 810740302842593320) (lf 1108015258624950320) (lf 1138821)) (node (lf 1400875) (lf 9298122870339612098590) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1044920335634071572) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936169) (lf 7969732108252646506510) (lf 17248936169) (lf 17248936169))) (node (node (lf 43433863553039) (lf 112163272900684) (lf 140753998102596) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 7896071249239915102252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1130531060959739942) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050849) (lf 1153030366190682132) (lf 17249050849) (lf 17249050849))) (node (node (lf 47832447049751) (lf 105562780467216) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897448) (lf 864791188845625398) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241820701) (lf 1062958374113345606) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 7969741127546529169444) (lf 3162439) (lf 3162439))) (node (node (lf 6509797393) (lf 7822338307344378200092) (lf 6509797393) (lf 6509797393)) (node (lf 140750441922744) (lf 85222217662476) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 936831191234035724) (lf 7315693637) (lf 7315693637)) (node (lf 702640711203520528) (lf 972868784883269670) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 4630618117) (lf 1008900885470511148) (lf 1153030368606601272) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 7527055300772736909352) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396644407632502259728) (lf 1130517865746268182) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056519836713138) (lf 7969885230639977381902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908614) (lf 1135023667417153620) (lf 9003056051943247773766) (lf 783713206245908614)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 118757658394672) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 6789140491931134230550) (lf 3178765) (lf 3178765))) (node (node (lf 5972877333) (lf 6641539521041959993372) (lf 5972877333) (lf 5972877333)) (node (lf 1466523) (lf 7822338327135587500096) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1098992668690514000) (lf 6510338135) (lf 6510338135)) (node (lf 3391829) (lf 7674674287159932289060) (lf 3391829) (lf 3391829))) (node (node (lf 88255274414894044026257412) (lf 7084306415907579953182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 127553751547916) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274535) (lf 4563795980) (lf 7047274535) (lf 7047274535)) (node (lf 13087408144) (lf 8781623047872106397734) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 1368199) (lf 878307492533633076) (lf 1153055657374416952) (lf 1368199)) (node (lf 105015105872015) (lf 9298023796645367906344) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 137999715696676) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259798) (lf 7305649324896429572116) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1543675923) (lf 6346382602065745772560) (lf 9003056057440805912656) (lf 1543675923)) (node (lf 135801968320663) (lf 11677532206) (lf 135801968320663) (lf 135801968320663)) (node (lf 729161) (lf 1130517868027969592) (lf 729161) (lf 729161)) (node (lf 3227941) (lf 1107967979624464406) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 8264898035527627112476) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 123151745400904) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 140754334580840) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490145) (lf 9076689887159191650340) (lf 3490145) (lf 3490145))) (node (node (lf 100617059377319) (lf 8264925058224903012382) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 85221681004558) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 129749620391948) (lf 15503777959) (lf 15503777959)) (node (lf 85767142006812) (lf 108856349327408) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 1006739467) (lf 1008911880586788928) (lf 140751447654468) (lf 1006739467)) (node (lf 11215908654132681342992) (lf 783720898397323308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217428) (lf 1130537657895387172) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1024123) (lf 7305739396888977145876) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 7084324422609508073488) (lf 1153051261475323992) (lf 117110136283283)) (node (lf 466999) (lf 8265006135112823734324) (lf 466999) (lf 466999)) (node (lf 1827027) (lf 127553751547972) (lf 1827027) (lf 1827027)) (node (lf 3359031) (lf 1153030366324899862) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459918) (lf 8264952078723155656732) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 138552156323916) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 936826793187459084) (lf 1876163) (lf 1876163)) (node (lf 3342703) (lf 9076861023945032040484) (lf 3342703) (lf 3342703))) (node (node (lf 57727649128487) (lf 8265006123018195828766) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 1130538755930636302) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1062977062656868364) (lf 68726792233005) (lf 68726792233005)) (node (lf 878307491057238046) (lf 1044949469739221040) (lf 878307491057238046) (lf 878307491057238046))))) (node (node (node (node (lf 1138823) (lf 783720904101576748) (lf 140753863868464) (lf 1138823)) (node (lf 15772000427) (lf 138549069316126) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 1130537656821645332) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709713) (lf 9076536752677232869390) (lf 15906709713) (lf 15906709713))) (node (node (lf 81605370723245044590043142) (lf 1008918479804039244) (lf 8781587036667273412678) (lf 81605370723245044590043142)) (node (lf 134702591025331) (lf 94563235069996) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 1130534359494672422) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304157438144) (lf 8560262109091584475156) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 100615985488007) (lf 963849490866438160) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 12214403126) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1130537660177088582) (lf 15101305045) (lf 15101305045)) (node (lf 3342663) (lf 828752495148138532) (lf 3342663) (lf 3342663))) (node (node (lf 794689) (lf 1134992876326469660) (lf 794689) (lf 794689)) (node (lf 614467) (lf 137999849668620) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 90164517175308) (lf 6778560549) (lf 6778560549)) (node (lf 774708755769425936) (lf 140748628983846) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 1220741) (lf 11543273516) (lf 9002947957855609290808) (lf 1220741)) (node (lf 129754989961386) (lf 7084360464600666636328) (lf 129754989961386) (lf 129754989961386)) (node (lf 14027432081) (lf 1062934734277804054) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 7969930266636251168782) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175854093) (lf 1008923977362178134) (lf 1153051260267364422) (lf 26939175854093)) (node (lf 65424633258023) (lf 7084369475098456277038) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 129752774836272) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 7969732112650693017622) (lf 3162383) (lf 3162383))) (node (node (lf 466965) (lf 7822131141761518780444) (lf 466965) (lf 466965)) (node (lf 2056347) (lf 12885540928) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 140751448268880) (lf 6376054815) (lf 6376054815)) (node (lf 3359063) (lf 891802890871013412) (lf 3359063) (lf 3359063))) (node (node (lf 99517413499013) (lf 9297915704756752678942) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 130852286480396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 127550328537100) (lf 7986798663) (lf 7986798663)) (node (lf 878296495806578716) (lf 1153049059096592422) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 13355835527) (lf 954862087988478004) (lf 1044943972181000260) (lf 13355835527)) (node (lf 1071952929991475342) (lf 963862685005971496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 1130512369127571492) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 9002749779680795328532) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14161191059) (lf 702640711539064848) (lf 9003074071839315427408) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1008901980485697582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034163414) (lf 1130534360702631992) (lf 15034163414) (lf 15034163414)) (node (lf 3211559) (lf 1153022669743390742) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663780156267462668) (lf 7084324429206577840156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1135023662652096584) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764496) (lf 1108015261108060268) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309923) (lf 8707800041680603316260) (lf 3309923) (lf 3309923))) (node (node (lf 100617059360903) (lf 7822230222052832739358) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 137998239301646) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282128667113555558440) (lf 972886377069330444) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 1008895937198424092) (lf 129749620391984) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 24740957921293) (lf 12886237248) (lf 1098997064119550020) (lf 24740957921293)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 91269867372582) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283269) (lf 94567664025616) (lf 1153055659521900632) (lf 117110136283269)) (node (lf 3825639465) (lf 954862082686779444) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 130852286480452) (lf 1728715) (lf 1728715)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491))) (node (node (lf 4362330141) (lf 864776895194464284) (lf 4362330141) (lf 4362330141)) (node (lf 12819292335) (lf 16912449614) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 140747017928716) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 972868784883105830) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999397) (lf 10603790366) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 738675560972320788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 140753863868428) (lf 16980484301) (lf 16980484301)) (node (lf 954870333990141982) (lf 140751447654448) (lf 954870333990141982) (lf 954870333990141982))))) (node (node (node (node (lf 1204363) (lf 864785697394393132) (lf 1044936275599589432) (lf 1204363)) (node (lf 1417261) (lf 774711499716657192) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 747682760361295894) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857723298000) (lf 972855590743572494) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 96216999387271) (lf 13690830915) (lf 8560262136579375169606) (lf 96216999387271)) (node (lf 134702591025317) (lf 9298077842039919706156) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 101165472088112) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 1153049057888632852) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 9298113855443775946768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 1008906378532208694) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1130522267685158992) (lf 14832804045) (lf 14832804045)) (node (lf 3440973) (lf 972867685371478052) (lf 3440973) (lf 3440973))) (node (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 138001057775628) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1044925280483049484) (lf 16443613413) (lf 16443613413)) (node (lf 810737552788455440) (lf 8707755006783841157158) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 1543626759) (lf 918841538044854318) (lf 1153040264211398712) (lf 1543626759)) (node (lf 26941189316623) (lf 9297969753449839362088) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 1098963531296833558) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 8707908115977032499214) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44533509398543) (lf 1135030264486920288) (lf 8560262142076933308496) (lf 44533509398543)) (node (lf 93696104703966975552176150) (lf 8264961095818015064110) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 138005084799024) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 1153011674626949142) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 86871887822876) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 8265105220901695832128) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 140754334449752) (lf 14967038111) (lf 14967038111)) (node (lf 3490135) (lf 1062939679261229092) (lf 3490135) (lf 3490135))) (node (node (lf 8412526040113556504708) (lf 7527046288075924013086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 135250333057036) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577798375) (lf 936849882931986444) (lf 16577798375) (lf 16577798375)) (node (lf 878300893853155356) (lf 1153056755678101542) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 11342585991) (lf 12080144436) (lf 1107994367903711300) (lf 11342585991)) (node (lf 26941189365801) (lf 11274928168) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974708232082422267924) (lf 1130517866685792292) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986815065) (lf 7969741118750436147220) (lf 7986815065) (lf 7986815065))) (node (node (lf 1220629) (lf 6346391609265000529936) (lf 1153055658985029712) (lf 1220629)) (node (lf 35737953558581) (lf 9298167915131978907694) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 140749837656120) (lf 778323) (lf 778323)) (node (lf 3457325) (lf 1062931982679834646) (lf 3457325) (lf 3457325))) (node (node (lf 120958896808090) (lf 8264916049926136627228) (lf 120958896808090) (lf 120958896808090)) (node (lf 16980091053) (lf 15033172040) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214430691536) (lf 140754334629998) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309929) (lf 1153035864822644772) (lf 3309929) (lf 3309929))) (node (node (lf 8486285992611741450374) (lf 98966650126366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1130517865209397262) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 972891874627551244) (lf 1925227) (lf 1925227)) (node (lf 1135014318951071772) (lf 972886377069330480) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 80999653353768227677749252) (lf 112163272884296) (lf 1071984262045827140) (lf 80999653353768227677749252)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 91269867536422) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050138345532) (lf 1044916484390289428) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 954862087049461892) (lf 783705505234534416) (lf 9076861061328427384936) (lf 954862087049461892)) (node (lf 466985) (lf 112162266251316) (lf 466985) (lf 466985)) (node (lf 1663131) (lf 17181139012) (lf 1663131) (lf 1663131)) (node (lf 3408193) (lf 9003056025554968707094) (lf 3408193) (lf 3408193))) (node (node (lf 794655) (lf 7896071240443822080028) (lf 794655) (lf 794655)) (node (lf 4362543153) (lf 138552693194836) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 936830091722391564) (lf 1925283) (lf 1925283)) (node (lf 3391869) (lf 7969822193439333613606) (lf 3391869) (lf 3391869))) (node (node (lf 12416524455) (lf 112160789856286) (lf 12416524455) (lf 12416524455)) (node (lf 129756332400842) (lf 85222083657748) (lf 129756332400842) (lf 129756332400842)) (node (lf 1957999) (lf 675618012652552206) (lf 1957999) (lf 1957999)) (node (lf 1135014319085289502) (lf 1098997064119550000) (lf 1135014319085289502) (lf 1135014319085289502)))))))
set_option maxRecDepth 524288 in
private def p27355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc4929c6091ead492e0348037026e3942485c2031e1a07947978c5b1216018409892531d6a04dc09d8e511ea6488c06a84d90d16147488d490b80ca0bbc17e82f9006e492c4855253809204c475a8d9b026e04ec7288f5301aa494c913d21b0b720abc9138f5ca4a716ec02483950dae1b743bd86fb0e0e1c5c1da847709aa48640178f38a4a3470404a91ef0e25493e291815aa49b19747ad524b9206243413c834f054949261968252a48f072413891b3a3661b52922c31f04a5490e2ee92418ada193a91fc37105a20c741c3523d8562072a91dc40f0c01488e23592231e710a6e14d8310a47312641668122a46f0a842358640852b0a6c14a83388b73066c2dc52358bc217c2919c0b3015548c62e09178a45f15dc2bc8026a45b0b1419c522b847a02aa914c395057247dc90d9205a40a1c52913c4990249489622b8f5aa43f487c7ab52238b263d6a8e3c19f03c116e62dc91c6a4430b2c0f046838c561a0c31d521f8c2a3d7a90ec19b0b720ae40e5521b833616ec0e5518f8b86463a90cc44d074e3ce2905d20b0769485e16792158932194a909cf592423183c7af520f847a02c2906c715240a072223cc3950b6e11e41da520b88ee194a904c73f0e21481e23582a101fd48163a486daa407171432c84938af6181a247c493091e1402900d19f0eb147fe12081c8895715ec31d44518726164c22883a6895312a427784aaa3fb01748b551fb88a60e9a8fcc2b923d147de2db848507690b66026806885af0b5c19282d8a3eb166c2ee5191833246428f4c19b23d147ce0cd823f0392024c8f8c6d923df1dcc35d51ed8022003408f51eb801a04828f4c5af008a072a1ddc39b0775479e105806a855b015c1df42a9855a0c7415451e58a2e14ec2ab473780ba1cda19ec4950775049e0938af1069629da093c343067a0cfc5414123824e0064091464381aa03e231fc6430ada18fa8f1c01f22354786347855aa3bf1e1436fc7710dbd2cee31a8637167505be190831b0a7a05ba0f1c37906f6078a8e7c37705a1473606a812083570664016822b0355387606a80fe9adf47348e78d6f0182387232bc6710d2d194e32985750cad47760c381951349449e0a491270a01476e0cf91d98b9a078a8ebc37322c11c0e0c389828abf06540c98b448abb157c272855c8df30c6438186f8a3ab194432782cf0949474e29e8556a3a3064c0bd81871261473e05d80b51b65110e221862ea39b02f406180c71ad1472e0d08215004d472688880f8a38f0acc0e551c586e60e1a8e1c5bb23830e541d951bf872a01241da51bd833e17242c251bb819601aa8dcc1ff0b92013c0ef491f8096032a483c91f120e18cc482491f8c6a18dc48f46e58ee61b928dbc5d7039246d60578758a3671de43704cdb8426094a60bccdb050a305a074c0e90c66305a8d8c633147546be22c91ad8f061cc63bb87308c5b1614339862d0a0146ae1ca819b0daa1c3c0e58647076946a60a8802b010d469e1b383808eeb1e0c33586a78d4e1dd28d2c5090cf1468e1c983a4a34300b401a8d7aa33f1de4387519d833206aa33dc66f0cf5466e02680648cf319bc33c5199895a13528cbc66f069219ea8cac3930b160f4c1d251938d661b3a8c8c2850b1a00c40d6468b81aa03ea1c8c34b0bde19fa0b6c14902d9040e0bd893e81fb1494345400981fa00440814005801200141f68080871f067401c85a3053e08140de406d87220c6c1c7406b80da0034035469f809a01aa34ec00b0d3e1a721e1c05b07851b063bb86c087870e6c25085cb0785463e0cf82c9040207828c6c58d035545e61cd9178a31709fc19c43c1873617041e04f879efe197c7c34fb18cd219847d8518984f20b4a8c3c35b06be06fa8c2c0d50249460e1cd83bca303036c092517f842608c25f5cbed17d614028bec7490e151b363bd86cc877b125c1de517b8b8245c28bcc497078145de06a917580760a8c07f46d3892a1952352c6a50da501d60a68074a2e70e6c1de517187360efa8b7c5c722db173c12a516b8736173c1df51698b9a07828b3c19f03c5036606c811ea2cb035408f46c58a3a1b128b1c0f301da009a8b0c21304b1457e1cd83c2a2bb0e6c2e783c2a29f051c8a7515b833e173c0f1515986a60e32359c7730d65455e1aa838ca29b051c8a647258f161c923b3c7730ecd455628d851d1321454e315863a8ddb14641fe46ad8d5a1bb28a8c6710d151cfe3bd87068e6f173c0f047298f161cda354c6a90e511bc639f87510de145260a39148a29f149c8a6c35302bd452e38587490da145262949134a28f1c1c3bd875aa28b05240a680a8a28718d41a4867ca283051c0af513f8dd61ddc3c1513d8426095289dc6ab0f0d44e62e28650a26f0d441c3512d868e44b289ac36102bd097616d832d04b944ce0d081a3067144c61098236a25f0f7c28051198cde4462896c66f0a2a18d433e512ba23e0e02894c1b106ae08c2893c0db02d91ba63c086e8a24b0e741cf8500a24712cc21f845ca24309e410983570671447e3bf86fea23b06240c988d6a237057c0ad835901fd446628a867c8ea71b2c057c7790da902b60568017015d1a6e34d87530acd445e194831b02bd445606a8026a22705240b7477f8f021dfa363c78b0d8d4446183910f869e0e1a886c1470d8b0d740af46ab8d561b120aec14702b9) (q (ReplayFast.packedGroup 6 0x3d4c32f86651eba3d6c92c82cd0c5646dc78641e19e3a48ec23a8f430b5a0ecc7ae81e11e1a07bc92391aa83c3057c0e58f2f2426394423a865b1eb63ce40198f5f247601347a1839518be316c0cf91f703fe0b24388830f061a076c0f0877b07060e1414b85750aee15a42b985c90e0e0ce47ac83a7074a086422a844d07c618ec1f08685091d0ece0e58f2f12ca057a0e5c15f020a11d47a185ad18ba3164334866105fe0bbc91d8f390caa3c340e5921b0766394232ac4750cd219547a9415f9d6a057c92546dda41247020afcf1d1e8611d40af829b87923ce20afceb508ea057c786920b1e8611d40f785ad072a1d8437d86dd243604341da87150e921d7c929415f88ea316c3aa8f2f03fe49647ae865b0cbe3d7c7ad8f53053611ac150863f001214a40af475588ea3d0c2d68755240248ec38784748eab3d0c3aa91f71e5d497e29e84d6a2430ddc890525d8dca09c237bc7510ded0a6e1c2829aa4b70a0c07f51f7a4b23d740ff804f033e11d47a185ad072a0ed48fb84771d6a0b240f081db0b9211547ac5259809e07fc3b7525388ea16b492952578df61b72929c1ef0bad484e01b8475009a03549038f5b0cb63d7416684992309072e91d84750b5a07c40e58eb50e76484a0e5d23b08ea16b402680d50396491e3bc87590bad1c3e0fc85d68cab19847ae85cd0932195236ac1f12425072e0cd83950daa1c3c0e583b5055e11dc092523d85860ce291dc4752417162c79c51b788ea44e47ac8f1d033616b41ca81ef0482072436e86fb0e2e482a249c5c5092644e23b0c4750b5a1d842eb51b5833609048db473ba36a175a22ac23d024604940b0801100c602cc0508e0d24aa103c38991ef012d113e3348f52876700cc1ca86d70dba1dec37d87070e2e0e941d383b507661154227853507ba138c39d8488a463003c0555169833e0b3c8b45221833e078c0b451e38a4e478a3b7c19f0edd0cf62e5833c8e5f1e0439751fb8726162c8fd447b872a11ea90fc393074d48560cd81caa427066c2d7923ca41b066c92a8249241919561678654a3b301640cf82cf23b1195623a86670caa18ac7ad46838b3e1a0a39bc19f0e6d484632f8f5c88f711ec1da51ff833647fa39dc73b0eee1d1239bc2c90e6d3d5e02b915e9eab162c2d485d692cb0b3490a476f8b9a48823aac4750b5a0e541da84770ea91db63308f5c8eab11d433386611eb63d74315870b8b9a193a23acf550bbe11d235fc05b2461119623285008bbf17041dfc39b00a20efa23ac475007a3d0c1ca8f55009a013c0258eb51e1a38340cd85bb0bbe16f42df8f591eba0924207848505721c2a2efcf1d0bbe3d547a1820b23ce02cc2ee85991eae11d40258e0d009e3c340268eb5007a484c11f85bb03360e5420787550eda1dbc3b986fb0e261b6435f83b7039a043c04b45df9e8611d40278f0d0b76012c706804d1d6a00f41ca8f551e5e3c740f689650dba1bec38b85df0b7a16fc7ac8f5d081e12141db45df9e3a3ce423a804f1e1a013475a8f2f1e8616ec0258e0d007a0e540f6823f12ca1b7437d87170ede487c2ef8f5d090a0edc2078f5924223d5290fcf550bba16647ab87552425177e7aa85db0bbd1d5620786278bc218022efc475007a3d0c0268eb5009e3c340f689650dba1bec3b786d70ef61d540258e0d047e16ec0cd801b003a0e547aa85df0c4e18ac7ad85930ace3d7c307861524b1177e2c285df2476484a3b2c77b0ec91c2e0e69205076d11d67a1870b08e91ade3bc86b6a42f1dcc3b6470b872a3d5462d8f1d0416479c91280691ca2004479c8d9b0e16169c2e185bd1e1a3d640cd82410256012475a80cb02a2485c0e686d70ef61d9490f92198452163c1f89234a42f0abc186830f023e0d3c050815912d11c2e7aa85dd0b0e16647ab822907e2486438587490ed217c42f092128de746cc13644759e861bcc23a92171ea5489e0cd92468de71bcc7a15225806e01a2911c6010dba1bec3b752199e72161c912803307511bce37992231e1a3cbc78e81ed1eaa494c06a890b244e1b543bc86e12431489e0249226a4a7394409b8f2ea49b0dfc138521983da02cc6cd837f04e209cc120822924a63d62379d2190de63d4a90cc475242f0f1c79c46f39e5e3d543798eb51eaa3cbc1018069006e04b472846f3a42e3d74379859b24991bce7aa85c30406177235dc78b0de60c6223ac47500a211d47aa8f4324ae013c786804b009a3ad401e86bb02663d4a35dcf1d1c1a02ec75a8163047e16ec0cd820b0256394435d81cd055e0ae47ae85bf0bba15b432846bb872a1b5c36e86d90ef61bec3b987070e2e1aec1da809308ee000c90c84d4a4b33d642f08f56a44b166c9128f38a4af0134911ceb502623cba90cd223243149562d9840f23812596158921a921700dc032447588ea3c740608d9a88eb3d548bd890a88e311c4273847492930d44118490b9e863d5448592571d6a082c03480371ca2252409c8f529293463c786820b00d63c740348d9b006e394479c80290b7601241ca8c5b02a249641da87110e2a1dec3a486b10db6032c92d82af23da0c3418780a1069e05644a4925512c9496e2dd80490336486c0e692558482097c7ac9255010d49666cd8e5102a2316c23b84d709aa145c0ad898ca4af082c0348037249704ac728490b9e863cbc485924aa4ab) (ReplayFast.packedGroup 6 0x3cb2799c4f10ab53cbe1238d9b9b36036275bc5af0b763d1a706c23f1c193ac62df85dc9c9f0d4c0ae4e4986ea05a22a1c4091d6e3aac2a18f8718bd37e60218eaf1d563ab40f686b89b133aac0208eb31d723ab40f786b89acb0de40b44c5585623d62628c27b01b92d3e2df924295ab2b540878aba8f171e2c7998f0903de3c5a4c3c52702b5261675983c51d61243628f846f120713dc1fe46dd89e2155a2b2cd891d723acc75885ad0812010c01786dd1e7111563968708881714f40b544059b320544727425d881a10247a5424780a245ca122c051078105566298c570a01054e1bb825c81a7058c75740b98d461b6a002d1bb009a3cbc0088125055e04840b08153000a0f0401b80d903ca080c10580b901a6102472481371c0d034e7058d991e363c2c05f80d2817300141018f2f00c207940268011024a0abc0a983c1006e036405c8f59121a380a05cce0b1b3202e42b24153809a00141e08f2f002203643bd8121024a0de492f911281a701bc020823f1e85034670583c51c11001679780290022013406c8903223244d4090812500d60de44c38005077a0b240688e111c1635947048e070b5a3ce439f8e050eb607e47af40d188123d1c7a786611e5900160598161006e00a406c80051aca38246fc83ed22261394278815102b60ff44c24005881210142058f4718a231546cc8f371c9e3c2c03783931e72066c02087050e121a6435b86b301a60344002809302aa054c122824708a9261e0268f2f00220494090837901b2446401b911309ca14f40ad8b4f0316261a88cc04d2231240e7978029009a03640f29119226a240c7088e0b1aca38242d6911b1e71240e89a80d9009a3cbc00881252232018401b89030812243648980bf0172364a481c0291e8e366479b8e4f017201bc1f68f390e121acc04080e312060c0c13c82a51e5a0d3c17e890ca26b01348b9511ba28e3d7a88cd1731b37366c7a383d31e6d3e1e7c387129f63010411f85af03913e1e396842e9ebf162c2eb4f5d8b8e457a7adce1107a6382204bc041047e07248f880969eb31d547a9d2050ed93d0e04991f103893ce61f691949b370f341e28f3c8d7316ec11f869d9b361d522b2cf1b1c163c2c7278d99033608fc020802b00de025435c91ef0db207140e482af0aca0494066869c9c93093c7258df91c92317c2dd823f1b353cbe065919a9e3b1a540364f1186f22cae29e911295eb2cac0c4819705e2261c5a78af51e1b147475ac3592281394628e815a9c2b10242038e149c1b02548f881c89b371c5c92b81c88f171e2c79081ed1e211e2e0f881f91e0d1e062e481de8ef71dec7a283c51e751dee1e883cb1e6d1de62a084d68eef17348ea4773808247ca3b8c14722350cf62d7833c8e1f16243874757829248823a8c5b324191d3e7d88f868e9301249144747833246321c8c66f07211a063378680835306640d441af833206ba0d6c1990359055e0a0815687530e4c1d44165828605920e6c19b039907160cd81c4876b0e541da41c9833607220e3c19b038d1d1633791428cfb19bc33e43b7872a0eda33fc66f0cfd0e961ea83a48deb1d4437a47438ea21d3a391c7510e451a8e3a486a28e2b1d2438a46bd8e921af235ac7490d691c863b887208e371dc438d46eb8eee1baa350c7810d411c763c0871c8e831e2c3a046ef8f161bba396c7730e591ac63bd86b08d331de434c45678eae159a271c74509c51d063a084e28deb1d1c27146a18e86138a18cc6f50631002e350800a8d331a6400546a38d46002a62fc5bb009210248e04c5d828e493a62dc5c707753166021925492cb14748e948e989a247923b6c04924350ab61cd82ac83c7067c0f14761833e46e2221c673088506ae2c881aa8eab01248e147078062468207ec67101f91bee0fb91908def0dcc89b46c580b6460a346c19d230d1a2602d91788d0b051c36246558a32455206ec14b01b918be339862e843b068410e41df833e077a0eec19f03b90f861ce83e082b3051c0ac415b828e056a0dfc19d037d06f60ce81bc837706740dd41db833e076a315c6710d1106e60ce81b882d705240b54171829205c20b4c14902d111d6338868c889f0d3488c43bd80b245a21d9c059231d0e9e02e915a849f010c0248e0282bf0cb419382d281b3317c23a8c5b074e01341d98f4302be010c0248e0d1e1a067c12781e5077a3c740fc80d8877b0ecc7a1815f00923c341d3804d049e079423a8c5b00c600dc7288d9b1e3a07e47af8f2f05920c3c1c281590182054446e424f87663d0c0af80491e1a067c0218e0d074e013462d8c5f077a113c31580d99e5e0b240ed80a1049e092c06c8339061a0d3c187462b874e0ecc7a1815f00921954786444f877a366c78e80c111d10ef61d98f4302be012478683a703fe195479743b3874e01341cd844f077a3d4a11dc099004d08d611a831f04750e9e1d983a7009e3ad4023916b1e850ece1d3804f22d6057a1d3ceb51e1a0ecc1d3445589c60c6437b8746876701140af83b31ea6113e028917108ea172c90843b3808a057c23a8c5b03963d7432d8f5b02563944150846b0012136431f851d22690e9e23a8f2f089e3ad47868f2f08ea01140af81cb0ed90e9601991fa867b07bc8da429b80a207862e3917083970e6c19e415f88ea3d0c14d815f1e8611d40e58f2f03c2))) (q (q (ReplayFast.packedGroup 6 0xfb41ff8a20826715848238133201e0794102820b03fe3dbc87f8fb90b1a08942d78f5b0d961b3c36680af0dca1d6c7d88e41122e436406285d704da0f3412090b5220a125c62d4917826603247a586c5216915865438df3122e383486c81330ac242241ff83ed14a60f1485a80510d7e4894781812d1d452a1e70690d90ac2403c1048f6f1be608d4112837f21120ffc1f68a8b05de0be453d8a8706e2444248bc561201e35646ab81f303da3dbc48b8fb89c1b43b42b04c5f881e38322b0d0ff2112317c85a83c90ac1317e62f91fd1f71158662f8fb9009e43fc88481331f0e43642a99089201e07e42b0911b0192446288dce4118be3ee402790ff221204cc7c390d90aa6422479c900f03f2158488c80b306fe184c2eb91050eba090c92e51199e72242c21d8ea307c600cc883d1a3228e175a62fd0ff22123e1c86c9089201e07e488c8c5f007a014402590b51c820f243a89106a2333e1c86c900f03f202cc0648e4106fe381a62fd0ff22123e1c86c90891e72403c4858ea318be42d41e48049067a441e30991049e5f01047974c5f82661b1462f4f87a01e07e4844856107a611a46f945618ac243fc2d485ad1f0d15862d3900f21da43642b081e503e617742ce8f6ea1db186c88445618ac23ee42dd85b51f0f42d414d91048ac304cc2d3856105ba35646ab804f0406245c844922523ea3dbc01a8ea30552441c7ac828508ae28e43688a3b078a45f485a83a922ba108c2688a3c9eb700b4112919c9eb300cc14281ac9e9f00e410482d89e970124026900f00ca003c01480391ede37cc112919d162b2c543654f43808a0ac490a4f398b164222797c06f016e3832755c03900d104ce0998eaa826b012c0344133826a3dbc104803921da04cc16c8f02922f082401c804f122d3cb62ce81ba9d5743fc09a8f6f21da19948838669071e411a70bc6cd0eb6175a709c22507da2a52707c4ef0aad04d609a8f03026643b209ad089026a37ca705c70d0d4a06b26b2c20b00d104d68078e151c16013401a8597026a02cc8768225233a1b3c36886b322fa3594759921f23463a8c22683ed0d1643640a780c900fe01bc7204d659aca43b2705d0ed006e04e47514135a1da403c09a8e13216a385c7558f6f1c1600a401b90891d4637cc1e38453044a383a759c453243d3aae09a90ed00723aac87f8669208e08146fc4eab807204d4026820900cd385e80781e51c2a3dbc01c8df89c2b07d40f381f321fe3ee41d990469c2704d402690ed201e382c0148039006e42247b78ea31be6114c1128e1303ea0f547074e13a2f643fa705d19b0269381e020823f0b5e489a62ac1e500d504d66f990ed026a39047058e07040a082462a4e079c0e012c8078f6f046a08944788d652111384601c82349c1f165c8ce914b243d382e025900f00ce00e48448f6f046a08946b28e09818223c26b2c3d5078e359487f4e078182403a48bc5c30b3a471c0ef81bd224206ea09ad00f016e43b470381350976245a09ac06b1e06091c85a83cf026a43fc10590469c0f3c0c87684a900a2019401b812f1d45380e1a883871bf70c9c11b4df9809a018a6c4c0390371315662a90fe9acb45ec85a4c5f825a3c0a521c2dd05ae0ac45214c558cd2411a201c035243e06b4226925a87ff0ffc27484028d3b16ec0248241080e1a725a6c5bb00922c56057922b03911e0612885c922cd08ee06a823b239911ee128878088d3446c12e446588d21192023c04708f527d61b88388922709e415247798b9a077a389c27f08851b5610d85848acb058c2428a00885f115412e4405847e02fc020806f07da025435b872b0855034e23680fe817b0c7c8a04097808a1b52040c51907f5001600280bd010237ec8dd81ff085d020605e8f2f017a013c8ae8097000a0364069856500d200a401b89f500d602cc7a38f371b3209741f6806f0e121acc20280808acb03640028097017a034c027915d03fe2c547a1454381de037212ec02f1e71034e027915d0ac902f604b800501b202f412280d31c16097470a854300d602cc70185bb1bf6011406c8913076a04cc3898e0f0e5a1de4704860908620fac70949138b7a12149218e168a87082c6fd842f8262381a12ec0d3017a09147058e03000a37ec04b87550e261cb412e806b01660364099842f1c1d09760f2820b18aa381a069c097000a036412e840901a6244c75540d384ba03640028097017a034c2a18b1581b227d620489128d73164c90f454398be1c4c396840900d602cc2a1842f885e135a12ec0d9017a091412e80bd048a001404b89131d65034e0f2820b13ea10246fc86b90416034a35cc0430d72315478b49f58416091479681311d65244e5a6810d02122c546b289f4817b02f47018e111c0a07bc2d780051bf6011404b82471c1638247af8759015e467c8f4810d076902f605e91ba885f150421740bd848e025c00280d91b12079405e891308123d1c7858f1b0b5e058c6cc806f0ee5244e06c80bd0196244a6c4ceb308123622784c23f039103461018068812f025c06c8f5b048a034204bc0971e123cbe10191ba9e13025c027915d1b35261618d82da812f025c8dd425d84ba183c7a8409781b200141238f2f017a2614105809701a704c47844097930a082c04b84091e85025e4c2820b03ca3d0c2dd81311e2e034c04b4f438262) (ReplayFast.packedGroup 6 0x209c013529fa53e0fbc1f58ba0a53f2ea41f88ce6a53b052c0a3814d02924a6e90780270fd605cc3db520f828e05243f481730f6920a6199814b065205340a48253251a4a6401388290fd2483c4125299829220ac41387eb241f02445ea83f117112e1e5c381f503de310a5c3cc6303ce3232209c179105d0fa60649144827f0c84199823719fe052c0a6813f004e33cc648819d18ce079c5d985791f0e1b2c05783e922e2343a1f4c14d029216ec02483e8827f0c84199823719fe32445d985ff029a05241cd8cf31a1e00bc2dd8049027e319c112859703ce467420986ca827f15bc0dd813f04123502209c0af07d33c240e4920f17cd04fe0f28c910736343c02485bb19e600bc5c38333027e051c19483c90b164a648be8715243e468c12e91c1076a142c1f4843f0a6a1a843938413011208fc12987bb00fa206294cc0490b7605340a486db0ebe3ec40e481cd17ce08f4693928b8192029a67fc4ff029613b40a6819f004e15bc2008cff17664a649458c66a53333cc112882707da349c94386111a814a56112820310114a1e1cd8d0f250e33ca67fc4ed09fe10041cd9293044e16444138cff17422e9401a9295175e16b41e4929783ea385c3a3529589da13fc2008227104e33fc5d083eb0c222ea267fc3f107de339c3098cfea52715bc9498229104e0fc49458c4ca5274a2c5c8528986420ccc11b8bb317324a24948cbb7176616241908333046e2e640a58329029a2e5412a8241251a089c5c8819d004e2e841cd8ba500920f2419e528d8296053440c8817004d4a260a5814d033e009c5d0928d25124a3e1138b90a51b05340a5819f0072009c2b7928b83fa06ea944c39b174a4a1e1e48822a50b18148b852838cea17a428052818a4601cc280927f8646450293ec1130232009a93bc39d07f51cf61bc853f023605b2320c5750ad21902354c4110d521cf2931c379022e05a24fbc9f702fa498a927c5e507c146461b0862a8e6b14a4927425b8a5249da117c33f04c208ba0e8c31f0636074439a425784b60c9c12b43918a0e46441c8527b84be08be108822ea4f317dc1fd4ae785e60ba4573415f839e057c12a527786c20572931d26316592d5e31a863716ad499628d9264a4eb0dcc12a52738a121d12938c44901b949be1aa9150a4db01540ed526b9df6058c71f5213a4261e0a6dbcdb702a2399a934c345034e0bdc14852658d264542931d26313ee05fc932526783a2075c1865265a01e2d7a931c9f702e62632930c775089d44fe89f828ca277494c89d8156a287145c8a1525f839e095292ec69100d9496e28284bf0a8949560d3828ca4a717bc2888680a49f0d848a8524b8a220e42923c0df08b548ee1ee83f6a46310fc2598488a4571354914c53b0ab5488623584d4a437137c22e52138e621172908c63f21ed17ce2fa85f30b094836318844ea3e318d48f852098c6648248d2520b860a0e1a904c7830f0e1cc43a1845d09be1512900c6c702c947fe37a8786a25744ac33e41d583aa0b4288cc2770c7246e2335c50d0cd6446433e51fb8702447c33f51f78e460fca8f9c3dd07e547c613b91b9869246e20eec5c903b947a622280dc8e6b027c12946ad8e6a1ab414851e58d1e46d28efc539012205928eac231238716840de51b9851e1bac3c1867ca36f0d448af51b5887215728d5c6330c6a2bda8d0c04b016146463c387430a893aae1028eaaa31f14343a2518d854218fa116d1df0459461e1aa915ea2ab0dec8aa5183a27e0a3a8bcc50d0c6619f28bac633089d03d607a815ca2d31cc422c515f86e60e328aec37304b1118e2318500a2b7147472751438a76450a8aac0a11655451e28b85588d871b0c0ab514389a21562890c0a104b1446e2e181dca2331a9c3c146c38e421b0a88ac5cb077d1c8e3918786a2131e0c353866ca20b0f8428050ff8bde0e4403e87850e420fda876c3710602443a86cc46b0c7d42d601d81b8a113073c12950478bde37d2807c51d22993ee628e91409f0f165c7ad4f6f8b3a3d2e01c81ba9e7307cc7ad4f0380a64452751c5bb03911e0602a87809c8311ac8ba4e158a7e05b2706c05703c11ae622b86b888f7015423d4df386a60e1a6acd2090ea9081e01d82068807165c2014d578a7e444a62dc0590592471a24fc49f22bd2a1e2c68f5a94a71b9413645eb8bd6087248bc58d0b52385c7ad44918922122c28046e78b6a47fa103c2070b3a0a740de46bd8b2e468a2b0c5cf03bd04ce0278068807f00fc0f28561208e07fc7dc900f02663c0c022820b21fe16bc1028f6f1be600b411287470d9602bc7848e41009607241209105047a1b343ad8f3903c242d40e690d9080b0324137d23100c907361e685d6807f04cc7818df30ac2411c807840521b201ac05980c91c8201bc01f8163122e0034028804f216a3ee411f85bb01261dcc35e81e703de1b6c3738f6f21fe07342ce82af03760c3c10f837d04dd245e09989171e0510168078df3018a04cc7819089072600bc1f68a531c8201bc01f8a8700a2013c85a8fb9078a10242024a8782663c0c6f9900f244a01a47518039019e3dbc0cc82250d321abc0414a5382663c0c0258917a44a04ac75141339be604cc844802f009a403c912806b05b23a8c05980391ede08d470a82250b2e3d6c36786b3122e43640648e4100de054403f4917882a)) (q (ReplayFast.packedGroup 6 0x79c95040b7975202548a28bdd016e1e6a3cecba9012a03046438ba9012a052c0a384ed09f605343ce87e703de079c0f68d2301b233340ce8039040e0e3c0138ce7181a34bc239845702a21f523f3c14b028e05340a492a1033a00e40138ce725321ecc0b987e6a533052494c52a197520254199814b0642051c0a681490462036411292a1253520260a5814d100e202401352a1828e00dc0308c0d253f05444a04d378c1634da94cc2091a464a3e1e489f68f3b45143cdcc8717520254199814b06420ca40a6825317ba08fc3ce879b004e00e411880d9044a23aa917d22f174931ce1128c72a45f101c5db519399ee2f5423d8c7ea2db101c2154e13990e31fc7098c42a2a3089454a4d5184aa4a9a66fc37f19bd020e8c980829a4f0ccc194814d029202c4661d16d055915ee2bd85fc950f012419e40a783ea2a1a04ac0a71966025494a83d5194532be1658650946b28d46514095814e32cc04a8caf252a00dc6518bff0792329c6238cbb82563082623c14b0292125c0904c13836e08c204accaf014e32cc651814d02960254013839b194e28d61e49294812b328c35780a719662e640ce819f188e31dc0f592950792329c34481e1055a308465d8bcf016a011404a48f387da4542053c0a700511abe0a5814d245d1a661e289f6835f15cc2fe40958b6a01bc12481c90db247bc04a840f22e2329a09fc2b31469029e30a8cc2805300a46518029173232dc09f80a7045600e462340a789da13fc2008029173232dc1f8813f06420ccc11b814712b600dc0a88bfe805304fc1908333046e13fc27680a7176610046798039251e354401440e1818a0fb447940299a1e00a45f383e91a4e0fb41e28a948053343c01c8c670b2e066401b8c13072600a403780b70086054403f86af0d6a1a6436880e1035d35460f080a7027e00e4633928f19e62ecc6a892991f0e4a5436786e522f635041e98d2714da0fa45f3529986660ca40f281e703ea32446a085c303be0ab412c5295829227da948c6e504e51e6603780b70105029e1908333046e04fc3cc80a6a517154c1c64bbb8ea606aa3cccbbb0452051c01b928b0f3230140608151119e01844a081e703e607d40958c7f198e33bc1d98c26a51713b427f8401006e00e411483f125122fdc9458c0d018a23cc0308a21152a079c1e28bfb18124a162e4928503bd4a2e1f884ed09fe10040f08a9518120f243088c0ea513051c9484bbb805213fc19084ed065e00e401b840117424a3c5c8928b175e16f45dd8611253e47d41058b9d054a0be453d4bbb97162e445d0832109da0cbc27d8bbb055611cc944528b8b1e07d43a386cd0eb607845d283c90b5a175a3b4c76922fa468a053c321066608dc09f8329014e096427f814709da052401c8401251e4a2c064929f2527256c0b989bea51705340a483330652029c0548258a513115c1458a7e982b1b343714799807231320bac2c923d9029e1908333046e04fc3cc8c15251e029c5c8817503ca07d40f38baf250e2e520bac5910bc200a40a38149233a1b3c3b386e50be24a7c0d28b890486254c4dc817504d906960a681492515029e27684ff027e10041908333046e1e6460a85e1251e05340a481a5014e16440d586cf0ece1b9490c85f1253e29b49458bd494db090c05b826c814f05340a48c4d07e229b4510824300c2029c5e341a5a5120694626528983ca07d40f38aa107e233bc9438c7e982b4a3c27f84ed176e31ac60a840119ee0fc451081f503ce4a2260ac591176e07940d586d122fa2edc01484ff028e13b42008cf707e2256c1d4803701ca3052948c15112b54a2664a8d45250f170c0ef4799807204fa0d2c3f1154104fe1908333046e13fc0a584ed029a04fc3cc819d034a06ec951802708024a1c944822925264a441048baea51313b427f84010666051c1948bb31aa207f412a8c91048220fc03e87baa50f0c8419982370f3205340a5819d004e15bc0df81bb028e0ca40a487eb25421eda3ccc13f06420ccc11b814b0652053495292af251e2094943825904aa067c0139295253e1e649448baf0c362f023ccc1470f6e05243f580790f3210e40bc8830a52b4a3c0a387b7176633cc03c83ed0f3203246935287a51e052c0a6928d255a4a646a88c67048232440cf80270aee4a1c0ef8d4103ca4a5294cd28d029a0524058814b029a4aac0cf9299004d4ab6946814d02922edc12180b117114a3e956928f17654abe27f84ed08014ab6112822918cd4aae9558243047e3252955c4ff09ea13b427d8bcb255309045f552a7829a052405852a586420ccc11b84ff09da32dc9528b98827f0c84199823709fe13b409f8cb717324a8c952c401188e08ac41283f119454a8e5cc8cb706420ccc11b84ff029613b40a6819d0376009c2008ca307360fc4653887f079208246594cff98fe08fc5ea41bb829605340dd484783ca2e540f381ef17223cb45d7482983ce036209fc13f06420ccc11b8cff09fe052c276814d1052089c1148b91033a009c2008ba107362e94423929f175245461e2887e908f08a427684ff08022e54199832907d2094c5c48847047e17bc41f4847972a0ccc190832909da094c5c4823f0c2645444234829827e0c84199823719fe13fc2768401105220941f4929e837706ec0ce856f004d4a868888177104120960a5814d104a) (ReplayFast.packedGroup 6 0x15840ef8be11a161abc20780390462318c1128a6e818b3514677833302960ca427684fb029a323412a8241018a2e1c0f685a1007206f46698027071e0a746a48473181e115c42240c58296051c0a68943101a009c01b8151181d02fe05b8617005102de05b81011a6e00a205bc4ff09da02dc0cf83fd012a0ccc0a58321028e0cbc0a680bf018a06ec0f2820303fe07f4118824f0736009c01b8061054a23c407083d3102e301446780e311d903866778c63044a0382127c24f19de318c68583ed005e08942cb919d078a10ae8a591a2849f13fc27a84ed09f610ac127825d08d21c342d686a5014e0552127cce3189a16b4053858d1c2d06ee0dd842f049e10ae1e683d319c5093e21781bb016e04042e481df047a025405f80c50bfe07041278ce3232616b4021806f08124942127c14d029602dc0cf824f004e0254080847b017e031427f84ed07fa0fb406587a4849f10bc04a81bb005202dc080860908f602fc0628333064200e4118824f07da0974384870d0e5a1a9421580a7178e1024629442f816e4a14080424f8072205c4798a1e837700a405b84ff09da067c1fe81010c1211ec04a80bf0666052c190814d19de0fb40dd839b004e00e401b823118c6303c112928883772f846778d0b078a10245a440bf820200a405f8609175d02fe04a80b7020206ec23d8b89017e17240ef823d033e052c0a6824f0072009c1cd8ba50812032c3d3424f833e2e841e98b89017e052c0a68b9103ea093c013839b174a1024408424f972207d45d080350b16093c3b78bbf0b563d7c3ad875d0d9a1b940d6827105060df4188424f806e2e2c5c88321065e2e741528285147106ee05b8ba10292080c5d783d313ed040605b80950296051c12781bb03ca07fc0fe8847085e2e445d78bb717422e7401a858d07a63d543ad873f0d9a487c0d686fb089a0a0c5c58037020110be04a80b7049e06ec0f281ff03fa211c1908333046213fc27683fd22d6244441288170f3a0f4c217482589fe025405b84ed033e0ff412781bb06420ccc0fe823103ca07fc423916b018a00a4412806111d623d2488cd0b18c635146778407044a0fb454d48479752339c6958d23199a036448b83d50792347468181cb0cc234ca0ddc24f09fe13b405b819f07fa0254199814b0642051c0a681bb108e2ea4691891107361584013823d007208c406c81f5014e250451086cf00f2294a488c24f108e348c6738149251e340a423c0b7033e00a40a58147029a052448885a1007206f43578027238e0e6c8768a23108e0fb49178a2e908f0e6c0a38149108e28be3e887f502ee21aa511c4ff09da0ff40a381490f9a1fcc0bb88689223025405b824f03760ccc190823122d613fc27683fd11d62a6c51188f307da2e440fa8bae91e733bc0fa8c4c91d748bc42383ed152a0f141e98d0a908f338c2038cf6904b052c0a68027104a15bc2be85fd1056188c20c868f106106ee10f81bb11d6211a0ddc039037523ae40b88eb07a62ebc1128c6291d723ac8b5879c91d7205c1d5842f17222ebc91781f514a910be062822507da318c635842f22d9211e5d4822501b1205e6438ba0849f02dc2e18203005216642ee40b7816e093c423475591d64a32127c0b7228a02dc04a8c0d06420ccc118824f11e62e1c3aa8e0d0f3b13fc27a84ed09f62e9411281548eab051c94e80371c1a0184604929f174902de60680b7012a00a44888755255618243ce8817014e1b448be825d19fd205e5f0823f19191e76621823f178d1d5604a891106520ccc129824f0642303411887550af2205c112917118a51d5605b809512220314194833304a6093c1908c0d046213fc0a584ed029a0ff4517879d004e1d545c388eb044a31341e98c6291d723ac0308a188eab13fc27a84ed09f61d548bd8b94945f02dc04a8911018a0ca41998253049e0c84606823109fe052c0a384ed029a0ff43ce8027198e28ba5cacb951905331e5c384ff09ea13b427d917b1c262e560f38154945f23c40308a2c92230ca41998253049e303405b8095174a2e545c48b9103ce02fc11f875510831abc8b8475589fe13b41fe875511fa23fc20b88fa8eab01845188a2d082e28ba127cc0d016e0254199814b065205343aa891104a6093c5ca8b891722079c05f8409047e28c442088ff00c2009a127c3290666244412984ff0642303411880b7012a13b469783fd198e0fb48a880c51886093c5e385bb081201bc11f92509a5f0f14663cc4d17aa31fc1128409047e29ba488c0b7108e23cc94a83cd078a33ba478c91111ae01f447848f38c1200a2423c333065235423aac3210666303411880b7012a00a427a832909da00544798ba1172a2e4442383c5009216ec01a869d176e18243058baf1ebe1d6c3ac873f0d9a02bc8cf91950e8e07243aa826108320e342ad887091e70c841998c0d046213fc27683fd002a02dc04a929d11e6321e1128c4c981b02dc0a6814b09fe13b41fe819d0072009c3ce809500520524606869917411fe63ec81730ff130360a6814b033a00e401386af0b4223cc63f8039028e303410281bd053a30140a887b303de17746774c0d8642051c1948149070e331c1bf87ef0fcf05cc3e1479d8736051c0a48ba519c60fb43e681730fe502de0a5814d0f3a340c1cd80b70f37067401c8026816f02dc643809501b2)))) (q (q (q (ReplayFast.packedGroup 6 0x204602691cc901b0d2c92940f58a4603d2404c1ef1f611ee61ba8b2a8c4f103c2d982430c4d1e861aa92648f3b14a48c8479b84123dba3b7c1cf239d1d7634891568eab14f43a8c6950ab51cee1bb90888e5b444c4fb470d868645e2160c52722810afe1608315057d078e0f1816c8d5314d421f86a9090d100e39f86cd08051a960269184808f011c9028f4289ff133c26684bb16b50fa6141863e8653115c1458a3a849f1cec0e440e18096025205bc597006a0ca2014c02900a21cb442040298d4a00a412780b7012a0fa40708a35194d0386026804f01c2320c5d28c2b0b5e13fa1f4c04b02920fa44fb40e1809a013c2d6814913ee0f240708c7f09fe309a352c029049e32cc68580b7012a2ebc027804b009a32345f08c330b7613fe03781630ee50cbe024875086531ae41458e0a84cf00d42cb919c805302540148609065213fc30b833309da02dc025804f04a61a941fe92ab123e23ec47e826711fe105c6954267829202b447f832f04ce103c68147098b2e3d6227ac0e701ca234a127c24f00510e3e2ea89f6849f0254028804f00960ca41c78321070e1d7427a870d049e1c243aa840f192a07c46a2470999a61c2464f470d8c2e1c323aec60d0e191d5664181ed194d1c260fc81ef18f51596207856489f709242078ad513990e3e199832909da13ec38480950096013c028804d04a6307c6108bc5185607bc0f3823f186630743048207071e30ec5fa8c3f08e6103c613845715a51c26384872d801a0252384c7090e19093e1278bce8e1b025402581e523751a9627f84ed07fa0254025805119562f3c5cc8ca3194e1024352470983ca025402780510e1216840de829d0e591c2630b8149170e27dc6598c770e120f24386472d812a013c0958bfb17fe07bc30b8c0e8e1b342c0f58c528e1331340f58cee805300a467940b582c626aa014c14913ee00a400683330642012c0278051009a2f9c6488d0f0b760f246a080b5041208dc79640b5986e32445d98c6702c601bc05a8cb703ce1dca379c5b507a607ac23446b5829605343cd46a587da0f145a4456180b20b240ed44f5828e052423dc47b12f605f449a447b831205cc4f4442f949a253c0bb89b4885714541a6867e87d301445ea83c917b10cbe133840d0812344a02ec05d0ac1099e27f84f509da13ec5ee8beb080e2f62127cbe103de2f2a0d2c0a7018b305413640bf84821bcc37340b7812a02dc5cc80b500962f3a05bc0c10176012c5c44095805203142fd80c5005202dc05f809502960ca40a681a5033a168401c8209037e009c1cd824f2222099c06080e084cf21941338822849f0ca48888437028e05243c8879302ee1e820d2c0c5005202dc05f80950642051c1948149034a27dc060824f065e08941f4842b006e2fdc0a888cb02fe05f409c88db11aa4a2c630442b829227dc04a8225005202dc35791710f3a0f2430b8c6287d308940f280c900c22f1c357917100de1e741e4804318c6080c3048c4318d616ec62f432f8296051c0a68149065e018494d432f828e0524080424f812a03041f180b7017e313440b83e9005a0794199832917aa1e6435a86d1014e33bc101825318fe08fc3aa41bb806a165c2158f86834b02dc04a814913ee093c0d28b89065e02ec0dd432f816e10dc062424f817e0ccc194832f04b20954693824e865f02dc05f833306520fa40f08253049f080c07041bb805202dc04a81a5171206ec121860d176d06ee0a38149065d031601480b7017e02541998321028e05240628039006e0184118860d037606941278bb71712090c05d832f91a205cc470424f828e0524060824f044a0402127c0c1028e31ac5e38bf70486054446841bb829227dc05b802906420ccc06280390462183405f8061012a0ca412c82551a4e080c0ff80e1070e03040dd8817044a1e741e48c628377051c0a488ef11be05dc467410191be05cc46740e197422ebc1e48ba4818b00a405b861701c205340a580c5004e00a405b80bf012a0c8419481010c1a18640dd81ff03fa0e246398cdf104106ee1998147065209540d292ab0f764a3403e883e820303840a6814b018a009c1cd8029016e02fc0f2809506660c84194821f046207f4127810119c631fc306825519ee069412081bb17a9093e306839b1a163234199832904aa35140d2824117c206ee207884282030e6c19983290c1a09540d292ab10760f246418bd91a263ec48d98a6c81c305340a580c5004e0e6c01480b7174a2e840a48617251e2eba062c029016e02541998321028e0ca40ce819f0462183430c8255034a4aac94687b9107a01f45e040bf818a02dc04a84ff06660c840a384f509da13ec0a48069007200dc11880bf0202205c0708b9117ee03040a88929119a03245e389f702c60f241ea8c1d02aa311c63040e180d20c841998039046202fc0808037012a03841128b8a81c302fc190833300d200e41188095028e03845d080c5029227dc1e483d5174a2eb4623812b171d04060a38149135205cc4a040e1844a4a7a05fc0690072031405f8095252a2e1c8b581f511e60f2462940c5818a02fc5d7809506660c840ce8013033e08c46318b87044a2022062c0b70052183405f8baf012a00a40628101017e351404a8333065209645f0824301c104061f480b681c302fc6a28baf016e02541998321034a) (ReplayFast.packedGroup 6 0x2c541334031887234ac3068613053600c41a38df51a82012c2c48ddd1b5601240f7824f047a09ba135cc1504d525664ac83c9079e372a4accdc707aa375a1a3c031053634ac3068613068e0a6c6a046c3817621021a3c6c31b5235cc1a3858b1b9d1b0e2c486c31b4e35b41a3c041068d1b0e6bb8589008636ac1a3c1ef047e093a018c29b087210cc695860d0c2634cc6a08ddd1b4616b420a81f50b1a175c3ad86cd0062089c6fa4031952a256454b81a9233a099c1ee8513068e00c436183f49a8337741e48dd29a6f089c6ce4d33809e00e40fe80669a5f30541394d2b8c2636ea693c35302b1240e28f890308e5093e2d7824e9a4705b44fb4d1d8a7a0dd40b6404783d2011a689c04d2449343e157876c99cf339c84e906107a242a2685d0031fd60f1c7ed4d038092090437391b304d5339e673907b078a4322673c3ab0796339a67fc04b00c933de2dd91be8ed30fc40178769243133ce81783c7204933be81383c72035339e83783c721392f1606c9037051639c2521c35311a520fe8be83a88cfb00645e244bf8d2618aa1f3c3550d260e32189c4bf0c661444337843f0a5e496c3a5874d0e5e1dfc22c867d0cf20c4c1f3874081fb0d5434880fc893f463c31c9212891314dc244444b828e20fa140c2810895016e02d849e86430ccc01485ed064208da11dc1051485014e029823a99c707d40f38fa699bf05fc0c587b099a7062c49f4c9182fe062c4944ac186ce0d945604c8d82fe1fba454c8a91c3238ec1208e1e915332446468f76897b0d2c33e44b7896e12f44544ccd8c9e0b5a265c7d50c661f7a260c4cb0981035e06b80fa84f7111413d48cf8292233a663c39f0b0215dc32884a2995709046554cb79236108c48c4c95992a3fc2659c227044a378a255c59f095617f2655c5b5244d0a861ad82a0994f0c1c34b4ad382fe23922bdc35915a515b62b6857a993f051c34b86570a52140214fc29d053d078e2e691d903c5150e03c892a84f709ec2a144678ae215fc2fe41af8ad206ba14fc29f08e5118e23384628323327c0c2819112512346468903499470c9406e4c9f935e05e44a3493182fe065c0c58930939700dc1554961922a272a1a0c3f115290a661a0833f0686258203bc07b00ee24ca149c299052532566d983f11fa12cce2848507166528ae51585d515853246121823f1f5d32361248ffc990f15d42b4863a953706740d185830ae22a6a4e5c9af1396097c4de49b99b6a08ac78f47eb8fe61fac92587fe922b24544d5826113512456131826513711306260891499070d2c3354c7f8a46443263dcdc102a239ca01dc2370076470a63bc645087a12b2630c17313892f5650a817313492dee31a8bd4941b42d40ac48f3941a23ca584cc6116f62c22630c63518c131ce2d081be9753003c5d440a9801e00340544c6b9cba39cc0f58e4c98cf069c5264b4d969a1b2a631d11f234d266e071899a98c318cc5814c5f84923df2629c03b046131361a1867e988f460c340462d8b9618b2621c0e722450db61b68b268d030d243404c3f801e007c07f42bd85c20af261dc783232d2dee31b8b7a981330ec6048aee98770bcc1718b10851b09dc146444b889618ba61bc6390a1a039c8dc4c3386e2482a4cdc0e7133530ae0ce819f0419309e13e82d498430dd460fc3510719304e057881681730e5405c4c0d86ca2c9a604c2e915d1046e1bc811a980b1cf418645eb86ea1d7205cc0490172205a126c24d0bd52fee182806c97eb0c7c1c34be78462168401c81bc97c300dc07c4bdd8ad218f25ecc59b0c792f5628a91b8979f0e7c2364bcb964e191c5c04bc786e61d725e2c00d01f52f063299050814b0dec03180a5009a05a25aac4cf098e2d525dfcbbf05fa2c425dfc2e716890886110867a976f16742cd82a8941b04340838a0c97673f1c78b822b1b592ebe08b8111004d2eb612c82530b92471a5d4c00d015517ae03885ea974b112428041b386b203c40d94ba186b20b025cec37905a507561bc81d4919f09e44674b99806e03ea35ec3eb0d792e561ba91129723147c1fd411b8a7e046c0b84b8f86ea443a5c5c5cb0ca11226323843f0966043c244447583ee3de2150c52904b60a8423a4935926a0bfc5264b8986ae304a5c3c53f023205c25adc01703b523b662d88ed02d12c960b6805322252b561ab8ad381e20562031c063006e056254dc63b054d29be026811e94db16fc3284a55809a0492529c04f238d28d61b99110945f083402791da83ab045c0ea4a238a220fbc33f49e3801a076a4bdc11902d524d617d82e71489245e19682aa922306c411a48ff8b7a16120d9c1b3054903f62fb80fc91fb47f425448f1834623c2468c3f1203519ae31984c70cd51c8e925872311a123ee07580f1004d234628885ef11a10b960e182e51ee523d60b69127024923ce592810913c523c613d80268dab44cc36a833891db01548e348eb82da444c02980aa91c3013c0ed421d80e2087246dc1b704690a4e149833891ab0a7411a48d38a464502468c07b083648ea467c379067108be36f822e81eb0d6407a48cd86b20572423c6030c0a1612023c5bb008d21160a39280908307bc70341cd8b5a0732234c3d308d120fe00791e2907b07d448b483b80663aca412c0411e111af601a86bc902f012475146b980661ae224fc5c7093d)) (q (ReplayFast.packedGroup 6 0x71406982050786316401940d38066000410281fd00720794069804d06560cc40da83a52336126419b82d322ca0ed41e48ccb026e302a1daccc9026e301a069c03906560cc406982d32336048c19b83a5874a0f341e98ce4874b34141e48ce8866f13cc19580c9222507162c48cd0836b06d41e483cf19d506d668483d519c9034e6a28039233602cc0698ccb195232146a885c51a2a090432982af038e1b64372924c81a70f241e68ca519d200e48cd80b3019232046648bd706fe2102019c001040a07f410481e5066a0cac66a8c8f196a00cc68680490b76034c0da82af056635340e285c504aa351c12086e70db61c543298cb508ee0edc203840f11f1071633981c50cb106d665a8cd506460cac0da838706fe2c4a0dacc8f1a1a16ec024803906560cc416983370b8a351c65a8cd506fe06d4059919a866f19cc32781c599e212641e38d3a836b090491340d38412081461a813119a900ce1048cb503fa323c10280d30066323c66a8c3505620cc419582d1066a07147068255036907166478cd5186a0ac4198832b05a20cd419b40d3841207f4647820519aa0cd419583310786353416982b301a6071419bc253036907362068aba836b32d466a8323065606d20e2c0d3041207f4647820519aa0f0c6a682b306620cac1698cb5066a0c8c7068255036b0e1c1bf8ab681a7082465a81fd191e00ce120823f1a8e38345f140018412000401981b51a1900ce000820903ca00cc057820519aa07f46478cb501a630d48cf80490b76205c3b68cf70dce209411e82af074a11dc9018d46836b000410481e5006602bc1028cd503fa323c65a80d3186a19cc0da8be3047e010441281c50b72169c15784a11a9906d610481fd040a000465a839b03ca00cc0578cd5191e034c61a80390cea13f419b84f309d606747068d471ae616d412081c7036a0acc3168d4c836b168430f40d38cea01147a182b10dce169c0e28d411a8d0006000809789e60cac691400183ca07f41028033012e07343ad873f0002169c2d780d31a8900060f281fd040a00cc04b80af0ce600040da8809242a0abc1d283b50b9612862508658876b467c0f280af0dce485415781c9047a194c33a8477076a2b0a1d2c2af03ca00cc05786e7233e0814191832b09d60e945e98cd71c1a0e1c6658cf708ee1a940ae8b2d0b4706244c643a583ca00cc05786e7233e16e45f78d5d1c1a346467b84770d4a04dc60c41b5800207940fe82050066025c8cf8039036a32141da91c108ee168c34e83a48b4732140268b15192e2f342038d0f19110e960fe82051a6506d60fe820518fa0f0c69540d386620cac0fe820507860b4c1cd80390cea19cc27584f9033a161464085a3036a326435c8bfd0d4a035424b80d280031c3c1e1870f000207940fe82050066025c0e6875b0e7e02bc33a886500920e9455c82411587352468a4ab995720c8c195838708a30dfc56143a5866a19cc195823d04aa071c2e282af0cb2339424c858b243e342422683a508a2302c8bb8d1690cb07f410281e50066025c01c819d19ba32140218bcd15720134191832b070e0dfc4fb886500ca02645d74cdd990a010c5e68ab906460cac1c3837f1a791c3e0fe82050e1e2ae466e8d2a9a7b013409b8bfd0d4a45944328065013249f266ec0490cc2346255ccccb009231f23a7cc8900923412387c1fd040a2ae4362874f0d8a34f43878cdc9a7b1b1415986691a7935ce0268d0f8192019255cc331065607f410282d303ca00cc04b80af0cea0cd46878253157235dc40482411ae62fb26bbc675179a090c6b98c969a1f0cc419581fd040a0b4c19a8d0f1572383412a4d0f83ca07f41028033012e19d411e8d0f193609046ae8d738b8e181a687c2050d8a1c3e330865f19a1025e057809718f10cbe65086611981025e65080971846198466086691962072c24c8ca91a1e194a019c205041219c4382832f196a32843338cbf0b4619846608669196232948a9858b089a487c235803318010cbe3ac8705040a07f410481e506560cc40e68cd5191e1c3c6868049065e19143a485b905a630d436d871519ee11dc3528d4b982204dc66a432f841207f40f282050eb2073464787050e1e34342dd80491a9a352c0e486db0e2a33dc23b832f0d3b17146a8432f991e0cd419582551a8e0cbc34e88f997c634940648bb119aa0c8c195838701820dfc47c4d518ce6193a6a5c2091a9a07f46478675047a09046a38d498b8a181a387c2090cea13f419b84f309d606741cd8cf10e1e353431681cb0b4634ec6a58451005e2ec2387c20903fa08141cd8cd50cea19cc1958331033a1914169870f0b0a168c32e8d4a9a8308f4303470f991e0acc19a832b0b8e09546a38241157107360e6870f18fa33242d78f5e8e1f0e6c33a84fd0ce60cdc27984eb033a1c3c31685850b8e35043308cfc9a833d543308d5c8e1f16842d1870f0b5e199c64c470f8e1e199c6aa41cd839a35146a08f5f199135162d685af190935063878f5f19ea182c6804d3398fa34ae3308c9a98b319a432f8cdc8b13198469e41cd839a34547aa8ce4839b16b42c48cd70e1e354c67c858b039a34b430c8d5e8b1316b47aa85d70b12320467a869d1a0218646744b15a33e02bc4048c9718b2321225fc5bb03ce20943a98266868f0d5425f40318c2618440188df0849f) (ReplayFast.packedGroup 6 0x40c20d5c4bf180e06ac1048f67018a189c0248601097e301c0d587f903ca41ec87783a30d9602bc373861121e5189e25f8c070356080c7d94601a00612fe30d81aa8747089c13341f9844e12fa0d5c7f9018a301c0f28c15035641c471c90e30b1e1b6430990e51ff216cc2f0840f0486189c48b86010ed63eb41d186cd03fe07f481d81f91ec11b6687581ab982a1fe406283c91c4e41cc7e98bfd018a0f246038c151c4e1fe483986d91e760e6c0f286cf0356256236cc5ad03ca07f47e98f8f104a1b645fed2170c4e2ff483a4c2d8a7a140260ac015003a343a5fec61320f5180687185e103ca245c3008fad0ed607f43b28bfd2469245e2d989168ff31fe430b861921d51fe606283c90c3241ea2a5c6cf03124a4221dccdf0ff103161cd8c07018a3e6c101909f03fa3d147ef8c15073642a41cd9055180e03147cd81ff20523f7c0fe8f450406427c0f283d3212230b436787670b2e342468386130c32152c85190a1044e10ea616c0b31bae30661bf82251a5e029a062c39b20aa301c0f2801d002a30647a280c52052082c7ef909f07a616bc8488065019238bc6eb826b98522092062c39b1832301c7ef82dd07363d140e0905503ca0834062837f0b2e00d406390910c22185c85190a10482089c13581f8818b0e6c82a8597006a42a43078615214642841208227018a07e260ac0a71bad09a660a826898531d4c0534c19873641546038209213e0f4c8488fdf040a40a400e80151832019221dd23507c610ea60cc0c90d8638ba605cfed078a3f4a3bdc39b0ef60362603c015003a01a25fecf61044e438a5f7c2251bd52fb65f69063079242fa5f6c3cd078a41c25efc5770ade177245bd0c3078a41d225bc4b7116e12c44554bd386f6444a2a8c51924ed152e1ce839f0a9615442804b8b844a12fa48bc0490482488c37341b186ae06c448b9128962b14548fb842a961f0be49304aeb8a9e15248924ae7869e0e3247cc40711f117c622b83a8858f0b1c91e4563904a158c2f841c7856609040e346c386fe1b0a4a6c0e701c625324a2ca3b01ca2512561c04f244904ce01c81328baf16342eb4ab986a6457a0ddc3ed037526ae11480be8b2b165411280c51eb507de0fa81f6885f145c2ab4191832210ba0fbc8ff03ee3f0a47fd03303e63fba47cc3c51ab21af235cc035243d0d1e28d834683f3089c0f9919c83e307e463c81f1194107e60f781f918f91996164926c8b3b35743308cd6866f0cdc6a7456589e60cac706872c853f47f435c423781921cb20e6c65b0cca34d424a8d1e837b172430341b984522a8205ac6730b9a32ba000c0b5000213cc1958d2300720b62069c619071902d605a8039037102d6561804b11f202d4026804f003a000433a83350ce60cac198819d04a60e940698d0517b632146168ca91a1a08fc2ce8eb10b0a0b6c68c85bd0572073468a40d39586034c05988f9016a0e940de804d009e012c00e80010cea19cc27984eb09f2067455c879b0b3a087c2c28565053e08da2b2c5691d62466211bc569074a0cac19a825309e605c419884f905a216841e28cf11852329475885bd095a2b9a069c00100d502d61958ac3009613cc0268171009e23e400089ab01a60f24614832b066a094c6408bd7194a08fc0f780b481a723e4561804b009e013419a801d0646034c61a879b0c2e08da069c9ab065613cc0b886750ce613e40ce80d3191e2f342ce85850b7e16f42568c9b0aca325a069c9ab06560cd412986750ce613cc19884f9033a23fc5f18bd10b3a16142df85bd05b612b45f780d317d923fe33a8673033a058c575823f049232d465e859d11fd2bae195833504a60cac279817113a126ae275832322820cac19a825309e605c40008bdb190a30b45d38ca9047e058c49689ab02a204c40f78c0b1996081c6864ae795d62f345e98ae717dd2bae5758c7d1936325c24282b504862af2575c4fb19ae3574573c1ed090a08ea561c039000201a255dcd0d157333c41e28d24956f0ac41bf8a408b4334946568ccf19121d3c2de81ed017e34b205cc19b017106f60de85a11a120f1468f45a187a20f1c68241bd99ca33a41e58cea8373000419a8323037206f42d0823691f30004432c03900a201a2369c6730b961b4a420c32306561c2e2a983870cad196624c870a859f19cc2e682cf0cb11c2e339870a892b19cc24a48178ce62e2a24ac5cb092a193a387cd2d1a0a38345ef46b98cea0cd419585c71c1a094c30346678ce6193c3288477055e199a34ecae7161e0b8c57546679ea633da2dcc4990c9d0ed61208ace81a70ae424285b8806719cc536400183fa0814000803301a60ed488a86668c5b18b467583d31a3d199e333833106560b4427984f9094a194a333c1cb06620cac168869d079230a466486730ce2199c3288cfb0ad218ec096846b180d1a76198832b05a219cc3388ccb185a04b460586670ca2345c2b484a188d618ea1dac033000208141da869d0942198466544a18792128234ecd19079233f2316c3d507ae33a22dcc24115790ed60198001040a0ed42c4c58907a612822c4cd350cc2333a250ccfd0cc233221dac0510072019410283b500651036498840d02fa05cc4c0440d93de062449d43b586460cac1c384390cae0cde67086611ac5034e06986c5066d071662c81c4866f081406983c30066))) (q (q (ReplayFast.packedGroup 6 0x46dc1c683710e46008600e857722ce008405885250736442c85e8f051c8a13ec7df45258afa15dc3f788c30a4a154434a87fe8aa31fbc46185250a3a051c2a891250fde230c292876b8a3a49fa2a8c7ef118614f443d817d1009127e286843f01ce127a292c7af0fde230c3b584330a4a154430585190aee15f4303915f069e009400a80f90f86156c29d84d501891f0e2b785810c7a1f0a3b5c7af105a1fbc4618695018a15342a3876b112f44941958323071920b641687ef11861ebc34a857d0aee15bc30391b700da17f42548624905b1fbc46187af0d2a15f42bb835510591ebe43d87af0db21fbc461857d0aee45543034893803a0254892887586460cd4000823090e322844458417114d21b67b981eb1f8921a6050811a8943128415247ef832e222c033887b0a8215f42bb801d002a01940bf880506ea181c26b853f0fdd218e4508419114d20c629888a686030d3c180482da2be181a410cf6d03de3c523ffcab90c0d1fe62c5803503ea441a3f9c0a117a51fbe05091128fd702845d64183873a060a3d8c7ef0a1215143a6877f0fe61fac1c8818510411dee3ce846b04b51b663bd86d90f611c8e43186471175149e3a6877f0e4623220c7c001066a0c8c11941838a4e0ff20bcc1790f22060c3d8417982f2063a3fbc19719191fce43481850fe51fbe3ff818510e9063e0c787928fcf136403341f783ee23fa2fbc5f70e691f66284850711351f567b8901703ce3ef23e1c39f0a3f147c23947c18d221e742b7858104b601b491b80c48f7f17e40ac47bb8ade160431e80f50c75149629287e68f670e742fd87f88f4b009400a835d0d0d1a361ce8527086e0ff2343cc7f01fe05622fcc8d51c05132e34885f924dd0c0618089f4887718cc1afc34322550d6e20c839084d710ec265868c818709ac1cd8025002a03ec1af8e8f1d0e0d6c34384cb0a9a146474a83c5018627da36cc77b03121fba061ce950186132c1cd8e8f0afa15dc61091550db2101c3038ea681873a1c6c383ed01861e92265c43b03160624610887086b70d7c012801501f61ecc3ea87bb08761f640cb87c306ea132c1ad838c8f67009400a80fb0f661eec0c587bf0a4a18cc45f47bf9062225c03e8d868f773a1c2be856f0a9a146c28c8e950bfa3a941f5863311351ece743857d0ade062c455854d0a36146474a85fd11260fac752435f8afa15bc1af87b302a21eec22b882d031622ac28d85190bfa22bc82388928f771ecc0a88dd28f6715f42b787d50f6e115c09b80e7204a1efc3d987c3032e1f6428d85190fbe17f43e685ef21151ece2bb801d069e457c18383010f761ecc8e387c103863e5a1afc35f0d0f1a1c21d868d8fb230840cb87c28d0f146c265435f81ca1f540c4817310da30843fb435b8ade0054346835f0d0e0d6c3db87bf01ce3964752822b1b0d09ae45a9125028e052400e8015087609ac2ad48b5916a19c431988c8916b22d4000832306620e7c23988b7054e222c1cd8d1b1a02007400a83c91aca353a45bc025002a49fc07c47f98a4e10023f3c39d24f11ebe3d7818d0fc91dee0be87e68c4f146c338839d073e189a3b5c01d01291c8e450924b10711b660c4886a8d6f1c8c3db4627829230b2300c1f503ce3eb2062c88b00cf019c06284bf8992230a238c3751aad019e033801d002a09ae21c806484d33f8c78d822b1b6107e611282691f0d07261b98cda83570f8c1d44067818a0e6c03381ab078e0f541e8909280cf031403383d117be082c1cd813b19dd019e2bb856f0bba0e6c033820b203204ec06240678736339c2bb856f0bba03141e5861520ce183c8348fd100ce079410482030ef63e341138d0280cf031413583cb08e2019c0d5839b097e33bc1bf8fd080cf12dc062826b079e11c40e480670c360dfc7ea4067819202cc062826b079e11c40e48c0703ca07e403381ff1faa38a46e68f9100de16ec0be877283f3186c0fc426b803a005403484710736180482b862703ca1adc80c820503fe3f3c79b8f8b0b5e12dc0648e2504d6371a35bc47107360dfc7e746018c4e11c41cd80670c023f3a313c471073603140d58fcf097e18061bf9018897f15dc2b784a888e311c425bc015003a0192238c1c9018a0f1c1ea83d1073611c425b837f0c363f8225bc37f1fb911c606283d107aa0f1c2bb856f073611c484990270953082c2ee447188e203141ea83c707363f040338fe088e3032405980c507aa0f1c0e4839b08e2019c6ec8e31005e01bc60381e5040a07fc7a38f9d044a3e1c020823f0d961b3c35b86b3012605dc03f40678416019a238c3d5078e0e6c30d902a8393072425f80c50c02019e00e9225002a0b6403380c50aee15bc1cd91f51d6210e423884a9096d12fe06284bf0416180225fc0c5073612fc1bf8d0a8c0318041e383cf210918061cd906107aa42ca25fc39b19e50e8e29e851d0ab107e60fc83c7079e407a0fcc39b20560f5480c41c98736339a0d5c39b0356415c1eb905283570f3c1e59064818b0e6c60381e5018a06ac5f68203181607247c78ce720c62fb43078615116e41cc20385e1122d072606283c5035607248608bed0736185467341c9818a06ac6038bed04060f147d285bb0092082c25f82090ef6302c0f2801d0042089c1d181f90d961b3c71b80af0dca072411e837f246609ca25fd01d078a) (ReplayFast.packedGroup 6 0x7940008c75064613ac19884f90b8247d46b082ab05163404239845716090ca60008c7503762f0a11dc00118ea08ec6a7829b1abe2f0c1df85cf193a331412080c1034908ee2e08d01008e000463a832309d60cc427c8051041648948fa8c1b055635842398328812f47f464e404799c2000463a833509e60cac19884f9198a07cc023804b009e01440268bf304a6327468d8c4105a208fc15885271ac612b42428abc808f33840238097066e08ec0008c75198a07cc19184eb0ce20cc427c82cf1ac20a9c1c48203244a28fc23991b0871319cc195833105a60b442df85b8859f000433983230ce20cc41674337800231d4339867105060a1c5ec8d608477025c0238001064619cc338833104760b3e2cd84a117b108ee0198d6319c219746b0409799c2011c04b800118ea19c41418287050a358486c8c1a812f353c02383370396346c2d6800118ea16346708cc503e6340401a83c91c2e06b2023c047193a47f433984f309f2025c3bb84a2812f34fc68d84b7012e338416784fa808f34fc0008c7519c20e24620823b1a3612dc023423b86560cc40e082d1102e31040e08d3f000231d46708cc503e613cc27c8d63094e11f41e0820d04750e2669f8ce107120f0c27d438999c2331469f81c106460cac1c483351a36149425f8d5f04aa090425b84508a4f00043398a2914da28ba292cd3f19c213ee3318d62897f000463a8cc503e6171433384b7878e3402200c03723350d0666281e5000231d40f38ac3193908e66808d5b000231d419a84fd064613ac5e18239080208ac1a0439f96ae46ac57c439d869a01f489d439b865a0c7c15241a583ea08940d242d785f20bf451b425b929a25120c1c0150d6903ee00891ea818b031407d8ddf07d6372a07dc3ef07e2418a062d0c11bd60fb483940c382fe062c49540678e621c7a00ac015096d00962428d6280430dec890401d8a7e1fca00ac88b002a230c03384bf0fce135c00e818300ce00840a3868d18fe148c3bd927f224a218c296853f0f61007600a806709ae230c010839d073e007464f853f0fed007627d8015804a005400e806903ca030c34780c50a9e149421c80b3004215f42b7839d0db205245758323066a000411883fd0bfa187c10188710a4a0e6c5d58d29195a34b43a789ab1911030e06281470ed62baa012c4390a4a007400a80690c46082c1018209018a15bc01280150b02096c16b84e50a2e147431d80fb01860aa42d9904e85af15dc012801d0b02156c29d853d0c9e048429387af05ae1c8a12dc0c50042146c313855b0db214ec12d92210f3916ce01082fd05f2213a2c9c4eb09e6156a293c02110d605f43fa4475869a055a135ce2318be4052069c3732279008601088c304d6034c29285770736160423a87b3229a1eec3d290ed18fe139432887e7099a149c663872321e241e480090f521f237b42c98769007e186443190c68a4f0084069847518fe136227dc183118509ae06980210f821a4413540d381a611d63f280210316230a0bcc2f90cd9034e8a480d300421f9c4618179082a453c411883110fe2214266839081a705e429180f5229e15bc3e0802111861f640a380d3224a14b420a85810c7a2f3c25785270a8907a63c581e903e607d40f38f8083d321b40f484748307062c3f241799116019c0108179073a060c5c884d883070084461888b09f6107401088c30306062c3e844fb8bda060c4458067095e0084461817901fa0e741fe8503106215143a6877f119219fc215834b0f6d060e0c181798042230c43185770ade05e42ee8179041605e410184fb0b6640d4833879301b2165c0f2852521aa0e6c84a8fa900923fc437386d70d9a3ce46f147938f3605e22d9c57d0ade17f492e817904162f7c0bc44fb907222842f685250c4217bc34888c8871708ac1128ff08497092c16341798a4a15f42b786230c3e1a442fe40d380420e2c06980c909d64534461817909e60cac00a919b02d9034e33880d30afa15bc2fe80010b661e4c27d87c3081e2f243d38bd08f8700042928c6d197a1e9e11388388f27149419a832b04b2354c5f48cb9081e090c42145b387361e4a069c39b0b66034c3c9cd110736000462b8bdb0a4a345419a832b04b232a41138243103116ce1c58793073e14941ce84f309d62fac2d98bd707c62fcc0008bc90c362f8c5e883c90ff11e4e1c58437114e14942078cf906460cac35b83c91a8e479c1c346b789e60cac39640d387160c8c19580d2871713ac1ce83fd0042230c2be86710ade17f4292839b071613ec35b88270f221e4c1138ca9080e32f23c9c00109e613ac292839b073a0e7c636840702a91e4600080d9044e32b235bc41919d215461f88baa89f7228c44785ef10550e2e4318d2880431a54010412983fe316a010c5770736009400e8581073e0084272812906a230841c683710ca2047c25684fa8253008428d856f0a4a03142a685190afa17f431040218d6e14ec1c58723004a1544313801d025215dc2c0864f230e00821c5c55106aa007400a837107160c1403446b78ab615443d085ed0ce203142a380292249154606287930a8e10e4807843311261e9c2a887df0f221adc3e645518aa2052444b47a78fa2061c3d347af8a4a0e6c870910b080e42f23c9c755201e1f940b988048aa305cc0c3879289f715dc2c0864f06a2)) (q (ReplayFast.packedGroup 6 0x32920e6c4f3065638343c081cd0592348a10fc047006a087c6568cbd07d232a42038b5087d3087c0ff84f306561cdc6914337874a2aea10fd1fd039b32d465683cd195106ae12181ab179906ee0fa81e7191d06b664483d7191506ae27e84f309d613e411f92a883331e4469440558002015422b8c6880ab089c1128bb4806b21d4023803519e234940008c6500aa13f419184f3065613ac0cc83c507a2343469d81ab0d1205b45d883fd228208941f69292835713f4275867107fa06ba0d2c335065638346614199808e000401a8c6509e60cac0cc81e503ce323c03589f70e5a348c3f986648333011c01a8cf11a4a000463281bb176100d602a8025000219d4338819901b233a401a859703ea182c69685a910ea06947aa87f90eb60f8c39f86cd0bfa1ae40d6859f089a2d5c69841a58002036443a8ce9074a06940538baa834b000406c8597006a19d433986710da245f40e68d310b3e18ec2fe844d0355066602a80250332182c1e98001043e31b40fa81a4843f0f4c000833509fa0c8c279832b09d619c410f833703ca07bc62283fd046227dc69181af059223b219bc5a9000211a45c9421f8b520f4c33a867103ea06ec3fc85d707c61d6c3668267043e17f42cf858b006a1b340d6873f0d7218dc5de41a5800231b40dd8bb8833300046278199044a2e8a0ccc335064600041188001189e07d40cc83a5018e182c0d241a983fe094a0d2d1fd19f200046278c81048206945d14199866a0cac50f860b03fe33e46408255048229aa02ac047004a000419a8323046601546278cf5044e2a640cc856919e20efc1d2419999e2000462781f519ea089c2c88ce90ce619c419b83a50c5a066467d80510c7618f4063828303521b3c372827306fa195c2688f5d0c3d0cde0008c4f19ea089c67484eb09fa0fec19a8323046611f454a4199874a18b424a865b19f90156023805509d613f41fd8001066a0c8c1198337033216ac2d783e908a20fac54a822718e202d462244519a6a02d464443e987a60e9431684951a690cde0008335064608cc0238c65066e34920ccc58f09d613f41fd8001066a0c8c119819907920f4c06c8791006a07d43a386cb0d9e02bc3b385510f22288491a81ff0e1e209464441998002066406c83eb08ae2a520ccc58f006a089c94b4055800219c46948c691a8600d42cb81f507a601540cc8f5f0eb61cfc36686b9035a11341f441998b5616bc01f80b51925015600a8d43000219d433985a51aaa01542d385af0b0a067c6494055800231a42cb80351ebe1d6c39f86cd0d7218dc0d64047802a00940008675066a19cc19184f30656011c0cf85c304020ecc05a85850c2a47d42c3860f0c3608cc22884531a46015427584fd07f606646748cf508f211f61f78ba28333005427584fd07f619cc33a819f0b0a161c05a847d1a5234c469a86291a5a000406c8199072617842d8869b0ec648645d5447d878a11f41568d1088fb01541f5847980020c8c27584f9244a11cc0ae80e9044e115e1148b9281d300041988323055619c44ad8a9d153e03a453d4453800232b46248cbd1972329465f8cc1033200d42f083eb072616c4314856722fa17c45618c0088a3011c1008025066a183c1958259076b013c94340478bbe011a04bc4eb09fa0fec198832b05b6025c6448c9319020cde11383eb1541025e0f38337012e011415c8d35007e35740638227017d025e0f38c3d012e30e219bca291436090419b423b89d613f41fd833106560b6c000867118f232b465c8c49197a33046528c23197e066c2da85e107d600d41c982b90c522c6c2b38633107d011e0128001066a0c8c195823b0c36082c307861504aa08cc8f380b306820f041da8451190233e402382411461114622984511912324c1e28407044e2a5a229cd2d066e0f1450f44518092090405f8a2d044e0f1469443c198f232b465c8cbd11f232921dac1e71912325c6498407044e2a921a0c001066a0cac12a8c4918da0364622840704822b6219bc00118da089c6a9423b841608e6642800118ae0cd4191832b1952183c30a81e704aa34541198d11012f09041138a18808f33a42038cf8804b000463a80971a3608e46a783370682306c6808597078234fc1e3883b0e0a467c0128c9d009233dc23c8477076a358a012c047012e346c11c8d4f066e0f0469f8341183634041e3845309f213ac23783b304764964620802516a50f0611c8d4f008e0cdc1a081e5012e000463a84eb09f233140f38c9d0b8608ec8fa847309a90cde11c8d4f008e025c68d8337000231d419a83231a020f141058d390c2e33141198d5b044e289a1dac6730b7e193a19bc2391a9e011c19b8c9d0402296219bc0150472353c33a8673066e357c2de8a590bb6221c2c243378bfe070419a832b198a09541da423b89e613e41d980b5095908e604b8d1b066e011c11c80b5193a08ec0008c750b1a025c68d86670b8a357c5438cc4847308ec023833506560f04026823903fe0ca6164806b05b223843f591ec8473025c68d8c9d009208ec0008c750b1a3314228833d1abe34041948d390c1a08e2228c097066e346a1e0cd63012e346c27984f9188212b424283c1193a0cdc3a443c1812e346c02381ff14ae0cde1e48d008477000463a81f51989025e0008c7504760cdc6a781eb012d0cde11d83411836) (ReplayFast.packedGroup 6 0x7c452c4047806a000401985d3041a009402480551a260cac191838703e2011c03f837f0cd232c2023c00106620c8c1528047146d01fe6688ca107aa01fa02ac32b06460e1c00085d3041a07c4279833105a205b404b805519a20f546644055816e0dfc02a81ad056230c41eb8c2e80ab000419a83230c3208cc02a8a1c816f31e41588c22812f13cc2758a41135a06140c08a4511ce10e42ab4049865600d400080330ba608340f884f3009200d4000832306620a9451c8047816e13ac33884f908de18fa019c047006a0094000832306560cc41c38033054e0b3c05d4033802a009401a8047034a0cac1918387000219d419a84fd0ce613ac3388bd900660134080861b0c2a08cc1fd8199012e16142ed922502ba015453b818912a9025e27584fd07f6000419a832304661afc02684f90bb2170c912806b02ba11cc05980550b4229e4074841714f901fe1bf8cc88067009401a832b06460e1c05d8025006a06942ef80330b7e170c03f4033804a00d40d2832b06460e1c30a84eb0bbe025c338867317b213e42398001066a08cc093833100660b543228055150629fc53b81ab85fa19aa019c0150ce619d430d861509d613f41fd81990b0a176c0198a5300fd025e0d2805d071200cc2ef807f802a0cd4195860f04aa185430d84eb09fa0fec0008323046619c43398bd90cea06640d585850bb208e41a0809700fd06ae307861b066a0cac12a80010646185411985870bb608ec11c8097068106660008335064608cc42888531036215420b8198834b0c8c33984eb0ce20a0c5ec80b7006e06ac00c81a48357005414180b7006e19d4339832309d601a42ec85db0b0a008c0d2d14101f104fe01b804d01aa049447480fe82030cac1918387017713cc27586570c36155a05bc001016e312c637828917f102de60b82870516300a02ac00100aa31245cd822b197101fe1e08ca880bb013c1019224808f00d40128d4b0002011c1068cb519aa0dfc1958323070e00dc027800118ca0cd427984eb00ca01740648bb104624504889822512ae05cc4de405d99e232d466a837f06560c8c1c3800118ca0cd427e84eb1a4a2ec411883fd044a0fb454540478002319466a8cb503e613cc1958cf1008e017451c82850092304202eccf1008e000419184f306560cc415280499a26348a023c0471a1a0c8c19583c7066e1c2c69d40478002319466a8cb503e60c8c19583310092011c1428c111a2630d48fe8387191e0b4455b404980a200041918331244a0a92023c00118ca335465a81f30ce60cac19891fd008e323c66a832b06623534169813e808f0f0c2e582d10ca100d60128047006a017403f8d0d196a02dc064804b00023194035806503ca07fc5d8800f191e089467885bb0092093a05bccb51a1a00046328335064613cc19584eb176208c48a09113044a1cb406185531a760f1c678407f80ba011c01a80b717c601fc05d8cb480ff01740238035016e2f8c14f8d470002319420a8335065632d48fe8255037606ac6478cb50b6a209436b86cd0d6201040008c65066a0c8c3388bb1046200b40378f2f044a1e644d58f8707ba01fc58a8a72816f06940e6405d836a009401a805d016e0cd4195829f04aa000419a832309e60cac275823122820734889821f0d2a474430c843900aa040210fc3350646000411882af0185073602884048187030c630895e836b009401a80b7039a21d402e83350656087c0da83290c26095468a824114e90ca60008c57044a2e9a0dac0b7006a00940da82af8c3201520dac3c9004a00d405b805d043e02d40da85530c26195c1be8d0319f1087e64283c91901073605b805d006a00940008335064613cc19581cd0652087c622872d019208c41578b968653000419a832309e60cac62b872d019208c45d382af844a382210fc04900ba351405b80b5006a0094000821f0c8e33dc38b871524ae1d7c37386130bae31b210fc025006a02dc02e80b5064613ac58b8a59060a450432b8b2d087244720e6c0b500020734157821f0b1a162c62742af800219cc279832b188a348c1669139172e20f464b421f800213f427984eb09f2087c0aa8667150e1714636421f8ce613cc195821f1a460b3489c8ba7107a345210fc4f30656199c54385c51a461cb402680c900ca2ee40078b4d1eb507360008c9b18e23464024858d067a184c6ae40b5800207d40f78c4480bb00d401281ff00d607fc27c81cd016a0cd4279832b0192087c02e84ad0d6e06d42a984d6843f184c12c41cd809e07fc19a832b065102de01a8025066a0cac05b8c7903fe013c19481ff1586114460040b7839a07ac05b82af0c3232e410f8cb109ae0fa465483c9194911460958c2287d307ac24a84971982308c5cd8bbb23f10abe2a98cb1043f0f3c32f8ca9222a330205bc32309e60cac27586710e5a348c02580c900ca01ac5cd9141002200dc88e8c01194a054405b897711ae32fc1838305032a04e431f8a551316134465841cd8002312201ac2af004a011c01a81cd043e000463c8cad189232f465286f317350abe02380351969087e65a8cad07d232d40008c4918f207ac2d785651952087c3b680af0eb2175a10fccad0aca32a40008c4918f219cc15791391982191c67b87110c161cfc65c86bd1949073601a8047043e13cc1958cb5195a073439683e987a6))))) (q (q (q (ReplayFast.packedGroup 6 0x23d2149c00105250a9e13f862e851f20d40ce81a101060cbc167424f849e390c11f8fba81070d74118402d805a020c8ce428b83ce07d47db4237a2920b3c8a48237100205cc3f0428586ce2122137c60d04ad08de0a486710661088e29e816c839b09dc61b41c78a7613442aa4179833e06841bd8286823f126426b401b84de08dc0bc837306e20dd41b1831b0af2006c01185830ca220d440088490446047c0cf81c7060e073440a42239002050c108819f0346067412f8815060e0a94142888701be041c17784cf1d863abc76a8c25027a0adc11186c1063107360e181071d81071e14581cd038e3b220e6c2b9039a3dca145cfcb039a3b3a142c01b0046047a137c17906e2218211bc17906e22184142814304de19bc11b817906e60d8c42e883510920d2413b821105c61be418c87890dd62034147889d01c6453c3f0428582f20dd4400426f82f20dd440088c502e60a12127c5ff04d6090c1208e1a846f0abc0bc863106361a44315852110ba18dc4584179804a004c00d817906aa08dc1538386846f05e415981a103460d5419c80290bda1e840a482370f6a104c3f4423786aa0e1c15983a5033a0a2c01441798ae2160c11b817904de0cdc1a78353070a18f40ce83690bda004c00d824f068217bc1e1862500ca10dc21c889503161f221e1c5790ae212a21a0c7db0682145c0c381730f521fec3dc853d0192156a19bc26f02f208dc0d081a306720cdc0ce8147074a0a2e00d814900460a2c08f83c285170c1414543c38786089c5fb812b18390f0e65d8bfe866f004c00d82a7860e01a2137c1a1034609bc1a7920f067109be0bc82370342006c0d1826f012a0ce2137c5ed0ae2160c1a983850f6a18f4153826f100e082c3128337030e10e43cb43a58026008c07c426f833e06743ea4179906a0e1c0bc819d033e07a40f2826e86831f6c0c588bc82f30d3c1a988c5102a160c6158bd90ba63c741d287bd0fae1f141a084c90a1212f43c186a702f10e9642e8013004603e40c5833d05f2038c73b436986d208ac1148f2686d336841138db884df15e42b885dc849f09bc31a824e850f02841294237805244cc1a9834f0af215c414384a9046d0cde19b87b4846f08dc1454337831620ba14fcf0f03de3d82145c013003601a211bc02922660d3c1a98369050e0e1419b82dd0afe15c40098023060a472414587bd02e6062c3f688590f7208dc06485fd0c490a2e2b885830c7a00a4899833b0afe067414f828b074a0d041e180e30bfa39521d2c19d1ee10a7e3da8833053e207428a82770c6a311a145c57f0ae20e941458e6b044a0d041e185fd1b050f0e0b9818b067a08dc31a87fa874b15c42c1863d0af20e94734900d200e119c21b8ff3077e3f9c6dc83cd02a21f121e0c3d3220d0e962b885830c7a08946fb43378ae2004c0118583033a1e343cf8797074a0f048e4863d066e038c6c28e57044a39a21e0c79f0ae2067c2c1819d0f2a069c31e83371e563dac0f78f12874b1e7c2b88583033a082c31e8795034e0cdc7b843899e6a0e947e3428780da004c011819d050e0e24615861501f23cd47e38e75053e0e961128dc2871301b41c4819f033a07a430a8f351f06079c7e3438980da15c40cf81a10b06203c409863d0c6a3e147e490450c160954825824110150a1e0cf819d050e30ac0f482f9101d0a1e03685830c2a2f640098023033a03e409b82870f7a062c78e8858850f39d475082871ca90d86009836086d3004c0598361803601921a0c6350fb50cf642c863511790cde3d486350f3d0cc61ba835522650cbe1a881a1033a08c2194c19f0036008c0d18121173a0492167c87703121f8215ec36910010ad618d82d309320b42159c1470ce20d8489942b18af2067c2c18ccc855f217431a88c4854f206c31a8832853f206c07187b4851314cc29c8b74850b45243f0426f90b618dc456424f8c66215a11dc277057908e61ba83e6846f14f40d6421f86f602840b441f384c2469a0f8ca550022466a0efc53d165600540b641cd856a0ac47bd41c79d9e0acc76041c5a22e444a0dec3611f7106d602b9172835b146421a855a834b16c40f681c6802b00547814199802a23c20c2c01511f5055600a8bae824f005436a40e9802a17ca05dc015108d02de00a927c812f00548b14053802a014a03fc0152395012600a91bc808f00542c24027802a009a01ad1710ae60f82019c68f0ef64792012c025006a00cc023807f009221041d286c5074a0cac19882d10da61622024c07f0066174c01a8001041a00d4019804900ff02dc05d80350066011c279832b1a4603a432c804f23fa06140f2832f0d6e025c00084fd09e613ac27c859d024e1d6c03f826f02aa00046258323065603241c380d9080e2bd203fc6cd107a2e7c37d8b8d00fe2e8a093c0010bae049a0c2c04f09e60cac0ef806b046e0cd419180010462174c27e84eb0ce20ff40d7861e824f312c3308c7082031cf426a40b7804a00d4019804706460cac38580b681d319d40de40bb804a00d4023803300020c8c1958331009e210405b83870cae02ec48582a500020cd4191806b039e1a741188c4b19422e7c1128a98817745544fb40b78ba647f419b40978b5616a46ae40558ef20b540ed4047808e00cc01a80550ce613cc27c8777038901fe06a8037080501568fe80468093) (q (ReplayFast.packedGroup 6 0x498a11bc7e3028608dc15a82bf832e21e215aca4311650ac604b8c5c831b02740c642398e5e491a11bc06711820e4c1cc83950a5e065c28287e310f2453c44f88a5083215143a5874d0e521cbc243812b08b506060e182be82872304033c06706c20cf2033c2d7028614dc0c0810900ce143c0a0833d07260e641ca8487046e1ce4337872f118e0ac422c41818966019a0a1c06703021fc425981428303019c25888030287050c19e8067072a0e5c3dc8d1d0112041435488a482870cf434a8889082a1574257833d00ce06042ad852d0a7a229440184170286227c07e82cf118d060628c88a5082e227a033c18110f20c0c45987e300ce231c11c81731005019e28b833100ce22e43378515056a1d5440143318872061c3d64303829e0d8216bc8b900cf0e8c26888b3067a0cc41ec8c2106060b5c03380e5118e20dc319832e86630e8c26888b306060e8c257806707ea10143fe406786620b5c29d851b00ce10542ad43f582e60c0a16bc2d70a760f640d6889e87b30e8c26888b306630c0c1d1833d0d2612bc20288c686070cf429d833105ae0f6418187ca87b30cf41988347a29e227a16bc2d70f590cc619e900f06621f1c20b87ce86630e8c26884af07260e541a383310fa61f1c03384570e661c6c1ec434785ae0cf429d83470a3a0fd43d184390ea10fd68a7833c868f0b5c19e853b0f961e3c181c69503590b5e19e83a309a212bc1c983030826107c1fa889108a21c6439782d71132106c32a83470f96393c31880df053d0fd620f8413067a0e8c26884af084a114438c871d08a60e4c1cb80790a260fd2212c413067a0e8c25783930732019c28584250e66116c06f915b0836115e16b87dc884b107c20983a3095e1c6c228441f867a061c80787c680cf142c19e83a3095e0e4c1cc83970f420d1c2f6863100cd104e181841f082621f220fc303084a107c446430387461344181833d030e114e80787d2885f10cc2ad4303830e0c0a20dc50f074612bc1c9839901ca116a181c33107c60cf41d184af0f8e106c22887190e5e0b5c18187dc85af0e4c1cc82d688370cc43e3841f0f9d104e20d888087470cc41d1833d0d2a46d43d643a3830e1f8a19ec18110f10cc60c0900f10f108de1cc8395046d06060c081890fc50606444833d0662060444f88b3086623a40be880308ae14f41608987063605bc079805302d90cf619e83a30d1e231a1d1c5f7118d0cf60c0889e8663130c198418d8132025c4c34181867a104c347855d08261a3c19e818108720e8c0c64413885e104c40188c7030219bc28888e9056a22e20c0c803087206043d6442f8a7a104c19e842f0872115a209c8b308a6117c34784530825117e19e845e831b1eb40c687e288bf0e4c83d44539166130c444433d88a60cf426a445388a6115e0c987ac88a706243f1817d100603d442f82fd00661a148aa88c7106e212c288863504c20d9c1af445187260e541ec433d88a213442578393072a0e5c44488b30f5a1094285818906620f643f188c70e321a3c19e873488a3134429d84af11660fec209c331118d019e1f9806708b10cf62f6833c846f08dc39c8486880b14541c9839922ea0fa631991ae87871a5460f43a58a7a14742ad4361a01e1f8a19ec71d07e50ad60a18399072e14dc25d86a10e720ad2198c39307320ca6319850d235e1c32167c50d059d0c0e1c983470c620a7c06f915b01fa1f2a16bc6330a1a1162167c39307320e5c337863322d2138a15ac399072a042424342b18c620d1a14fc45f09b611820eac601053d06ce13c830303660754013428f863a44c2142c2ff05ad08de1cb83990d41077e1ae9130817b02f403a41a399660cc20d0c15502d9057e1bb830502bd067e09282d881f303e446980fe833b028412b4185830a038c0738988830b25ac0728af6826707f409940478b3e179402340138026077a00ac013002905e6009818482ab004c0aa40e9802603a205dc013017502de00980b6812f004c04b40538026014a023c013008d009e009802682bb011490e402389ca05b200dc1511b59004e167840506c2008c11b82cf0026150400d81a1033a020c2bf857102f205741ac82c10bfa40441d283c282bb15c42c1863d02ba405a0bcc54100361a5a0aec19707d221ca009c013080a0b3c1b08023803605e4147887704c22122009c237080a0b3c0118361059e101411b853d003610e44b284af02ba0c6c19d835902da041405982851ca2037c09f801305ba04f43608701070221da0aecfb9059d008e00d886f05fa15c42c1802309b2135c07a873d0c7a0cf41858fc88047220c26786972005004e28e819f03460ac4474853b00260ad42ab40138026008c0ae8a9b01fd0ac62bc85830c9e0ca41584405859e006c43b817d10010fa631a884c803706840ce808300350b3e1f482ce857b145c26a428590ee0af414281790f55100e29e83fb8a3610e48f043e9834206744a4801a874b065c1d243c3903e21cc2f78866874b22f441785ef112908b61a5924b0bde08b21cec6230bc618921c5c039041909f613e927086c7142431a87750e890d060b5816909ca445a092c011001a049219bc337125206244d7433782e605f44a341f783ee0362198c38b1b650cbe289839c838f145c0e34319806e37e2171c1ff15850ade0008c688567000463242af964a) (ReplayFast.packedGroup 6 0x46c4cc89a706a210641c3854505ba1d2c3a686ef0efe49cc4b990ed222225d44a8810d0c8e06020e4c18b134503de05e81110ee200dc0ad40a395562dcc07b8b82802b0dd48868d2709ca2e540b68099006e005202cc21f0fe613cc050837b0292308437b81c922c20f641b080590c0a471a03ac075014606540ef801d1235077e051817f13fd028e0ca81df0146054c8a4841b1486130210dc47304360f820efc1df0a7e1fcc03a44f9938e1d144dd41d383b2074c18644b5919601f446f40838426020a0efc19703be109a10dc21b04a903ce07980ed0307026c04f8026800300040c141fb842600ea0efc07509862f1c0bf84b501a7084c224803b06e637cc8ac835303be07ec30580d289eb492c3a28a8489c744243a240f7899a0c0a03ac0f700ea062c0bf8195132627fc48d9149038a1cf45b78aff14862c740e68b6689b7097c7ff44bf831625a207bc07501ee17ac25f44c9832a237225fc0f72292130a118c17f127d03de03a823101ee065425f8a4303aa1306260892711ee0c0c48e41d586ea14fc0b68113172a0d4c0e282cf00c2075225fc17f01ee12d64e484cd142e12c61818a06893b148c07a8e4f13be037c8f8449b88322812116c4b513662754108825f034e08b2118c0f70316133408dc9a713320c0c4b140f780ea03dc610806d183e0c9c261808302360a746934215842a02c20dbc4c90a8903de051807506a203dc8868c7f09ca349c0db8375038a05b40ea80611c3906de6938c7f02fe046c2fc85ed036e106450341b7899a037c2838a172412282a08dc17f099a281c2838531083215143a6877f096103de0bf818b014601d41a88541097e03dc295893f02920dd429f816d08e20e1c08982cf00c20c3408d81b7046208d419a82170c1618542808447093612742e880e881ef01d425f818b01460d44261814906ea14fc0b68471070e044c16784cd00c20c3408d81b701ee08c411a832d066a085c30a82ab08c602344a844c382fe334a25fc17f03161cf449f44b781fe489201dc353010600ec69344b582fe270203dc07b0a8512c650b874513bd02461a68349125d022e0458090893f12d424f4467860e18fa224c6f704260dcc190835104f90f062c583c0884707bc05f407588462d942118075083a2d2a211c075084610645a84421884232da10bc215042e0f8219fc0b702d907ce19f81f280eb065c03a433d8a7e110415f8845013a0ac2198c3430679071629f83310af60b5c05b82cf038901d603a873d084f05fc4f9407580ea062c2a08449130501d61cd84b1166a2ccc0bf818b00ea24c44f089f113d20bbc26685310a8a0e443a689bd0e5e1dfc1ae8c7f08ce05644f580df0c660a7c8d283f10bda24441878dc480eb2ccc59b84cd13062d1c298854507221d34549877f221a109c274833115aa0b5c16780748963062c254d149130511268a486968737065448741c5a2260c9c22481c48307084c0c1409192022394048891c823749b408d427f807200dc1cd8b8883af400c7d981e71ecd05c60eb80d88237046c5ad817084d70d4461941fb83f645fa127c24f04d5075e6718f7503d63fba0c1c1d704fe060c19c418fa3ae0724161818e86c3084c1a891d70392182c0fd8232831f0dcc10983510672182c0c7427f84fe07641b042a78c6e282213ec293046107561ba873d061a0e1a0b8c11b13c605c2047c447011d045608a827c811f192c153408d83aa3c7c7bb81eb1ff1022e047808b0119023e503808f13a1128e7be900b03d63caa1cec623073a181a250c025067102360468ad885c308541704495a27e1a02243c1e71295121631a8b0488fb052c5d2447989ea2364071890488e717a4234c07307c1116e17e82ef08b5119e4e9874513e1117e31f845721ed047608e8115004d116e17c8ae488af2cec578863315d9114e1778a4088a309e416d4429888e12b208cc63308b901d608c80b700fe01d2213caf324e62d1a210c4290842109c5a4444989d201d2212c4470c5d107e00f8449220910161938b2500fd02ae0e182ba8147028c0ca8ad2814714fc0a9835d01560dec109911302da028c05b8c5302b102ae0a9841f0a7e0dd40b6811308e202ac212840481570dd4592835d0156003c07c8d26884b14fc1ba816d02262c940a48ad500fe453469384eb0529107e0ca841b832e243a170c07509d244320e6c2e10399054e0ca818b11b903fe00c800d01fd049e0a981d9024d0e8e1d186da88270ddc92f440586ea37ca1fac50d18990e56339918a80cf0e540c989228017019c00543a380ce1a8a1cac39507450f661b98351042648b437b43a39246061c4d14399869e457a1cac395201e2d021cbc36715b90e561ca8b8086c70be41b14395832a248a1c9d26d03b60164724436181d20a3a1adc371060a37ca1a3c52909950d0628c84330ea9050e34a8ab880cf019c0c58142846f0b3c889406780ce08dc46041718a7e02dc0b84237899a08da15fc53f0a46071211cc35d02b108de03388c10fc608dc2838347057d08de11b87e3057e05fc11c8802846f08dc45c43038a620d6a11cd14f113e019c4608393073211c452188a5011222cc20c83031a4e08e4393433da496098463143318892044c0758c5086070e541cb853108210b5e1a082cf813a026401340bd856a0de4291911309e202f415842b5813a))) (q (q (ReplayFast.packedGroup 6 0xd7c26e8220836f00545574119896646b408c4197802a2c2a0c6c015164d054e00a8152831700545e54181802a2b820bfc0151249054e0c08a8881fb00545ba40a5968a00560cb818b01fa005405281530462007425489a2814b05fc0db818d0149005624480150466109c290839a846712241cd8015084e02cc0c680fd08362d0415f873d167a073429840fd846600548a480fd130514c6589848912e908ce5a38489134d07661098377072a02ec000c21306ee0e5489e81d9000203a4119452fa2f6187a076c2bf01d9106e254841a8a5b0c3403644f589ea268a295c04d0241056e85a815a8a530dd470a452784be070c78345258c8e2c4a284d173226a015c0b4450789f2258a254c4a90a0e00540bf8197031602948a78ba113a502962a0840d014a24ba283c015095214840c644a98952127c00a847702fe065c283914f13e600548a78b3d01db0b0418d80ed130d141e254818b036f142493987870e8626640db898c8953062c00a84a9229e141a254c197168e062c0cb84a88a4302841ec450f80960f62266c1330469127604e804d1c911186566836b16251126286846086c732441b141198a1a046220fc50d223107ee22481fa8237143408d414b899a2d52043c49d156502160a5841e8007021c00180848a0f03f44d345058346036227ec4fd137208a469b44fd9ec62fbc7fd44fb8ada167c31e44618c72463c8d6846089f325cc0d3895086cf0d9c4b444f58c8e25d2258c4b112a6130e1328942896309841318940814b0a0c25880a509860074876821f024a28d416c40a589860a0c2588a35069e02940a944c38912130a25ec775097901ee34b903e80ef01ec03b89be885310a431d44a383b21142145c4a310420a2c25144f3a2de3d5a26dc0391395132626b890c8963063425844c182f20562258c17f002a12c40c5914f127d12fe09a80ca8973468406544b1802a15045d0840c831b063424ecab5002a2e8425f449b8ca643e220ec57517b9063620e818d0912126a0c6c18b12e503b605e818d01da29540b4449b883a065c579445f975233fa21fc20d071631ca20ec197031610fc24d845f002a0dd48888951133210dc87689750726070c20c896304be3dd420e898c8937117c244d14f0029117e00a8ba1130510fe0c584c917420052210c647164106de298841d036d106621b85fb07fd0dbe00c8068868b00dc321428d86de477a110c277068a1bfc11086e9051910161a98a0c8037006c73042218cde1bf437f86bb0efe088215fc18d057d06861bc81a0868f0c744c242d1938a0d1c4ed405580aa0b421f2d0b121061a64868433f867e45242f58bd487b310dc06543bb84ca0984519421981420ad410f873b022208641c8c061004d0d8e4da8173129d0d8656b81c314b90cfe19f8b44868f069c4da433f831245244d242eda4920b6a0c0c1a71489043e32382ed021e12243788180862740441bf90488607321c8fa839c85ef146c349855a823310fc08c42eb94460f948ff422f8bde492c117878485af0bdc92a422d8a7e0cfa0efc613019507761828f1c836b077431140a9815233fa03ac075077501fe0e2807e832b09e41554075836a171c8fe8256802b005403a819702fe2cd42f589fe80eb065c0ef801500ea2da459a8b6f06a60b5c57f817f032a03d44ff891b16ce0dd403f90ed070e2a8458e82dd04590b5e03a801516d212e40ef849f16ce0d8c0bf81950c8e27fc48d80bd1639077e00a818b132502f615a80bd01320ac208dc639188501fe1ae807f023502ae1b580aa82372b54886815909ca03ac16781c880ff0d7456a910d02b20ad427580eb00fe233a00ac197002a0e6c00a8195023623dc03a815300ce12e42979149124e10841c8411b832a01d40a980670a0e0d1c493811b121203d449084210625046e25c852f0e8a1e1c3a184210a8902ae17580aa8147191c5234059814203da00ac075002a01645a080a3166e12e42a0811b15260c0c8a48b4683931a940b540f786f2444c0b484e501ed046e8a4835d18fe443434b815909a61394275845f15aa03ac16b8405119e1a92051c17f002a27ca02cc0150316260a00ac05906a605fc03a801501a62f1c8e282dd0236028c0e48a43142e27944e4822d1415072625c811b06a6457c5e380d302fe1504876835b141a07244ee89b7138e069c0ef849b01b1077e30d89f709ae17547b041c981a612e425889c8823702843f9821f09ca03dc3528e4e81472f1c069817f1386283c2668303140100560bf8507014614bc25c811b0bd600540ef81c915c62ddc5948419021a191c1b585450e961bbc394823b24622c3407a8b7e83930dd46f982dd002a12e40e480f506c21064181831315510d865908b71154a08b63238c828393005452181c883bf12e42a090ed06b6290c269863f03922b8c5588b0d16fe29a431b84da839312e4297850709ea1e1c3a1854508322c0424f8b70823712e40bf85070a82046c329812313ca043432382ef1df23c142698691093a285a08dc4b90a5e05fc1b890ed0eba285c4ef811b093e282a08dcc7f21da141c08d854507221d343bf84f8823731fc1ad90ed083208b44e640a3942217ac00a80a280b305fc0c5807503922f1c0ef84b90986016408d41df9272268402c84cd132a0c0c4ae41c98316141c0e4852f0972130c2f5837512d2) (ReplayFast.packedGroup 6 0x17b431887130092169430880ca824f43b40af83051b12051c0ad82d305da0b0c1688377070a077c12c80cb06660cd430d861902ae113c31887130b4a049a0abc34d0a2a1e1c35581570f061bac0a7845506c6030c0a8865482af053c0c2815685a70ddc1648253063e0d548af42d18142392416982c9063e06740ef915e82b7051c0a7867721da002431f815b05a2190c18a82d70b690c5687686770c8618fc0a7800901ca3aa2169c37701423924164828685a3056c87686770c7e051c0a7800922aa0b4416982d781c63aa2169c6770c7e3aa4072817313ad0b468aa814721da19dc0b982a6852348ac2ae415b82be051c34a90ed0cee190c22787830d4e18fc0a7830505ba056a0c2c0e308a9056e00484d9029619b474c825b0baa06120a3c1470d2a2ae4876897321da057c1828147236e362455c896309f219dc31a8f710c7e450c0ad424b81f601a20adc6770c6a141c4d18951131a195c03a85d51e9a3d1c20e91f4828f051c55c8488828f057c1c28677060a43b40ad810505a212240a381fb080a290c321863f0496065c15f812b24d21bac1b48c3a849719dc31f864305ba0ddc2de858f084e16741a48783098e30dc07386eb0d4e19b413a829103ea0b6c7108cbf04950b46082821f05a2058c2f142d182be041404482ed043e0c1487681fb080a290c16884d911f90b4631f864309fe134c0b182d11ec9056e18a82d3091202240af835502be0c1416b815b00d1063e190818e86ab0b240ef8256862b016424442d385a6057a16bc15f21da499c04f82ec85ab19dc0cb82bf036e159431a81a70bde3af427d8eba85a70c1416e90ed091207ec8a78233032e0afc0db85650c6a0a241a481a70bde144440684950efa0c54900415f86ee37cc036815f0d2a12220afd1c506aa01b40af86950701057e21282d3238a0c7c8ae808906ee0c7416a810500420cec03686f702be1a541198635225a1df43c186c70dd6176418a82d68bb30a240b242d7857e0b5c0db442580da1a54876819685a70b4c036438987122eca140c4250502048222ac5d902e6160a169d1c506ee0c74169825103bd10c617f8fc7208207d479a42ed86ee0bb212ec3ed04ba115421845c78312061c48745ad8b5a171c86883c52105171e1e683c920d916b684d905f07a642c22d4c5a90b5a16bc7d042e785ce0bc430041cd8b66171c2fa81cd0bf91a6626c814b0d231a5c3219210810f021c2f9468d81ca16d2344c66f07010b7e2df85b905be17fa343cdb102a2398a340c33f070119d60e082868ce327ec0e389f88cd70624244455193d6062449b45438cd624cc0c489e68277139c7074139827604e409b85431e6104ee2a8813b18d5114e338867486af0bf4229419586ae065233ac98302e627ca338c17d031224fa051c0a314c9149633885248ce7408481a83ed1b8519ae0be866a8ce3062427a42a5861e0a92335c17312f115fe2c481890afd19a6167840a8ccf13a4799466589d21b72093c377024d198e0aa8c27004d19862448189014915de0c485768cb742f487c83cf220514962928b408cb31fcc272910c8a5b2b9c296465793320eb44c64627887223ba217c53b0d2a146421741d5834e065a096cef1206604b474841798d2a457a038d00f02f205fc0ea807089d7442433c4179a01e0d4c1ba80710a7e02cc5218b2522921cf40c683810be207340cb911100c5021e3138605039a021a0adc0371a4d045e14e815a80e301c41ba83532282195c2728b2480e301c41ba811702d901c60388b95022f13948a640719a4e045c5218353228213ac32c807102f1196601b8e1c86c30d842bd465782b245048c280228cab18d4934465185fa0292038c071119d193e64391f48c9b15bc0e185fc8c970d0c8fd44a386ee19342514015802a266a1b0c01506c10eee00a83ba867f005419f4647802a23ca321c01516110db600a836c8c7b0054606463b802a3022317c015177d18b600a89348c5700545384629802a273a313c01515bd189600a8b6a8c0f00545b14431802a10c2302c015157d180600a8ae88bff005458c45fd802a2c422fbc015164517d600a8b388be7005456d45f1802a2df22f4c015167d179600a8b808bc7005449d45e1802a27f22ecc01513b5175e00a89ee8b8f00545a145bf802a2cc22dec015150116e600a8afc8b6b005458145b3802a2bba2d8c015151116ae00a89c48b4f005455145a1802a2a422cec015154d166e00a8a3c8b1f0054512458d802a29122c4c0151499161600a89808b0700544b74581802a29822bfc015129d15f600a8a5a885b0054216457b802a2c7a2bcc01515a115de00a89668ae3005456b456f802a2b2a2b6c0151405159e00a8a128acb00545b645558e0e46722a8ce971cbe07ac7294545801a00643434543a07607ac7bf45419d6e16b47854537920e14da29cce7d1d220f24744453788f23aa208ac009022a1352299d1d10a63243c0be88e48a432d1c0be8189127907662f685f50052076226ec31b1bf50e261c4822704523652259c51d119912a66d281511cb5122600a89a4884f00545408aad231e2a9a153c2a713ae18cc4ee42a78c6a0a9a20dc0151522319c57742d1802a0b421cdc01516bd0d961b28a630c6a28ea1b2c6330c6e28fa118c36504610e0600a8b84857f00545334233802a2852118c3490702)) (q (ReplayFast.packedGroup 6 0x26c0c586530042016c269819f02960c1c233864321e9016e8aa805901360074050837b22261394277821f0d4a135c2374021a2aa016404d801d0142194c0c5837b2226087c1c3806d063e008402d86130c1e055c26b84cf035101660a2801d043e0b148aa80590cd645540524145833a087c8aa80a106f6051402c8219068a0a3c0e085b30b0a038c0eb8d89083639320ebd1610426032c30684cd04a507068aa814500b219aa0a2d155014a455417386810686028433083d90cb206dc2b2814504ca08820cec0a122aa0b740eb81e504321a0416382cb07b2196410880a5036e051605091550c7a1a0419f8689043e041400e80b302c2065c2f2818d0aca09dc11085ef24961df4377823b041e0aec32486bb038205140ce877317e2182c5f242cba2aa1982163c01d043e075c10c82c5824a0b120ebc30f22aa01640eb42c5803a087c8aa833f058e08640ab9135058a329c10584d70316194c32d42c58d2e18bc16242c785b2087a162c18b17810b0e3398dbd07d636fa15ec07123b907461d08156837b133c0abc1d1165a06f41cd89f706ea14fc691811308e20af44c681870e7a2464167869502ad0af616181d18b4627dc1cd81d122aa0b1448c41d1837a27dc1cd837d0e7a2c5c17482bd0d0a0cf40e29149061618fc1cf8cd9159e2bec54c81d116c10af60c98918837b0e6c4fb81bd131a06240c38b2d123210e434a8755057a15720dec1bd162e0e6c28e82ef13ee0b14038853d12322cb43f98685159e2a641fd843916c2155c19884d501da2d2a162c9f7032601c459641bd837a0b0e596807113ed06f65ae839b058606f41cd42c396c227dc7868afb0326127c48c80bd16b101de03b84b511c50a1e1438538852313c42ac428f851e0bec17a85b2851f1624178859a802b00543468582850f0a1c74583c51cfd0a1e1e68286851727b40b9897e850f0f4c73d42818b8e23720ebc33f00021a5c3288377081a028443484d709fe40fc2bf8169056a0b2475581d684ab475426e42518d0219840f98677038a03d427f84d30d2e062c24d421186860d2c2d0420f841e0c5c108818105760dec33a42218a2218f48fd81fb8bde06da0f9c55f02fd054e0a9860083c7137412941db847a098c0ed82e483bf14fc0f183a70959076629f809d12f5074e0bd817e83a30dac11081f2839f01cc23241a9a18e43a41e690a6831f017c1c8415f8d2a04be00083730a5a0e3418f806d02be04ba0bcd16f22e104be1b9806d071a0c7c000852d03520744097831d22b245540598205041601840ff818304aa38340bc9143024647a20bcc373071a0c7c12a855d0a5a079418e806d15ce0f9c11e837d0c7e13549389239050227dc6cd80bb0b0e05e40c280e301ca2c120c2c99f01ce25ca0bcc18504e205e437186cd0aa906167328e63079a399a0bcc271044a1b846bc8c131af9055e030852c825f0dcc8ac8ae70012450c1c6831f063a01b48aa80010a5a194c0bc844302ae061403a818f0176176c32989f70b5a04bc27a418f83fe09520c2c00106e614b41c6831f02be01b20bcc37322b22b9c004846b2369055e00083730a5a456457380090a2e0e3418f806d02ae156c0afc0c90351055e00083730a5a0e3418f806d035213bc1b9915915ce002428b846d06e64564573800922860e3418f84f30002194c296806d22aa151c0ab84f513ee082c2d6415786e600048aa80df00da0b741f3817313ca09dc5bd8a16828f0a9c0b98635024f18dc4ce409f801211948a34001813e3c7404f837307860b7404f8157028e0dcc1f380010c8a049c4b18ab10c6a498425786952369049e04f830508720b740ab814700021914093863502f2146434a815f0aba12bc930895082f3051c0938635060a0b7404f843902ae000432286950aba12bc93084bd0a0614440af894a824f051c876809f060a362400082cd02ae0dcc1f38a69034e1a540938ebf001204ac72c415f813e1a54093829082b7038c19741578286027a0a3c147013e43b40a18972824f00041658305013e43b41b9843907861a540938d8911d21714921828a828f43b404f9155025f05cc4ef409f8136027c08ec23302e6122204dc09b00020dcc1688bf5043e0ef4143409f8136027c34080010c8a43b41b9914f06a637cc0fd8a0d059a0afc0db81970aca0b54288924b0c6a1e0c25e86eb025e49a204dcbfb060a073c00090ed06e60e1c37b923f063e026a04fc00121da0dcc16e806d070e1bdc18e831f013e073c3b7809b8e76497c04d85c50c1e08341c581bf023a490204fd0ed05f20bfc2cd4001813e0cfc0008380813f0dcc1f3809f028e050c4d3414782e6027c8aa837307ce285a04fc09f0872032a04fc14704a2057c182815b013e455421c88e902f2092c1a34147a1da057c182812786e610e40bc86950c420c7c311859904aa074c2ee40498a360cfa000c127000246dc0af814705a20c148768048824f057c0a382d1060a43b4109804982ae053c89684548003057c1c2804901c20ddc00082c5094100060af8385009203841bb83950002095401282c68003057c0a3804901c20e1400082d1060a43b4305860f017636240ab920d0b4900061bb800103b2094414782da8093057c1bb8049031e307a024c15f028e056c16982ed05a20c148768377024e0e3418f915d0c0636240ab842b089e) (ReplayFast.packedGroup 6 0x1fe03880a480df01c463f8239221a037c272850300fe0a3c61f80870d0201bc2cd858d083e1602043c037034101be03f801d067e08e463f80710d0203fc14782d306120734043826303b60d7c30086390bed016e1ff8472808301041cd828706664162020d0c120e60c5c850403f8c22010414d80c90586016c049803f1c7e0cbc719403f853601bc061804d007e3aac05c8def21562e2c7b440b9865e20246ed8c291e9101be1b59004807f0a6c061804d016608fc0678def21564104017806f0b7607b41bf81370ee602e40fc8e9b02c203347b48e41239a43f424c865d007d033e14d832f0d8640b2061cfb5065e3e7a049c04d01923f5c7158dcf1f2641f440486d70d9a029c79f8eab0d86408202dc04105360b0c05985c9026604a4218809300b63f5c6e78f3f1832408202dc1330b9204a4218829b01660cbc7f18ddb1e92016c81680a706fe34ba049c0c30aa64402020c29b0192010402785c90eae033c0498efb025604c474d82e32081024e1978092819f3b7c0958e8105c604c481040939c663bac0b18ddb1fc604cc11a8f4900b607d44d4813103fe40b2020c0c905ce02cc020800b01260cbc7198fe31bb63e7c775806f0b5e07ba049c0b3200a37bc71f90ab24d63ed403785bb0ee607b40f281e7208248947b4829d1b120b9415d404180820cbc0218e3e808338cc0208f9e801702cc1738313200a37bc71f8fb51df63a6c017806f047e066c067800b23de49ac0494313865e38cc7f18ddb1d1a3e7c7758809005e01bc0cd80cf07450b9e0598fd71c56373c82c8edf1f2641f403785bb03df058c0f7877281873da480280b30192030c71f8def046a0074112862b047e090c7da90fb0c261d84036831305cd030e7b49005019237bc11a82250b56030c0be926b0b42013469383531a2630cc8b243a187420f4c855831721950f4e1a4832f21290e8683e9059067a419a161c3d307420b0c1a2905887a741cc871832f21410f468358de507e208ae1158aa0879f3f6c7f5832120050f360de83cb8c6a138a1e4c3ef1ba10e5e2a5896286cb3f6418b8fe486af0d5c18b836485e714748a6803396821474886814f155605f4508801d059a0e5c56e8b8304c200cc5bc850d05fa10ea019c033134605f417980ed14210bce07a8c7f0d1e28445558b6917062c1c00e82f306622b72019c0330a2e113421c89a318fe0e9407a866707fa05f45078a011386276431a86710bde0d5486f84fb21b500ce01989a285170a2c0be818912710f1e524817d13610f160be89fe824f049c4b842c3874241f20e0c67303820b0a1dec31b23110eee505817302fa25f21d8c4a301610d0e5db89130bba0c6c1019188811b3aac04641ab82fa0d0c0d5855080f7052c26c807a875f17d40e885be81cb17a407285f4875b09a47e642318c6a08c21d4d03320360cbc81343a787be12e21d0c157064242aa1b5c32f1fc5005631f801500123a6204bc9870a1e025a0d3c25f034d0da61b58369065e055c7ef426f863649120d3c1a7023d031e0638e92814300240504213949618cc52741e384de084c0f1434b869637a46ec83211b990d2e1a58dcb065e375a1a5c34502ae371a0aec1970c6a0e0208fc1191e3e047c78d83211e31047e1df81191e3e17042e58f210cbe3ca208cc11f1e42046478383a11e31046608f8f21074e046475684971e360cbc78c41199e32047c790834b065e3c6c0e58f291b2604642268f2b005e162c176815d0c321b5c791873f07e20ea208cc11909b10e9e1a5811909ad0d2e08f8f21069603621d0c32f23fa3c6a1a5c3491e31047e2ef8f1b023e036418b8f18823f04642ef8f1b1e320c5c06c811f23ce184430b843701923c947918d931c0a0fc42078606823f3c5c09b8e4b023e04c4756411f89b211ac793865d023e3ca208cc5531e550396072811882370d2c0d382f501ce18e4356811a849309241d08243047e3b1a1d0cdfd04823802124cec11d9a09246ff439f82e62372081c18702050e6e84a832120cd046608c9178872b0d341a5896287230fa4386438b864e2f9c26e4377867a0cbc835436fa1020a1c873429189d20a421b5cfd51fc20c847fc43699fa60d147e74255864e0c6c12a43659fc23e740f38f46811b02340b882f1050e0d5e7c88fd503ce3cf20abc3d502ad0d5620b815686930f4c0ab4345879e055a19ec3cd02ad0cce1e58156865f0f240ab4321878e055a18bc3c502ad0c561d8815685ff0ebc0ab42f187ae055a176c5d502ad0bae038823285d30de433142e78c4e1682172c35d0a8909761e9825c85af0d6426042d58ba61502169cac108c10b461fd833e806700cc19f42cd88060cfa165c51105d5086e039821a858f04ac09b8ed2858b147472880370ee10aee10f8be0850f0f440ab4277877618ac131858e84db13140ab4269867e1a5a132c2270b2208fc13686e30dc21d94057856284a704dc0988e4684970134125423b809a2954788812084430b3c065421f80220dba10cc3710619084603980ca841f11ac0ab8247050d075e00f8019016107061f788d083530eb40ab419f8a06145428984cb0c4901d61bd916f02f201d41568b86833b18cc242414583c214ba050c63f04b60d9473b409b84d2016c6cc82271bb5016e11282291e910166220851e80430bfc1ab401da2aa0cfc10f801d00b2)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc5738b8f069e005401e800b093a052430a85fb042e016426d808d09ae136429f846280b3033c0bf80eb093a01a2020c03f01d60dd45c7834f029209f201fc161019e05fc07580f701e600fc1ba8ae7171e0d3c00a803d001612740a480f9008218540b880ab06720a5414b808d06aa135c26c80590ac902ae05a81bb056500fe067817f007e097c2d3404181f2033c0bf800b01ee03cc0758375069e005401e849d00c612240b0868102920ffc07f842b0efa1bbc2b2811d067209d40a2804109ae04a42948355020a00fc055857a825320a47d4411d856e079c64940ff8aca07ec34040f9819e05fc00580cb003a0874126856b0ae6179c2ee861e81ef033c0bf80eb171e0dd4005801d02920a4c065821d0ad63d2a079c0eb06ea2b9c08f80f30a5211c408980cf02fe002c167801501d600f424e8063091200dc25481eb1b6e45ec307868701ee03e473281511b6503e6203836481ef033c0bf8015003a0d82079c0eb06ea033c0bf8ae7002a00f4005801d0ca6062c7bd8ff503d64024122860f1fd2404c203836081e3002c11040ed819e05fc00e818081d7018c2bf80630912062400a830f0c5a033c0bf800b003a19340758269036a0392075c015019e05fc00e864d0c5a0c3c88d80e584d23e22071c01506ea0c3489b40cfa3ba05ec175855e801b003c00682b0819b0c7c20940c985f20bbc30040c5889612e2061d0cf20d6055c86240bd89fa031455040b9a0ee429419790e6810f05cc472407da05e04dc0988e8f08023bba038c17b00ab0154807800b073d015600581d2807f15c400e856c801710e419f838100e210e404380a5001610e40c08087087200fc3288330807f00fc21c843702fa178201fc00b010e015421c8437030219ac00a803f0bfe098407a85b905be08c201fc015066208bc03e848901ea18ea005c439086e159421c8681082a002c05c8439001606dc21c80550d0217bc2918c5d228203cc18d831f04b2183401f408780aa290c04384390d02002c20a80b9891214440db80fd07ba43fa043c439086e159202ac439086e159421c86810a22105400581b70bde492c3c287210be2074402a4083a4961592038c439001606da02ad1f301f9008e8219025065e40ba005c055004610e42068071001604cc0414071801601c4027808706ba48940ac4087804610e4038800b00aa12240279287067e06440438697071e030c80540878ade05dc3144055801601c421c8015003a2382011c00b00e210e401180150079008e0118351087201c408e815905ca4892011c43906a2002c03890ed0046186401e87bf023900f600e8392804743b48db88e0801710e406680c900aa02e40058ae709ba1834043400b8872015405c84370046032406680710c26186430d88db0bf20b640348e49007a01440058181091209241b18173025617841768d8107e239fa05cc05506a210e40118071067e10dc1c59137061a00540cb80cf06c501560118439081a015403880230192033421c80b900720b6412a8168817308d430686190171015606480710872015400a821f017a2e24193911302d214fc52a40bd8872015400a807100d2076405e405588721034011c0cd00e210e419f843706ba05640318c7f221a00dc689806909ce139402882e501c613640a5869720f60f3c011805504c60eba071c4d921da052c25286530316191c77c40cf802a122417a80cf033e05cc2b382ed0799033e00a840c819b03240f140c384c60292038c0710c261834061835109ba0e32061c43900e21834330833f18fe244434c40bd88721984064835d221a056427281c880e310e405e80710cc102f60388439067e31fc064805f09b2052c17082d70d2101c621c80bd01860c1c1a8807101a6056452184d9030200dc07c814b03ae0b8c45440c3887202f418280c30302047406484710316194c26b84ff200243c41218e3c818710e400e811c817b01b430c8e028173093c2bb856e810f093c0c040558b0207442be40238af207442f94015802a05fc15e81f3002b008c00a80bd0cc1008e19f90ed0e7a005405e848900460b7402a8681032e14540a0868901c617942b2815d01fa12ec1ee874524c214d43be87830e821b04240813c80ab1cf40118305056a005421b92250991008e00e833f21da0ad439e8015017a12241bc9137070e0c743408023086e0f6404c808700aa055401b84c8810f0cfc00a80bd09121cf48768379226e1a0401180870c8a13fc0cb815d161d021e1ec8099056a01841744023832e06dc2b2815d02b5005605c8023010e19dc39e80148173021c011848921da1cf41a6818901c9008e1bc806300e207cc07b809901723ad40d98111004502e6038873d010e19dc31f86970c8613fc26990f6810f021c05982bd03e5021e0bf82cd0701005632184d309fe005203fc2c30aa60e82037c17d121d004e16080ed130e0c6c225801280c701bc03f84b301d603c403181c5059e08ec334407f80fe021a009c0370025021e037806380c60c6472840638a7a102c0b6804b0636018a03fc06f1f7201bc18d816f044601fc18d8223017a0444162407f819204fc728406f80de01fc04380b906b2007413b80931b12047a05cc06f00fe021c160801d067e0e040db82bf0302159417d8330812706dc0ea82be810f01fc0c9817e80df01c4342806f03e5) (ReplayFast.packedGroup 6 0x740a0816d013a1cf40788099064a0c6c23e8027031e2e6401c926d061e008415281e90141068601f84ab023e068422b411f835a047c1a48317215d047e82e833d210103a628883bb0c6606dc0e887830f0a1cc4390829f08b2037c270811f07f100ee05180fd095e00940be80e90076003c00f8181141607242a185210a1607440d58c770721072600f819a81d305f407e85ed0052012c027805f03b2095c0788a0b0a02123422385d101d2258409681d113fd04b67e88fd5067a3f3a01dc5ed00520094078850108fa10f4013818f006e04a40c482fd025a00ec0e8899e8077252c4c7899105da143401d412d831204b408f898f06522642096c1c9025635ea051c5ed0052009407884908123091c01280c301fe17b401484d5016e03b430a80f70c160714065804b038e024400e816d013203c4192837908ca47a43298027031e00e4470830f004204b40f481d30146408a048c0b30a860a2c2908091023e07240958d7d1afe0c5c6bd411f83b604ac08f81cd839a3a4208fc3ed023d02460258029004a119401b846b244a0f6c039802704f6073c04881db80820fb476c81d7867a3b72048c1e50a2219bc09881090216024433f87850f0e1c840eb81ad07e6076c8139093212e3f7410281ff027203640eec2410b29076e197848308fe348437a41d78cde0fb40ea833d090611fc67682ca83ab406482b905b1f9e08140ff8f371f16089421141cf8a22072408480910cfe1e1439083f907ee0c5c1a48dd88393362c6c783171b19071e09481cf056107162f6802901da030c07f8025038a00dc4858cff002e00640b58533249e11940cd41c5825214cc0a0816d06f6117a0d8c1b1067a0d246e38f371f9e029c0fa8d2e836303640d781f504e61b8c36680a704ce37220d7cfdd065e3f420d6d0cf06ee426209dd09b21a20cbc83641399f320cbc7c6411f9cfe0cf473d40f18422493a061c0ed01e2186430a80f70c1601fc028811f00d601944858039077e47f40d78c87038a030c0d8845f1ade241a078c61501ee002c03f811f02760efc12391fd222a06bc6438107094e00fc07883bb08f6150c1aa81ac81e300fc089873d173203c40e3803900c209fc09c81c90141074e18b834904a640aa096c12d058e0736744832f1cf9071e0e3830e83930b741068020838f06c418541c5a2fe0c6c89e41ad83a209b4831407f835a01fa08fc11f048d06ee0c98702836f143433c41b58e121d4c0d241b383da489a05ec235017906b60d982f1035906ce0d98333050e415a0d9c1b320c9055e0da832102ae3a2a0dace7f068a39ea0d9c321212506b603f834502ae414a0a6c093029a44ba061c0c306de0bc41a4907680ff01fc8319055067a41c203fc07f21220cbc85f407f862e0d2484f401580fe0052019c0330029069e17980148027004c00a41a19e1a00520cfc42f0029066e1628014832f08ec00a41918dda0052040c081002906361488014813f027c00a415f82be0052097c12f0029062e9148014830319a400a417f8cce005209dc13b002905de332801482df077400a416985ee00520b2c3410029058e1e180148287050c00a4161874a00520aec1c70029056e0d6801482b3164c00a4031806200520aacd1d0029054e3dc801482971d5400a41418816005209fcf1d002904a67288014823f23a400a411da3a60052083c53b002903fe2a4801481fb134400a40f98a2e005207bc68f002903ce29e801481db1a5400a40eb8d260052072c4330029038e2ae801481a7156c00a40cf8ab20052064c557002902de2a98014816b153c00a40ab8a9a0052052c51d0029024e28c8014811b009c11680b71945020e00a84350dd901ee00a853b0b9a173c25640419db63b9c1978ef0807f1a1400a403da01e005201dc63309d5005600a803f091200ec0c6801504660104340810700f60054119914f0f061b2401e80d301fa0a340c0407b8076033c0bf868100161b040c680150466041c177804100f631fc69385f101be131c09e407b8082033c0bf914f002a08cc1b6818d020e0a2401e877d0d8e059404480ca80770104876803b0912005401fc173046500ee067804102fe00040c0803b06a60d6c5068197057e069c0db403b807e029487680cf02fe01ec1358015000208cc067817f001600540b98489019600ec172821480f70cfc3288697007e033c19f8b47002a175c2d9817309120d740bf8635001631fc88681590bea18fc28180df098e11246fb90df04ba0f2a01fc015007d010600a80a5007f05f4119403d810606da00ac0cf02fe005401e82690ca20104128800b061640e417883332086177c817403d819e05fc01f803d0a5211c40898099031d010600a804104a20c2a020c651067e09a481f807b007e110432880cf02fe002c13490390082125c02cd02f062e4092020c0cf02fe005401f801d0302063432883ad04d207640ef8ed701ca0ae412090510926413201fc0150ca6062c01f826909ae13fc87c403f802a033c0bf803d06ea444406486530316002c26b850909fe429c863903d067a082c874403d857e03ac067817f007e01046c48015007a016407681b70126149a02cc0cf02fe00fc0208d89002a00740a98605023e097c2d84041807e038c075403f857e00fc067817f01d6127402088db00d101060208335065a00fc0758375019e)) (q (ReplayFast.packedGroup 6 0x15602a800b0131015601880f301ca002c076806d02a60dd41c6831f06460154038806f00e611a423988eb249e15ac2b992750c3a08042ee407186ea03b41c68323063e2b9c2f5815300da03cc0a480cf031a03e404f847919fe2ea403a806b0416119c483815701710156018837501da0e3418f800b02a6055403680550c220ecc93a845e80df00c41ba815501e60524055848f09aa0abc0b7800c80ab00c41ba80ed071a0c8c18f80e50016054c0aa806d02920154055806b08be05bc0ff81f10436123a02ac45f00ea0da4060834a806301bc02a837300e2050c076800b236e457c018831f01520962037c079007a015603789f303260152037c17b00ab002c045805500dd022e00588e480f3002c04580ad030e05ec03c892c815b002c299807111c901e600580ad0362184403c8d711ad60a6c1978d6c80f3039403c41b181ca06c403cc9ff00f224fa0d8c00b1aea01ac6b482411ace080c8fe8d711ada0cbc6b541af89aa02020cec235033906b686d90b7062e422a0d5c00b004d06761c481ae80ef0ffc06c83d121ad00c60728077006105d605280ed031505c684e90b3069241820b6c041025604320afd08d21760c5c86f40d582da035407441479dee0d2478040418082057c0a38ed882db04dc08641679ce239b418b8e6e81430de4050816c81e303c4777415f86920c5c774414783ae010209ac2a7028e05cc4b6863312e1049600684d480c71a7c00682d91a2600e4092801d00c6032c3628167020a043409b80db0ac20404090825b01da2b9a090c12102e1049616c869f001a092c24b8105026a344c086821f14de0b6401c819b024904d6007815f0971049619b812502e205d40fb4125826e036c1648121833a0d5c1a4833d1e6d04060068101061d043608681cc810f021c46e400d801a01aa06dc1250751025e1878021035a0ea2006c00b0196002c01380ed043e003400581b1004e042407e84af012e0b4402583ff244a17b430a85fb120618c410780db003a041409a8b47072a19ec3c186a7026e19b41768a50820b002c0d5810481b7048419b80db02560bb477441b181fa091a006c1b10016009c00880ed027a00e40068e110a0a06f64b18189152506e61888285024906c60058027002203f409e80391c2206e40e081bd01da091c0d841bd823206dc0de41c18016009c0088247002906f66cf83491b2d06e60058027002204f4708803901fa091407681b1023206cc0db8d97062e36620dbc3ef037106ce79f83171e9106c60058027002238440068111036608940d841b38222065411381b19542258c1aa8189151906be0e08aa0835b0c3c0108124835704b40d0c31706923f820cec1f506ad06566e783171bb504460ca811107de08aa0cacdaf062e36c20bbc00b192904f600584be8213002c0844125824a0c5c1a4902a802f003c00b8068812f03e400583fd07be025a09ac189096104be0c4896280bb017409985c30685049e12081b2824b407c19e90188247002c05280d282233f8c18b8fd6821b043419e83491cf5043674583171cfd042607f8026820b002c07dc1af1fdd03d621f8347061503461888451061d032600580ca817b013c0684081817a002c0718615037a0202061c19d024d02f6005807f017a002c0648107048d02f600580e300fe01440498011028902060058177010202f40658209007204d204ecb6503a22dc2014c5210c660eea013c15d004e00a450881a702e6268a014c15d004e030c503815d013a04240618027005204bc03680f506e20c141c6831d14be0bb47808b4f076a0b6a07ac15d004e027401482470ca61084776815d004e02740148ef5062e0574013809d00523b8a061c1a9018604240ae8247004e02740148eee8187027452181a902ba009c04e802900da091c84e8feb1dde04340958e8f05c63e8c83083492166082c10382bb1ea20c040f389ac813b05740618027048e02dc04e835501f205fc1fe8b3481e33b9418b8ef681b70a2c0d4847a818705f401380f902fe0ff41e28a0706fa009c1238355013902de59b817d140d027684e803b835200ce019828a8053048c03683050495009e07980e301a603e426a401b8a02123c06d80e88023009c06180b5016e17b401280290022123c078919b001e493a008c03b0bda00a407b861501da009c06180ff016a02dc012809d0036004407480db01e21402074c197059e14aa008c4d501ea028c2f68029020a12bc012801100c203ec0928039032e03c400e82790112118c15484db032a0b7419d80e903122d1c215877d0f061e1439286c10dbe04f40a881a102222a4a0d0cac715922b141ee8355035214d42084111a4f62942074c01d12c6260c4d383671326144419884c30c95006e00d80a390221a9401b80a08037135462e804d0bda00a4012845301e2006c28080a12301006e01c801a81430de40888236803713542f68029004a018407d8311050a03c400e8463023e006c0c489730c6a2f144cb83551321006e0598b47130631ec00d81b11456097c31a8a36813b009c0768401025202660dd82808123062446e403b804e1b1406140278c1603dc30a80ed018603fc05a80b7038a024407e80a300762d1c0138b2f0c66047c2cf86830851009e0e280ed01ee030c05b80b501fe1854305809100762d1c05180fd095e17b401281a101d2) (ReplayFast.packedGroup 6 0x303c0648051092201cc1d882ac8077036c73980512449009e0408107021206ba011c00b07fe067200ec135000a04ac7428e9306923a72002ceff1dc20d2477940038016038c03c801d004e00140058003062e05c424c8023007602f47d1403b803a126401180270006001418b800b02e23d3c7a8815d020e048c85e8feb0166079c02190b90c1206b41f5826500ba38d2011c01d004e00140058003062e05c401d8ddd0046016a021c317003a3d3c7a881e7009a35943458059036a3a3a002c01d004e000c025805d016641847168043081210b4395919f000a11dc24c83b70b6e423a025c0530007002c837800b003a009c84e8ff70166000c19790d31e9e03640d584d51bce0fc40d6818b0092182486e804b2072082c1d9864f1f56057c0f381dc8097002c00e81ab09aa041c0918499007604dc3458e94804f125c03c4003801642747fb801d009a02cc19790d31e9e03640019039041648941d98e951f56012c6f340038016007484e832f21a63d3c06c85971bce002c7fb801d0166089479c86cf0d66009c00184d5029e054424c804f1d2901760058027003a13540bf802501c2123c052849900ba0d2418b90b31bba016c09b803b0d163a3a02ec00b004e007426a817f01060094070848f014a12646e98fdb00ba04dc01d868b1d0d017600e9061067a42147a78f41009a0164036820b076605442438f9680b702cc00e8059062e01347a783b3041648947f58e8f1f463d44025c1e7044a3e1c36786b32351008e84e8ddd07da418200ec031003a01ac02d812b0262008c105805d00a2242c025405d82da00540ae818b014a01ba011ce79204a40e4485831700a201f200ec00b003a0324706802280973a1c74a83491d3d008e2ef8622803b01e4005805b020e0574091801d001605c409581311d1e40bc33e8066803b041c091800b02ba009402d818b02fe139c2768049025604c4256804b021a008c8c6867d013e4894183815f0c461714014801d0739012e00580c9009601b418b8e95006e0172036ce87204a019e105922480bb041c091800b02ba3a5481c867d1ac9016e02d80311ded016e7728415028e177c078405386aa0152027c68b00770b7401c803700da01840318021050a01741de89128067040c043402f825a068407d402b81b20c5c19e8f3c80333e1c0539056802b005400c401780ce01c200ac031019602cc0188017003201fc26a8025007605c4030805b03220f7c0c783ff0c1610641f180ff009603840e38071020a03b40f2801501b607fc102802b021a083c0778053023e024c0208075009e00cc11e810b0b2a07547a380d905aa00bc1e0402b806200ac0a88963044a3cdc7a380d905aa0f0202dc03101c201fc07f80f90022187c02d8465003605b200cc07b01160062049c03108b60c2c06d408b80ca02a40188d6f0a61006603d8533006200ec0388019006e04340a881bb11b901ee018803b01da05c2038cdd51bb20d246e340679bc20cbc6e4403b800a01ec0334005800a015200ac1af010200340308031026203540204005800a01e40d78081001a018400a80750ca603b40d48071075600c401d80570a4a04ea02bc317080e0cf483f403b835e02040068061002a01d402b800500f203b40d480310c2a082c10483ff046a0674045813708b614140778317080e3a0a00ac07901da00ea002c1a9075601e40d78081001a018407c8109006203b4307860b004a041400a80330292015c00f84452506140402d83e102821064051810d0116089c0028205026e036a045c071025e2a3a03dc1a900a901e60d581ae80eb03cc050405781d20602000c1e50132024c000811d01e6015c0b281250e7a0ffc03c8096809f0e9c0c84017824a01d2000c1e50002026403580170971011e1ca8299168d00060f2805701160264035808100c60494083809d0266013c91283ff032213dc256807b24b2011c52981f7055200040dc409d83ca01ac040800d00ae022c04c8063020a087c090803900d2060c13782c10cfa05b2045c08b0133002c035408b81260ffc0c884f100f31854069405783ca21942ef81e5048e01e4045806b09161b140e581e5020e47f40f4830f0622034439e832b029a032415680570761022e2ef824700f2122c36281e5001a041c8fe815518aa056c0f48383070a03ac1df802501920ee4643814d016205e4000832d061a4894155407983ca01d6040806a80df19f4485405580aa01d403c8b7100de2c041808b2101162dcc0368ae707320c1c1ba8ad914be043c503408b820e01d402a806f16020c04590807916e200c4036819f02d20e64183809d16ee2b6418188e114be18cc0e18f9480df01d402a8031050601bc0458b7302ea26640b9806d180a281a045c06f050601d402a808b043201b2045c06f14be01e45b8807502c61d74552811b16ed01be03c807500de00c426a81751332022c362815502e6281a045c079050601d4018806f09aa05d40048b7101ce0be4045820b02cd022e018810c80f301d4018805501f2052c0138a0702f6247203ac055006201d40b080b680eb26640c48b3680e3069c033406f80aa00c4071405581da015459b819302fa062417e891d140e266401f8013003a2a945b2833115b1015607b8b76806300c4005805500cb04a401b840119fe050200cc0f319fe01940b58019032d))) (q (q (ReplayFast.packedGroup 5 0x2340b4801c801b001c8fe80810d8a000402f917b000602d40e5800b007e3ad48a783ff01ea0b02003c0070016000c017800103ca02cc006860b00aa003c10281fd01b60dfc00882ff00ae0c54009832f0272049c8344013801602cc8668cab1f4d004604080070016000c0178001001e081406d837f03fa0034305801503ca02cc00880130692425c7cc8cab0482011413880410dc2126405781a50275004e000800b000e003c0fe8003001a182c00885a9010200bc10280db06fe00540f280b31f16416c0938241008a09c402086e1093202bc0d2905e80230204003800b000600bc000800f040a036c1bf81fd001a004400a808307be063c30581e501663e748568cab0482011413880410dc2126408980af034a0f92007c00f0016001c001800d0c16015400b80b301b200ac7a3825d1e6d003e0068013001d005e0388057002d004e04080070016000c00a80110c1603b407e800117420b0400980c5019a024a007c0070016000c006801100aa106430580ed005e003c02b8017044a06f2007c0070016000c0068011083200bc00081e5016601c400c8225072d0036000800b000e017c04a80810006032c01280b500c2005407e80270c3e0ffc239801b08fa14040b6819b01ad001e00180ed0c2a0004005820b0412001c00683ff046a008c0d18aa102ee0dfc549400d800e000410480030c2a002c1ff82350222003411382250329003600583ff00a62a82003c0010412000c30a80810016046406c81b3000e0ffc11a8aa1036e0fac6cb4007836608a404d83171b2d000600380810002000c0768615043e003401382d10c9e002c09e819b07fe00e470883bb0a8600a40e89087079201da003c0810002000c0768615024a1cf40ec8101004201a401c80228003020400180b5001600940318125004e001c01680410192014424580e100d248948b885010252003c2ba8035000203b419b80370e7a008476883491da500b60408003016a002c0128125004e04c4095802d0192014424580e100d248948b885010252003c2ba8035000200ec0768036807739b41a48e70806f02040808336805b04ac0988081000602d410f800b00c60494006802f021a036c01b8b99240e0b8c25b8181174200fc08b811f0022048415085a501da187c1878213011e05f405d8914800f02040058063000e3bc40958e91123e4892003c0810016018c059803b00823b74765829b10ca47f477e8eb91d8a36442cb81e707da08940168007017d00ee10f8003010200340058131025600ec0768311061e0404021922517320b8c14e805117420d5c02983c68087020400180b500160094031812502da) (ReplayFast.packedGroup 4 0x5ec487400380d600060018025010202d4000805f00c2001c013800b048e0efc24586af0a020014108818e800b02040018007077e15cc1238025016a009c04284190102000c05a8025000e091c01383bf0ae6021400f85690916000402f91fd0d8a45ec0308009041a06fc0cc80dd01be0a8c076800b000e000402f917b001a009c0f0861f05a201542f680c9011200145a382fd0021001601382d10016000402f800703c245ec30f85ed00aa004417e800b0002017c003917b0102091c07e86c5167a18cc09880048013020400180b5004a001c1238027077e15cc042800d003e000402f806109161b1416e8009060e066406e80df001e17b4064808905a20154008c0470006009404080b5004e000402f8061000e0efc3578247091614041ed80fd075612bc0088015002606244d3401387ea1e0c398850d0c66486c00940158312267a009c63322f214343be878309d61c94398841106920a7a008c003004a020405a80270002017c0308007077e1abc123848b0a020f6c07e83ab095e02cc5a38983085614543be87830f0e1c9439886a70d5611d459e8633053e19b422e825d09be1042007c00100be001c00581448013020400180b5004a002c0038247004e0efc2b98085001a007c24580fd0002017c362917b00c2045432080090616)) (q (ReplayFast.packedGroup 2 0xc400480ed01a603e4001813f060e001c052815909da05fc04f8467018606140638e688013002c0c9800b00120004045400b801600040c3817b130601944f94007800a00c402480f701a50016002803d000203cc0194005800a03cc003400b8002243a004c0010121001e4f9800103262392002c00102fa) (ReplayFast.packedGroup 1 0x14000800901da000c09f80070062034c07c846702b213b4052830702fe027c29b8187000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27355 : (runProg 6 (evenMask 217) (s27355,get4 s27355 0) p27355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h63 h64 h68 h70 h76 h80 h88 h98 h100 h103 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s27355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4250 u63 63) u127 127),(R Z7671 u88 88),(R u1 Z3 1)⟩,⟨Z1024,(R Z5286 u103 103),Z1024,Z1024⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z6188 u88 88),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R Z2810 u56 56),Z7064,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z269,(R (R Z4559 u100 100) u103 103),(R Z7756 u98 98),Z269⟩,⟨(R u93 Z1299 93),Z5438,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R Z6412 u98 98),Z2205,Z2205⟩,⟨Z3183,(R Z7252 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z510,(R (R Z4825 u63 63) u127 127),(R Z7836 u64 64),Z510⟩,⟨Z1440,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2328 109),(R (R Z6568 u64 64) u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3616,(R Z7387 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z785 16),Z5143,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1628 u64 64),(R (R Z5856 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),(R Z6911 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3875,Z7582,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4328,(R Z7692 u98 98),(R u65 Z30 65)⟩,⟨Z1102,Z5318,Z1102,Z1102⟩,⟨Z2039,(R Z6246 u88 88),Z2039,Z2039⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7115 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z334,(R (R Z4620 u63 63) u127 127),Z7777,Z334⟩,⟨Z1349,(R (R Z5480 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2235,(R Z6452 u88 88),Z2235,Z2235⟩,⟨Z3321,Z7284,Z3321,Z3321⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4888 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6605,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3675,(R Z7506 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5181,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z6062 u70 70) u98 98),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z6956 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z4008,Z7601,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4390 u103 103),Z7718,(R u1 Z100 1)⟩,⟨Z1155,Z5352,Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R Z6292 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2996 u124 124),Z7165,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4707 u63 63) u127 127),Z7798,(R u16 Z367 16)⟩,⟨Z1385,(R (R Z5531 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u12 Z2255 12),(R Z6488 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3434,(R Z7320 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5073,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6654,Z2435,Z2435⟩,⟨Z3733,(R (R Z7530 u64 64) u98 98),Z3733,Z3733⟩⟩,⟨⟨Z936,(R Z5214 u103 103),Z936,Z936⟩,⟨(R Z1815 u100 100),(R (R Z6098 u64 64) u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2604 113),(R Z6986 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4144,(R Z7634 u88 88),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4510 u63 63) u127 127),(R (R Z7740 u64 64) u98 98),(R u68 Z179 68)⟩,⟨Z1203,Z5398,Z1203,Z1203⟩,⟨Z2162,Z6374,Z2162,Z2162⟩,⟨(R u60 Z3061 60),(R Z7227 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z462 12),Z4770,(R Z7817 u64 64),(R u12 Z462 12)⟩,⟨(R u12 Z1416 12),(R (R Z5580 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),(R Z6532 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3545,(R Z7359 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z724,Z5100,Z724,Z724⟩,⟨(R u93 Z1536 93),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),(R Z6708 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3800,Z7546,Z3800,Z3800⟩⟩,⟨⟨Z986,Z5247,Z986,Z986⟩,⟨(R Z1920 u103 103),Z6146,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7010 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R (R Z4186 u63 63) u127 127),(R Z7654 u88 88),(R (R Z4186 u63 63) u127 127),(R (R Z4186 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4256,(R Z7676 u88 88),(R u1 Z12 1)⟩,⟨(R u68 Z1031 68),Z5296,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1984,Z6198,Z1984,Z1984⟩,⟨(R u120 Z2867 120),(R Z7085 u98 98),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z300,(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7761 u98 98),Z300⟩,⟨Z1323,Z5449,Z1323,Z1323⟩,⟨Z2212,Z6420,Z2212,Z2212⟩,⟨Z3207,Z7257,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4837 u63 63) u127 127),(R Z7848 u64 64),(R u12 Z519 12)⟩,⟨(R Z1460 u76 76),Z5645,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2332 45),Z6576,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3635,Z7490,Z3635,Z3635⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z5150 u100 100),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R Z1654 u88 88),(R Z6030 u70 70),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R Z6918 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3879,(R Z7587 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z35,(R Z4338 u103 103),Z7698,Z35⟩,⟨Z1111,Z5328,Z1111,Z1111⟩,⟨Z2048,(R Z6256 u98 98),Z2048,Z2048⟩,⟨(R u49 Z2895 49),(R Z7131 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4652,(R Z7781 u64 64),(R Z348 u103 103)⟩,⟨Z1357,(R (R Z5493 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2239,(R Z6460 u88 88),Z2239,Z2239⟩,⟨Z3335,(R Z7291 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z564,Z5057,Z564,Z564⟩,⟨(R u93 Z1491 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6612,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3684,(R Z7510 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z905,Z5193,Z905,Z905⟩,⟨Z1737,(R Z6070 u70 70),Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z6966 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z4042,Z7607,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4418 u63 63) u127 127),(R Z7726 u64 64),(R u1 Z104 1)⟩,⟨Z1167,Z5364,Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R Z6356 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3019,Z7202,Z3019,Z3019⟩⟩,⟨⟨(R u68 Z386 68),(R (R Z4732 u63 63) u127 127),(R Z7802 u64 64),(R u68 Z386 68)⟩,⟨Z1394,Z5536,Z1394,Z1394⟩,⟨(R u60 Z2259 60),(R Z6496 u98 98),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3463,(R Z7332 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5078 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5753 u100 100) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,Z6662,Z2467,Z2467⟩,⟨Z3756,Z7534,Z3756,Z3756⟩⟩,⟨⟨Z959,(R (R Z5221 u63 63) u127 127),Z959,Z959⟩,⟨Z1821,Z6116,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R (R Z6993 u70 70) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4154,(R Z7640 u88 88),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4520,(R Z7744 u98 98),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1222,(R (R Z5417 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2175,Z6384,Z2175,Z2175⟩,⟨(R u60 Z3072 60),(R Z7235 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z478,(R (R Z4798 u63 63) u127 127),Z7821,Z478⟩,⟨(R u60 Z1420 60),Z5593,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R Z6540 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3564,Z7364,Z3564,Z3564⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5114 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3816,Z7552,Z3816,Z3816⟩⟩,⟨⟨Z991,(R Z5260 u103 103),Z991,Z991⟩,⟨Z1931,Z6152,Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z7016 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4194,(R Z7658 u88 88),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4284 u103 103),(R (R Z7681 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1999,Z6212,Z1999,Z1999⟩,⟨(R u120 Z2872 120),Z7089,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z320,Z4595,Z7769,Z320⟩,⟨Z1333,Z5459,Z1333,Z1333⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨(R u120 Z3305 120),Z7266,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z550,(R Z4859 u100 100),Z550,Z550⟩,⟨(R (R Z1465 u76 76) u124 124),Z5658,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3644,Z7495,Z3644,Z3644⟩⟩,⟨⟨(R u16 Z793 16),Z5163,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6046 u70 70),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6926 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3980,(R Z7591 u98 98),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4352,Z7705,(R u1 Z43 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5332 u103 103),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z2056 u56 56),Z6268,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4670 u63 63) u127 127),Z7785,(R Z352 u103 103)⟩,⟨Z1368,(R (R Z5508 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2244,(R Z6468 u88 88),Z2244,Z2244⟩,⟨Z3373,(R Z7310 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5062,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1495 93),Z5720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z6620,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3710,Z7515,Z3710,Z3710⟩⟩,⟨⟨Z920,Z5199,Z920,Z920⟩,⟨Z1772,(R Z6080 u70 70),Z1772,Z1772⟩,⟨(R u49 Z2586 49),(R (R Z6973 u70 70) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z4124,Z7616,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4430 u100 100),(R Z7732 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1193,(R (R Z5372 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2150,Z6365,Z2150,Z2150⟩,⟨(R (R Z3047 u124 124) u127 127),Z7207,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4754,Z7806,(R u1 Z414 1)⟩,⟨Z1407,Z5554,Z1407,Z1407⟩,⟨Z2269,Z6508,Z2269,Z2269⟩,⟨Z3495,(R Z7343 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5087 u63 63) u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1528 93),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z6674,Z2475,Z2475⟩,⟨Z3763,(R Z7538 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z968,(R (R Z5234 u63 63) u127 127),Z968,Z968⟩,⟨Z1829,(R Z6124 u88 88),Z1829,Z1829⟩,⟨Z2626,(R (R Z6998 u70 70) u98 98),Z2626,Z2626⟩,⟨(R Z4160 u103 103),(R (R Z7644 u88 88) u98 98),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4536,(R Z7748 u98 98),(R u65 Z232 65)⟩,⟨(R Z1226 u56 56),Z5426,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2186 u98 98),Z6396,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7240,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z502,(R Z4803 u100 100),Z7828,Z502⟩,⟨(R u12 Z1425 12),Z5606,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2319 109),(R Z6548 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3578,Z7371,Z3578,Z3578⟩⟩,⟨⟨Z776,Z5125,Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z6895 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3830,(R Z7565 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z998,Z5266,Z998,Z998⟩,⟨Z1943,(R Z6165 u64 64),Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R (R Z7026 u64 64) u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨(R Z4215 u100 100),(R Z7662 u88 88),(R Z4215 u100 100),(R Z4215 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4316,(R Z7688 u98 98),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5313,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2032,Z6228,Z2032,Z2032⟩,⟨(R u120 Z2880 120),Z7100,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z328,Z4615,Z7773,Z328⟩,⟨Z1344,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1344,Z1344⟩,⟨Z2225,Z6440,Z2225,Z2225⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R (R Z4867 u63 63) u100 100) u127 127),Z556,Z556⟩,⟨(R u29 Z1483 29),Z5675,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z6596,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3653,(R (R Z7502 u88 88) u98 98),Z3653,Z3653⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6054 u70 70) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6950 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3992,Z7597,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4368 u63 63) u127 127),(R Z7711 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1146 u70 70),(R Z5342 u100 100),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u120 Z2076 120),Z6276,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2965,Z7152,Z2965,Z2965⟩⟩,⟨⟨Z357,(R (R Z4691 u63 63) u127 127),(R Z7793 u64 64),Z357⟩,⟨Z1380,(R Z5522 u100 100),Z1380,Z1380⟩,⟨(R u12 Z2249 12),(R Z6476 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z5067,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1499 93),Z5733,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),(R Z6628 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3718,(R Z7523 u98 98),Z3718,Z3718⟩⟩,⟨⟨Z930,Z5208,Z930,Z930⟩,⟨Z1811,(R Z6088 u70 70),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R (R Z6979 u70 70) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z4134,Z7625,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4450,(R Z7736 u98 98),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5381 u63 63) u100 100) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,Z6369,Z2157,Z2157⟩,⟨(R Z3051 u127 127),(R Z7214 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4761,Z7810,(R u65 Z446 65)⟩,⟨Z1411,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1411,Z1411⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6521,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3501,(R Z7353 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z5092 u100 100),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2484 u80 80),Z6684,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3793,Z7542,Z3793,Z3793⟩⟩,⟨⟨Z980,Z5241,Z980,Z980⟩,⟨(R Z1840 u4 4),Z6134,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u120 Z2661 120),(R Z7003 u70 70),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z4172,(R (R Z7648 u88 88) u98 98),Z4172,Z4172⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4551 u63 63) u127 127),(R Z7752 u98 98),Z262⟩,⟨(R u93 Z1281 93),(R Z5433 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨(R Z3179 u64 64),(R Z7247 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z506 u76 76),Z4815,(R Z7832 u64 64),(R Z506 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5615 u100 100),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2323 109),(R Z6556 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3596,Z7381,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z781 16),Z5139,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1591 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R Z6904 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3866,(R Z7572 u88 88),Z3866,Z3866⟩⟩,⟨⟨Z1007,Z5278,Z1007,Z1007⟩,⟨Z1949,Z6180,Z1949,Z1949⟩,⟨(R u120 Z2775 120),Z7039,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z4236,(R Z7667 u88 88),Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4251 u63 63) u127 127),(R (R Z7672 u64 64) u88 88),(R u1 Z4 1)⟩,⟨(R u68 Z1025 68),(R Z5287 u103 103),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1976 u70 70) u98 98),Z6192,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R u120 Z2817 120),Z7082,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z270,(R Z4570 u100 100),(R Z7757 u98 98),Z270⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨Z3195,(R Z7253 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z511 u76 76),(R Z4828 u100 100),(R Z7842 u64 64),(R Z511 u76 76)⟩,⟨Z1441,Z5633,Z1441,Z1441⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨Z3620,Z7390,Z3620,Z3620⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z5147 u63 63) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1639,(R (R Z5862 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R Z6912 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3876,Z7583,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4332 u100 100),(R Z7695 u98 98),(R u65 Z31 65)⟩,⟨Z1106,(R Z5319 u103 103),Z1106,Z1106⟩,⟨Z2041,(R Z6248 u88 88),Z2041,Z2041⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7117 u64 64) u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z340,(R Z4644 u103 103),Z7778,Z340⟩,⟨Z1353,(R Z5483 u103 103),Z1353,Z1353⟩,⟨Z2236,(R (R Z6454 u88 88) u98 98),Z2236,Z2236⟩,⟨Z3325,Z7285,Z3325,Z3325⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4893 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),Z5688,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6606,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3677,(R Z7507 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5182 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1725,(R (R Z6064 u70 70) u98 98),Z1725,Z1725⟩,⟨(R u113 Z2557 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z4015,(R Z7604 u64 64),Z4015,Z4015⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4392 u103 103),(R Z7722 u64 64),(R u1 Z101 1)⟩,⟨Z1158,Z5357,Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2998 u124 124),(R Z7169 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4708 u63 63) u127 127),Z7799,(R u16 Z368 16)⟩,⟨Z1388,(R Z5532 u100 100),Z1388,Z1388⟩,⟨(R u60 Z2256 60),(R (R Z6490 u64 64) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3455,Z7321,Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5074,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),Z5745,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2453 16),Z6656,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3735,Z7531,Z3735,Z3735⟩⟩,⟨⟨Z941,Z5216,Z941,Z941⟩,⟨(R Z1817 u103 103),(R (R Z6100 u64 64) u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6987 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4148,(R Z7635 u88 88),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R (R Z4512 u63 63) u127 127),(R Z7741 u98 98),(R (R u68 Z188 68) u76 76)⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨Z2165,Z6378,Z2165,Z2165⟩,⟨(R u60 Z3062 60),(R Z7229 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z471 12),Z4775,Z7818,(R u12 Z471 12)⟩,⟨(R u60 Z1417 60),(R (R Z5586 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),(R Z6534 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3546,(R Z7360 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5101 u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,(R Z5791 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2495 49),(R Z6712 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3810,Z7547,Z3810,Z3810⟩⟩,⟨⟨Z988,Z5253,Z988,Z988⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z7011 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R (R Z4187 u63 63) u127 127),(R Z7655 u88 88),(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4258,(R (R Z7677 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R u68 Z1035 68),(R (R Z5297 u63 63) u127 127),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1986,Z6200,Z1986,Z1986⟩,⟨(R u120 Z2868 120),Z7086,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z308,(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R Z7762 u64 64) u98 98),Z308⟩,⟨Z1327,Z5455,Z1327,Z1327⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨Z3208,Z7259,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z521 12),(R Z4839 u100 100),(R Z7851 u64 64),(R u12 Z521 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5646 u63 63) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3639,Z7492,Z3639,Z3639⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z5152 u100 100),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R Z1655 u80 80),(R Z6034 u70 70),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z6922 u70 70) u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3881,(R Z7588 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4340 u103 103),Z7699,(R u1 Z40 1)⟩,⟨Z1114,Z5329,Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6258,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2921 113),(R Z7132 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4656,Z7782,(R Z349 u103 103)⟩,⟨Z1358,(R (R Z5498 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2240,(R Z6462 u88 88),Z2240,Z2240⟩,⟨Z3337,Z7307,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5058,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1492 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2381,Z6614,Z2381,Z2381⟩,⟨Z3689,(R (R Z7511 u64 64) u88 88),Z3689,Z3689⟩⟩,⟨⟨Z906,Z5194,Z906,Z906⟩,⟨Z1765,(R Z6072 u70 70),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7611 u64 64),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4419 u63 63) u127 127),Z7727,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,Z5366,Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z6360,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3041,(R Z7203 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4751,Z7803,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1395,Z5537,Z1395,Z1395⟩,⟨(R u12 Z2260 12),Z6500,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3488,(R Z7337 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5079,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,Z6664,Z2469,Z2469⟩,⟨Z3758,Z7535,Z3758,Z3758⟩⟩,⟨⟨Z960,Z5224,Z960,Z960⟩,⟨Z1823,Z6118,Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R (R Z6994 u70 70) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4155,(R Z7641 u88 88),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R Z4524 u103 103),(R Z7745 u98 98),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R Z1223 u56 56),(R Z5421 u100 100),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7237 u64 64) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z491,Z4799,(R Z7822 u64 64),Z491⟩,⟨(R u12 Z1421 12),(R Z5598 u100 100),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2316 109),(R Z6544 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3566,Z7365,Z3566,Z3566⟩⟩,⟨⟨(R Z772 u80 80),(R Z5117 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5809,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z6891 u70 70) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3820,Z7554,Z3820,Z3820⟩⟩,⟨⟨Z993,Z5261,Z993,Z993⟩,⟨Z1936,Z6154,Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z7017 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4196,(R (R Z7659 u64 64) u88 88),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4306,(R Z7683 u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5305,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,Z6214,Z2001,Z2001⟩,⟨(R u120 Z2874 120),Z7090,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z321,Z4596,Z7770,Z321⟩,⟨Z1335,(R (R Z5463 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2222,Z6432,Z2222,Z2222⟩,⟨Z3306,Z7269,Z3306,Z3306⟩⟩,⟨⟨Z551,(R (R Z4860 u100 100) u103 103),Z551,Z551⟩,⟨(R u29 Z1471 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z6586,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3645,Z7498,Z3645,Z3645⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z5164 u63 63) u127 127),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6048 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3984,(R Z7592 u98 98),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,Z7706,(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),Z5335,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2070 120),Z6270,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z2958 60),Z7140,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z353,(R (R Z4671 u63 63) u127 127),(R Z7786 u64 64),Z353⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R u60 Z2245 60),(R Z6470 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3375,Z7311,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5064,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1496 93),Z5723,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6622,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3712,Z7516,Z3712,Z3712⟩⟩,⟨⟨Z923,(R Z5200 u103 103),Z923,Z923⟩,⟨Z1788,(R Z6082 u70 70),Z1788,Z1788⟩,⟨(R u49 Z2587 49),(R (R Z6974 u70 70) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z4128,(R Z7617 u64 64),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4434,(R Z7733 u98 98),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z5373 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨(R (R Z3048 u124 124) u127 127),Z7208,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4755,(R Z7807 u64 64),(R u1 Z415 1)⟩,⟨Z1408,(R Z5559 u103 103),Z1408,Z1408⟩,⟨(R (R Z2291 u76 76) u124 124),Z6510,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3496,Z7345,Z3496,Z3496⟩⟩,⟨⟨Z688,Z5088,Z688,Z688⟩,⟨(R u93 Z1529 93),(R Z5768 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2478,Z6676,Z2478,Z2478⟩,⟨Z3765,Z7539,Z3765,Z3765⟩⟩,⟨⟨Z969,Z5236,Z969,Z969⟩,⟨Z1830,Z6128,Z1830,Z1830⟩,⟨Z2628,(R (R (R Z7000 u64 64) u70 70) u98 98),Z2628,Z2628⟩,⟨Z4163,(R (R Z7645 u88 88) u98 98),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4546,(R Z7749 u98 98),(R u65 Z233 65)⟩,⟨(R Z1227 u56 56),Z5429,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2187 u98 98),(R Z6398 u64 64),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7242,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z503,Z4804,(R Z7829 u64 64),Z503⟩,⟨(R u60 Z1426 60),(R (R Z5607 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R Z6550 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3589,Z7374,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z5126 u63 63) u127 127),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z6896 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3854,(R Z7567 u88 88),Z3854,Z3854⟩⟩,⟨⟨Z1000,(R (R Z5267 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1945,(R Z6168 u64 64),Z1945,Z1945⟩,⟨(R u120 Z2764 120),(R Z7029 u70 70),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z4220,(R Z7664 u88 88),Z4220,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4318,(R Z7689 u98 98),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5315,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2034,(R Z6232 u64 64),Z2034,Z2034⟩,⟨(R u120 Z2883 120),(R Z7106 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z329,Z4616,Z7774,Z329⟩,⟨Z1345,(R Z5473 u103 103),Z1345,Z1345⟩,⟨Z2230,Z6444,Z2230,Z2230⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩,⟨⟨Z557,(R (R Z4875 u63 63) u127 127),Z557,Z557⟩,⟨(R u93 Z1484 93),Z5678,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z6600 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3656,(R Z7503 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5173,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6056 u70 70) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6951 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3994,Z7598,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4384 u100 100),Z7712,(R u65 Z69 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5345,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6278,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z2993 u124 124),Z7154,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4692 u63 63) u127 127),(R Z7795 u64 64),(R u16 Z361 16)⟩,⟨Z1381,(R Z5524 u103 103),Z1381,Z1381⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6478 u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3385,Z7315,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5068,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1500,Z5736,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6632,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3719,(R Z7524 u98 98),Z3719,Z3719⟩⟩,⟨⟨Z932,Z5209,Z932,Z932⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6090 u70 70),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z4136,(R Z7629 u64 64),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R Z7737 u98 98),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z5385,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2158,Z6370,Z2158,Z2158⟩,⟨(R u60 Z3054 60),(R Z7215 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4763,(R Z7811 u64 64),(R u65 Z447 65)⟩,⟨Z1412,Z5567,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6524,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3505,(R Z7354 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5093,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5774 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),(R Z6688 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3794,Z7543,Z3794,Z3794⟩⟩,⟨⟨Z983,Z5242,Z983,Z983⟩,⟨Z1871,Z6136,Z1871,Z1871⟩,⟨(R u120 Z2667 120),(R Z7004 u70 70),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z4182,(R (R (R Z7651 u64 64) u88 88) u98 98),Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z263,(R (R Z4552 u63 63) u127 127),(R (R Z7753 u64 64) u98 98),Z263⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7248 u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4816 u100 100),Z7833,(R Z507 u76 76)⟩,⟨(R u12 Z1430 12),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2324 109),(R Z6560 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3613,Z7383,Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z5140 u103 103),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1593 93),Z5845,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R Z6907 u70 70) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3868,(R Z7576 u88 88),Z3868,Z3868⟩⟩,⟨⟨Z1017,Z5279,Z1017,Z1017⟩,⟨(R Z1971 u98 98),Z6182,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2776 120),Z7054,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z4246,(R Z7668 u88 88),Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4252 u63 63) u127 127),(R Z7673 u88 88),(R u1 Z5 1)⟩,⟨(R u68 Z1029 68),(R Z5290 u103 103),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1981,(R Z6194 u98 98),Z1981,Z1981⟩,⟨(R u120 Z2820 120),(R Z7083 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z271,(R Z4584 u100 100),(R (R Z7758 u64 64) u98 98),Z271⟩,⟨Z1321,(R (R Z5442 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨Z3196,(R Z7254 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z512,Z4831,Z7844,Z512⟩,⟨Z1444,(R (R Z5637 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z6572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3632,(R Z7397 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u16 Z787 16),(R Z5148 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1645,(R (R Z5868 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R Z6914 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3877,Z7585,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4334,(R (R Z7696 u64 64) u98 98),(R u65 Z32 65)⟩,⟨Z1107,Z5322,Z1107,Z1107⟩,⟨Z2043,Z6251,Z2043,Z2043⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7128 u98 98),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z343,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7779,Z343⟩,⟨Z1354,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1354,Z1354⟩,⟨Z2237,(R (R Z6456 u88 88) u98 98),Z2237,Z2237⟩,⟨Z3328,(R Z7286 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4897 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5693,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6608,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3680,(R Z7508 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z883,(R (R Z5186 u63 63) u127 127),Z883,Z883⟩,⟨Z1735,(R Z6066 u70 70),Z1735,Z1735⟩,⟨(R Z2574 u98 98),(R (R Z6959 u70 70) u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z4016,Z7605,Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4396,Z7724,(R u1 Z102 1)⟩,⟨Z1160,Z5358,Z1160,Z1160⟩,⟨(R u109 Z2116 109),Z6352,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R Z7172 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z369,(R (R Z4730 u63 63) u127 127),Z7800,Z369⟩,⟨Z1389,Z5533,Z1389,Z1389⟩,⟨(R u12 Z2257 12),(R (R Z6492 u64 64) u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3456,Z7326,Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5075,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),Z6658,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3737,Z7532,Z3737,Z3737⟩⟩,⟨⟨Z957,Z5217,Z957,Z957⟩,⟨Z1819,Z6106,Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z4150 u100 100),(R Z7637 u88 88),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z4516 u100 100),(R Z7742 u98 98),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1212,(R (R Z5407 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2166,Z6380,Z2166,Z2166⟩,⟨(R u60 Z3066 60),(R Z7230 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4783 u63 63) u127 127),Z7819,(R u12 Z472 12)⟩,⟨Z1418,Z5587,Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R Z6536 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3547,(R (R Z7361 u64 64) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z750,(R Z5105 u100 100),Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R Z6887 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3811,Z7549,Z3811,Z3811⟩⟩,⟨⟨Z989,(R (R Z5257 u63 63) u127 127),Z989,Z989⟩,⟨Z1928,Z6149,Z1928,Z1928⟩,⟨(R u113 Z2713 113),(R Z7013 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R (R Z4188 u63 63) u127 127),(R Z7656 u88 88),(R (R Z4188 u63 63) u127 127),(R (R Z4188 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4260,(R Z7679 u88 88),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z5298,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1987,Z6202,Z1987,Z1987⟩,⟨(R u120 Z2869 120),Z7087,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z309,(R Z4591 u103 103),(R (R Z7767 u64 64) u98 98),Z309⟩,⟨Z1329,(R Z5456 u103 103),Z1329,Z1329⟩,⟨Z2218,Z6426,Z2218,Z2218⟩,⟨Z3209,Z7260,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z522 12),(R Z4849 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5652 u63 63) u127 127),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3641,Z7493,Z3641,Z3641⟩⟩,⟨⟨(R u16 Z791 16),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6036 u70 70),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6923 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3978,(R Z7589 u98 98),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4344,Z7700,(R u1 Z41 1)⟩,⟨Z1117,(R Z5330 u100 100),Z1117,Z1117⟩,⟨(R Z2054 u56 56),Z6260,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u113 Z2933 113),(R (R Z7136 u64 64) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4666,Z7783,(R Z350 u103 103)⟩,⟨Z1359,Z5501,Z1359,Z1359⟩,⟨Z2241,(R Z6464 u88 88),Z2241,Z2241⟩,⟨Z3339,(R Z7308 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z568 12),Z5059,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6616,Z2382,Z2382⟩,⟨Z3691,Z7513,Z3691,Z3691⟩⟩,⟨⟨Z907,Z5196,Z907,Z907⟩,⟨Z1770,(R Z6074 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2578 49),(R (R Z6971 u70 70) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z4047 u63 63) u127 127),Z7612,(R (R Z4047 u63 63) u127 127),(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4426,(R Z7729 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1190,Z5368,Z1190,Z1190⟩,⟨Z2136,(R Z6362 u98 98),Z2136,Z2136⟩,⟨Z3045,Z7204,Z3045,Z3045⟩⟩,⟨⟨Z406,Z4752,Z7804,Z406⟩,⟨Z1396,(R (R Z5541 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6502,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3489,(R Z7339 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5081,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5762 u100 100) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2472,Z6668,Z2472,Z2472⟩,⟨Z3759,Z7536,Z3759,Z3759⟩⟩,⟨⟨Z962,(R Z5227 u103 103),Z962,Z962⟩,⟨Z1824,Z6120,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z6995 u70 70) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4156,(R (R Z7642 u64 64) u88 88),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z4528,(R Z7746 u98 98),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R Z1224 u56 56),Z5422,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2183 u98 98),Z6388,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7238 u98 98),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z492,Z4800,Z7825,Z492⟩,⟨(R u60 Z1422 60),Z5601,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2317 109),(R Z6545 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3570,Z7368,Z3570,Z3570⟩⟩,⟨⟨(R Z773 u80 80),Z5120,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R Z6892 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3821,(R Z7556 u64 64),Z3821,Z3821⟩⟩,⟨⟨Z994,Z5262,Z994,Z994⟩,⟨Z1937,Z6156,Z1937,Z1937⟩,⟨Z2734,(R Z7020 u70 70),Z2734,Z2734⟩,⟨Z4202,(R Z7660 u88 88),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4310 u63 63) u127 127),(R (R Z7684 u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,⟨(R u120 Z2877 120),Z7091,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z323,Z4602,Z7771,Z323⟩,⟨Z1336,(R Z5464 u100 100),Z1336,Z1336⟩,⟨Z2223,Z6434,Z2223,Z2223⟩,⟨(R u120 Z3310 120),(R Z7271 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z554,(R Z4861 u100 100),Z554,Z554⟩,⟨(R u29 Z1473 29),(R (R Z5664 u100 100) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z6588,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3649,(R Z7500 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z5166 u103 103),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6050 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6948 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3986,(R Z7594 u98 98),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4366 u63 63) u127 127),Z7707,(R u1 Z45 1)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5340,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2071,Z6272,Z2071,Z2071⟩,⟨(R u60 Z2959 60),(R Z7144 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4672 u63 63) u127 127),Z7789,(R u16 Z355 16)⟩,⟨Z1370,(R (R Z5520 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u12 Z2246 12),(R Z6472 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3378,Z7312,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z575 12),(R Z5065 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6624,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3715,Z7517,Z3715,Z3715⟩⟩,⟨⟨Z924,Z5203,Z924,Z924⟩,⟨Z1789,(R Z6084 u70 70),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z6975 u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z4130,Z7618,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4438 u103 103),(R Z7734 u98 98),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R (R Z5374 u100 100) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2154,Z6367,Z2154,Z2154⟩,⟨(R Z3049 u124 124),Z7210,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4757,Z7808,(R u65 Z434 65)⟩,⟨Z1409,(R Z5560 u103 103),Z1409,Z1409⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6512,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3498,Z7351,Z3498,Z3498⟩⟩,⟨⟨Z689,Z5089,Z689,Z689⟩,⟨(R u93 Z1530 93),(R Z5769 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2482,Z6680,Z2482,Z2482⟩,⟨Z3767,Z7540,Z3767,Z3767⟩⟩,⟨⟨Z970,(R Z5239 u103 103),Z970,Z970⟩,⟨Z1832,(R Z6130 u98 98),Z1832,Z1832⟩,⟨(R u60 Z2648 60),(R Z7001 u70 70),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z4164,(R (R Z7646 u88 88) u98 98),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4548,(R Z7750 u98 98),(R Z244 u70 70)⟩,⟨Z1254,(R (R Z5430 u63 63) u127 127),Z1254,Z1254⟩,⟨(R Z2188 u98 98),(R Z6400 u64 64),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7243,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z504,(R Z4805 u103 103),Z7830,Z504⟩,⟨(R u12 Z1427 12),(R (R Z5609 u100 100) u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2321 109),(R Z6552 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3593,Z7375,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z5137 u63 63) u127 127),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z6897 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3860,(R Z7570 u88 88),Z3860,Z3860⟩⟩,⟨⟨Z1002,(R (R Z5269 u100 100) u103 103),Z1002,Z1002⟩,⟨Z1946,Z6170,Z1946,Z1946⟩,⟨(R u120 Z2773 120),(R (R Z7030 u64 64) u70 70),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨(R Z4224 u103 103),(R Z7665 u88 88),(R Z4224 u103 103),(R Z4224 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4322,(R Z7690 u98 98),(R u65 Z27 65)⟩,⟨Z1091,Z5316,Z1091,Z1091⟩,⟨Z2035,Z6238,Z2035,Z2035⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7110 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z331,(R (R Z4618 u63 63) u127 127),(R Z7775 u64 64),Z331⟩,⟨Z1347,Z5474,Z1347,Z1347⟩,⟨Z2231,(R Z6448 u64 64),Z2231,Z2231⟩,⟨Z3319,Z7280,Z3319,Z3319⟩⟩,⟨⟨Z558,(R (R (R Z4882 u63 63) u103 103) u127 127),Z558,Z558⟩,⟨(R u93 Z1485 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6602,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3672,(R Z7504 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5176,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6058 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6952 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3996,Z7599,Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z88,Z4386,Z7716,Z88⟩,⟨Z1148,Z5347,Z1148,Z1148⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨(R Z2994 u124 124),Z7156,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z362 16),Z4702,(R Z7796 u64 64),(R u16 Z362 16)⟩,⟨Z1383,Z5526,Z1383,Z1383⟩,⟨Z2253,(R Z6480 u88 88),Z2253,Z2253⟩,⟨Z3388,Z7317,Z3388,Z3388⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z5071,(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u29 Z1501 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6648,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3721,(R Z7525 u98 98),Z3721,Z3721⟩⟩,⟨⟨Z933,Z5211,Z933,Z933⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6092 u70 70),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6982 u70 70) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z4138,(R Z7631 u64 64),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4466 u63 63) u127 127),(R Z7738 u98 98),(R u65 Z130 65)⟩,⟨Z1200,(R Z5392 u103 103),Z1200,Z1200⟩,⟨Z2159,Z6371,Z2159,Z2159⟩,⟨(R u60 Z3056 60),Z7216,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z455,(R (R Z4767 u63 63) u127 127),(R Z7814 u64 64),Z455⟩,⟨Z1413,(R (R Z5576 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6528,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3506,(R Z7356 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R Z720 u80 80),Z5096,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2486 u80 80),Z6696,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3795,Z7544,Z3795,Z3795⟩⟩,⟨⟨Z984,Z5245,Z984,Z984⟩,⟨(R u45 Z1873 45),Z6138,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7008 u64 64) u70 70),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z4183,(R Z7652 u88 88),Z4183,Z4183⟩⟩⟩,⟨⟨⟨Z267,(R Z4555 u100 100),(R Z7754 u98 98),Z267⟩,⟨(R u93 Z1292 93),(R Z5435 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6408,Z2199,Z2199⟩,⟨(R Z3181 u64 64),(R Z7249 u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4817,Z7834,(R Z508 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5620,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2325 109),(R Z6564 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3614,Z7384,Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5141,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1606,(R (R Z5846 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6908 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3873,(R (R Z7577 u64 64) u88 88),Z3873,Z3873⟩⟩,⟨⟨(R u68 Z1018 68),Z5280,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R Z1972 u70 70) u98 98),Z6184,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2785,Z7055,Z2785,Z2785⟩,⟨Z4247,(R Z7669 u88 88),Z4247,Z4247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4254,(R Z7675 u88 88),(R u1 Z8 1)⟩,⟨Z1030,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1030,Z1030⟩,⟨Z1983,(R Z6196 u98 98),Z1983,Z1983⟩,⟨(R (R Z2839 u103 103) u127 127),Z7084,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z273,(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z7760 u98 98),Z273⟩,⟨Z1322,Z5445,Z1322,Z1322⟩,⟨Z2211,Z6418,Z2211,Z2211⟩,⟨Z3204,(R (R Z7256 u64 64) u98 98),Z3204,Z3204⟩⟩,⟨⟨(R u12 Z518 12),Z4836,Z7846,(R u12 Z518 12)⟩,⟨Z1450,(R (R Z5642 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u45 Z2331 45),Z6574,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3633,(R Z7489 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z5149 u100 100) u103 103),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5935,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,(R (R Z6916 u64 64) u70 70),Z2522,Z2522⟩,⟨Z3878,Z7586,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4336,Z7697,(R u65 Z34 65)⟩,⟨Z1108,(R (R Z5326 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2045,(R Z6254 u98 98),Z2045,Z2045⟩,⟨Z2893,(R Z7130 u98 98),Z2893,Z2893⟩⟩,⟨⟨Z347,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7780,Z347⟩,⟨Z1355,Z5489,Z1355,Z1355⟩,⟨Z2238,(R Z6458 u88 88),Z2238,Z2238⟩,⟨Z3333,(R Z7289 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4903 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6610,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3682,(R Z7509 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z894,(R (R Z5192 u63 63) u127 127),Z894,Z894⟩,⟨Z1736,(R Z6068 u70 70),Z1736,Z1736⟩,⟨Z2575,(R Z6962 u70 70),Z2575,Z2575⟩,⟨(R Z4020 u103 103),Z7606,(R Z4020 u103 103),(R Z4020 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4416,Z7725,(R u1 Z103 1)⟩,⟨Z1165,(R (R Z5362 u63 63) u127 127),Z1165,Z1165⟩,⟨(R u109 Z2121 109),(R Z6354 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),Z7182,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4731 u63 63) u127 127),Z7801,(R u16 Z373 16)⟩,⟨Z1391,(R Z5534 u103 103),Z1391,Z1391⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6494 u98 98),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3460,Z7328,Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5077,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2466,Z6660,Z2466,Z2466⟩,⟨Z3739,Z7533,Z3739,Z3739⟩⟩,⟨⟨Z958,Z5220,Z958,Z958⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R (R Z6992 u70 70) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z4151 u100 100),(R Z7638 u88 88),(R Z4151 u100 100),(R Z4151 u100 100)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4518,(R Z7743 u98 98),(R (R u68 Z190 68) u100 100)⟩,⟨Z1215,(R (R Z5411 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2174,Z6382,Z2174,Z2174⟩,⟨(R u60 Z3067 60),(R Z7232 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z475 12),Z4787,Z7820,(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),(R Z5588 u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),(R Z6538 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3550,Z7362,Z3550,Z3550⟩⟩,⟨⟨Z767,Z5110,Z767,Z767⟩,⟨(R u29 Z1555 29),(R (R Z5801 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6888 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3813,(R Z7551 u64 64),Z3813,Z3813⟩⟩,⟨⟨Z990,Z5259,Z990,Z990⟩,⟨Z1930,Z6150,Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4192,(R Z7657 u88 88),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4262,(R Z7680 u88 88),(R u65 Z20 65)⟩,⟨Z1042,Z5301,Z1042,Z1042⟩,⟨Z1996,Z6210,Z1996,Z1996⟩,⟨(R u120 Z2871 120),Z7088,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z310,(R Z4592 u103 103),(R (R Z7768 u64 64) u98 98),Z310⟩,⟨Z1330,Z5458,Z1330,Z1330⟩,⟨Z2219,Z6428,Z2219,Z2219⟩,⟨(R u120 Z3304 120),(R Z7264 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z531,(R (R Z4858 u63 63) u127 127),Z531,Z531⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5653 u100 100),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),Z6582,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3642,Z7494,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z792 16),Z5158,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6038 u70 70),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6924 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3979,(R Z7590 u98 98),Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R Z7704 u64 64),(R u1 Z42 1)⟩,⟨Z1119,Z5331,Z1119,Z1119⟩,⟨(R Z2055 u56 56),Z6264,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2942,Z7138,Z2942,Z2942⟩⟩,⟨⟨(R Z351 u103 103),Z4668,Z7784,(R Z351 u103 103)⟩,⟨Z1360,(R (R Z5502 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2242,(R Z6466 u88 88),Z2242,Z2242⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z569 12),Z5060,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),Z5718,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6618,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3708,Z7514,Z3708,Z3708⟩⟩,⟨⟨Z908,Z5197,Z908,Z908⟩,⟨Z1771,(R Z6078 u70 70),Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R (R (R Z6972 u70 70) u88 88) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z4048 u63 63) u127 127),Z7614,(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4428,(R Z7731 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1191,Z5371,Z1191,Z1191⟩,⟨Z2145,(R Z6364 u98 98),Z2145,Z2145⟩,⟨(R (R Z3046 u124 124) u127 127),Z7206,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4753,Z7805,(R u1 Z408 1)⟩,⟨Z1406,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1406,Z1406⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6504,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3491,(R Z7341 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z671,Z5083,Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R Z5763 u100 100) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z6672 u64 64),Z2473,Z2473⟩,⟨Z3762,Z7537,Z3762,Z3762⟩⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨Z1826,(R Z6122 u88 88),Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R (R Z6996 u70 70) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z4159 u103 103),(R (R Z7643 u88 88) u98 98),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4534,(R (R Z7747 u64 64) u98 98),(R u1 Z195 1)⟩,⟨(R Z1225 u56 56),(R Z5423 u103 103),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2184 u98 98),Z6392,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7239,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,Z4802,(R Z7826 u64 64),Z495⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5603,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2318 109),(R Z6546 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3572,(R Z7369 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z774 u80 80),Z5122,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5816 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R Z6893 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3825,Z7559,Z3825,Z3825⟩⟩,⟨⟨Z996,Z5263,Z996,Z996⟩,⟨Z1940,Z6164,Z1940,Z1940⟩,⟨Z2754,(R Z7022 u70 70),Z2754,Z2754⟩,⟨Z4212,(R Z7661 u88 88),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4314,(R (R Z7686 u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,Z6224,Z2031,Z2031⟩,⟨(R u120 Z2878 120),Z7093,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z325,Z4604,Z7772,Z325⟩,⟨Z1337,(R (R Z5465 u100 100) u103 103),Z1337,Z1337⟩,⟨Z2224,Z6436,Z2224,Z2224⟩,⟨(R (R Z3313 u124 124) u127 127),Z7272,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R Z4862 u100 100),Z555,Z555⟩,⟨(R u29 Z1477 29),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6592,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3651,(R Z7501 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z5170 u103 103),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6052 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6949 u70 70) u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3990,(R (R Z7596 u64 64) u98 98),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4367 u63 63) u127 127),Z7709,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5341,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u120 Z2072 120),Z6274,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z2962 60),Z7145,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z356,Z4676,(R Z7790 u64 64),Z356⟩,⟨Z1375,Z5521,Z1375,Z1375⟩,⟨Z2247,(R Z6474 u88 88),Z2247,Z2247⟩,⟨Z3382,Z7313,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5066,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z6626 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3716,(R Z7522 u98 98),Z3716,Z3716⟩⟩,⟨⟨Z926,Z5206,Z926,Z926⟩,⟨Z1791,(R Z6086 u70 70),Z1791,Z1791⟩,⟨(R u49 Z2589 49),(R (R Z6976 u70 70) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z4132,(R Z7622 u64 64),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4442,(R Z7735 u98 98),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z5376 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),Z7212,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4758 u100 100),Z7809,(R u65 Z441 65)⟩,⟨Z1410,(R Z5561 u103 103),Z1410,Z1410⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6520,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3500,(R Z7352 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z696,Z5091,Z696,Z696⟩,⟨(R u93 Z1531 93),(R Z5772 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2483 u80 80),Z6682,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3773,Z7541,Z3773,Z3773⟩⟩,⟨⟨Z979,Z5240,Z979,Z979⟩,⟨Z1835,(R Z6132 u98 98),Z1835,Z1835⟩,⟨(R Z2651 u56 56),(R Z7002 u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z4170,(R (R Z7647 u88 88) u98 98),Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4550 u63 63) u127 127),(R Z7751 u98 98),Z261⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z6402 u88 88),Z2189,Z2189⟩,⟨Z3158,Z7245,Z3158,Z3158⟩⟩,⟨⟨Z505,(R (R Z4812 u63 63) u127 127),(R Z7831 u64 64),Z505⟩,⟨(R u60 Z1428 60),(R Z5610 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2322 109),(R Z6554 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3595,(R Z7376 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z780 16),(R Z5138 u100 100),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3861,(R Z7571 u88 88),Z3861,Z3861⟩⟩,⟨⟨Z1004,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1004,Z1004⟩,⟨Z1948,Z6178,Z1948,Z1948⟩,⟨(R u120 Z2774 120),(R (R Z7035 u64 64) u70 70),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z4228,(R (R Z7666 u64 64) u88 88),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R Z7691 u98 98),(R u65 Z28 65)⟩,⟨Z1095,(R Z5317 u100 100),Z1095,Z1095⟩,⟨Z2037,Z6242,Z2037,Z2037⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7111 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z332,(R (R Z4619 u63 63) u127 127),Z7776,Z332⟩,⟨Z1348,Z5479,Z1348,Z1348⟩,⟨Z2233,(R Z6450 u88 88),Z2233,Z2233⟩,⟨Z3320,(R Z7282 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z559 u76 76),Z4887,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5682 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6604,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3674,(R Z7505 u88 88),Z3674,Z3674⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5177 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6060 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6953 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3998,Z7600,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4388,(R Z7717 u64 64),(R u1 Z99 1)⟩,⟨Z1154,Z5350,Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6282,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),Z7158,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z363,Z4704,Z7797,Z363⟩,⟨Z1384,Z5527,Z1384,Z1384⟩,⟨(R u60 Z2254 60),(R Z6484 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3390,(R Z7319 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R Z5072 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1502 29),Z5738,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z6652 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3722,(R Z7526 u98 98),Z3722,Z3722⟩⟩,⟨⟨Z934,Z5213,Z934,Z934⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6094 u70 70),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),(R Z6984 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z4140,(R Z7632 u64 64),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4467 u63 63) u127 127),(R Z7739 u98 98),(R u68 Z173 68)⟩,⟨Z1202,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1202,Z1202⟩,⟨Z2160,Z6372,Z2160,Z2160⟩,⟨(R u60 Z3060 60),Z7220,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z459,Z4769,(R Z7816 u64 64),Z459⟩,⟨Z1414,Z5579,Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R Z6530 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3531,(R Z7357 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5097,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2487 u80 80),(R Z6700 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3799,(R Z7545 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z985,(R (R Z5246 u63 63) u127 127),Z985,Z985⟩,⟨(R u109 Z1906 109),Z6140,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z7009 u70 70),Z2681,Z2681⟩,⟨Z4184,(R Z7653 u88 88),Z4184,Z4184⟩⟩⟩,⟨⟨⟨Z268,(R Z4556 u100 100),(R Z7755 u98 98),Z268⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,(R Z6410 u98 98),Z2204,Z2204⟩,⟨(R Z3182 u64 64),(R Z7251 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4818 u103 103),Z7835,(R Z509 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5624 u63 63) u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2326 109),(R (R Z6566 u64 64) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3615,Z7385,Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5142,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5852 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2517 113),(R Z6909 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3874,Z7581,Z3874,Z3874⟩⟩,⟨⟨(R u68 Z1023 68),(R (R Z5284 u63 63) u127 127),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z6186 u88 88),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2787,(R Z7056 u88 88),Z2787,Z2787⟩,⟨Z4248,(R Z7670 u88 88),Z4248,Z4248⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27355 ok27355)
