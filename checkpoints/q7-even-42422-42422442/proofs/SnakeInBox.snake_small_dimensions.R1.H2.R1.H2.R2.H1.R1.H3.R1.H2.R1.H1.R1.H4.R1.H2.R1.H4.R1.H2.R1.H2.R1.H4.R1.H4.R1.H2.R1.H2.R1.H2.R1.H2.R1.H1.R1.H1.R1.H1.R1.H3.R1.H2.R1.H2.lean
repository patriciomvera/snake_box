import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667170844) (lf 57349) (lf 57349)) (node (lf 846763051944411276) (lf 95661806960680) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 138005085798510) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 9076626836764408348708) (lf 16577847527) (lf 16577847527))) (node (node (lf 40134926082057) (lf 6641530507245635469328) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 11677466670) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 140746615816200) (lf 1925323) (lf 1925323)) (node (lf 16175177961) (lf 134153572581444) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 819738699360550936) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 82473304375316) (lf 119311441748119) (lf 119311441748119)) (lf 3408145)) (node (node (lf 87421443301523) (lf 8855355975473992138780) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717040857240) (lf 15838961772) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101321375) (lf 130853024677926) (lf 15101321375) (lf 15101321375)) (lf 3178833))) (node (node (node (lf 872488965) (lf 95668450738216) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 131948912050216) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 675614716265152520) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582820) (lf 1153049058962374692) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 900803498022609030) (lf 94567664025616) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739076749) (lf 12080119860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 91268860657676) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443539636) (lf 1107994367903793222) (lf 16443539636) (lf 16443539636))) (node (node (lf 44531361898509) (lf 8855446045267516456984) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 137997836746760) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 828743700665794580) (lf 5973401625) (lf 5973401625)) (lf 3440927)) (node (node (lf 7895918115861830975622) (lf 6420241643651337650206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 1130512369127571492) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 127556503011396) (lf 843877) (lf 843877)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 918829992434565166) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 16107044904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 8560027915313891016712) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873101) (lf 8707746009480191049784) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000833945388945089052676) (lf 131951059927056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458746023) (lf 8265060179407863906358) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418185) (lf 7969732107153134878732) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056427) (lf 134155988697168) (lf 2056427) (lf 2056427))) (node (node (lf 7748434236364146507923) (lf 85766202261532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1130512367516958732) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622395033) (lf 118757322850326) (lf 123709622395033) (lf 123709622395033)) (lf 3457327)) (node (node (lf 10330573028832560988180) (lf 819741997895434270) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 138005085356088) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 2097232) (lf 1990851) (lf 1990851)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 8265060173910305767468) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 7969876220142187741192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 1099005864776106040) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552966797) (lf 1008889885857480728) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 14362001472) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 1098987170125365260) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3227907)) (node (node (lf 702645114753925252) (lf 810733699129049116) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 10403102742) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 101166076067876) (lf 1827019) (lf 1827019)) (lf 3473729)) (node (node (lf 7969822186296669536392) (lf 7896125284738862252062) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228243487) (lf 140750777180230) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 17181818990) (lf 15906676901) (lf 15906676901)) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 1080971123422527516) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 1008905279020367912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5167980613) (lf 140754334695542) (lf 5167980613) (lf 5167980613)) (node (lf 16577781927) (lf 8560172045895129923620) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869320014209030) (lf 6346391609265000529936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 8265060175009817395246) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 8707908112678497615880) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 8707836088069808390212) (lf 1990771) (lf 1990771))) (node (node (lf 10671497359) (lf 963853888912883736) (lf 10671497359) (lf 10671497359)) (node (lf 134702859460757) (lf 1130481580922486792) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 107762072190996) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 100615985504407) (lf 117658213859356) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416630936) (lf 2056436) (lf 12416630936) (lf 12416630936)) (node (lf 1843297) (lf 107764488110136) (lf 1843297) (lf 1843297)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 109962102112296) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 1008916274136809512) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 107761266884616) (lf 13490512007) (lf 13490512007)) (node (lf 131957033566408) (lf 1153022670817132582) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9597722763) (lf 819734301314039824) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 8265105214304626065460) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 9395896332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 135805928259766) (lf 1098997069622476870) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724190736521) (lf 6346391615862070296604) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 1130534357481406472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401625) (lf 8560172037099036901396) (lf 5973401625) (lf 5973401625)) (lf 3309861)) (node (node (lf 7896026205551422750854) (lf 8855211861385427648542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 1130511269750145062) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 17181474884) (lf 1892581) (lf 1892581)) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 918833290969448500) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 810742495222071340) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852101) (lf 7969741112153366380552) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057627309) (lf 891813886658396216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112709673787531) (lf 7379400274593406222360) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174669997) (lf 123157516910646) (lf 16174669997) (lf 16174669997)) (node (lf 62127843418129) (lf 9076536751577721241612) (lf 62127843418129) (lf 62127843418129)) (node (lf 25502253116) (lf 8707908156658962727000) (lf 25502253116) (lf 25502253116))) (node (node (lf 29139004497941) (lf 1080949679992406044) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 138005084995596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 135249997512726) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3408183)) (node (node (lf 101715094462613) (lf 100066161770526) (lf 101715094462613) (lf 101715094462613)) (node (lf 499757) (lf 1130522266879852612) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 135254426697816) (lf 7315726437) (lf 7315726437)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 123156845821996) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 1153029265873731592) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946281) (lf 1099009163311038520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980976582794) (lf 94568200896536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638579237) (lf 8855355999663247949896) (lf 31339638579237) (lf 31339638579237)) (node (lf 186922882859028) (lf 8707836057283482812428) (lf 186922882859028) (lf 186922882859028)) (lf 3514795)) (node (node (lf 810733705035423876) (lf 819740898383806492) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825655833) (lf 16845684774) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 118758262374436) (lf 2056395) (lf 2056395)) (lf 3178821)) (node (node (lf 253979) (lf 8265105202209998159902) (lf 253979) (lf 253979)) (node (lf 105015575691422) (lf 16846323792) (lf 105015575691422) (lf 105015575691422)) (node (lf 7449944167) (lf 6789149506826970382372) (lf 7449944167) (lf 7449944167)) (lf 810737553325326360)))) (node (node (node (node (lf 1138823) (lf 774708756708950046) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399830) (lf 900819985864507432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 8559919828922833928200) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274537) (lf 8560181053094384680996) (lf 7047274537) (lf 7047274537))) (node (node (lf 84122371432581) (lf 774698303698042896) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234469) (lf 8855446057362144362542) (lf 11611234469) (lf 11611234469)) (node (lf 59928551661581) (lf 1108019657879502856) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 1099008064604700740) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 7896107267041817853976) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 738675560167014408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 127553281785876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424537)) (node (node (lf 118209782161559) (lf 783713199668396062) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 2097179) (lf 499739) (lf 499739)) (node (lf 193520556769360) (lf 127555697705016) (lf 193520556769360) (lf 193520556769360)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 1597480) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 1008918473160097832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 127552476479496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 9076770953051996094502) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 9664200720) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 900819985864589366) (lf 11745452199) (lf 11745452199)) (node (lf 16040648847) (lf 130851279847436) (lf 16040648847) (lf 16040648847)) (node (lf 7986815065) (lf 1153049061244076102) (lf 7986815065) (lf 7986815065))) (node (node (lf 79724123619464) (lf 7526983236581629083676) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 140754333794312) (lf 101717107957927) (lf 101717107957927)) (node (lf 729161) (lf 8707908119275567382548) (lf 729161) (lf 729161)) (lf 3309863)) (node (node (lf 48929945346069) (lf 7527055295275178770462) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 16376184902) (lf 1876131) (lf 1876131)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 7896026213243641315372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 7231952413996934955016) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218401956012) (lf 1062950674377605176) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95117487743109) (lf 7895918115857467949080) (lf 95117487743109) (lf 95117487743109)) (node (lf 16107552940) (lf 1008916274136809536) (lf 16107552940) (lf 16107552940)) (node (lf 62128917192721) (lf 7969822179145682452492) (lf 62128917192721) (lf 62128917192721)) (node (lf 2105568) (lf 140753864687704) (lf 2105568) (lf 2105568))) (node (node (lf 83417800140907063963435012) (lf 8264916049926136627228) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 1130511268139532302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 9076536757075279380502) (lf 778267) (lf 778267)) (lf 3391803)) (node (node (lf 119309428007063) (lf 1008893184392560670) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684992669) (lf 138005085454404) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 16376463464) (lf 7315693605) (lf 7315693605)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 5756068777307456864272) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 819750793988456494) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296258756) (lf 8707754990291166740488) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1657386792527921232) (lf 891820483728162884) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 17043571204107) (lf 8264925054926368129048) (lf 17043571204107) (lf 17043571204107)) (node (lf 11363464596172608782356) (lf 8855446071655795523656) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426915254343) (lf 9530114062) (lf 65426915254343) (lf 65426915254343)) (lf 3293449)) (node (node (lf 30238650343447) (lf 900805692213428252) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638497305) (lf 13288824902) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 16375906340) (lf 15101304989) (lf 15101304989)) (lf 3342661)) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 138005085618264) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927719) (lf 8560036937906308562980) (lf 7449927719) (lf 7449927719)) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (node (lf 999886538786652302) (lf 109955995140136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 7305577260705321746440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047028777) (lf 8781623046772594769956) (lf 7047028777) (lf 7047028777))) (node (node (lf 684626317392527492) (lf 918813493921382416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185293) (lf 8264961099116549947444) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 82472767504396) (lf 112713566560397) (lf 112713566560397)) (node (lf 134706416615604) (lf 972886377069412422) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745353871) (lf 112160387203096) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 828747552714588168) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 17181081620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077)) (node (node (lf 100615985488007) (lf 918821190502776862) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 1130494776941264932) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709958095064) (lf 17181376568) (lf 123709958095064) (lf 123709958095064)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 94568939257900) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 1080981565829988392) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 17180983304) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 1108019659892768806) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 109960827043856) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452263) (lf 7527172402059630149686) (lf 16040452263) (lf 16040452263)) (node (lf 130856783528078) (lf 6125057699778824273932) (lf 130856783528078) (lf 130856783528078)) (node (lf 206716105588792) (lf 134154914824272) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 82814444134824463330082835) (lf 774704900767809564) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505339063) (lf 16845471756) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 101165136543766) (lf 6510288921) (lf 6510288921)) (lf 3457321)) (node (node (lf 48929945329673) (lf 7527082316872943042590) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 138001057972280) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 15570108496) (lf 1892515) (lf 1892515)) (lf 3342703))) (node (node (node (lf 4764852231) (lf 548928) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583015338118) (lf 1008900880973955116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 8707691939896383438856) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648379043718709350) (lf 8560262128882793775160) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 112711552868493) (lf 819738698689347608) (lf 112711552868493) (lf 112711552868493)) (node (lf 16107536528) (lf 1008918473160097856) (lf 16107536528) (lf 16107536528)) (node (lf 712787) (lf 1153022669072302092) (lf 712787) (lf 712787)) (node (lf 3162371) (lf 1108019664321953896) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657349) (lf 783712101364776988) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813353) (lf 10403086356) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 8707908120375079010326) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 119309428007049) (lf 7896107270340352737310) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592303) (lf 1130522267014070342) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 16376496236) (lf 15638241477) (lf 15638241477)) (lf 3539325))) (node (node (node (lf 40133852209159) (lf 8855121781696298680336) (lf 40133852209159) (lf 40133852209159)) (node (lf 11611234443) (lf 100067235512366) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 1044909887320621064) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303419363561) (lf 1153030369411907652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961448974183116652550) (lf 810731500105793560) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 8855446073854818779212) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 17181032462) (lf 65426780905495) (lf 65426780905495)) (lf 3293453)) (node (node (lf 84022336846697872777953286) (lf 10469507100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543145) (lf 14496784472) (lf 4362543145) (lf 4362543145)) (node (lf 6510338079) (lf 108862791794726) (lf 6510338079) (lf 6510338079)) (lf 3260743)) (node (node (lf 1279055281468424204) (lf 918828887084204072) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 581699) (lf 140753058881640) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 7305739405685070168100) (lf 16040927463) (lf 16040927463)) (lf 774708756574732316))))) (node (node (node (node (node (lf 90117) (lf 900827138327379996) (lf 90117) (lf 90117)) (node (lf 990878240020267148) (lf 1008901980485435432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 135256306049142) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1153022670682914852) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760533807327459983364) (lf 702640711002193936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7527172397661583638574) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 8560262102494514708488) (lf 1663115) (lf 1663115)) (node (lf 17248952557) (lf 1107993268392165444) (lf 17248952557) (lf 17248952557))) (node (node (lf 87420906365063) (lf 8264961083723387158552) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025317) (lf 131956428636256) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 675621313334919188) (lf 122610110881991) (lf 122610110881991)) (lf 3457297)) (node (node (lf 100615582834835) (lf 112160655638556) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416630964) (lf 16846258284) (lf 12416630964) (lf 12416630964)) (node (lf 1827031) (lf 16375922726) (lf 1827031) (lf 1827031)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 98966985670696) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 524328) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 90169080578056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 1153056755543883812) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803498022609028) (lf 783705504295010320) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 101164465455116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 140750776565830) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 123155503644696) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 1044920334828765192) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1098979474080727060) (lf 53332287348809) (lf 53332287348809)) (lf 3178789)) (node (node (lf 7896026205551489900690) (lf 774706001621647390) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 1044925283906158628) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 129755526299716) (lf 827427) (lf 827427)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 783720897457799212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 1098968478158979080) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057873069) (lf 1098986073566511160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000834017446539126980612) (lf 702645107438092312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 8560027917512914272268) (lf 44535388905489) (lf 44535388905489)) (node (lf 3113068) (lf 1108013059601662032) (lf 3113068) (lf 3113068))) (node (node (lf 1220629) (lf 900805692213231644) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 137998105182220) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 127553416003606) (lf 123159866687688) (lf 123159866687688)) (lf 3424565)) (node (node (lf 10330573028832560988168) (lf 7527091324072197799966) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074909) (lf 140754334187576) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 127557845188696) (lf 1990819) (lf 1990819)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 1080976073842098252) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 8560172030501967134728) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194287) (lf 9076843020541638803512) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 10200875032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1080987063388209216) (lf 12282388627) (lf 12282388627)) (node (lf 5973254165) (lf 972854491232206860) (lf 5973254165) (lf 5973254165)) (lf 3326211)) (node (node (lf 810733705035423890) (lf 7379508363183486566428) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543159) (lf 16845553686) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 107763145932836) (lf 2056415) (lf 2056415)) (lf 3506497)) (node (node (lf 972878684850667656) (lf 8265060166213724373022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 138003205521488) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 16510779510) (lf 16443547845) (lf 16443547845)) (lf 734172511369134104)))) (node (node (node (node (lf 1138821) (lf 10940022812) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 1080962874132037672) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 76974940848136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 8707745998485074772004) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209028) (lf 711647910256951312) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11068316684945203691532) (lf 112161863598126) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 1099005861554880520) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 1153040265016705092) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 1008889885857677336) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 1130485978969063432) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 108861583835156) (lf 135804250415255) (lf 135804250415255)) (lf 3211543)) (node (node (lf 118208171548823) (lf 8855446047466539712540) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416614552) (lf 16509747227) (lf 12416614552) (lf 12416614552)) (node (lf 1585320401457315920) (lf 108863999754296) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 109955995164712) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 1080973869248479272) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 108860778528776) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 1098986072358551590) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 117659824472116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681671) (lf 118756651761676) (lf 16040681671) (lf 16040681671)) (node (lf 135805928128694) (lf 1153040265150922822) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9731956877) (lf 6420178592157042720796) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 138005084962824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 891794095449096212) (lf 6510288969) (lf 6510288969)) (lf 3162407)) (node (node (lf 1253401) (lf 94568603549726) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 1044926383417786406) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 13288210502) (lf 1925349) (lf 1925349)) (lf 3309929))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 8264952087519248678956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 8560036922513145774088) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152652) (lf 9076689898154307928120) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95118293049483) (lf 85772107743256) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174669969) (lf 131953610063926) (lf 16174669969) (lf 16174669969)) (node (lf 62128917192777) (lf 1153011673955860492) (lf 62128917192777) (lf 62128917192777)) (node (lf 25502253116) (lf 1099005866923589720) (lf 25502253116) (lf 25502253116))) (node (node (lf 1946361877) (lf 10469310492) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 1130538755796418572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866572952) (lf 17181098006) (lf 123159866572952) (lf 123159866572952)) (lf 3424567)) (node (node (lf 119307280507029) (lf 900806791725056030) (lf 119307280507029) (lf 119307280507029)) (node (lf 499741) (lf 1130531062973005892) (lf 499741) (lf 499741)) (node (lf 7047258181) (lf 17181638744) (lf 7047258181) (lf 7047258181)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 810743594733699118) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 891787498379329544) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946257) (lf 1108019661100728376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046286980775231620) (lf 783709902341521432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 8265105225299742343240) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 90169483231246) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 16845832248) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 127554355527716) (lf 1663131) (lf 1663131)) (lf 3195205)) (node (node (lf 221203) (lf 8855401012569777553438) (lf 221203) (lf 221203)) (node (lf 1441187619047702584) (lf 138005219033168) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 7231871364596804927524) (lf 7047274567) (lf 7047274567)) (lf 900803493190197272)))) (node (node (node (node (lf 1204359) (lf 783715955963707422) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399822) (lf 918834384642424872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026932878649893058) (lf 78074452492296) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161865) (lf 1098987171735978020) (lf 7584161865) (lf 7584161865))) (node (node (lf 110510650499205) (lf 810727101253877776) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234445) (lf 123156980039726) (lf 11611234445) (lf 11611234445)) (node (lf 12249124497688531386436) (lf 1153056753664835592) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880243) (lf 1099009164116344900) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911367) (lf 8265042148516679974936) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1130493675550572552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 129752305074196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773)) (node (node (lf 100615985488019) (lf 819741997224230942) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 2097307) (lf 516147) (lf 516147)) (node (lf 141302345490649) (lf 129754720993336) (lf 141302345490649) (lf 141302345490649)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 783720904101576748) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 1080976068271767592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 129751499767816) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1153040263003439142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 7527172381168909221904) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 918834384642506806) (lf 11745452175) (lf 11745452175)) (node (lf 130856783528134) (lf 16375709708) (lf 130856783528134) (lf 130856783528134)) (node (lf 7986815033) (lf 1108019662040252486) (lf 7986815033) (lf 7986815033))) (node (node (lf 1204243) (lf 8264852999531353325596) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 1130481581190922252) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973286937) (lf 1153049057888632852) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 31337759301641) (lf 8264925058224903012382) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 138005085208614) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 135253218738246) (lf 1925351) (lf 1925351)) (lf 3162479))) (node (node (node (lf 4764803079) (lf 109962102112320) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 828737103596027912) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 134152767275064) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (node (lf 131953073684624) (lf 1080973869248479296) (lf 131953073684624) (lf 131953073684624)) (node (lf 12396644407632368042000) (lf 8560117989505461846028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248944352) (lf 1153056759033544792) (lf 17248944352) (lf 17248944352))) (node (node (lf 86321931657363) (lf 8855211860285916020764) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 1130531059349127182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297153620230170) (lf 828744800177422358) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3440955)) (node (node (lf 101715094446217) (lf 1080950779504230430) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915929829532) (lf 1130538759554515012) (lf 103915929829532) (lf 103915929829532)) (node (lf 6778560549) (lf 135255500439656) (lf 6778560549) (lf 6778560549)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 684626310882066448) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 7527091332868290822190) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 972888033719779464) (lf 1098987169856929800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192107241) (lf 8560181070686570725444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603766799) (lf 8855220865286147522584) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608667668) (lf 123158724870216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48934106488855) (lf 127552879132686) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 47830836387863) (lf 918820090991345692) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 16845946950) (lf 3825639465) (lf 3825639465)) (node (lf 14832738461) (lf 135250937036836) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 1130533264412213352) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798663) (lf 1098969579549671460) (lf 7986798663) (lf 7986798663)) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (node (lf 999903581552459926) (lf 112155286831144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 666607517010395144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807456308923179341512744) (lf 1098997067340775460) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379382255801213173892) (lf 963849490866176016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629957) (lf 6051207673089068548108) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443654324) (lf 1044943972181082182) (lf 16443654324) (lf 16443654324))) (node (node (lf 6420178585566483398790) (lf 8265105198911463276568) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 1130504670667014152) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 7231862348601457147924) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 118208171532423) (lf 1008893184392364062) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 828752501791981604) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 108864805060676) (lf 140752589668572) (lf 140752589668572)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 918828892922937388) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 14362001448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 1153056755678101542) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143965709) (lf 112159850332176) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583343) (lf 8265042165009354391606) (lf 16040583343) (lf 16040583343)) (node (lf 130856783495310) (lf 6789140486433576091660) (lf 130856783495310) (lf 130856783495310)) (node (lf 1693418338057388088) (lf 1108004263508508752) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10134659219) (lf 783712100156768284) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1130494775330652172) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 107762206408726) (lf 123709622509769) (lf 123709622509769)) (lf 3375405)) (node (node (lf 48932092846101) (lf 8264952079822667284510) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 1130522266074546232) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 15838576720) (lf 1990891) (lf 1990891)) (lf 3408241))) (node (node (node (lf 2617434119) (lf 1597504) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981061849222) (lf 1080958476085624876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 9076626821371245559816) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503521126143666995246) (lf 1098997068682952760) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049477) (lf 83567179005976) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1080976068271767616) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 7969876222341210996748) (lf 16309215443) (lf 16309215443)) (node (lf 3187075) (lf 140753864818792) (lf 3187075) (lf 3187075))) (node (node (lf 99516339658901) (lf 7527055294175667142684) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 16845537300) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1153049058022850582) (lf 2056413) (lf 2056413)) (lf 3375425)) (node (node (lf 828746454143238280) (lf 8265042151815214858270) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 1130531063107223622) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 135255768875116) (lf 15638241445) (lf 15638241445)) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 83572547584016) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772000427) (lf 900815587818078254) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1062924286098538504) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 972885277557784644) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961448981879765196806) (lf 7379508360984463310872) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322573477) (lf 123158993305676) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 7969732108252646506510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 8855337961075482624028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543129) (lf 16846094424) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 11140726822) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 10478020865789331144716) (lf 963864884028997672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 140754334580840) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 7969822192339821985828) (lf 16577798375) (lf 16577798375)) (lf 783715955829489692))))) (node (node (node (node (node (lf 155659) (lf 918823944650850332) (lf 155659) (lf 155659)) (node (lf 990895282651873428) (lf 98960341893160) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 138005220065398) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 7305793448880598712356) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605864921497911300) (lf 85771570872336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 7896107279136445759534) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 8707836055084459556872) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 140750642348100) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956871) (lf 100065759117336) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 137997836312584) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 90169885884436) (lf 122610110881943) (lf 122610110881943)) (lf 3490067)) (node (node (lf 118207768879251) (lf 8265105201110486532124) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 16846274670) (lf 101717040857240) (lf 101717040857240)) (node (lf 14967038111) (lf 135251071254566) (lf 14967038111) (lf 14967038111)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 100066497314856) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 918844280247222312) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 91268592222216) (lf 14430052551) (lf 14430052551)) (node (lf 128108541542600) (lf 8560118003799113007142) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 107761535320076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 8560262136579375169606) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 131951596797976) (lf 44531361882121) (lf 44531361882121)) (node (lf 65425170161703) (lf 1130531058946473992) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288983) (lf 7305793440084505690132) (lf 6510288983) (lf 6510288983)) (lf 3195173)) (node (node (lf 7896026202252887867526) (lf 7527046288075924013086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 138005085192228) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 16376168516) (lf 843843) (lf 843843)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8264925065921484406828) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1153011673687425032) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823949) (lf 9076680890955053170744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321394720907) (lf 6715317487938654404632) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 8265105215404137693238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 8707601870102859120652) (lf 62128917192781) (lf 62128917192781)) (node (lf 25502253116) (lf 140753058463824) (lf 25502253116) (lf 25502253116))) (node (node (lf 15944596496403) (lf 918820090991149084) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015642742935) (lf 1130531059214909452) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687640) (lf 129752439291926) (lf 123159866687640) (lf 123159866687640)) (lf 3522869)) (node (node (lf 10330573028832560971784) (lf 7896026205547059920926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499765) (lf 1130512371275055172) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 129756868477016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 13691805772) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 117659287601196) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125705) (lf 8707745983091911983112) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317913796782) (lf 1153049060304551992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7526974222789667537028) (lf 6420241640352802766872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 15033172032) (lf 16308920467) (lf 16308920467)) (node (lf 186922882973764) (lf 1044912086343876620) (lf 186922882973764) (lf 186922882973764)) (lf 3449251)) (node (node (lf 810731505810817156) (lf 7527082315773431414812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772715033) (lf 738672804676984854) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 108862657576996) (lf 1728715) (lf 1728715)) (lf 3522881)) (node (node (lf 972878684850651272) (lf 8855355976573503766558) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292319) (lf 138004279394384) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 2097396) (lf 16443547813) (lf 16443547813)) (lf 734173610880778264)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (node (lf 10551816850382935736334) (lf 12080021544) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840344261) (lf 6789032397843495747592) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8781532974780047196196) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 7526983229984559317008) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865973856059428) (lf 8265105211006091182126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 1153049057083326472) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 1099005865581412420) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 1080947480969347096) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 10402988040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 9932767252) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 100615582834823) (lf 123155772080156) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 16510050422) (lf 516157) (lf 516157)) (node (lf 193520556818520) (lf 12348686392) (lf 193520556818520) (lf 193520556818520)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 112163272884264) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 13422362664) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 9127460872) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 9076689888258703278118) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 918813493921579024) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 123157382692916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13624729743) (lf 127552744914956) (lf 13624729743) (lf 13624729743)) (node (lf 1112522164304265398) (lf 8707908146763358076998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956873) (lf 6641539521041959993372) (lf 9731956873) (lf 9731956873)) (node (lf 93696104703966975552176150) (lf 1130538755527983112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794713) (lf 1044916484390387732) (lf 794713) (lf 794713)) (lf 3211559)) (node (node (lf 13745439023113) (lf 783713200876404766) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 1130531060959739942) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 118760544075846) (lf 1990885) (lf 1990885)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 100066497396790) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 98967589650476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 1098969577670623240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 972878680488017976) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112710479093899) (lf 6420178589958019465240) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174653585) (lf 918844280247222336) (lf 16174653585) (lf 16174653585)) (node (lf 53331750363153) (lf 7231952416195958210572) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248944352) (lf 1153049062452035672) (lf 17248944352) (lf 17248944352))) (node (node (lf 3556974613) (lf 774704902110019612) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925142) (lf 1130494775464869902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 6789140491931134230550) (lf 778323) (lf 778323)) (lf 3506487)) (node (node (lf 101715094462601) (lf 918821190502973470) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 1130533261996294212) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 129757942218856) (lf 7047258149) (lf 7047258149)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 8264952088618760306734) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 7969885227341442498568) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913489) (lf 140753864425528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582788) (lf 7527055291976643887128) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 8855401035659521736776) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 91268994875406) (lf 48934106587207) (lf 48934106587207)) (lf 3178761)) (node (node (lf 17044108140563) (lf 8264961085922410414108) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542169) (lf 13154607172) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 129753378816036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227973)) (node (node (lf 1286299) (lf 117658348077086) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 17181139024) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 7305658340891777351716) (lf 7047274535) (lf 7047274535)) (lf 918823944382414872)))) (node (node (node (node (lf 1335431) (lf 900806791724818462) (lf 1335431) (lf 1335431)) (node (lf 105014031999119) (lf 1008906378532012072) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 81372987424776) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161833) (lf 9076689887159191650340) (lf 7584161833) (lf 7584161833))) (node (node (lf 110511187370117) (lf 79169132494864) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 819754092523339828) (lf 15906218155) (lf 15906218155)) (node (lf 12249124497688531386380) (lf 78074720927756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224480056519836713138) (lf 1108019661906034756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480967) (lf 109961363914776) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 747682759421771784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 16375775252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 118208171532435) (lf 86865713889310) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 2097403) (lf 516139) (lf 516139)) (node (lf 141302345474265) (lf 16376070200) (lf 141302345474265) (lf 141302345474265)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 810742501865848876) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 13690830888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 16375676936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1099005863568146470) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 7896107262643771342864) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819226791) (lf 1008906378532094006) (lf 12819226791) (lf 12819226791)) (node (lf 122059348295822) (lf 135249326424076) (lf 122059348295822) (lf 122059348295822)) (node (lf 7986683961) (lf 1044953867785797712) (lf 7986683961) (lf 7986683961))) (node (node (lf 1543675923) (lf 8855148809891132719132) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1130484879725854732) (lf 105015777091751) (lf 105015777091751)) (node (lf 729113) (lf 90170020102166) (lf 729113) (lf 729113)) (lf 3375401)) (node (node (lf 48929945346057) (lf 8855220868584682405918) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 140754334040102) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 17181491270) (lf 1990887) (lf 1990887)) (lf 3211631))) (node (node (node (lf 1543626759) (lf 112161125400640) (lf 1543626759) (lf 1543626759)) (node (lf 819750800901554310) (lf 918828887084367916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333810761) (lf 7969822176946659196936) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080994217999302828) (lf 1107986671322398776) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95118293082253) (lf 783709901133512728) (lf 95118293082253) (lf 95118293082253)) (node (lf 131953073684624) (lf 13422362688) (lf 131953073684624) (lf 131953073684624)) (node (lf 12396716465226405969936) (lf 8707691942095406694412) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248944352) (lf 1099008067020619880) (lf 17248944352) (lf 17248944352))) (node (node (lf 99516071190675) (lf 94568469331996) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 1130533258372415502) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1062931982679932950) (lf 1827037) (lf 1827037)) (lf 3473723)) (node (node (lf 119307280490633) (lf 10603724830) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 140754334285892) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 17181769832) (lf 15906709733) (lf 15906709733)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 6641512492847125954576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 7896026214343152943150) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 1153030365385375752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303419363565) (lf 8707755023276515573828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 25840603750411) (lf 95667712540696) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 8265105227498765598796) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 129751902421006) (lf 65426915254295) (lf 65426915254295)) (lf 3195149)) (node (node (lf 47832447000599) (lf 1008892084880932892) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 1269840) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 17181212708) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 1286173) (lf 819749693805658152) (lf 1286173) (lf 1286173)) (node (lf 175926223011896) (lf 1130534363923857512) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798631) (lf 1153012775078117412) (lf 7986798631) (lf 7986798631)) (lf 13087473688)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 117653516058664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 8559955857719852957704) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 9076770951952484466724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900799099506311300) (lf 9664004112) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992653) (lf 918833285130879028) (lf 12684992653) (lf 12684992653)) (node (lf 121509793800333) (lf 675616915288408076) (lf 121509793800333) (lf 121509793800333)) (node (lf 134706416615604) (lf 1062958370958999622) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1187857) (lf 8855401009271242670104) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1130511267736879112) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288983) (lf 7969732111551181389844) (lf 6510288983) (lf 6510288983)) (lf 3359007)) (node (node (lf 118209782210711) (lf 1080950779504033822) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 1130504672546062372) (lf 1548467) (lf 1548467)) (node (lf 140752589668568) (lf 13153992772) (lf 140752589668568) (lf 140752589668568)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049378) (lf 1080987063388209192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 6789140484234552836104) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 882806687403638840) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 8265105194513416765456) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452239) (lf 109963377180726) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770662473870) (lf 7231862344203410636812) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 206715166064696) (lf 140751984590928) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 14161191059) (lf 810733698323644444) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1130504670935449612) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 108861718052886) (lf 123709622509721) (lf 123709622509721)) (lf 3457325)) (node (node (lf 48932092846089) (lf 8855247890182446678046) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 1044936279022436408) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 1998928) (lf 1925315) (lf 1925315)) (lf 3457393))) (node (node (node (lf 4764917767) (lf 963880277192015939) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 11543248940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 1153022668803866632) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503521126143666995246) (lf 1153040264211398712) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479093893) (lf 900803493189976088) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 13690830912) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1098986070613721100) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 1108019664724607086) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190661) (lf 8264925057125391384604) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655861) (lf 1130522263658627092) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 1108019658819026966) (lf 1810587) (lf 1810587)) (lf 3408193)) (node (node (lf 972861642219094152) (lf 8855337962174994251806) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309039) (lf 1130533262130511942) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 17181802604) (lf 16443613413) (lf 16443613413)) (lf 878287698908119056))) (node (node (node (lf 40133852274697) (lf 5829873768000938803216) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 918829986595995694) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 134149546049544) (lf 1679563) (lf 1679563)) (node (lf 17248952559) (lf 1044942872669454404) (lf 17248952559) (lf 17248952559))) (node (node (lf 87420906365067) (lf 7896017195049270280216) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1098986070747938830) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 84023517546404981246148614) (lf 109961632350236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825541145) (lf 15570526312) (lf 3825541145) (lf 3825541145)) (node (lf 15101321431) (lf 127554489745446) (lf 15101321431) (lf 15101321431)) (lf 3342663)) (node (node (lf 103914386137229) (lf 1008900880973791272) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1130534364192292972) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863)) (lf 810737553593761820))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918841536836894748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 918833285130780712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 17181925620) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 7969876235535350530084) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869319544422404) (lf 711647908646338576) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 109962840309806) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388921925) (lf 1153040260990173192) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011731837160) (lf 8560262135479863541828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938927759) (lf 918817891968090136) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859460773) (lf 1130480481410842632) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 101165002326036) (lf 135804250415303) (lf 135804250415303)) (lf 3195157)) (node (node (lf 87421443301511) (lf 8855401011470265925660) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717040857240) (lf 1999003) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826975) (lf 17181229094) (lf 1826975) (lf 1826975)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 10939269160) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 963880277192015912) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 101164197019656) (lf 15503794375) (lf 15503794375)) (node (lf 131957033582792) (lf 9076626837863919976486) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 112162266251316) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 108861046964236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 135805928259798) (lf 8707836089169320017990) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1224988445433233416) (lf 711654505716105244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 1130533257969762312) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 882786896194338836) (lf 53332287348761) (lf 53332287348761)) (lf 3227941)) (node (node (lf 7896026205551489900678) (lf 7895981169550786134046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 1130504672680280102) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 135253084520516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 98966985769012) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 6789149491433807593480) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823917) (lf 1153029269094957112) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 702645109048705048) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468561) (lf 117659958689846) (lf 11745468561) (lf 11745468561)) (node (lf 53331750395921) (lf 8781388846397831544844) (lf 53331750395921) (lf 53331750395921)) (node (lf 3113020) (lf 134156257165392) (lf 3113020) (lf 3113020))) (node (node (lf 1946329107) (lf 1008892084880736284) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 1130533258238197772) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374549144) (lf 16375791638) (lf 119311374549144) (lf 119311374549144)) (lf 3359031)) (node (node (lf 84122774184073) (lf 8264961087021922041886) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 138001863278660) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 16376332376) (lf 1876069) (lf 1876069)) (lf 3539321))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 8855446056262632734764) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 1098986070345285640) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 1153051259327840312) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 8264916047727113371672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 16107044928) (lf 1482805) (lf 1482805)) (node (lf 186922882973716) (lf 134149814485004) (lf 186922882973716) (lf 186922882973716)) (lf 3482023)) (node (node (lf 810733704834072708) (lf 98966515908636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 16845668388) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 11006509092) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 237595) (lf 112160789856286) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 138004547862608) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 17181884534) (lf 15369543845) (lf 15369543845)) (lf 774708756306296856)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 100059853537320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 7305541231908302716936) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584161895) (lf 7969885242734605287460) (lf 7584161895) (lf 7584161895))) (node (node (lf 110511187370119) (lf 86871082516496) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 117659421818926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 1099008060578168840) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 1153049061109858372) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480971) (lf 10201071640) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 16845438984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 118757188632596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 118207768879239) (lf 131951865233436) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 16846340214) (lf 499763) (lf 499763)) (node (lf 193520556818512) (lf 118759604551736) (lf 193520556818512) (lf 193520556818512)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 1335336) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 963882476215304232) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777927) (lf 118756383326216) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 8560262118987189125158) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 963849490866372624) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 131953475846196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966907023) (lf 129751768203276) (lf 14966907023) (lf 14966907023)) (node (lf 135805122822326) (lf 1099005865715630150) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 9731940489) (lf 711654507326717980) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 140747891343368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 140747421122580) (lf 6510288921) (lf 6510288921)) (lf 3260711)) (node (node (lf 31337759301653) (lf 7379481342685233922078) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 1130533259983028262) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 127556637229126) (lf 1876163) (lf 1876163)) (lf 3244397))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 819749694476828716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 1153012773199069192) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855504637150434525356) (lf 1044936275599687736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86321394720901) (lf 711652308303462424) (lf 86321394720901) (lf 86321394720901)) (node (lf 11678351504) (lf 963880277192015936) (lf 11678351504) (lf 11678351504)) (node (lf 62127843385361) (lf 828739302619283468) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105584) (lf 1108019663248212056) (lf 2105584) (lf 2105584))) (node (node (lf 3557007381) (lf 7527046286976412385308) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 1130504671069667342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 8560027923010472411158) (lf 778315) (lf 778315)) (lf 3359035)) (node (node (lf 119307280507017) (lf 963857187447767070) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 1130534361507938372) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 130857453863016) (lf 7315693637) (lf 7315693637)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 98967723868206) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 8560181037701221892104) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722695761) (lf 1153056756886061112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 7895990173451506008088) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782372) (lf 117661166649416) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232775721031) (lf 108861181181966) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)) (node (node (lf 47830433718291) (lf 100066027552796) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543157) (lf 16845930564) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 130852890460196) (lf 15101305037) (lf 15101305037)) (lf 3293509)) (node (node (lf 1302683) (lf 8855446048566051340318) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 1130531064315183192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 7969741127546529169444) (lf 7449927751) (lf 7449927751)) (lf 918841536568459288)))) (node (node (node (node (lf 1204363) (lf 900806791725080606) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 12214255656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 7231790284410349322248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 8560262117887677497380) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 900799095143464976) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 7896026217641687826484) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871749) (lf 6051198665889813790732) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443654372) (lf 140753864523844) (lf 16443654372) (lf 16443654372))) (node (node (lf 11745222791) (lf 7896125281440327368728) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 1130494775062216712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 135249863294996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)) (node (node (lf 118209782145171) (lf 900806791724859422) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 747687708499165220) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 135252279214136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 819749701120606252) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 1008923970718318632) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 135249057988616) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194637) (lf 1153049059096592422) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143932939) (lf 8265042144118633463824) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745419407) (lf 12214337590) (lf 11745419407) (lf 11745419407)) (node (lf 130855441318030) (lf 17181016076) (lf 130855441318030) (lf 130855441318030)) (node (lf 7047159865) (lf 1062968266563715152) (lf 7047159865) (lf 7047159865))) (node (node (lf 3422724115) (lf 86871887822876) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 9395462156) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 91269531746326) (lf 6510288969) (lf 6510288969)) (lf 3424553)) (node (node (lf 31337759285257) (lf 95668115193886) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 1130511270958104632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 14496235600) (lf 1892547) (lf 1892547)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 1335360) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 963864884029161516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 8560117987306438590472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 140749837041720) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 810731499300388888) (lf 112710479126669) (lf 112710479126669)) (node (lf 16107552912) (lf 963882476215304256) (lf 16107552912) (lf 16107552912)) (node (lf 12396716473473078722576) (lf 1098979473543856140) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17248944352) (lf 1153051262549065832) (lf 17248944352) (lf 17248944352))) (node (node (lf 99516339626131) (lf 6715398554930970476572) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 140754333843470) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 140747555340310) (lf 1810643) (lf 1810643)) (lf 3506491)) (node (node (lf 119309428007061) (lf 7527172388865490616350) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592311) (lf 138001997496390) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 130857722298476) (lf 16443580645) (lf 16443580645)) (lf 3506557))) (node (node (node (lf 1122313) (lf 7895891089861657165840) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 8264961095818015064110) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258696) (lf 972852292208951304) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194349) (lf 1098987173883461700) (lf 16175194349) (lf 16175194349))) (node (node (lf 9961376916589078724614) (lf 6715425574329711493144) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025331) (lf 117661435084876) (lf 134702591025331) (lf 134702591025331)) (node (lf 52232641372183) (lf 135249460641806) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 47832447049751) (lf 1080949679992602652) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953443865) (lf 2056272) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 101166210285606) (lf 6510338135) (lf 6510338135)) (lf 3227975)) (node (node (lf 1279055281468424212) (lf 94562295316520) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 565315) (lf 138005085749352) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 7231952429390097743908) (lf 6912794663) (lf 6912794663)) (lf 89620666974236)))) (node (node (node (node (lf 1089541) (lf 94568939094056) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 123151745286184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027664485213765386246) (lf 82472499068936) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461640) (lf 1099005863433928740) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803497552822404) (lf 774698305040252944) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218125) (lf 1008905279020466228) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 90169349013516) (lf 130305886822541) (lf 130305886822541)) (node (lf 134706416615604) (lf 134153706799174) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9346855575561) (lf 117657945423896) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 1130512367248523272) (lf 31339772698647) (lf 31339772698647)) (node (lf 729175) (lf 8560027921910960783380) (lf 729175) (lf 729175)) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 10603528222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 891802896575283236) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 118760409858116) (lf 140752589652184) (lf 140752589652184)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 11544059948) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 7969732104954111623176) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016382146554406048989228) (lf 8560172056890246201400) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 123154966773776) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971431) (lf 7896125297933001785398) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 7305649320498383061004) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056435) (lf 1062977062656868432) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 819740897712603164) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1130511268005314572) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 10066984982) (lf 119311441666201) (lf 119311441666201)) (lf 3359023)) (node (node (lf 10330428896601853558792) (lf 98966650126366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532541) (lf 1130533261190987832) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 16509747280) (lf 1925283) (lf 1925283)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 13422362691) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 109962706092076) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 882780299124572168) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 8707908139066776682552) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552835717) (lf 963853888912687128) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 1008923970718318656) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 891789697402585100) (lf 16309182611) (lf 16309182611)) (node (lf 3219847) (lf 140753999134838) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 95667980976156) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 138005085061140) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 91270471270436) (lf 1827027) (lf 1827027)) (lf 3440961)) (node (node (lf 972878684850667668) (lf 109961766567966) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309023) (lf 1130534361642156102) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 135255903092846) (lf 15906676933) (lf 15906676933)) (lf 10939924496))) (node (node (node (lf 40134926016521) (lf 702640709391581200) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772016811) (lf 1008901980485582894) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1107960283043332104) (lf 13758980235) (lf 13758980235)) (node (lf 141303419347177) (lf 1062957271447371844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387275) (lf 98966247473176) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859493557) (lf 123159664394326) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 1108019658282156046) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 8265060165114212745244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 16846225512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843423) (lf 129753513033766) (lf 1843423) (lf 1843423)) (lf 3457357)) (node (node (lf 121506572181645) (lf 1080958476085461032) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 138005085782124) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1098979475154468900) (lf 15638257831) (lf 15638257831)) (lf 819744752848519196))))))
set_option maxRecDepth 524288 in
private def p27496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x406e1ff901aa0573e1c32550298cf6189a813c7130e3d3e6e7cd876aa04b07f40b3501b808a406a811c5ff20431a14310501f844617dc128501d8bfe3d5a80dc46908313e9e11181b3063e3e9c04450198ef6401c12750178de640563ac877d1f5d404e15c8f52a0230764050500f86320e2214ec29d05260eda806cf2f0ee9402e004801320130c140b250078f2e1cc236dc6db0ed11ef630087bd0b7716ec3324505853e127c07345018a0a14042b650059ef61e9a801c29d03fa3f3a800c64d1f0f16ec34b4517880211847c345158a2a157c28b4fff8d16178c2e24ffd8a9610942a24ffb8bc63e22776c3ff1dd91ede19387b682f70fe4211817b0e1a1de27fcc0870de31e5c3784ff7839e018c04f43518c0e019c218434f869e0e941a84ff5806a04a43574ff38bae18927b6c2211ed91ede11187b69fe306940d1800d0212026a37fc7c10dfd3fbe2e085b51fdb14242184feb801a00240cf4fe9801206827f3c22304ca093c7d280868f6f17b402d82508e1b1edc386431788de0282189c317073a0c4a7f2c583084a143a796c0731e593f8e2bf859a9fc30efc1e48a489fbf00d404c801101cd069e0d38d070372363a0d3c1b7037a343a0d1c1a70026068a7eecfdd1fbe35ac1358d909fbf09bc1388d609fbb30c4613826d18453f6e112803f04753f661ed85791ed11a861be837911f11a6e23e84b48cab1a842d6869a8ca319542d586509faf02f47b3863d051e3f563ea873d8f7e1cf2057c4bb096602bc08d4fd384ea0aba7e8c5e704853f3e05480e287431a2c34c421d87420e6c2c0821c8673043c00e433386720ccc1db4fcd87c60d227e5c13b03413f262d48fc78b5619927e2c56309691eb63ac87ac9f871b6c3d34eb99d723b02118c22100560a241184eb99d721adc7294fc18152046a7dfc5830ad91abe05480e68d571aac2da86ae9e0f07bc783856c9f7b15bc7b84fb98aaa3ee27ddc57f0b323ee62ac84b28b3f0ffc2b7841a8b3b167c2aa859c8e971f143a54fb78d4a24127dac3ff0bc6106a799c3e71e65081e0f682069f6716042cc4fb1845209e400e4f9580a63e52190c32104a11dce37686db8db61dcc2104faf8bee10861fc842088270ffc20942bb85761992767ce6b0d6e3b3a7d6c3f900be108a7d5c2dd076d3ea60e78f589f4f09447d2c72b0dd93e8e09f850109c13e862bf84b49f3f181403282589f3b0214392c7251f371f2c3774f998e561e9a7cbcf7b0f013e561fc8421010a3e4e3b987c90dd93e4622c843f163d3e3e5e082ed16bd3e362728f8b8fa61e263e287889f130ffc2358f87807610627c2c5c50d7e1a442b646758cea1b3a7c1c5f90c413e061ec83ec9eff18645104f7d877a0fba3e1c7d30d721b9637287c288170fdc2054f7b8f921dca7bcc55d0ad6128a7bbc22104613dbe35f8f6e9eeb0fdc2e5844b08153dce2ee86969ee315fc2cc4f6f8d1a15b27b6c2ed0b9a00bc1194f6b84ee02b408d40ed82760582074c0e9001603b2777c3e51ddd3da67b0858c9e9f0f647a74f6787923d9631e86c89ec7163c7b0c3f11ebf1e743cf8762843707bc10d4f5d8a56162a3c7c57b03d205cc107816989fa1e3c390416382c600340b440a3844a00e42f2830304810286051800901413d6603180a09af3011420a46df8dde1b7600386df0db91c463e2871099df1764209425d809e0144029804d00963d646778d3d1af20adc1138f531b5e09743048db30d66362c19d825484bb3d4c6d782271eae09746c583470d6636ca7adc5cd04613d66092804f1a7e0494028804d009633c46bd82b70c163d4c7988f571b720d1c6c686b31b7d3d5e113833b04b53d562ff825a9ea7089c2ff82589ea30b741a54f4f877e0fc27a6c04502c93aee75d8e4d1c9e1ac472a4ebb9d763ad435a8ec29d771adc3598eba9e970ffc112804700391c1e3e587068f671f243d94f498bce011c20b476f8f2e1dba7a3c7cb0e493d1628386ac9e870074058c1f301613d0615a82b1076d3cfe2b78f3988fa128a38ecf390e393cf6304825a9e7704ec0cf43f58ae20fd279cc7db0f313cde2588daa9e6b1e442c74f338b0e07bc08c821c9e63089c305825c8def1f0437b47af8f821eba3a2c68b0d2d1bae37587449e5f1f2c3b54f2d8c16096a795c7af0f821db2794c7130f351e463e7879a8f1f1b943c7474d8f221e7c3a64f278ede1e5c39446e98ae61ba2792c18b03c53c8e3b587cb0f513c861e286c69e3f18c432646298b521aa2313c6270b5218a278ecd951b8e1adc6e84f1b845a358278cc3f30fad1ef630086a88dcf1b9c3de4f17878e3bf278ac7cf1e270f0c3634f1181ba081a787c22904560eda786c47f0ad93bc61eb8ef09e171d74389c7d10e253c2677b83ec9e0f04fc10d4f05880610142b64f038a3e3c0626c84e69dff037c11b82a28f771eec3384efd8c721b2277dc2dd1df309dc1e683b683ef079c0fb4ef78f9e1d7277ac3cf02b60812779c20704060f3c0b24ef185b60caa777c1ef0312086a776c5e308311cae3e4872a8ecb1bac3b247a38db61e8c2d347418f7e1d0239fc7db0e7d3bae09d801c9dd307bc10e47bb8f761f3e3e887ce9dcf1d6c38cc7db0e391ba60f680e107eb0f4410343f38dd21c62102c1ed04090e361fa838d07e53b960f4857907b60842771c36107ae0fca770c4810965) (q (ReplayFast.packedGroup 6 0xd404588b7839e024445b90d199d6048464f48b7916a3e7c45b851d1ad1432e864800d00c6400c28681cd039e430e86190d08117018c70490cb0a1a3fc480181cd039e37ec0458e169bef3c8c86d4cbb9bee123465d50cba19638442258e049c1311542248e08a1bf15fc2a450dd890612e286dc5cb0c3543663018430a1af10c42d49052a1934324031809f039a358286acd6b1ad21ac46b950d39ad611546b450d19bf638043588dfca19f401c80f4347868e357a866c48d1ee9432e21f84351c114326031809f1fee071c8618fe7096e17e486486230cf235d2864cd051ad21764863c4e31ac541de83b8faea18b35ac3598d72a18735a435b8d6aa18335a421e8d64a17f19f416850bd818a0072858c3e5215f160477450a38ae2080a7ffcfff1c1e10fc70b50778efa1ccc127505b8cf2189a828cf710afe429a825c4b720330ae4804c60504b13e9e7d38e0f086a381a7d3c449087a3812045cdef04ce022a67dc57f0d35022e67d8e171bde387402b8fa70115400e0d081a507ca161c7744fa78bda015c398877b1f4e383c21f84209fff115421e8e109fe3182c2184fe78bfa10c27ebc0f50db93e7e7b8857f1f3d3e9e28686b31c3904fe782813e82f701740bd4f5b80d23fc2788c0511fcd3bce1328fa69de307b477947db8bde40623e8c05f20a11f2e1e48fd68f9301ac85847c5806a42ba3e0c06121451efe0eb90088f4b17e483b479f80b6412a3cec5d50f491e5e09590028f2b0ffc7ff479380be416a15dc67d05751e161108f5a841b07a4106421383d2084a3bfc5731e2108d611082348467088411941f983ce07e20fdc1e703f51d9e1ab8ef0842307a4108420f83d2083a129c22304a5092e111824a88470fe4211424f8446093a126c22304991c6e3b3871a82731e7c09c47598f3e1e72371c7590dc51bce3ac86f28ef71e5c3bd46f98f2e1be23abc7bf0efd1ce63df87388e071efc38147438f8a1d0a39bc7c50e6d1d4e3e887528dc31f4437045538fb6154a3a3c7db0e8d1d563e087848deb1f2c37a46d98f921b622a9c7930aa51d4e3ca855287331d5c1cc47518ea60e62382c75507311b863a8839882731c1409c40078dc2001a36cc6d9000d1b8e3718006a0031774800503980b240e2805c1d7201542ee2b88fb29fdf01c47f750b983b20c5a80fc05f203d0d4620083509fa308947e842318ba208c27d1c4051f453ebe02f8fae9edb09b47b64d7987fe35e2677c3ff19dd42de0378f5687eb07b41fa414183e2050234ac6bf0d290a06114828084b3089c12c4257844e095a100c1ed0401080e0f68202841307b41044243844a090a120c225048108f6112823c847f089411f4255844e095220ac3ff0829106e1ff841a8c671b043194431880210c2270c40509c108ee112823a843307bc10c421f83de087a10bc1ef042d42d61e586c6882f0ffc20b434780de0d1a286c6070a194076037901ca08301ac8204f3180e63cc27a4c3ff1e913d660968f58a167060400e50b1825a0272857c12f013142b607e801ca15707347ac50a980ca089c15b8258a14f156425c50a58bc6145a851c12d013142860969010a13f1194200850706a140f62aa8f9f8ab212d277dc5df20790b062c08548857f0f8c77d425b80ca089c7cf8605057e0b0412d509d85ce0592816c06520591cce3ac8732a093099c824509b814e03da12dc25b21330cc41db40ad82360b3c7e082d7015a425e34182a2a12b11f425346018c021a9a7cccf990c353f0e01d846b1fed3cf62f58fc2868f089c1a38f3ca00b401430d50938dba1dd2848c5650a310cf6113833d0c12095a847c47d09654236113825b04b20cc47a0502d844e40b23c3c7d10f0d41fe78583ea9edf0fe483f413f9ede15b409f84e0a11704f42b64f2d844e01cc3058f2d04b20cc47a082ff0ca9422611182a9049d09461118250a093088c2f69048a10f0cec1c45019844640e415490188ee717ac3b950858bd6108283dc22720f5420e01181b9010d4206088801ca0ff13cc211507d83a2151a83dc33b1e5940b6304902c8f5b1bcc3d6861aa0f304d40d8817ca0e3074c8384fed80e23fb2257c4af0ad9143620080710a1a10c283bc67b0c4512ee33d84b7896e158425d50758416068237dc7c90df541ce0ea9071806e027a3dcc65d0e661d643dc501b8bb2406a20cc3ff00821062837c0a501f11d3e3ed874f073140be2fe902ea0db16cc310506b853a04c2834c3cd0629419e15282cea0cb1a2c3535063a09a40e2830d05d010541462799050a0bf175431886730c9d16862d08420a0bb1bcc3ac877d083f0fe420f505187f209942fb905120b70c7c80f501580be405480f5059844e3cb282bc1c7013d3d561138f54a0ab00dc04c5015a02a1cca829c3ff083141468038422a09f1084826c0f90dfe1dda80bc5fb0c411dae3b587cb00be405a384c7c90e11412e2d185a120930c7c12850478aca143a81ec3ff008240f2822c47d0971022e111808aa08718b431f4fed8bfa10042318feca0830adc7a9503f8b6e16e400e5007a00e1dea81ec49f082d40ee24e84990ad940be2ec902ea07317bc21047a58d0218822d3c7cb0f4a169a81bc22704b540d62fe845f206717643125031860a1a7280bc7751f5d0c8680b8082811717d4190408981120004045502f88be187a816c33d04b5) (ReplayFast.packedGroup 6 0x119c237860d00ee1b8c0e681d31ac6121c6828d3521f204d401886dd01e205ea243c355090e149439b44879ace347444d848704e61cd43df84f309de13b45b285528f7f3e7c45e46e3800a000c233816f8976347c35a8dff096e175c7c140fb998a1ad42ea9017199103d6002800308ce3592001c005102e000c07a80fb1abe35a46b5800508d610cc6b38faf0efa1ccc3ba805907f205bc08e90d11ac634d437180350f8a41240098d610f7e35c20b7c00508d610cc6b38faf0eea3cbc6b1816d02de04bc64f416f800a10cc7d7877508d6358c1fc816f1ac2205401b8099201635c240acd670dc73cbc87d8d0500623dd4242848b192d1b6e2458f7482df099c80a836910e503ee6af805908663ebc3be87331ad2076445a8d6a81eb001407a84651ac903d640b8d688117430c26a4003902e00142198d6700c6022c3e290d1102a01640b780031be21b6c65c4003800a101c02c8d6707f2018c3e290d10866088c2fb8faf0eea1ddc3be8f2f0dfe1ccc66180f5122203dc07d800305523dd4663848b198a19d4665416f82de37bc2358dea82df016420e83f900c61f1421982230bee3ebc3ba87770efa1bfc3998cc302de11ac65e80f5213505be0b786e321d9205640a8ded08ca37ba40ac7db0116018c1118057102a11944578e10902b015c1118e17122233023edc7db08ca22ca3edce0f08c2381a045c433039e073470b8def21da37ec2f680570d66386c70e808b1c321f6c154866d1c1e093c230872b102a381a40bcd4f10ba001428d840708e235ac3588d73102e35c244dc51f1135353e20e8d6b0d62347e6a784b690bb358c00284611c221ac442e8e149a3b3ebc7cb84d29a3719ec7c14c979ada276614f8fde8267018c4ec40f59e5e015c111820b0342068c7e581330632094c07a86dd1a3632f40188c969a3705b40148d1a997f19f416b48af922232fa371c063039a1f1466080a701ee082c0d08fcb02661b8c68e4737913622bc13987370ebe0e32661c0630f8a330c05380f7041606847e581331a3e1b8e01486e29c0b0e7c1034d4f9ae6022c6b84c9b80b64122488c3f7014e05b401689110ed12766801809892231bec36c80f7026641d245acd61209234d2459c46b1c092176709808b096d205e3039064902b1e9c86d47eb884219b480245498f4e05fe7bd8fae82df383c6f78cc100ae029c0908faf202a1ddc18c86ff0346082c07b4005800a01947f8904a82db00b4866408b8d161802002c00521ce431a002cceb1abe359c04588b3116a05b4050811d0fd605bc0978d650a9201547d787770ef21bfc386881501ee03ec00280a7048e05fc2a38c9a902b22d46b38faf0eee1d546b58173193e12dc30a84d515da123c33b8d6c8a9324442798d6b1abe35a47d787770a921d5430a858909ad1fae0458d3482db22d4459808b1ace019c86c80a1013e047400f803b006a00dc0b6416fa1ea43cc87b416da19234d402a87eb02da276440b816f102a029c64f416d80aa35ac6af816d02e6327c6b1822310ba029c6a747eb80aa1fac6af8c9f1ade43ec05382a90dfa03e287bc8dd144e05cc4cb50f591ba289c0ba8a10a1a70e6c1a94007800e03e2862c03b2183176420b48b59166151c45a4f898ac2166a6a8c5a91f112a162fd8624916b359c86080671fce434a459c8b5218a3544459808b150a431e81484b6950b00d4542812f1ffd2a160ec90f6916b33ac8628d511166022c0978d67096e3e7c86488b5218e03cc87c8a8515d6198c2688aeca1e70f9410b50c7a1f22762862c06706a23f9c86381d9218a358286ac2df0281431e0338fe706a243526a8cd671aa2431a870c6790c3d3ffe032809c9aa33ffc6a888b3006a105434d857f0a85435e17181409fff354445980351ace438c7ff4d51916600d486b4d4d8ae6080a459cd67011643cc6a881d9218e353445984b70bf23fcc6b848b3993e359c8798d51011607648638d4d1ac612344594d4fa1c24332459cd6721a212dc81e8f39116602346b08d6b144a40641338d5e9a9b019c1a88fe71fe20d3c6a68d611ad6353c6af481581ee205400350c7a18e359421a8d62a18f019c7f38d63089635aa003c6ff000d3e9e2b085989aa3354487f85d71ae11b6e01690cd0bd61b6a704c065203135467d381d31ace43446a890f31c12022c25b88b51ac2023480c90f51abd3e9e8798fa6a1871d543b64d51a1e60d448614d4f863e099c5084d4d9a9e35343598d50a1873e9c0e990c29f4f35a48638d049c133e9c0338fe71c12381c2258e16a1ff439c8654f438432157c7a14c9b993613cc66050fd8b02086287dc0570446341464f8d35026a00a405386dc916b22d487ccd651ad213cc69a50f3a1d643ca87bcd5f1ac243d687a831f1a6943d687a82671ad543d680a8d64a1e700ec81e9053082a43c62ef9094a1df35ac35b8d60a1db37ec70b82671bdd43ae01d90d780ce435a874c6850c4d439e0338fe6a1cb17e425b50e38bb2414a7a1c21704320e941d3856102823d0a865c7a5096d11fe23f80b0a193161c10c48b7891a102a2d0c5a10815022e04590ca85831754339862281170b04031808b1fce432401a88b71acd0b06031808b1fce432401d800d1ace3e9c0e781a1034a0f941608ee8a1c31b643b4408b8116432e03190c920070034801408ba196359c864800d0076))) (q (q (ReplayFast.packedGroup 6 0x32328b9ce8518d21164747517189b21484273516f8aaa15648a1516d80da1462121c5e5048545561e79154a2d701b421851698f9e42d2362c5711de90a361e486390d8a1f4c3ea87430e7a0a328b3c0d7040545963048256a2c709d43e5516189ba05028afc037013945760358254a2b714347f8834aa2b31364899d1330fa50ba6174874ea2af120c058515582b608028a9c5e1047d16ee2da85baa2a315c47b846918d2213828a5c0b32295453e0378254a29b178411e42ab848e0aaa7b2c5711fc507ee7b28f1903f50a36116828d05df0e5c177514b828608028a4c52d0b15451e29684e6a28b11f425051438cc6042c25c51418afa166a89fc54d09cd44ce3c484e68c8f120c89946438c8e190c2e2513d8fb242d289dc3d101aa08040a9815922021564046801d1f6244e609680b0a26f15bc2cc513581a2031c00e5133820202c2898c561094d44be367859ca25b177c829512b8e8e1a943b351299e121b1a893c3ed224b3bdc36442f1878a0bc2890c74b0e411e2e30282568dd70f4489042f38f161bac17951238e361e2a3e3c7650f8d44862b8910085e30bc43a187d30d8d447e30a8670a23b1eec361511b848e0ca288cc0d50401445e29e8f70a22b1f5c3ac858aa22716047774fd59faa0a32886c3e7221905260a481f69fd73fac7fb5111850a1b82887c3c1017e053c0fd510d820e42ba885c5ff04ad442637287d2a20f179411e51058fa61b9435e51038faa1d5c24a510181aa081a87fc7130e1d43ee021823aa1f315c410350f780a211142fb80871f26108a87ac1c71f9543be2ed90ed807208fa873c46721cd43860db82ed0e4a02220ffc03d02ce07b40ff856c9dd701a477550d18bee093a3a0c5cd004a1bbc3768f470e561e141198735078209d4382425d810e097404447058bda014439a825105b60f7415787410e09433626490cca04b11a48294fd7823a3e52161c06b05851cee2ed8d1a8e1300f481281671e1e42f22d2c74f0e760a3a25dc03f047d092e37687090e561bbc1118d4f063e04d42d2824b1fae12ea866c76b08153fd60218ff48e6f174c39b5025807a40925cfc5e7008e2e7a863c0430bca0c2c12050c3893a42b60208414a13b1174829509b8bce011c20d50938eba0fba83ac027010d412e284845d1fe141261818240a05b00842f481250f5b19b43d68084a047179c0239052a02b140c27f856ca01f0aa439a500b837a02223f5c5e90fd540260238ba0a00b0114776500388be414a257c4ad095d3fd62ed8fdf860209027d2c5d3081522de2e988b68bdf17bc01081251f293e5e2fe86229eeb17c41274f6f82fe1bb270ec5d908d2189270dc34f063e284270cc073211938562f8805102460aa40428fa5049d384e2fe8e1188c61892707c06f1741383619b83889c17381c84685a9048208fc17a82911e820edc19a82549c0f0a5c17e823a9bf3182c12c4df785220eda6f6c04d20723e4c0414deb80ca027a6b2c40b1e46186a04dc0610252073c04d42ed80620bb41194d6388de00e47fb4d4f80b60c7c1284d358bca090268fc2dd07c60d32665c5550a2533262ed84670bfa1892663c0d9094933160c281409987018c0e6809e998300e40328ba0997b176c11f4cbb8bb2145a65cc55f0b3115262a4861a992f17e48704ba18bfe176c5cfd03704b2090415f823e96cb179c120491b8bce08fa488ce09096d22f601d8414916b0a6411f48b380c6073404c48af87f2424c243489b8b064112439cf4706ba08ca42ec0650131205e7a38232902b019c233809c8fb700ec236809c8f7f056c3c1c3cf0f0315cc10247498066173430d87a91e5e3d1c2058f77090a0a0c7fa47378066427411947358bda09a412742eb8dde1bb47a3872b04663ddc127825107820bac13a83dd0dc21d2419544a980a209a484144a5894a156425446e38c16042c12c45f39e7211f42aa84b28b4304ec8568fca85870b0c80444ef803a064c08d44d79bee05b225dc135035e05e2243c05d1edd000e0018cea84ff00b424684d50f061e047978f7b0b41096e09d8f4c82670b7418640f98c12096207ac27f0b8900162af85650971000e00180051ace03d409980f91ae235d42eb902281f30164219902d1ae617cc21087751e5e01946b580f91ad211ac0ec8d6302da1f1464f413381ea107400180051ac204cc2378d690d6a347a099cd611ad61acc6b981331ae105ee806903881f716cc32540f58006001407d87db02f6101c30680f5173e2e84238848703b2384c25b825b05fe0e2a243cdf90d66385470981338c12419207dc0fb026635920bdc17b1c2211bc707417b88ca119c70b40f581ea001207cc0f91ad505be0b6848d011504ce00284671ad503ee001860d01f343bc358902d1ae503d62328d6881e317e42ea86730c41000e6758d5f000a000c2378d6901e200142198d6701ea000c2368133025e14b408e8faf0efa1ccc3bb87550dfe17dc02b8d1d09ae199c07d80f9091a122c66285d51f06331c154900f04a503e602b8cbd014e123c07c8e0b055217547c18e0c81f7358c65d848d091603ea099c0f1000a03d4001846708de04cc0b7817b21f212ec6b38535123a3e7c268891a82f704cc002846d08ce11bc306843300ee121c6b140f1800a000c2378d69000a025c0d5843301ea3ebc3ba85f707f2015c111800308da) (ReplayFast.packedGroup 6 0x4242070c0e1246949d6798915d096d49ce6228263191949c63ae8f4ea4df0b7c09d830ca4db1b445ca526b822a3ba2934c6d51b31499e2c18ff0a3f30f348fc830ca4cb060408a5263884a11ca930c1d10435497e21284b6a4bb0de41c6525b845648ca10fc18b043d49662488e3ca4af3c648f751318aaa44c2859c187216549561df922fa4520fc21cbc06101390ce6070922e865348fc0fb4115822a0ce2153c397054e0ca2109c3e10425420608b908082270f2c38d81f6821b044c0865253846e0574189517f82be45fa928c2471aed49061bc9240a49f1a5c187524d80de0962925c69706214926795863ea48f055c0af801ca48b1a5c189524386f60d8c481524186c6285291fcf0b07e148f677383f0a4770f6c1bd91ad23b948e62f28696a46f3b9c10949b387b20f6c4d952358ae64252086c10d00391a560aa801c85c30b8434a4a61861e0c44021823e8c6718e45304481890218ca919c2df003944f68bc871b8e3644f2918c7cf0d9548be2b98208a37715742b591bb094d33b66dc8d6704c635ea675cced19d6098c679522d808211e207acf0f01ea0eda4e3c3db07ae271a915c03f197948761ec921ca4531d74913c7cf23a9489601e80e6a447081c102803d0d5d48868bc921f9e160e3290ec3d714ed486e1ff840108e148662d685a90d59485e8fc83148e4f1ebc39348918806224232cc7b30cb137de1e682f51bed485600b81a4a4271a5c6f2521180ca0952907c3970559483617a83b68f970efc7b387cb0fb20e543b283f0a4170f941db520995ca0efc8ff9208916b00fc45a5209871a0de451f520782ee15ec10852058f7647f2901c76523c548061df8355071a47fe3ae87cf0d8d47f631b86c8a3f70ddc1c651f9875a0a8a8fbc65f0cc217128fac3cf040947ce2c184b88497016c12550cd899e433279ec4351e7909fe21a827ea00f17dc80351c7887e471a8d9c6830d9d46962f691b2a33301448d24e198c163862831c05920c51fae21f87ea89af112c26b4ef380a23bca8c0c5e3230143c623e90f0992f176464b442180a61082807c57b23310a361b9828c82930f0c0a4425d80420972254c45b09511b8e03986e2916f01448074505805622da0f5c0410a0904e60f581388c8b0f1c32251f18afe41128f0c57f23c147be1e581f8a34f15bc84a4fa580663e92868c05f21a1465e03891a6a20317948cb50f580c643d284ec3d12201412e022909c9d9f01c48254797807a1e5a72dcecf0d661ac472d477f83da1dfa10fc587043d47362f191cc9237011c48d50c588da43127f8c0731fe13f460238fd0a3db13142c742ef85de0a2a8f5c14b23d30f2c0fb5181882615cc8c0421f87ce046410f50f1a1e2128a8f3c0d522a947962bb858ca3c70dec1c650f3833a43ca8f0c56f0b2d05a60b48210a3bf0d7c1c651dd8af605cc10851db821204c28ecc58702123ba28ebc18907ca0d228eac3bf0d8d126e24d84b8a3a7011489651d18ae6081a8e7c0bb03f1126e7e0806d09650cbe24b849b0ad90cb6197839306591cd602887348e6f3d1c39b51cd808a106a8e4c0630276071c0d25007890e401c6a7502b8bba40aa1d7c0710a1a0eba8e3c05f0fd53e6603883af8a120eba127cf99049d43865b68b79086e2dc2793c5d31e4d220602f88809e4f00cc793507780663e94242902aa0db00cc2e98f769e4f102c7938f769ff30bb40db8ff90e5122062fb90768cff19fc80048758ba64382176c5d305d921c6438887502962202438c14f029a21c279ac5df0082127c20d4bbd8b96102a5d5cf350d910a8601f82a09737010c8a94b97808e454a58cc5b50d2d2c5658a8b9717352c5658c91c91645193e2ea868120da193a588cb1516222c8a5d1c10b007a04c25cdcbbd04de2e6a5cbc271238d2c5658a8bab04c22e8a58ac26904de2e5a588cb1504c62c428e5c5df0825472613682711621471e591826b174547160c881de8c471a042ff8622a387071c04c42a18bc20a8411f479d8bfe1e728e0c03922a546fe09684b88c9f1a042ea864e9f2f1a042ea8f96913307c40f98898a2a70a6c8a950498bca41228dec769054a1cac12747258e4a3db2210c43b0841325e22f8c969f3b174c0198f9d1eed46ee2b581ed0aba07cc07480e3008212828dcc0ef0969022613881b3011146de1308084a36b17c4336844b04c6135a8d9c5c904d2186a8d8c683172546be1e586c8a35b3b9c1f74df980e637e2816c4590b9a09bc81645ef888217ba311c5d50c451f4622287d0a35706d427990f6913316bc2d8801c91231004259487f90fe226405f8890828f051c36e51a98bfe1882121c0430485413e02c904e8847014c211430b8616059a8d3c1f103de14240d051a584ca06f4043503f83e207cc81f51a38b66194a1d7c1f107520ebc0f781a1035207441a551a18116102a8cfc57922f94676283834ca3370f6c1f7519982e6083a5cfc60b00e62e7a8cbc3030479191605f81f88c83190432285c4a32b06540cd801c84870c2c121519387fe100c250519187ca16140ce821aa31f15dc570518d8b6a16a434e518b87ca062410b51898b0a062c10c51878b0a062c10d518587ca066410b5183a2f23ca42c651818bc64014829917f81ba08228bec21322f71c742c650918b06424425e5179878e02e40fc51778af227528bac44d0896)) (q (ReplayFast.packedGroup 6 0x12e29c7c5830a214e3603884308e3b1c742c7538b8a7214dc48a5389a42e1052240c5c504f612029c3c5a908614e161d28ee8a7070e941cd830ea30b1e2c8c28258a7033cc48798ff0a6ff3d7c1c6537d802e0034073537b892232a29bcc5630ad212ca9bbc4531cf5482e0f7920aa6eb408c14c84a4a6e7491c1025371877a07e29b7d183125d4db62f08652a5bf4b7c35742df89ba0b7a9b5c4df24953e1e7a484131af2178c1894b198bba3e1c3294a61963229829b4c5d70bb60c3a9b3c8b9097e22ea9b2c04506254d8e4bc8add017622c29b0c52f1195485e0239216a6bf260c95d8918a6bb45f445853498b121b428d0c48b0b9e46829a0c13303514ac62b984a0a4b30efc8cd520d817624a28d1d2fb01d545ee4d3863d13c1034e069801c94030f845004cc58bc243b216fc2df1989411e2d491a2841f15e48bd820e9d334ac46b0411b8016002408d4e2f8306076a712d2591ca1385e9a086c68d2b00f434a4dfd9d323ad42238c769be335841448d929bdf411c2594de9806e1a5404f4993a6920de41b18992809305740244cf187b24ce2609cc1319e232a408f8c2c99e304840918c0a9893019c01c809c8e3b1c741084c1399e232540928c12988315e48bd8210987b02f405c893092d30bf490648a9949e22a48c1896891b323641b188da987731046248c3d04c609bc61d4c49988209c41338c3a987b30f41348de898833104624825f04d630ea624ce2504c2315a620cdfd1be209946204c3f9c2e30fc131826f189130fe61f82691bdd385e70b8c8304c238ba9adc5e30d2d485e1e68041008a485a9acc3ad073e0c529abc4310b6a13829aac2df02aa05029a9c3cf03da48ce7879233076d4d4677b838ca69f16d42d48696a49f0894115924e81c3192407051d181ae4742927c5c30b62493a9a6d1d5077e3c229a5c3e1233d4d264ca83671381446e1ee911aa68f155c0a0517d8af20f6c8be53458eb21642925d2d724954d0e1e48a42a42b004490a5341879227da99fc10923114cf6009800902cd4cee084918aa673191478592daa66f0f948ec49f187b627c299ac3e123b94cce6ea8de11f8f3e0c2fc8fc6a66305cc39091dc86870d0c7a0529582e64a52997c5e50d313fe60138ff8833f4c9c0cf4a99953228545048357143d4cb606d932b82b20802994c03901314c9e00b801302354c962588470a2430f7c890520f848e0d9c907911aa64315cc0ac9320a6473bdc7c0433987a20ce23b3c16b0ecd4c8606e8202a63f29b41ab8a76a63b10b403a531b80821aba956c115255a00727c2c6071f094c6632a8de4a2e305348b852cd84ea0f043704af98c724b32319caf90c6e18ca57ccaf914cd49ae2c381ed1e1e15cc3bf847d1e0e49aa78ac3c31e291a762f1869c8d731784325435b8d4a147c35c432b86b60caa952c3cb25494c5e1ab92e6a14f15548535315884a11da989d3031e323c82938d16924e14c461eb8ac89e2311142fb8f10a61f11f415c84b8a61b462c470530b8bfa17120e0c1c10e293c5678a875d26130dbc1f7530787b60fc2982c5db04814c0e1e1814f03ed0bc60a782f0a54b4a9478c91fca40f0f7c903530184de39925b2c04716c944860bb857b065644841084a99a6022a641b58ab4a6030d641af8a9ea5ff00340098098a5fb00fc69a52b1a562364297dc03f007a0c3297ccac925ef1a9457f527ba5e649ec073428f87760a3a97ac00902c14b8e07692e2a5e7004400480e6a5e300d47ff461d8c3a109c23a52ed879e4bb2977d2e300720c32976c15b09764552975c6d11b314ba63319044989f099c6274af98c7a2be223fc27d019a11fa973c3d707d54b962ed85d70625455e13e9156a5c70c3496b823ea5c3178432641998332064c00e52df807a00fc189471b8e3647ba612cc31184a098c611517f8ae60f3c8bf468b8d1618a434b52dd89ba15b2935c5871e0a49aa96dc3bb07e1478e3ad91e28e431c840e0c711038112ee96b84bb06194b6620384e8a5af0c342f28310a5ab1a8c28c52d387ca0d2a968c0710349482e16e920aa59f0f2436352cd879248c2965c27525930f24147873d0faa1b2a963c03702c1067e034819ea58b018404c52c380823f3a960cef707e14afe77b90b4a57b122c7d252bb8296044a95ccdf9096d4ade2c390449897181c3544c478b0e3bba27ec6a509b2147c0bb84fc8dbf1b7c0434c3b988e30ec1368c4aa52f4a5c07c834ca50b4a146138d7704d236420b4c6a509b215ec0b450ffa1fe0712956c1872191490e92192ad143d4ad61de92b3829607da958c2631aed4abe0a59170a55b0d9c1be8902a557181433252a98ac24a9e06580b0a54b0f2c8e75295a52a1c82951c6d11b0d4a8608a90c8a53f109c25b44818c8612042e2529d88fa4a2a94dc2471b0d4a662ad91f4a52f0b741a452958e22070a949c21b00d23ba2948c3cd02be036c100528f81324a3401b8200a51b00d404c4f8b9f161b0a945c4250b0612ca939d273189d4a2603080990016046a943d28704d609946af5287984a097c6115285a50a099c1328c30a50b35f41388c24a4ff17ec35685ad0c41475e0c4927f23ad4a0e7148c4f04d637d2932c58704364994774528184da357a93fc34d0c1209640358216a4fb018c0d2527b801a069293cc065206d49d63c59274a4ef123c364509180de) (ReplayFast.packedGroup 6 0x9a41338b27177e1f0425a43b38c024efc41684a1083a15a42b18b43178646e41d993ed167609a41338b070f822cf21d9c3b307562d34599826904ce0a645848b4f1fb604bc94c80e8a37310742b4856323712f0e20e85690ac62d145abc03f05324fac25a46018cce4efc5b7841d002e15a42b193d50cfa2d0c3008bf3175a173c598c76b255518062b18569083a4efc5a18b6f25c205b43b48f2f1ef61ea400b86bf176a3eb42758b310c022f0a598cb6f0b9617ac20e801716ae1f0459853d58942194a970c059024209fa35cc6c10d7147262fc8fc58cca0af425a4f23883a15a47e24bf5891e048426a46538d82178414d86528f8300e4030812d0f8202740ec8470905b20b45b74be780b242125a1c2c3096920b62508be717ea20b42ed8b42905b2f9c8e48031002e20b42f28bf717d2300636d8f2327a920b65f384a1105a2f945fac48b146920b64168be709422d0c245866f14652d0e5f384a1116a2d0c2488a34905b2f9c2e791c90062005c35f8667105a17ac30d87a91e5e1b6c970482d8cce2f9c2e791c90062128420e80170d7e08945f2848b144a20b420584750eda00e43d7823f0506410c8fb8bf497cf1afc6008be70bc24b8634b8be8980348e46008bff277e03c45fb4c01a47217ac5a484d70cda30049708bfe969348e45a453d58bd619bc86d4b4997fe0a845a451c9a3922dda5edc3a30ab60c040e98bdb02c604bc10352ab805a4f828e4d1c92556123424590c71692431c1508bfea77f10749bc52ab894228d28e4d1c90d7e1a5c5af51c98bca2d7a89cc6b717813f7e18c84eb23913e467bd8bef8bd610825f1c053004606dc0434b319662186a5edc0390602074c5ecd2ff02c92f2636082b925552cc6598826917692f1e0218fde885f4f945f840178866005c5e48f49085e2f64220843b178d2f665908435163910be00b843317923d242178b1f27de2f125e4c433204612862b4855b09460a842504b659f222c842238bd6802f005c0308563085e15a425a44bd8ac615a425e4017807210bc219809f002e0ffc2d785b7048210cc1d183b117924f4ca028ff30acf2f6c5e5843517c9005e2198039013e0e8c1d8801717b2500c5b24017886600e404e8567002e027c21783a3076208945e4907303b22f8c89a84bb04752f8e01c84330ad20ecc04e91390acf00e421983b10ace089400e93bf17b310cc01c809d085e2f2448d82cd0c4e2f645f18bd708862f925f1c455087a2f6a5eccbd917de10fc5f14bc997924f545ec843517c54f56224843717ad2f265e28bc7087a2f229dfcff720e60502217c433085e4f7ca0093bf0072019c04f93d927b6076484f93d4a7b34f7c9ec9400a8073feca0253bfa7fe4f645e54b978ad2156c5cb93bf094d4f7ea0193ff085e4f7c5e55403885e10cc22d902327e71afc5e48bb727e62f4a5dbc6b3176e4cbc5e8463f8c5a19a431f5401885e4f7c58e442f88021b0435f82252806171421794032802112c227845308662c84112840107660ec42b38039189208fc5f18ff720e6050400e91350c8d501683981d90621500ea00844b0bca2fa2a00cb7f27ff08942ed930a9e8b1afc3038f44a33b41648ce8ff0a7fb013c0d99074a7f7009c36d53f9a0ba021a285c50b27f148e635f9238a7f31afc30486a6a7ef4cbc5d94c4b8d7e312a9fad32f16554fce30385070d4d4fc62298bc6a65f1afc181932ea5c319dc97050839ede420a9f7c44d17ad433e8678faca6171b0435f840126154fb601f829927d704ac35753e98276072c0d253e78d8215a41da85630ab62f4c5e284011f094f9635f86968617011c18553e38042049404253e18922102a970c6c105364b829efc433204541d62299074a7b74f6c5e4844b17c54f7660286b317814f6e2278455178d4f662f38516a7af2fac5dcc6b317714f565e98c098d662eda5e1cbc30d6630229e9d3d3087e112c5e253d397ae10e45e353d18b321b427adc4650a12073c7ad4bab898a18dc5d553cf8cd618b4144863e849f17b412753cd984a09bc1348d5ea5cf3d7c97341c18296070495953cb8ade3f8a9e4c3db0af23d8a9e3c3c90c722eaa9e2c36325cd4bf618192fca00f097c803505780c600dc82b5283a506099412f8c44a787035c25253c1904a209c1ab8822a36f00948db53bf8532246a9dec29924553eb62fb8faca77735846bb8261184d4ee61448c32a76f0e6c1ce850d1fe20d2299ed33d22bd4bd600992f4a76b14e42c853b38ae208228a4c7912169409e8f49027042112263e191d4872314b426c857722921e643cd87870f9e139436386c3072212242a953b1877e18e489292da8a6f14dc2c8530987724c229d7c5770a4a1632899d1331e414eb60358f5289fb15ec27e52f1825e4bc28abc11122ad0bae01782ea8e0b09a4382474184d21d020a3c3f7028d0bbe1e082eea0ef177483b48af80ba22ba2d0c0690b4113be03484eea2b701c48ad529983da0c0494c8968a73f0ef49cf53ab8a124e326f7c5831bdd4ea61ec83d714f13186630844b19054e9e25c848301d54e9611b80489e97060c7a553a38022002407553a192f229743228adca73f41fc0fc42df82aa0b7a9cec5790aee27b29a5c0f326954e6e2bc888ea7333c647b3539787b647727bec3db1ef94e567b3889e842703cc10953938b12152a9c8c5630ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc2de85af08020ffc59f8891169a10142e0856f0b2a15c4325880708e6202431b8da31b7612342648caf0fba04a481e45c1967e2d342d785c11ee22c9434b8b88880b2ba440185710b7a16dc2008403080a15fc2b68fc526f12d362d785c1242522462d785c124262d3c59f8b4d164a10041ff84710cf222425a7cae910c122462bf8890969b10042018563172a19f42594b498afe15b259fc5af0b821a5c5c34ae988020ffc5748b4d169243845b88435167d2d362008b73087210d430f8b7e96932d245748403080a2d2c2c985950ad92d2e2008b4d0c3e13525a4cae9080236d45a58437167e372a574cae908020ffc5b78da91b362db421e8b251b3d1fbe1ff8b491b3a1fbc5a4861f169e10e46dc4b4f969210046d5461f9b8210cc2db85af0d0a187a5a6c449086a36b25a4c7ef169a2d2c3428b48969b10041ff8b4d1b3610fc6d04b4d886a112c6d74b4996921fba5a5c40107fe36a421a8db4969310cc2db85af0c3d2bc657891e8968f4e6432247ef8fde16bc2e086971b792cfe5ba8b77164a3702574c3ff1b391fbe3f78ae8964b16542c98f0494671004201858714652ba62d785c10d2e0ffc6d24a33821212d23f7cb2510c245a43cd87ef14664aec574853f0fe92ba6519851b10de2cfc2c647ef9466150457492bb0fdd28ce20083ff08e22d1c2e085af0d2e0ffc5a48a330d0a3b425a4c6851d2d2d1e1ff840108e22d162db85af0c412ba62b78ae89687123c6d14b41a2922cf259fc57710d52cf6296858c96630f2c38987cf24ee47ba592c48d091628f2578cf19235d2ba620183ff2326128c31a80b3147b495c8d74a3389c6044a514c035245924f619a9098916f24f40a588d690c7019483847c1809a048c22c80848ed7013c3b547a58b9a186a3b5c025036609ac0434755814e047c831473b839a49f235cc3c91df9194e01d8eec8c87173c95544d589aa370c6db843f1b5913d630c8613133913c62788d3d09ea36ca278c4f309e23522300cd1509c636922f2cf4901b2246a26ac4d51b72110c6d544d588aa10f46d744d3886a1dac95e44a188da17643d2442f885e28f43098a28885f185430c8af0876b11a481143b38ac6156c9e84017802e2e5c84d40179662005c6fc80731679005e1da8b3127fe0ecc3e08017085e2f2c01385cf0916102c3b687550942134c26a85890cce1b4c5fd44a196624ffc1d987c10942048c0928b5327da2d12217c3b507661f0425080170d8219bc2e4842f175209a48d28b330f4e0a9439585e5091e2cfc45a93ed0b522d4445b8bcf0cca19f45ea45e596624ffc1d980770942005c51284790a364fca217c7c1076a19bc1d9801727f63cbc3d491a5085e09c49fb8ba6885f005c1d983b50f8219bc9fd8f2f0f52469424584a11466436c2f48bb50cfa2ec21dacb3108021b0435f822527aa0ed45fe86030b8a17945ff43b5a7aa2cc41da8baf1bf2195c59a43b5a7aa1f041da8bcd091a2d1c59893ff17e60ecc01384a1002e09a470a93ed16a90ed659893ff094210bc2508a35076612841388653177e4cbc5ff43b3876a0ecc9ff8b1f21de0a0c5e285db0f82128400b86c10ad2158c1128653116a2f745a085cf09164aac3b687af0c02199c33591c917bd180636086bf20862f7c2fc867b10c617121dac3b316e612841da86010c86194c5934643876608945748b250802128435f822524722fc43588bff180a1ae439d86070c852c9601c87c10942005c1d583b108ca427c5928b491fee41642468b6315722da41938b8e8c030ed4250842f8ca62fca1dac3b5085e2dfc5b780670c0237e459ed019166b0adc9c84b2580ce119484f809f1fee07641a6482d83b2027a300cb850f82122c3378b69044a1afc36084010c0617142f284a1002e158c2ad860104ce289451984650cfa165c518852d17e1180611286bf0d82100430185c50bca019c01c860108ca027c0ec8b6a8c0318042718bf08c03180489c8bdb16bd18065dd8bdb16b910be1da84010d821afc1128b290c0617142f28b2a876b1f0400b866b076a2c9458e85e9085e2c1c26b816d0eda1d543008b09105a2c5c58dc2b71bf120b613393f5163518063358bf4885f195c25093ed27210ed632b83b50b521794300842f17a118060338569189210c409691f2885f195c31a85630ab6119421793d10d0d10be1da85e508ca1f0424585a90c0219ac32b8bf1094228cc2718b5f17b62f041338bb321524e421dac601007208fc14c83b3044a20b401c823f0506158c20082250ab61b042b483b51f0a172403387c1091618fc3d8876f02da1b6c5a580310d6210bc59a846520e5180601c87c10cd618b400b8bcb0b9e122c59e823f116a0a0c3008b44967b17945fb4b3b80c6470a599c26900a2093a598c3b316e52ba65e685e1105b2edc9f347c197d20ecc5eb93ff17ca10043608569076a158c2ad82250bca3e1499793d68e771b049b64601a4924aaa1d9cb77277e1cec9df8b6f0766122c24686010942194c33e8b47116a17946034601894210742b485630d722d5c5a343b3a77e2dbc25083b30c021ae45f985cf002e2f245d68f2327da2cc45a2460187664efc250841d002e1b0435f83a307621804574847108ea00e479182bd0f8201840968665013216a40ea924b048118069df83b31792128435c882d083a15a42b1866f175e) (ReplayFast.packedGroup 6 0x12446b243ff87fe3baa59ac3ff26e512061ff8480965b0ffc92d4b2b87fe48ca594c3ff26a51a561ff869496430ffc6f44b1f87fe491a0ccc3ff03312c761ff92ac962f0ffc8594b1387fe4a82585c3ff23ed2c261ff9264960b0ffc840411587fe0452086c3ff021903d61ff80f490e70ffc8ca464187fe1902384c3ff0e111ede1ff91348e830ffc89d45a187fe168232dc3ff1e8518be1ff8fb08b8b0ffc2e2401d87fe00722b3c44d2579158e2f6805104d600942b182510ace0da404345678b9a21cc377456380a2173413580250e5a1cc47a386f104660dd4043450b853e4faa1d9c0510e82016a192c1231f290c3e0218ba084b717dc02f90cd1e7a1e92124c1cb04b500060008b2b07660c3c2858325002e15a41d1856307560ec42b3862f0a1a4eac1a585a90c0612e47ad8be920960c345ff8249141918be2b383ab07620d247a2865b17fe18bc3db844b17711ede5ff8c088cb7159c1d583b106923d149ee44a7a25a129a2b3c3b116ca18342b38ffb00760eac7fb834927ba1afc6a886a88a170004595830f064a28b225ec05d0fd5026e01a809a861f1edc00083b30cb60eac1d8830f00ca382407c84bd039e3d62187c001061e2c1459583b316120924585850b27b92c2e00b83b107460c340ed8b6311f62c3c0d68b5a9613005c1d883a3061a196c30686bf0d322ffc585430f960a000459583b30cb6183400b86bf07460ec40698b09061e401434b8b0b8bba3f7400b8b7316ce2c3c5b78b77170600946004b098caa2e22582c00116562c141d947b780021edc1d94b058cb62dcc21f8b768f6f196c15c82b70979196e1d883ab0c164eac8ce462f97a6112c5f540f981f20d3412a45a5804a013c04344ef8276071c01b8736864b005c2778325173913be00b826d04ce2e621d9cb2b00022dec35b8b6a864b09b41318ba6849b06f47884249802e3e3c5d2419d87922692069c06520e502b62828f9b27c5016e02891b680032cd41d98b2b000228b400b826904de2e62000c3ff015a2cac1d98b95166a2f2400b8b21162e2ca45898b050bda19b42e682630f4a471c3d487a7163e3cbc7a3872b0f66093c584806d01a602cc054812b0f6e000402d82330f0a2c2c141850d165a09241268abd054a3f0416a819d0d0610c459385b9257a13bc0208b1c84930f04124832505b6196c317862d0b491ede00b8b1304c617b43d287a70e56094418c8c4b165a1edc58585630ab61b442cc8b0783a20e22069c01716261b042b4855b160e00ac1188785164e0a0c34180d30c9902b659583b3172a2cd45e485690ac602b425c424f8552015c12740ad802e0e8c2b183ab00c22dfc0968b6304362da45bb8b8516ce016c056866d0b9a098c152824e96ff04b48554b2b97ee2dfa1d9cbf716fe2e541d98bc9180e2cac5ff8be997d211642258b1c97d34fc45904b2b965611645f44c078ad2158c85084b8980b04bc8084bff8d7e4d6a5fed2cd0eb92f2633e86ce966b2e5459a867d1791159e9e98566966b4de459a8df8894f129c20a4bfb8bd61e925fbd0e917292fd62d486a697e304f4783839b04092f961ed8bdf877a2f7691f81f897b7129c8e98f38946713447b141fb879602fc0fd45df814e418a069c6510bbe128a064c3ff0192034a46bc3ff019e42f2437cd39184e06b4683486b90d6236c1b788d690d70dd41bd8a0490b7053445b481d801a3fa22d7c5af103a338c2458cda903b123c2488e7a8b5f3adc674848d1d1110161b5838c88070dfc68f440189f236b21ffc5af10b628cc40e840510de0ffc200840310d614748be80ef096d100e1ff8403251516be20285ae97af0ef49e24bd5820e462a5e8c37b26fe4ed25e7c4d10b2117062c285c097971b3c7f14bb584d63fe2574c55b0ac6166a519c3ff0802100c2c384b290cb36146ef82a919ed0d0e1a18fcc90c30f1c9594831a4e609841378e368feb2ba46ba47ef84e209b462247e18a7216322d7c40307fe100425985830b5e21821ffc3ff080a21ba2dbc4d9029a44ca1ffc85b0b6e19f42db87ef10ca28cc6e084c7097e1f8443088310cf610041ff8bb508e2025c28d87f50b1a0ddc9bf4a338fde21942bc881d14661f842638dc0977f31a45df8c748fdf100c1ff8bcb25621fba2e0c1070b812f2e33b85b6978b12342458cae97870f6c96d4bc19cda3b7c3598eda977f10e46464bb787b20fc2403cd9d26f636ea2dec0d91e7d16de20285b70b7a19944038bb70a3621bc42d8b7110392eee8ba9172901f14b42c847ef8fde203a5dbc4010806161c08c84b4976b10041ff847497670efc8fe4bb1877e3da25d7d3971dce466a5d6c1731a952ea61de93c8972f0efc9e44b71877e3f625b6d2b3029643fa5afcf5f07dd16be2a185ae96bb15146e54b57a68a1f5a5aac2611acd139e981912309cd2d4e77b919a96a315cc06b8208969f15cc8b34b4d887630c25a5c2db06ba1a948904b45878a3c247904b3f9e1607da592c31503ae0c3a574cc3904c2361a448d287277520263e78f20900f2d142d7921b10c1187e2788d408b5f16bc404843d1696187c403480987fe2d2c2008d9a900f10041ff88071ce611547384807888610f473e48038aaa08122d7c4011b5a10cc2db85af0c4a0ffc4018e7b08723ad2401c43f086a3a1a38ec57907be1c723eed2e70b2117061f38ee8880b)) (q (ReplayFast.packedGroup 6 0xaa467c82cd025a04ac61c8cb71b820984028902d103e375414486811bb9308e9148f4e8b7f16c42e19212857716fc2dc82271b0e0aec6c04c198a8216725d4c3bd07b615e45d483f1024248da600c227044a327c6508c95195a32c415482631041211e1de83288fff1ffc05c883686b30d64423835f10892e9e29d8f7090cf0f64421484f9f4615b241ec227044a36046b782631b9d0e4e86485b9002a006c09884b70726069404b84308727003c00a818b084a027a114c3cb07e21d8c3ac93af1079044e1148393022616c4007801b0b8608940b09244822708a4089880a872708a4405811306aa08a440585b1001e006c2e181610d2e213c6008e7285e30bc43898393212508a6433822896ab0dbc1b1884490cf49541ea83db230e20621f6d3511e2d044e1f68112909f08ac112906890970424828470f8b02086a114c80b109e170c2dc86a710ce08a41a5c22704560d541b7834b16aa212a114c229044a300441f870f0e261f3c8f791af1e4202cc31a8ba710951c3e1de822704561c3c3ae919b07de20641ea83d922260d4c42187f102d6443429481c30fbe01ec4174c01877a48843ef91690eba466c1f7881907b24434421484f90160ef44278c0107ae2122600c363109d2e9e1e682a296d3089c11287e696cf147c2444b558736493a5a9c3bf06de2d4c7904b39a3aa2ca63c893ae961f14ec2ce484d8af22cf2424d2bf07dd05a60bb8168906b0ef45d341c182e20702411c5790fc11ff6294864c8ff314d40e0469f879e4eca1f6c69f07d91fb62dc85b10c411fa62258d648be7089c11285f28fc707446a843ed8fd2053c3f14395844e005400d822b03424b4c0d2428f8faa1f6439e8765051e0e541f647e7a79a30946be82611ad51e0626084091cf91c862cf8f708e070f6c40c469f829605343fe464d8af605cc39045f39876208a1e9c3d30be634ac2268d248be710ec2208d2687a7306460b843518350e862998b6c86b30d641b5884c868f003c00c80e30f02039a117cc01071903d641f882f01ea0f4c08e822f001e006407180e70ae6089c00a822b044a0b3c16c83e31f9a0d2c1d08d61250e0d1c6b587db0d0245121d0c2d9001e006407180e70ae616c41138015044a17cc943825f04da1f146be8ef50d0a0e846f245f3844e089474c86851b3108be1138225193e328412f8ca281eb0f4c08e8227001e005411280f5193e3284117826304c20b646568c0b102a1f6c3408ca7194a32a42698cae845f17cc41083e307a603d459c8355045e2ca4413422f87a603d42d885c30d3232ca07ac5f306aa0f4c08e85b1044e003c11485c30032038c07a839b079e1934413882110461a7c11786991b0637941c682d90cfa1a143b086671b7a0b146e8870301de049c22c8b328d3f16c42e182250d3d193608e800f0032038c07a83cf0b62170c112864d0d3f1a646b8464d823a003c00c80e301ea0f3c1169201108d03d608e800f0032038c073857303da16e42d88227002a170c1158225040a20bc16783e301ea2d9c5b48261161e074c3e245f3823a419a1e9c82f016604742d88227001e00542e1822507a64a1c3f6809922aa1a7c2f9864d017a21241168d708c9b20d41b5883887a720fc2df85b1044e08941e98d611d320a246c986810c990f4e05c80bd016604743f3837f059e0b641f183d30ff20494113822516aa35ea1e9c11d045208ac11281d303b2308c6a683d30ffa08b46908b67076d34868d891ba984716c400785c3044a2124116869f083618046b443d39a9a0f4a3f3c7e707151fe61138225184a308c34093b88fdb1fb43fc80bb107617ce08e800f002a089411392870166348408e800f002a089411392870166097c13685f31af91fb605e80b9100a04740078015044a089c94380b30fda34866af82671ad617ce40a87db0be612923f6c00f002a089411392870166097c13682891afa35fc40a87db0be703c42f947e78fce047400780150132354c61c47e78166089c112807700f64a1c9dd837f1a421f9c1e78207017a15cc3f64d53844e0894612868505b11fde40f80b90fed2ca600c8015001e08a4594811d01c6089c1128ca3193e32841bf80991816098440f92210fed34863f180b90fcd0cae16d832a9a0701a4038903c984334846108d53036e340a690ce7b183606cc6904e7b835e06b46294e7392aa4aec47440e5802200240724e718b06109434d41698a3e05a2108d1ad0421312e00880091895363e6cb8d8f0d623642109c3db247a084a736c3e7215d37a60b985271881354608490c89a2b0f9c083821699d318f45fb4ce38da6377266dc4c70b1d331626393c897a70f9c5e9420d82d60832625c581162e040c10c47458bae1d12622c26f1ba930262a58dca980f149c8f24c019ebe16325ffc57904252fde1df912507e12fae212938e97d31b3c2cd4bd38b0242bc1ff821a8e430f6c390821097930dec5dcc3bf175d2e9e83f92b289cf053c2734ba5889a02b25d0c33b24212e7604a808f00390d1e1338346973302a401e83fe971311448054b859dd22e0e1cd820696ff246c66284a4858317e41604817805e186c3d4814d102d16960d685a496f718c430185c496ef36fc67b8123186d2dce1df930696df103c06e84a296d70efc3638ef71dc52d962b7859a96c7181415c893d04ad2d6e2e585e90cd2) (ReplayFast.packedGroup 6 0x345c6f18ffb186e0bac11885a504ba35240d5908684a3378c3298041196a108c6b980751ba6098c12884a9186e01443a5823180ea374c2e68d17005e1bbc3788f470f561e14118861b0506376c33390008e974f8c6df4653884635cc2548c370ca6378a382c2351bb5194e03a8dd304c6345c01781510bc6414c22e8dbf1b66017c1928cf689533c140a8425182a201d46e982eb186e00ec12842eb80ea0ed46e942518866076404f80671b7e10fc6d942358cde36fa0a8c7051b2e194c03a8dd3046a36cc3828d970e0e37240a88c371a2e008c5c585cd04de1d2c6c2805109520bac37786ed02d63d1c39581dd04660944173831907091d2e03a8dd302a230dc13785cd046a36cc3828d970e0e345c6e4845b004641ec0398d49203237e40278ddf056e36fc5bb87ac8e0f17b42f48d851bbe01cc80c470580ea3a5c6e942359a2e37240a88c3700ea374c22d8053046a365c13886e18ee62f8a11ac0751ba6345c6e48151186e08d4329cd730847011c8248de2846b0d5402985eb083a06e422d80231716173413780870dde1bb47a38f7b0466108c24382e709e20bac6c2833b070505466e480751ba6345c01d86e11ae61734382849d1b6617ac35b8d970e961dd43bc877d0e0e3d1c38687330ca605446a481cd210e0e246c2831904c6407a0a8c02f044204d402e81b109e641e44578319014a0e241c1809705ce08d40a88283016a07d40718cb48ca7194c6f1474b80ea374c2f5803b090e3524459812d1b7e2f9c67b470580ea374c22a8dbe8dc301d46e98dc91c1e028e0518de28a2b3ebc6c2449da14a378a1dac4591b7d0a162238bfa834b0a1465a4075834a01d41da90e51c3911b66f68dde876b1764709432588820c9203ac1a500ea30dc1d9ccbb0bb211b486540759b92069468b8023037201d467b80771b7e2ddc22b83211b6640bc3428de68643013404186ed1ef63ebc6f68d852026377a03acd171b9206e401181a519ee013403b80751a9201c40378db31b0a11145bb832080eb345c6e481b90046069403b816b03ba01dc6e481eb1ae60a1c6c2807504c2117c77588dc850f33dc026807700e636cc2788b77088a41820f5c0771b9233dc9de8cb5023e0cac28a84f1026221da0d2cd17034a01a4030806d00d6352461b8db31b0a06b401181eb1ae60a1c6e48dcf088a0ecc7c98fac850f11a48748de6834b06946b98287076a3722143cb8d034a35cc1958db31ac2361468b8287186e008c0dc84451ede0ece9de8cb500a2020c0928dbe8657117c811428788da408a0d2cd17034a41046c242859e6a376a0d2c09d186e09841428db308be12c46ef8dbf034a04ac65a85d11f2e376a142c02f1b7e08562fb809d186e09840d284411fad07ae04e8c3704c200942ec800900d201b46a48db3235640946e4417f82fe36ca0d2c05f1ba6027461b8261004a01442ec8b8f03d60a1422f84691b6637248d58d49050e345c022813b034a13ac8678fad21ee0c643be81ab1e761bcc10a93e3196a1e5c20d926b02c1069602f8dd3013a30dc1308025050a117c6d984691b9246ac6a481eb050e345c09d8051171a2e3c19586ed27c6021c65a81ab1b261e5c7e581a507ca3c3a195c05f1ba6027461b828508be36cc0f5817e850f017c6e9809d186e09846e4805121050a1602f8dd3013a30dc13081eb0bb2225c0928419196907ae2ec844108ae36cc7098dc8813b018409687da80bf017c65a8041015204ac0f58ddb0cde0a1461b8061050e10cc04e428780c204ac02082630bda173430d87a702fe3bdc6d9428580be32d409580a903d6376c337804104c617b42e680ef17162e345c78051004a11642b191a516661ea43d387ab1e8e1cac3788785046609440438283050e0a1416d83dd0d5e1d443708705093212743a5875d238e0cac1f58db3036a05d46e4845d202a2b3a02fc0ef1716017c61b805108b2049481683b280bf098c2e6812d1dfa36cc02f87eb1bbe0af41318db300be17343f58ddf197e379a782cffb1bc53bf601d812d00c23bde230809c9dd7115c6df4ee7889a36fa771c4351b7d0c1e2fb805f09de1cb43ba82511fbe3eb217dcd351bc64404883830705f6365c9778edf84e230da32cc48b0cda17a422586590db63e940188d731da3345c69ad0c71bc5196631686590ed118fe7048ddf1b2e09b46b980392382376c74b846b1b4e36fc2458de3218e34d418382fb1a2e4bbc01882830db63cac31f4e978d6e372273dc06500723092739cdc9171a2e3c35b8d971bc6028c6b982631b0a3cb430684709c1f1adc6cb4e0b815a2ed465a8df79732345a6e7c06900da13c26c9c1b9036a345c5cc8d488f871f0c7904b838432085c2aa8b828e4f003400481a48ba3123c2e882310e4e4f3a364c3c926a21b226c1c3bd1ed136061b78b5e9af70efc91e4b6f8ae62dba0b4c3df02d12e7e00b8b9e861f005c1874d71829e3c0a6b7c27127f918fe2e4863e86b30d649e04caf858632ba6b0c0172011354e00b8e0e967700dc59d4d2b88de034a5f3c43f17cd330600b8cc09a4b0f7490741478062051a690d21524f532c68e59388966b0f3c59a4caf8c0a4612240cb0b0901328614d9374993f0adc9874c95802e37da153c3dd054d21d61358874984b005c7054969802e25a25afcb5f0b1928061ed8a00903f089c6c382251aea))) (q (q (ReplayFast.packedGroup 6 0x49346cb830f054a017c6b9804b1b663fb46e481bd00ea00846d3844d004e01340918ba5010e32d4376803d0df641bc00e404b971a01bc1878d73203a365c2ff924d00be04ec0108da71b7e11340138077044e10740298ba51c1632d467b8b77007a016404284730dde072c39b40238042369c0118ff51ae636fc0528f531bf2012c0328db3186e10ec20f87751e5e011e2b38046814b008c0528c3703a6378c182838a814b008c7fa8d7300ea36fc04ec1230042369c22682b91bbe011c045c48b257a19ac04540599b7e048c0108da7089a0292011c5ff0042369c6cb8023186e01648208cf71b7e2ddc226809d00be029644b82cb0c460ae45158ddb0cd6377a04ec0211b4e113402680271bf249346d98d490366418202cc023186e365c5c6843300b236cc23180731bf23724187805f1ae641040108da71bc630dc6df8cf716ee01345c48f9d0dde0a0c79785671bb6022633f8de680b310cc0108da7004630dc0138d970bfe014c02c93ad249a35240d98b7720c101668208d97004630dc02f843300b1017e5c68b8f04d635cc0218cbd260a0ad417c8ef880b330dc02980211b4e009c5bb905d0109008e1138065006e3d4c152802320ae04ec59d843308ce007408e80ff1b66029467b8059209a107a011c0651ea617fc93c83e3171a33046b98d491a3e0d34011843308ce36fc6d9805d00bd01d68208cf680bf00846d3841f0eea3cbc95e80478f3a376a011c037044e01942ff927905c600741d68f5307c62e345c78fff0e12191a010c0231ba6008461b8025813a0eca011c0251b66008461b802300ea10cc0238d7301121ddc37f805f19ee01640a88063038e2cec3e2811d196a029c07b820b21ea3cec27583190272361413190ce827300946d985eb00ea10cc02f8cf7004230dc0118151167604746df8063008e35cc0e387c5196a029c82782a500b217347048ba1027105460108c37004a017c0a889111b0905460128021186e01d42358dc909e23524044877d0e66011c6b984331b66008c1318c9b219e365c18c8de303a60c141c341399bbe18fc3f5405f808e35cc0128db3004230dc03a8dbf0b9a008c022806100be04b46c28099167638240e98d491bbe18fc25e4089804230dc03a8dbf08d6372421980251b6617ac011848717ce352467b812d1675011e69a8022804b008424e8c36804302246e980251ae600841958db28043008c0448dd3004a35cc7fa8d97171a01140238d491aa6361413280510446406c6e481bd044a050c5c583f9088a054467b8b9907fe32d4052802104ba1b7c12690f70dde1bb427686f50e56407c18e831b0272426c2428dbf024a030406183c704ea0e620a8c0251ae602246e98b8d004601140238d491aa636142fb8ff51b2e09949de8cb51b7e00841924047804602246e9901b1b9200946b98ff51b2e06f403b8b8d02d6078c0238db30fa23614187806b03d5011e01180891ba6117c0234025804602246e985d9008a00948018db2804b009401180891ba6406c6e48077088a0544130826b1b0a365c820901d19ee35245bb81b5050e0c820a8c0230112374c80d8dc9088a014c20e802502a2352427881b527f105460a88d85004602246e9901b1b9211140128077203a01bc6cb81bd208233dc5bb832082a336fc01280230112374c80d8dc9235617dc6a4832519ee01a410a4089811236fc128909b1ae502261188d8502a236cc03a843300ee008c2068dbf04a235cc0d28bc700d601bc6cb8cf716ee35245f38f93011109461188d8502a236cc2f5826f004a0c9467b806b034908c603a82eb081a08c40118251178e35ca128cdbf05d60944376872b0e6a0a9437887ab0dde3d1c13485ed00ea10cc03b80250f0a1e9402f82830cce19bc6ed849f02620b52175c023239a378a128c075086601dc1288d7300b636fc02f8b7684a3108c118c26900ea10cc0118d970ac635cc1288231196a090e14c82431bc5094601186ed0e56326c6a48de30276473412186e9061508c602884330e9505460398150834b008c0228b8d034a09c41378d97184a35ca0d2c1a52032377a0d2c1511b66014c6df87eb0bde17240d2415180ea10cc5c68dbf2032377c2f4866d173e35cc13780250f4a1eac37887c1163633da03ac023008f40146f1402380ea374c0118d9704a2011c1368230808f378c12880471b66008c6cb815100ea374c68b8ffb186e408c2238be30e4a35ca128c0471b66008c6cb815100ea374c68b843308d630dc13880530dc1011e0a8845d008e08c68118d72808f05440238f05186d047e6df866d1bbd011e0118d9700ea374c0238d8505d6158a023c0231b2e345c03a8dd31eda1ca437881511d9e35241da876a804701d46e98023005f17ac3838db28047054403a8dd31a2e2e345c782511b0a12a461b802f004635cc02385e71c0e2e7c61288b5047e36cc035806f196a0a442238cf71a922d8c08f81ad08d900be0a882511b0a12a461b80751ba6173413785a52032377c118802f08ba36cc6df80530fd508c603a8dd302a212a41da8c36805f09446c28151095230dc2d290191bbe01d46e9826f046232d477d8ddb0c5a19a42e68d17005e088441587a50f523d1c2d382330d12378c173869c8b4b01d46e9826f1a2e00bc035807319ee36cc1928dbe895300ec23581d91bd508c61288d8502a2) (ReplayFast.packedGroup 6 0x142468b8d49026a01540238d97233a06bc171817d003a1c2c01c8f471eda35ca023d2f1196a029c0108da7005a0fdc5c68e7b202235cc08e8221000d010e0118dd3008635cc023826700bf028c6cb4047808e376c021804da38235ca023c0431ae6008c6e985ed0042369c2e580470c361ea47978643196a01346d9812f189101360108da70046374c2f685cb0a92011e01182351ba5010e0118dd30bda00846d38263008e1ea486d87050046374c13186350086372435b8a19071a0efc89240438046374c2f68263008636cc03380470f52378c0108da721b6199c396824520e6345c0268d97214233dc02b808b00b319d46f3404d8046374c0108da71eda1ca43b79076808f00846d380330046374c1318f2f1e8e2ef43c284850506013402386511bb5011e0118dd30042369c0198f2f008d01360118dd30042369c0198f2f009a199c0118dd304c617b40108da70b9619dc6ef8dbf236a093c65a874919ed01366ed80478db636fa021cdbf0042369c01980231ba6098c2e5825b112e04bc0968cb519ee05b48068be6804700846d380231b0a010c61b804700be35cc0268d1700b2074c04e90710142019c0978dbf1b6632d47d7900d0a0902760118d8500be35cc0218c37009a345c02c81d3008e00846d384671b7e36cc7d7877509a63cbc6ed8fa50a0a121465a812f13b101660268d1700be35cc0238043186e008c6c280211b4e365c12f809d1b9201642338db3200e0c1c6a4405980be35cc0118d851b2e097c0268d17008e010c61b905700b1027602f8d73004636146cb825f008630dc0268d17006e011c2378ff700b3386c6a4404d8046361402f8d73008e010c61b80211b4e01646cb825f05da138c3918dc91ef611bc026809c80b300846d380590046011c0218c370042369c23790b9180a42843138dbf0cf60b2c3408bc510ca1294541405f808630dc051805e80eb05ec6ef405f808630dc02f8dc91ac635242378047004636146cb834f063e28441bc8ab080bf3b4401084e31b4d011e21980211b4e011c026c5fd00e9011e7718db2808700846d38ee70086378c2eb8d1a8087017c6f180231b0a010c6cb80471fea35cc6ef804d1bb618b40108da70b9e17c411183f720621a243d187690ace36fa023c047011300840528da6809b011c0218d97004636140108da7009a0984044404d808e010c6cb80211b4e0134044cd731fea0292026cddf1b7e011c0118d8500a200846d384e31a2e1a042f88027015a385465a8cf7053e04ac04491bd05a5011e0118d8500a200846d380271b92011c6b982611b7e02b465a804d1bbe385467b812b00be384c6d9888109a60a946ed8681053e0b4a02fc5d71bc501366e480231b0a011c6b98dbf0042369c078867b1bb6189c2b3846302fe1da2023cdc90bb6384c6d985db0046361402880211b4e4ef465a8dbf024a346c6ef827f0cce19ac3108ddb0b6a3dcc6f140438046361402880211b4e009c132804d00861cc4378877b2332021c6e481b31a923fb404e40438046361413280510042369c01380430ed21dc43799199010e37240d98d491fda05fa021c05f1ae6008c6c2826500a200846d3802700ee011c67b8dbf16ee02140218d490f3e092c2058d1709162e6c6ed40438042369c0218db300be35cc7f68dc91bc6431c052c4e31a2d011e0218db300be35cc0118d8504ca00846d384b11bbe17c46a78d49277a3fb465a8dc90c86138c6ed8b9b1a2d010e02f8d73044a008c6c2826500a200846d380270f26434480f8d49054a0c64052877d0de6011c04380851a2e06ac08e80430276030408a819e818301dc5bb40a58046145202fc0231b0a099402880211b4e01345da8d1700be1bbc7978f4720da0a0c0448dbe813b3ebc6d9408b9b0a377c4328f74811300846d38fa5090a008c6c28051004e02b42b38cb51bb600f482f850b1bbe385467b405f8046361402880211b4e01345da8d1704ca0d54013807723321dac04380851b9235240d5813b1fda36cc6df8b771c16003c1ca873709d61dd47d6404d80423b9c6d3404788762f8a011c0231a2e00846d3805f186e36fc226808b008e365c43a8d73011200c482093bd19ee32d402680a7091a020c3778f2f0dea102c06085a3028d022e8208b76808f017c61b901d1a92013c0108da7089a02240118d170062020c3778f2f1bc6022c65a92fd008e35ca045c0211b4e14146b983030ca9022602f8c370046345c0db81ad1b2e40746a4405f8042369c0118d1700622e3466080651ae63d4c152805f196a410467b80a71b7e12340908e091bbe022406182891bb6188c21984670bbe36ca044c48d0ba61be437b87b10eda4f3c2828ddb0866188a02fc03500be00846d380650046345c2718dc908de20b404f80230bfe077c23780759fe6378a02fc0211b4e01940118d170f8a073c02cc4e31b91012e7048dde804717fc1138b8d171e008c275804b186e34ac0329279006e439c6e48f5307c613c409d81c7167643d41a0801d0b423ba413e8561076e02c40fe80ec8097012c69a8d728097012c6a480211b4e36fc22680770bfe2e345c780591b2e410467b8b77013a095c19a83310f3a376c0458ddf1bce42fc8358cbe80b300846d385d3089a009c135876b1bc61bbc7978f470ace3ddc6ed82830111012e6df85ff044e2e3409d901d00de)) (q (ReplayFast.packedGroup 6 0x35d41138d87001e00543fa82631b82375434088150fb637746da84d31b51006602c83bf00be1f7c07a82cf0032012c1eb83f117ee01543ae404b844a35d4113800f002a209441b822d0fea2114025809880ab18d41138d87077e003c112883f00aa0c8c18d8d4b1b3222cc3fa882e803303d4113800f002a089400c880b01c632dc5d487f70ffe02e440887f507ae08a41f3918701310196266853680b30164904405f8da2016602c87f110ae017c799886700b9017e02c8857077e017c3f283db245d017e42b881907b601761bd934c80b31f7c2dc85b1001e00542e1822b044a006402c86c50226200402e85410a7a1a5c829885308622c941e680e3107202e466e8ce7086a338202ec0590d8a044c40083cb216a1f5c1f98fbd022620043ef91cf10a9016642b81130ae2445c02c85b90b861a9c381934d06962d5202cc8570226444c2c085b10b861a640288227001e08942b88fb30a82414c2cd868500b20814851839b043a086c930809b18760d644148e431cc2112c7294059844e08940e581d703aa086c61d83d506b2209c5a285f280ab2e446ba91111bb9014636785be809b15047b8404b879e056c1a39154808f0dbc9a64043844e08946b68d7f19ea098c1548dcd0cf6375a018c7e70d0a1fd2017c2371659008e1a28341076d001e02a80a7000d00860108da70046374c017844b1b7d00be0108da70046374c0188c37004e36fc01786ef1e5e2ef49fd816d090a376c65a8de7053e1a0c328402f805e365c01180210062010c23a8dbf1b4e30dc013804d1ba61f046b78cf71a92011c0288d850c160adc92640478046010c010803108ea11e461b802f1b2e369c6e98d6f1a921424013804d1b7e1f0467b808727c606ac0db8cb5072a37da017c0230086008401884751b7e369c61b8027009a374c01780ad00961ea43d58f2f0de22ef49fd816d010a12146ed8cb50992011c5bb404b806230dc0118043004211d4056802f1b7e369c0268dd321b6199c336866f1bbe376c02586ef0dda3d1c39580c101160b42025c0230086008401884751b4e30dc013804d010a12c45bb40339006086a018c04d0042369c0118dd30b9601646ed8dbf0cde122c02587e909ae00c40198cb51a2e090c6b9404b8046374c2f685e90096361202cd1c11ae601646ef8de30cee18c40108da7009a177478f864b0506121479340598042369c8e08d730066013402180231ba6172c2f480591aca186c24287a90f4e3d1c7bd87b320da0a0c6df84d7196a00d4097874925e6039c67b80192072093c6d98d8508ca182c93c885d1b9209641f184e3054a378c68b865d0bba074c277862b0b8a1a3c1a640598046028c6e9404d8086008c6e9805f1bb601cc6ef804d186e028c02e404d809a36140118dd3171a2e3c138826f1b2e01646b9405d80be376c0268d850086008c6e980211b4e019403a8d7304da365c739846503b236cc6df87c5196a1414970876919ee3dec15b9085174201746a4407580be47046ed404d804601346e940738046374c0398d85009b09a4131804d186d01ce0118dd3171a2e3c03a80591c1235cc1378c3680bf008c6e980731b0a09a41318267186e017c6b940738042369c0118dd300e635cc1378c371c12377c32c8dbe80e7010c03a80211b4e008c6e985cb171a01cc80c8ddf0cd2309401f8cb50c8612443b687af20860a0c17d40758046374c6cb863f1dbd01ce0118dd30042369c5c68b8f00220024035806500e633dc61b8db304e2365c703808905320a4465a8b6300ea190a044ce07047608fc17a85a90b563d0412b8281127901662f0829b22a608f4005800905fa0bd48468f410b660a0449e8254808f00846d380231ba6172c05693ed0a1641d46b9803d102e345a021cde7008630dc0108da70046374c01380891e5e2ef46df848d196a1b6c6ed80a500b212142e580d31bbe17a430d87ab0de21f0467b804727da35ca023c0211b4e011c6f140a5804602946e940d38042369c0218c37004e022479780231ba636fc36d86751bb501660118dd30042369c0218c37004e02247978dbf0cda1b6c6ef80591bb503060118dd30042369c141829b1ae609bc83640a584de0a846b94089808630dc0118dd30042369c3ba87b5011209c4134826f0c2a18446cb8d851ae602945c68b8f1bf2386415282b9052e0bf46ef914d0cba18b46ed40ad80a2013c6c2907b1a9102962108db28117008c6e982a505721cd46c2402f804600bc6e940898f521bbc0108da70046374c2e580890c3617ac2f48db30116377a044c6ef0046374c30780891b66022c08f40a38cda36fa045c0211b4e010c61b80270046374c2588cf70f8236fa044c7750042369c0218421186d011e7978f471f4a41b424282831631010e02380231ba6010c6c280211b4e38249788ddf196a00b45ad8ddb2366379a023c0471b66010c6c280231ba600846d380a31ae609b46cb8e0925e2377c65a80891b9242840454089808636140118dd3014635cc1368d9710c60222051c0471b66010c6c280390046374c0108da71c124bc43e48ddf196a022e67b8dbf0cda4b82023c0431b0a3fc49338065044e00846d392f11bf2455c0238dc90116029204ec2e322c1022e01b9057003a04f42894047a5e237e48ab82b5054a416418c860b215233dc7f884eb00ca089c0118dd301a6) (ReplayFast.packedGroup 6 0x246448288ff098e14b41ab83b90fb906562dc86e915ba131c8c88195121e2adc1b482e7070a36320cac19b154103d62c283e71dd2086c0ca80f48b731ba408789d513ce131c40785b3a44e1e6a2d8c36722350fee29683fa8b5712fc7ae4495830a00721fdc4c50c6e1b0c3e987d50fae1e243ab87590b16153c2a684952296451a0cdc31b2522047c07f819b01e218bc1fd410f8a0a461c1d291890316043c09e82bb22c10596009800902c9169e01b8bd88b4b4b0c8a242f186de0bc48bc45a386f6168690f92b48acf004c21845638a5a2d722b0c4c717a1154e06d801c8a930f9c13b83d10a0a00cc18780f502724aa477440338302054c019453797fe1c643cc857919b514d62968f68893f150489b441f95c2107c24f92548a2b0dbc1c6441f9e66107c570450b881e1292205c3d9081514161e8932c89f7032c2ab813d02720502277c58f09db1e447b344e38af20fda1c9c587264215cc0cf90c907262e1226bd0b50fae1d6440744d3879615e41c3429784e2313a079c291052e0eda02ac0f307c2015225ec6cd1b8112a60a0801c893f0f6c4f643f587b60fd2176c37b26a102962b882ec800f0294003449d814a1b62248c0a50db9121e8d3912d1e7d006e00d880689030004257447f8296409a236ca2901ce1abc86e445fa15a35e48514423879e02a2210cf4d1e7d107e9148f4f151d102e1eb8a7487ff0f6454743fd81ea11fa1fdc483254d0fe697b802087ef0f241c343f587ae27121dac3bf07b60ece2978f6880a30efc02843ad97522f921ccc535220a42d20a3c3e71cda086c0c080f4815315c487c8205007a0f940a380a9215d02669488ef522aa056c2ab80cb027202641d2814102790e563ae8bd6818700a4061432b86f60caa1c9c0cd02710e1e36387911679096e0d2932a814b2164052825a86b3178c20940a58a5a02921a6c63521290d2e2c38109208908461de81770af608421a3c0ab00390d162b981ed08fa160c7388b6f0ada040408284dd00390d0661d82cd12350cc6216832d819a037400e432b8c721b22043cb4f01ae15cc9908153010d0c960ad82df22aa06940c7808d03b9067e087819e86470f4488c432182be03fa18ed3231ecd0c6e26e819502ae435218cc183031a069210bc0fd1705021e103839b01fa085c5c28187010e04e207ec10301fa0072187c3e701ea085a185cb291e41021e2b08086860f019c86c42fd848e0cb2052c86d014a216217dc6cf27950be60208eec85df0e6c87c42ed87a20fd4065820501b606ba052c25b014a14c442f42eb8d560082169c415082600249c342bb82a604f214fc53b225d0296052851b04b62162052c0a5053e42ec40640a590b2029440d91d525761f643f9876522262f5c42842ab8aae2faa14fc0a510350a1e7c686ca850316042b8859a84ff15c42cc424b8c6e2fda052c8590496167413f824b1ee215642ab857f0d9e21a4212928b1fca3e7c28886790cc2197c9928477014a00ec2cf85ad0d520cfc78e427f83d20ff41fd857b0aa61f348ea426d812e04c212ec637235d096e1fb83fd04af3e348ea424b8a821fcc29d825710d215ec0f4824a84af14ec12b857b10d1095e3c6851b10d20ff41fc817309f509467328c8d04ca38da127c24f1d1e10ec758424f88a6111c73c424d87ba0aaa125c3fb07fa1d4a122c52f1e4244cc3eb854d0eb21f82121c36306d20d7447c423b9b12364421c8d8a846b01b47f34087834a3814058401b8036021a118c1530349051e2c08147043508ae1448272833f161c23e857301fe08ac1d583a30436067c102422b83da2fc42b642298e4e330a113c27d016108961e88206842b15fc84741fd83fa05340a788c883fb258c0a588fa83d704a4946400f801e2e620dec00f189506de0078b9c8367003c5bd41af801e2f4a0d2c00f11ad032600780c8833f003c1ff4199801e4c2a0bfc00f166905f6007848082f7003c34a416d801e2c820a8c00f163d051e0078198827b003c58e4139801e2c5a08fc00f162504560078b0a8227003c584410d801e2c1207fc00f022903d6007810c81e3003c43940e3801e1902069c00f0f6d03060078740815b003c32d40a5801e1e52051c00f0b890076007801c813708b417740998aaa086a045c6a5004102261e791d0810f2f14652408599b2395c2478e6680eb45cc5dd8ec508a63202039c0d70ae6161c0848b8480ab14b48cf404381ae48d2007c00f105d006e4038bc51685003e00d800f0d9d00c69418e291c06098462e401b801e089c11287ed1aea37541318d86802b0dcc350400f802a0b2c421800f105e005411382251b0e35d440f82631bc219ec6ea400f806220bc02a8015059a0b2c11382250cfa1a0c34290a700e604bc84a8c01107a33b4675800f003601d4042808700860aa42478d5f051220ea043c83326722102042c3d907b6204a03ac015059620143fd848f0085006e41c8801017e2152007c00f0036081c101839b079e3bc4113822b044a071c0e9834906b23a62039c68516d220ba018c015266e47644178055044a00c409783930cae19f433d82bb1aea098c6ea405580aa20ba02fc3c91ece18f47ea4059906249cc6fa82691c41015600a812d0063089c112803080a315e4109404b89a24f1a00cd1151e41005642b805100320b2400a8c2310410056028805f044a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9616582088c1f183c4bc46a190d60dc4350470b93be042c331925e8e130f1c5b6470789a22d5c35c470591a64aec49b47038c6e1b0a37fc0bd24191bee7b389aa8dc33d9c4d445cd8a7223d2274c4c5098e21e2121c6e113cd0826121820909d2173237cc9e50996275a25ec62f097908461ef821084b7003412d42bb82b20aea114c1cd0451090e2428242836716ec0d945b78a4216da142c26f050918c61ed86308def014420f46f388c243aa0f5c06103d50a3e1dd828e8de30ef442446ef8356216a36fc3d907b626c2308c58d24061e82121c61104861b7c10446e18af2190a36fc05d0db70f641ed89b68d470f641ed89b48c23090c0cd84c70412184402883950d45184608490f3275201721cac3d91149090e0cd84c50486249410488d3072a18441bc88e28c230f6c2bc8610872b0eec36d42438336131c10485890da221ec084824321e6232c4828b3107290ece1dd83b28c870efc1d944e987b22a2a104cadd0336082425f8ad48413190c0cd86df15ba131c8bb852d0b1a1e6c3c387cf13aa2a0445885c907c23d9c1e7919f14ba1b0c07780d50916065c27482088dbf190c2c486d10486014434a46dda57624ba274c14309d11b6e47482cd00a11b6609a80068d930f6467446a79ece293a351cce9114113be2778f670c7a153c88146958d2a22c2307c64514b905260a4860e8d330f6496d42438d32090a34ec3bb1f010c761df831c8d33161418d8699019e031407e80f104311a662c2831b0d32085c07880fd0b851a661e7815f04011a5e02882d48b873ba41d385c317091a565408a5d22c62b72347c7cb149906ce7e481b28d1302045b6467f9cb63b2a28cc1cd0fcd0cf612a85831bf20cf419d85188ceb32046ab81ad1a5d19b69a78bc08cd3375432fcc3904d2361a112c495044919763f78c8c805f02c401782a28cb711dc23985d91f0518a62d686288cb3382495c429784f202c20cbc425207902760cb809c84cf3a6412fc25f04ce4a0212fcd6b04be35f2128c03b1f6906ee128829718ba09a471441a7834e305461381bb185d03ee2d480fa84ab3cc48ae878b04aa45948484653a25a3ce231fc5092079173e2b4928b000112f600e85530161089629f8bea80b7116c2278c5e80a30144458934900a2016c1128dc1099a45dc2968dcb0b1a1e6c3898ad50a7e18fa112c05b0b9e089432480510ba612f4321c9790c834aec48745cfa69201442e78dc0844b194c16b934900a2016c79991770a5a372c2c6879b0e26190c26882250a7e1902329c0511161190e26b89788c8325dc8f5890c8c7f25e48f5890e8b9f131c56e44898fc23ca48f5422589a21334569410f88e200ec23b4051821e01447998224841f0f3477f410f85ae032c28d80510ba61224324820f021e12f616f83cd230e46241d38eff01fd12260659349041e014429f93671b81083e065851b00a2173c244919101de083a032c4130bc632c2028c4bd05921624032926d097a01441d683bd0ba61b545c982bf245e18c61eb89c88c57153459e44bd80ca01441d683bd24522edc4db406580ca0b24028922923220ef49d483f080cb3ccc02883bd23224ea47b09191275201441de92290a5a0fbc5e783631595014602d863f097a01443d0876500ca18c430dd29d057a39c225ec05b0c7e01443cc8719097a0b2431544bd8b12016c30d84bc8c7f016c02887a10eca46441c6836312dd18c64be8937099a2e5a315c93717fe257a30dc4d1098e2602032cf4f12bd0146032805b0c3618ac40784d10c624a7433180508c63213449a462b8c36019402d8e710232188e611895e8c37016c40784c71305019602d806512f918462968b5e8c1f4acc47f438595424c0c4bc43218caa0c82121d191070a090c6cc405192be014449b45f7937e171446945f3895640522f7c5ef0be610e45a645f39b5e114c61545ef9b3636842238c288bdb07c496e45e9807601140ee45e78bb2106a2efcf490bb230ea121c2430bbd1786538835d14d5090e121837b06de23da2efc24312020dd454a45dd89a2131c56d419586d2283a02dc52d032a016c2449189021d172e2ab8cca8913173c87982258a5a043e9cd858d01b71e6c3e791d51161016e2c486d100b6036c98c405b884a016c06540db8b121b440ca86e901b5016e07781950a36016c087820fa73616343cd87cf26ba475444540db8b9636a445d84091171016e9c9805b01971624368852d1b95016e2c486d1263203bc28d8195044a036c065853f0866162436883d109d6016c10284890aae155496a40db832a05ac06d820e80b7003c0a88db51a9601840358c391b0e17dc7d68ef30efa3664379830100b635d2122c87b114e05341224225844a174e32a858906431b446f2424590f60914453422587a208040ca853f0a3603bc11285570aaa0c8424486a30a3205ac107c20f111d0c860ab8320891322c443d837b0911173e458887b16d622aa14bc29704a1173648c805d15b9172e1e891811961036e06580da8b933c8455045c5829a0912127c24f177d036e06d80f08b87156405845bf87724c5a2b0c7a10eca4c2224ac18f0929154e0658552832b06542b085b98af216ce29685b30b1915863748add098e066e2c486d11b81065637485b9032a2754469856113cd06560cd85b9032a46443748589070a16fc1bd92ea8b7f) (ReplayFast.packedGroup 6 0x1624368858902124644738938b0a960e2472e837b0eed040e1df80b587b2047408480b50445032608180fd0192142a107c3d90486066c48c891f119624942628577077a3d8a017c0d9079a04242c3847d208a1a6c30182cd0f6a1edc7e485bb0cca12942ad827b108e482c107814320a610a4017838924950ab699f81090b0e35440c08187055905ee77a9155019e03140bd418b8fa205743e8818b01220772156c69b0192411413690d883cf0f649d8898e826f161c08483d9023a082c23e84b90cae088c014c3d904ea1a64423875b0eba1cfc09b87131fa64dc4053802903cd088e423814b11d102d61ec820b04ea33c434c88470eb61d7439f871326e200a405a813703ce195c95b82431231079e15682af0446124209bc1e7026e1d3a04ccc2314de026461188a48a4f090c47a40999846026459c86f681331f044af80990f82257c16a88f50a4e107a3e0d13d148d1ec63528b668ee3149420f4331806a3f3a04cc099059d0c6e1df877085ab066c8bf831b033603fc16a889b0cee0cc23cac577077a0f643b8c5251ed11d361de8a32866315cc2c2847d01fe425419884b489530f6c3b842e98122074c254405f80be2b92131c5170261017e02f8aac820f191c043c7ab0261017e02f80870dd21e541c6875d0f9e42d44c640878ffa098c174836b06da021c083930d1531021e1b6805f0e9a021c47889210f66239a3a6c74d148a49c44a8474d8e9a0db43d887b39e9e2be43ae47b18f624c7a3a6ca6715221d3434c42e985d20e323a6c75d0f9e42d44c544bd85d20fc21a2c5730689098e5568ae504c60b2c25e8a03266e0f6454c8b44897b0efc165836b0f660ba6404875c84c72b944f88795168907a61318c431c3e09a46f9405f897a0b3416581e900be1fc499b8a9880bf0b2c166805f14960ba452c405f83d2082c16582cd00be1f8454c87c10e9a1b2202fc2cd05962bec1e0805f06d61ecc3ae87cf1ecd0ba63bc8a4483d30b2c16682e913fa2824518899b140628040f487f085d30ba416682cb10021f92174c2cd05961ffc3f041e9878a3d9c0f482e890030dac57247ff80be1ff64f8804680bf29641168a5900be2b623f5c05b0fd51fee6fc825900d612da3fcc39d21a51fde1ce81408fe7003400481a88fe327f450f8a31063a280a131c7f104c609bc62647f19c6a0984645405b8fe2016c3b747f18892115422b8c62836b343c68081b518291fb663c8dfd088631aa3f5cc6118ed1f7e02284168f831f7c3e08a1e8fd301c40d047e5953e1e543f0405f94fe09d402f47e194962a94536831d153d1f7e1b88377153d03e607c83488fbb03b410d47dba136006a248c057092203da182c1e3060a07723e8d18905be03f20bdc1390aae155410d8219074a040c07e817b02811f2e04881388f93091c1b387c59aa249d471381d11c611f0e97781da8f830db4504436982e20da43fc47b58212161c3da47b78212161c84a87b5a08a06cc34d47b39f022a4a1fcc6ab07f22b223d8d33b12451e561b787948f5f0dec3fe434581ae11f41a28bda8f5b2aec0bb8aea8e9b4cec4dd44bd8e9a2bea10bc0d501fa085c0c384bc8f57041400e47a3a3b235441d38181030e04e406986468ee30ef43b8474d8f462b9217ec6a506ce05dc27e874d05f91e8e3d182c7077e2c0c8fe87d90eca3d3c54947a7811a00723d2c2dd25d91e8e319865119c50ba613a82e88f3f041498e420d81de08340ee479d82aa057400e427984f2191a108c36304211e5e26c851f09cd1e561bc8a088f2735c4891910e8f1710947dc8ba68f0b189c76b477d9aa2042468190a721b240f23bdc2810ae216048ec8d5102124cdc1cd8b85040a033c062813b01e24b4433e84b68ef30f6402342e980be0ba43e64749846a12e2364c7490d920b243b94777918a0d7c4614773921e308c47a46c98e921b2448c890f11d20b2c3e5887a840f0f3c8fa8157034a081a364c6c9120e308c47646c991ea23a4364890e8ee34c0c1b5907e85b70f641ab82db17fa1a723b7ce7d1d6a114463c476d918e053c47c476b88f217f42394015802a21aa3b4ce4719b2123472b475191d22d1c465474b871249423a4c7491246243c48c8925077e47f43ec87651e9e23d412583db11a64434052887b0f9623a23a4c923121e2464465892504ba4a943ec887b0eca3d3c47a910d16e6234a3a0c6a50f8505d60ba817313851cde0848d51214e12dc90a91f500e2054239ac5770c851cce0cd85638b12158a398c3891a711846529869914f1149e2bb85270c21191644f864511051ca63528a168e071e6c3e787028923124437e408b81162ada121c19b0b1214e43688b5c84130f846f4419b8336246410482428e4b0f5c1ed89c28487066c56e89e707b6090a104cf330411066e1048f33033513a61df8baa833713a40cd88d289d315e40cd87250e520144274858f0f421d94487872d978623a2394c7250af2066c104890f124a47b43d0876517860b1c474472583361c94028890f10f623a41dd8cc48e1718f44d4419b8e16066c44784c717a227520cdc70b00a2066c26387288e570f8c7d547298af222c445083db076502fe43e80bf11111c2e39587290e161314407470b841227cc40784bf0e151cae3cd87cf0e52082416386fa8e531ca42bc83b48e531c942bc820915ce13149e382c714b9)) (q (ReplayFast.packedGroup 6 0x1cac4ea86310c850ed61738209058e09ee13d819b09224e74121852d121e16343d087650e5a234a13dc27b0922234c2bc83f711d109ee29c827b0af20ed413d88230f361f3c15ad2cf14b909ee24882b50f06050c30783bf04f616ea307c49113a9173696789a28b774b3c4d545b1926e223c8bc89aa856b124438242b189ca247a134cb9304e209a41378d991b0e35d415a82b08b0b042c738456383462eb4272454d912211bc133454ba1364d9229bc4411d490ac615889688a4f01bc7aa450b80de40da272c4eb0d563edc01044d1a56a250a25ac10f258912461738f330411103e0a8820084130384104840f0a5a15dc2c687a10eca4974471440f921e082607082af005208241ec873484130824121840f0aee1224374892e881f268c1e484078aee0e1a1fdcb4112a90ece40784c727362cf21c8c637223d0d360719094867b02443d3400f801e078a0cec19d070d0936126893486474e6c1c340e181c2107a16ac3bd05a9038619185b901c10b562968fd8834b0f3c0cd815b04020b7c456852d064a479c0d2853f14aa02340c78acd259e076c3e983550dca1af430c8a1a81c30384157832300ba0cf456e82d50a5a15e42c6879b0e26183a19ec19b069a14dc19e91e70ded0cf60ad83e10af20b7c1c78ef5064a45542ab851b034a467c046818f01de076c19e931c871f0fdc44f434d8af214b41c3934b079222b48f38a5486470abc611832281c303842dc834d15c10e062b9804301ae194a1a6c0e1055e0d3429683e10af22ec21a6c2af01c215e41a687bf167a1e6c3e790b512f10d361f085890da214b48cf80ef1ce23022070c05d055e00a4070432b8b22223c26689de85ab0b3437b41f98a7e07e2070cc2301c224bc1e59177070d03863df88cf0dba45dc1c383c901c2268a126c6b912510176157832b00520b5402e85b90a5a093219cc101096907e621280971ce211cc082810103f109361268978865700a44f68029055e0b5402e8c23125e0cac29689d307960e1c36384d70a9a1f4c26587891396139429f8097080e498a195c92f2576233a191c02913a9017602e857905a20c8c04491e70486245c48e890923da1e843b2925d11bd017619589eb139e0f643d989a723ce0174468432b85a20c8e8f3808903350b5634b841e855f02d453742a789a20a9a107c2dd079e056c8aa83190f8507e6207801c816b00a44db85790b6614b401480b5136e15e42c6879b0f9e0b540ad81f923ce0ce437b88a3041e29f205ac0b514dd0a9e0bb871c849b15e48a4858c816b00a41268527016a0a9c2dc82af257624aa157c3cf16a2050c2e691d5077e09ee3e983870f1244fa05ac27b135a23ac05a853910461e6c3c387cf055e0b5685a8958855f0f3c5a8814303f2192496c8cc684f709ec0cd80b5048623bc47988ed0aee13a213dc27b0b7226da153c5b9119909ee47589ad10461e6c3e7827b01b24aec4ac86c30ae60d3213dc1f904f615e41ed82a70766291a153c8f32762239213dc8cd136a0cac4d041f9935a15e40fc425b87763f62126c2cf00a21624368856283f34d0c1c340b5848623aa014c0b500522a0205ac029154200a405a81f902064cfc3558ae10a4a2adc99f8ae10d4a1f2451141f9816a00a4167825b0dee4ebc3cc879b0e26288c0fc8103156d07e635287470e7e07d469285b1049a195c1c780ef03f24adc9b1424d8e8e1cfc1b38d25054e093212dc9790f7e22c456e84c722c60e4437b8a5c84471a9c55940b5805202d4111890f048602244bc4223816a00a44878979048614b4111805105a9088e1118ae7231e03841fb8a5c844722c426893b50e0e1e6c52e878706721bdc0a18f00841f131c1c8418787ee255205ac0290c8100be2bb8b40805300a40178a6e81330d8c3d84029805e0264014820f044500a60178099005202d40c34029805e00a40c3c24311fd04f6084858723b235441cd8181030e069412d85c30279085e191909d0a0a054c2ac8216844735440c08187029206944b3420f877a0f640a480b317b905268ec83a71aa2476c32387ca816b01cc4b3402980520ef401788ff1556301c7948148805316141de81f507b200bc04c811d04161624084869b1ce2464482293810cae00a452680d9059a1b4c3da8fc9094a145c4238381116e40bc0dd402f813200bc05a852702064cfc0f340b5855a02d20f3c6ab004229e43528a8e816b02244af92bb11e900be04c8589005e05ec08180b50daa079c4b78363267e262435585250d4a3b4c3f18e6e83cf162405a86d5005e040c1ec933f0f2a2c045638363273e02cc51d86151baa04241368626826f15dc2928d82816b00bc081817b016a04dc4b7933f13121a9429286ab06c6252c12387c4826f4cfc3558021026e33c41668a650d4a294a09bcaf70d4a2b0a081c3e505ba0dfc8eb40b5855a00be05a8103079a00bc12181371232232c1fd8924826f07d4107402f816a040c374802f119600bc05a81030b121b4429c86e90b1204242c387b50d3641146638fc90a2e40d47fe8caf190e3b347198269129500be05a810307b200ba081c5890da21ccc04483bf026e079c4aa40b5859a162436880b50336090c08188cb0a8a14b499b87370d560e2433d8ed31cba1acc766410383ea1d4448c40b581120efc08180b507b20fc43b187591196301c4c441038206) (ReplayFast.packedGroup 6 0x6040c48019005e26fc7b387d90eca10144cf420f897e10242d5854f092506260c080b50032279a06bc5770a4a360205ac02f003202d48bb8b3d0f361f3c2e440b5816a00642dc89aa816b060405a8019005e223c0c480d7099a49544ef861b0db506261dd8407083d035e40787a1031226fa05ac0b523a20e7c5a781532642035c3238107036e0e020c3c3e11501059e0c1801c816b14b405a802f0032083a05ac0b505aa15e459e816707b615820c0c579167a0f6c0c340b58032060405a420fa2ee16343cd87130709060600c81a5126d059e0178966816b00bc4df404f82ce07c48454033a64200cc0c083fd027100ce1f3830f0436054c019855f0fed0066107804f0446006410f86948033013c107841f0aee14747998029188e02d479080190fa6131c372810d158502d628e80b51155088e1df8223083e461c10f83d5097a00a2111cf330a3a15dc62393a91761013e1c9804e841f04f402741a5a6061c4c3cd852d0c56139a0c4c7650a29013e0278189034a00bc0ce87170e7a2a841e18f33150222c452e827501720a2c1168a22834b06240278f3300524c0c389875d029e0ef40d28bb705e2291a0d2c395108d067698188a722f229320c4c9790b0e3bbc7998029031215444aa896f05b6257a0c4cf33005205e41dc853482f30f644af404f9e6600a4027930307861c4c3ae879b055a05e49d78029041e0ffc0ce83ef1dde06241aa836b0aea163428d852b0349083e8c880290b7e18420d2c1e3012e289a0cec5bf14ea1a64528404f9e664cfc99b804f131105e60bc933f15c105e60178add14ba1e4c55041698d4a25ba027c04f1aa205ac4aa896f12f2257c1ab869d22561d6a086c35d06b502d61ae8740809f3ccc014402f85ce013c014827b01c215dc01780b5021a1efc296858d0f361f3c37d819c821b0fdc49440b585ce013c070852502d20b9c02780b507c200bc070857704f61634620879b0f4205dc3e78765021a056c5a7817923aa088a086c10d23aa25320b4c2e7009e0384275877105ce013c05a80e10aee4d2c59c838e821b1a6415a402f85ce013c01780e08197005c099404f819609ec0278ef50aaa15648a1827b0196013c0bc815b169e04340b48f330b121b5c3288ddd034a264c1c641a584f6056c5a7875d0ec61f3c3ac81a5064a146c29f85910df2131437041a58a5a47948bd41878f421d9496d410d821a05a613d80cb009e05a48b78ef482d314b40b4417986fe083a0b4c16904b615e42c6879b0f9e1ae457341698af216cc52e40cb9e66032c4d5817901973ccc271893709c614b479980cb02d2061c5a392270f3616344f3857508fa450a0c3c4e3021905a61e381691e660c8a065cf3302d214b4271888f168e032c9ce89f313ce16144ef84cb09ad032e2c68791019505a608e852d02d206942bc8186834b05e40b4cf33126e3ccc89e81690fae0fcc2d84169a16a24a2027c52d02d215e42c6879b0f9e013c15a4187a306061a0bcc57907f505a6027810d9e6645dc79983f71345032e85a824c809f14b45b8827b0196056c1e7804f1e6605a41c687630eb216342bb841f04f60b7c1c687630eb205e48bf810d1ce20caa0b4c35513260b7497740cb8a5a0efc0658fd902473ccc44740cb96e23ccc49b913d135501fe37f8c3d1349013e296804f04f6032c1bf83550b1205a42bc81230f7e16343cd87cf045e385c3688c391b9614fc201807f272a0692091c1690af2013c13d80cb06fe0d542c4858d0f361e8438987cf0eca496470b88a907be1b44091919f187214fc077840305b201fc331889b09c905a613d80cb06aa3ccc0b491550f7e02cc0bc89a31116273426384ee82f30e343b187590766279a0b4c0cb1e660d540b491771e660e343ae87130b6105a62c687a10eca0e34138404f84f6032c20f837f1e660a942c486d10d5630e4010852506aa06ac6e58b0703ae352c68c8135009e13e46da90591b0e0c9c2fa82530e5e1c340bc830902d109c64d1936f111505a61388169141d09c62bb83db18822d7c0bb827082470f7c2c486d1045e467c4588c8702463af2117c579045d0c262bb83090b1a1e643cd87a10e321f3c3b2920724ba4b3c52743098b1a1e6c3d087cf0eca49742e64271877627d2134d059206e17fc23b40cb84d2032a135c26b0cba3172135c26b2602380a135c26b0fde3882134c51b1e6609a413842b9a6d21892138c27b0b121b4461c8d9913260ae40ed816b061209941388d870a4e3752184cc4107be285a15cc57904f605740ad858d0f361e843e78765057209c41358dd5197a35d215cce1717860ed2134c5890da2366461c926d04f61e9428d8f33054a0c240b58191273a150c2c684330f361f3c1a18e1704ca09a41358d871baa35d415b82b91fda48ac67c8de11b6a1d5465b43438b1a1e6c38987990e323b942d84309972609ec0ed834306123792201c7a10eca14e455e434385ba0d0c2014545927e0d8c4a04539a3be2b52272c64511590ed64fb89f517ae24e213dc27b05ce082416383b48923008469f84f91b550ed613d805105ce08242c4926d076a0afc2c485450a5a2de21dac27b0dee139413bc27b05ce0824164827b079a0b9c1048277092216243668539076a1bdc028926d0ac62e4c39545398b120b9c104849104f61b341e68277076a1bdc2bb926d1726))) (q (q (ReplayFast.packedGroup 6 0xbc20f9189027e461a0cfc57d226d067633f8e5b1cc21ad476c41779b8e05dc6e841818c7627320bbc6b10041051e0088af280b71fac02d81470ede1134743414788b24dda05ac011147d026e3098f7e80a30c84019c571005e445c20f402f805e1b1402a402f80a200bc04d8033016a048e4df811387b6495204dc051013602d4453868f154d02d60288aa0813700bc16483210d9e3d9202ec581028d0146028802f00ba026c091836f016a1524019809914a6044c56140b58132272204dcb5300b9014602e832116a6444c2b8805123aa050c3e987d5214608143a1873d01660f444d5809b133d017619083c50ae2017452e80510d8e050c3e987d521461d0c39e80b30169043608687c70b7d044e31e80bd051e3d9a039c01114d100be03980550d8a29bc02a86c500e600bc889811302b7026454d411380aa01cc0ad402f80aa01cc089815b00aa1b1403989bf077e00ba0adc6c51541044e02a86c500e6229a045c51f22b101ce039811305ce022c8898f210fa61b940ad93a9008d056e53885e106b5022e3bc80730116044a09fc39b2445044e008807309d6311c1fc408ba22613ac355808a80e701cc36d804680e70b3c03980da81c3004497c40db80222b9206bc6390c6e2952039c57100bb0f44102814300a10156008920880a3136428f91328097004445f402f8af6084a014c68d09c100661cd821a8023004479985d3002200bc16480190ba600bc13d80110b12017401485770da62e4c5ca82bf0096223c4f989d50c621d32025c5d3005e09ec008858900ba1b4c5c98b95057e0064014804b0c620eb44558d7b240d012e2e9827b005201744588ae7054e2ada00cc5d304f600a42bb8019126e25e41ed831a8033006429780550096014400c824d048601cc5b889be80ab014400c824d1541012e02a801900a209344df804b0af2004400c82c900a209341fb8a4c8097014400c824d01ae090c4df8aaf00961ba452640d780a2006412688a6819711f47df404383da198c02140518b8a006600c805111a60156799801080a300642bc827b030223fa00cc055002200642a480510dd2279a028c055005215dc00880190a920144263858f0f361f3c4ea8bb3059227ca02ac13f00a2015400882c90031015602a83db005215dc06580d702ee147462040d7958613a456540cb80aa0f6c008801907a207b406b80db02b60afc1bf80ca81b72abc1258aa681af0f6c06b802880ab006400882c9005215dc2ee8add15ce1c0c2c7405180a2017413d88ff00ba0044185890f123e2d4c2e088d280a321ec06d80288087160c44d811700a900a600c805d0ded004600880510339004600880430b8a00a2008c0510086004447a4055a11e15cc23e85cf0bda10ac2b6832d09b60d32028c0430052171402a80511196010c989802880ab010c014801900ba044a028c0430052014409f8f210fb21d9448786990dd223a2028c043005207e4028830b083d010e021805500ba0382021c043055e015402e85c511e9010e02a805d0412010c0cf85790911067e02e931311fd010e1f0805500ba08240cf80430b8a259a021c1f9008618d42e28bf71541067e1f081f900ba232c021890f0c6a2fda02ac05501c2015400c86f70a4a0c2c12940e1841217da02ac05501c2067610b895e81c3067c02a8bff26961c7c389851d01c2147437b8019033a4d820cfc05509a6221202ac19f00aa0abc18585c50dee006447a419f833e04fc1048244833f014420f80db81b64eba0cdc345169d037606e819e8023004400c413f8dd20062028c19b00a20062089c30b0ded03fe055813e8023044c0a982bb01fe00442a941138a0a044c1d283d1040213ec10240ff8b0e05640a982bb01fe170a0b4c169131109e603181a084073f6c87d820284ef46347f9427182961db2134c6a5156d086609c821884b7293c507822d152908960c190d6844719f41a541f980ba07e42bc82230336090c13d818111f9088e02e827b04860c2c47f40d78772035a0fcc05d0486234c02e819b04864cdc1584137826e07e210bd313055d069654083dd156d017600c82c700b904de006822480bb0174269821680bb096c00c81a5044609a402e81370db62752134c223137d04de0d280190446085c09b89d4834b069410b41498f4603440a4425b859a0062129c9bf04a615dc070425393aa1b6c5d8421780320b3410b422f818e1eaa112c4dd0449085e10b801901aa0f4410081530a0a0304043c0c7010d085e4bc898f045e2d4c00c8937055a042499b933f0f46094c06884c504da085a117c967045e096c070851d16e1096e1638018845f00641118936842f00641118217131215dc4be85230b161e843b2822e84a7006410b898280b7146c02d40f3802e03ca0c3c3db030d040e5ea8102849b06ac13b420985ce0822070c2e701c1031e0638278848706ac121422f92f20ee498b896e84470b1c014404b8af2012a10fd0e7096d083e0378f5283131fcc0ed400f801e0792035c06b04d106061e283868033060452e852d003102d6511809b86e6026a00cc181003200bc05a86551b8e062429f820f0af2087a107c20f139506260c080b50032062410fc4ed0b1902d60c080b5003200bc4e68a9d0af20f041c3420f9ece1f543ab87d70eb218f410741898aee15e44e741818b72060400c89aa8303) (ReplayFast.packedGroup 6 0x1b140448404864f0c9c5e489f286570534557432791820c9699b8099159509ee333827b064902b60468091039e0754097812d01590c9600282ad0da6100432884030f0909ee99f866704f509a61348ae086171df47b8425d8c720f241eb8361224d08c6566825d12e106f60de85810ae208c40ac80fd17090ba63098615144d0b960a581fa85170a2c2ce40ffa34603fc18842bb94e6026453e42958a7a062a136c52106da0534326426b8f7646ba107d305041e2242130c56f0b4a469a108c56f2289082631c863d15f9077e31c894e839318dc31c89a483771c2c4f2418f92a618f44c0418396b22c340d68b6082db0ec400b830c82b7441436141498d0a30ea087c34b01c30dec06d40c18da630e46228d7480b30c2c12582ba800b0b34063800500b2030402f815b0dae05241e682c701c2063c3ce81db03ca0724087909b24de4d02087d1e708ea05b46fc801d0376060c08741c98f3a0f3423492e502da1884596934f0621063e16680590182017c0ad86d70292479c1638105085209b425b80b3053206147e3826a82b70b3436b815a830b0c8c1938be5061105b606893a482b70b340aa40f3898218dc0ad40c1812e023406380c101c208240b683cd00b20244596831125ae0cf42a1934f03be10c4312818309aa0eb41ad80990769038606380e1085e0cf2070c05901c2078c16686d70529038602c8005018e1254068805f059a05749298237205647e202cc2cd00b1034e9a78ff2813b0e041b5825d06e5016602f82c706fe49d402f86d701a607648f381d11aa203cc04e837f021e038402c40f3858e017c1bf80d303a235440ec8299046e0bd4098822f03e203ca069c05f0dae0dfc8f382c7013a031c06981cd0392453c0a487f3021e0614082822f165a07c433486d701c203ce1f480f281c349fc0708e231c76098464941858dae017c1e680c702620a640aa805905ca17642eb8473062a01c4596410f86560c24193832504220c8a069c05f018e034c082812d021d034e36b80d3012e0552069c05f06fe052436b809d018e034c0c782e50bb2061423942e58c423e0c94f418f81a611dc0c2c429021f1e740ee40d38c4e100c7628ecd1ab6323422b840707090276063809d092a06140c780d303a207342c1800500be0b349d286d702aa1094208810f0cb63b843258621269e485a04ec0c7013a017c16682c706fe095436b829503ba1e7c3ce42958a7e055631384031ba9027604b80c7067a0234838809d09ba160c0ec851322c20b949c7842b0d5104de0e682e8810f4dac9aa400581b2031c02f800502ba055419e8086800b036c156800500be0b1c008813707f24d3209bc3cd01b20b741bf830d053608dc84a903d025a38bc1174107877e449a002c05f058e036415680c708fe001414d8239046e42542528137214e145c8298011020a11743ce81e500930d549a6400588fe017c1e682c701b20ab423e80c7000a04c42448105094a128c7bc8049052a155c2ad810716564d540c183e8800b025c0468091025a0cf40b68b2d000a4d54661830c89130b3481782c71bf21b4c02c80b488ff017c06c80c7096204c404b808d067a0b7c86c4137859a11fc0858137057d11fe06c80c7094a44c434d8131067a1bcc217c2df00bd04de08280d9094a031c02f812d0f3a04dc1bf81db1e9647e209bc105018e017c3ce812d06460a9406c84a5055a0dbc1d9915d085e328409b82fd071d10be1e6832305464d642f1934f0c420d5c36b81bb00b218541818eda881711348d041738af605cc23f4011802226ca203c0110f59101600886c8880700442174401802218ca1ffc01126210ff6008924287f700444e343f9802249021fbc01124390fce0088d1c87df004452243df802223c21eec01114ed0f16008896c8787004456043b580222aea1d9c01115690eb60088aea872b00444c2439380222bd21c7c01115bd0e1e0088afe870b00444ed4381802224ca1b9c01113c50dbe00889d086d700444f743638022242a1aec01115b10d6e0088ad086af0044571434d8022240a1a5c01112450d16008892086870044489432d80222382195c011146d0c9e008899a864b004450a43238022287a18dc01112e90c2e008897e861300444a342f1802228c216dc01115110b56008895c857f004453f42bb8022262a15ac01116050ac60088afa855f0e2c43582a78dde341a147cc39035a3462145c57d1aa2042431f859a84f716043be8be8833f199c36740bd8a76067a051c6bf0d82028a05dc3bd175d02e605c8939017a251205cc0b9017627e2129c067086109362569014842715c48fa42098246036a0adc6172239048e00882090246056c554898506de3c4c3e687d90e8e1d947be869d13d22a345ea8d15158a03843b3415b8246056c886911304a64434889840b152e0d8c9a6415b82460934555412380be048c109815a848715048974213a21a444c9d48f150425056e0ad812382461e5c1218122842f0de49a642098022085c57f8209042e0934886911304a7102c023424d86de262478987d90eca3df44f6424589e210040104217842e017e008805e842f08243cb82170412090e5a98936842f444c109c09912dd082610486670d9e4c62104caab00222ab4104815ba226056a104c209137a0f6c9a68379141508261668a4c83f30de43ae8f7c827f)) (q (ReplayFast.packedGroup 6 0x101450d899905e2284c37583691289020e002840500a600c40d1808301861bac04d8abf12d602ec4e140c386e62ee41c9409b800a00c420280c30346026a061c17502e2278204dc40500a61cc2041c005080a00c41638a1b14fa2acc4e68171048e49d469b405380a60ddc1b28ab280a7286c1b08a1280630b1c166801100a6030c3758083000a354499b8727018e10140688299025e47641cd83a5229e0e2404d80f70d9e00c2068c1090a3604c403b898315ba0ef41bd8b6c8107020c06140c78212161c06c869b208a04c4033846521b1014e0298005090a10148ec83d5266e354406382cd0712030c375837b01c202cc06880f10d562f7c0b486cf1cdd03de1bd838901da01d415340e1859a4cdc0028485080a014c1bd83891aa2042400881311f861b3c3b440c3800a4cdc053c389059a0ff4934409d813a04c2029d3371aa2031c02980d101e2026e355829680eb0e24186405380ea020c163933702120b3436980530261020e16686cf051501d600281091aa24cdc00882cd058e1c9c0988ff708ca12dc3de8296802f0f6c4c840118802005c096812f00ee001416682c70506047403a801104164cdc6a883fd24221b4c0b58053196e361c6e08cf9071a015c053875d0ebe03dc1df87cf0e221bf493b81bf0dea030a029d211057e0c8c94d83b28023005c097812d00be027403a82c700b2014c15f82d506ee004441a4059858e0c240a5818a80a7005c097812d00be027403a82cd00b20d5c18d836f00a60d7431b814b15e1014e1f0812f025a017c04e831b00ea014c0b9838e80a704bc096805f013a0c6c1e5807500ee226c7388e0900a632841ad825f074101660028017025e04b402f809d00ea0b3416383770022020c02c809b00ce0384212889b013e00ec0d984a481c320d41ca409b8d36160c1c34059858e00441bb82cd106a0162041c2cd058e020c04d409d879a031c84e820102a2019c81e409b80220ddc02c91fb077a1d745d787cf0139020e163801106ee1ba48fd875b0e324cd441a838080eb00141a5405388fa014c8f9821e80a7128416084a4802f001416682c70106005c2028fbd01b20d0c1a2836307be0cb430b83d917ee18d4663909500a601d200bc401002e026c04182cd01c20c0431380c10169062e19183090022211a070c62701c21b5c2018e64830b0c5416e8388802f021c0d38017013503ce313805a802f0f3400280f3002e0a64148823705ea04c411781f11c1a0eda079c083059a03cc2ce815481e70f340418005059a00043138389210e1b5c3f382dd066e3ef47b8831500ca1574815805b053a006c512409b800a017c375809a81070014041805f0dd63ef4202809b82c60e2c0d34087836a021c0d681b91a81021e61781b1183d020e1e68005059a0b1c20086d7021e021c09880831872372c6cc809b1a3206e41a5409b86021fd405a4087800a043c16686d70166035414982991b321b5c1c49337030a1fd45c9926d1279014e2ec902f1a363ee2002c2cd00a6090c00240839bf24eb423b405380a6021c1668083000a3ef457e80f315a628842048627013614c47439023082a35e42098c3f001217a40f285a91ead03ce029800501e60c2c0c582c7010e014c04180f3059a1a8c0fb832513d5062e0798083059a0014375838481e703cc04180050dd6014c04382cd058e15f489b8afd00ca062c4bd89490812189c30c85311d0d062e0c586a303ee26741bc832681e70b1c166808700a6020c00286eb02464cfc2be9137155e03cc351820d00b635e40f2835516890836166862681e728ac4ee84a912f5020e0028053010e0b34375820d1f7a08c4041894101e625ca041cfbd0496184c041424b9436185c313805b0a62019432a8eca846308c4029820d0dd6021c16683db049607de1de83f10eb61d7438c871303ed092e1ed8fbd0496189c02d804700ca2592125c3bf098218dc8fe91270faa0d5437381e50ce235e4306805a8463014c7de820d0dd609ec118824b124e24c430b83bf098218dc902424b80a609ec375820d1f7a08c404382cd058e092c36f862700b6011c03289b888031674135c2cd0d9d092e27a80828463265449789cd0c2e020a106c6eb00a6021c163827b1f7a08344e589af13ae0f64125420d822629ec4b88acd04620f8431b87cd15e228f438c820c83ef0f6c9b881f7041b02cc0a1820d0261014e16686cf00a5020e260863704d501d66188db9088211346d78da11bf2408c3f34053800a150403a8ad500ea0b1c04380050a824f2c16686270a7a1bac0d5811d0246020c032827b00a637e42004075810e00142a093cb059a189c29e86eb080e048c0328074880f00142a082cd010e101c31380650caa026c76d44078a82189c03a44018c4e10043348a188803189c6ea865f132e093e500925481070c945764053849e37546da8da91872014c01380831f221bb21fdc3fb057e0f841b743f9815a3eca14bc2690041021e002812d025e0b34367859d03b207540e783d7052e4c641e6808687af15647c443b58ab23e9a1d8d0d920a10eb62e591168047008c8a740878122023419e8b2d010d0e164bb8325130d0db62d48a6086d30ef41b4432793ba0ef436385310fa61b9427a86bc864b04741928327064a0ef436383bd07b64b02192c32513e50c9e193898f056a0dac5a98aae86d7) (ReplayFast.packedGroup 6 0x5b201bc571214600dc77842558bb21f7a126c4490151092e168800505ad091e29980a8826749bc1868133270a06a2122c6511cc23b546458e3504ca06ca034c06922d90906122861e80fb01f405441bb839206ea008c59f0021053e4a0814f14090686031927d2162068211dc1e5034e10120f0c1dd03c108c60068013013d08be30585ff0401016e02d8479015100a6257824d005103ce07980a8843f1304054420f8152151c02d418b86fa062a0c3c1872661062e1bd8a20826b123c7124085815202147f383d280b306ac0c5402b80560df41bc8367120100ae02c88d8800f04d4015800681030204054409b88ee026c054420d8bca48ac100420b818e33342458cce840311d40fec5ef015107de20480a981522b5209ec13d0ef502a60548c23150d02a608980a913be0f9c8c3891523222dac55e414785ae029416c40d98a7a44ba05fc1ef1aa211f415685010a8d02a656a8a2d028e0de405f89df01b2444c0fb80a90ae2108c1e88aa304060e2c78d8a5e83ef051c1bc80bf13be03648898915257625f205fc3db269901fe03f80bf1119021604281f71a4e116469441f788a6113469641e1810e10120e0c887112609b444a413789e636c2070c6eb0065017e85b805f0c1618243028dee80bf41ec80e805f08ee038419d80d981b20baa02fc33b039a1cec5d081a325fe443402f82cb0569038680e833b086608a404d40d995de1a9455e40a7811a04da04dc09b01b2029c0708c6c837f16b45fa41b9a31a41920adc51b02b506d62b7847d169106ce0d986390c6e27e20d9cafd0c7a27fa0d8c5f1211106567dc86851fc5062e138814d12c1060e7dc8fe282f719540b188711a45043e29e8054820735e420a803b03c101ce1de8b3f176d017e06d805f07b24ec4002807280bf017c0028f3307de040c16a817b07be097499b83dc82073ccc00283ef27623ccc00283ef00be0fdc081810f07d9005e1ec801682eb25cc4b886150f0105c672f8e4f091e334a0b5cd5b191a06b469940e181b210fc64140d98136029c22a843d18dd029e22c84570a6d026e3f68dfd08b6111474d40838aae32e2018c38b006101661bd819480631a844374011974e414a002c00500b2026c008840501b215bc87840118136029c002838b010600c400882cd058e0384096865902d63f2425b40e181c2029c02c86eb000a05cc0b186a1013616a41c582c710de493494240e1814e0164375800502e6058c350809b0b520e2c00882cd058e189c23785db10de4934448409b814e00141c580590dd6020c0188011059a0b1c04d862708d211bc31091a90a7616f42fd8405069e05cc40e820e8137029c00280590dd6020c0188011058e047404d817102ea11d40704175800a029c02c81710b7a101416380110062020c375809b1bf21a841c5816302e621bc61d8509103a09020b9c163055d05c616382cd000a0044018808300b21bac053809b05f60e2c20284130d4214ec0b1841b103a21ba04dc38b025e04b432c816b19f6026c01d846b082d05ae232909f00ce0d3c04f85091039026e79f84050d420e2c08e8d891aee362c11d8ca301363632070c1630bde07f46848d11182a342c0138bef0bd63e543ba826f1e5e34145de8ca101c103566a280d51865055621684290a8d05468cb818281ab06b468940c19a8606b468840a784d6016416693cb014e40ac6f240a780b24f2c16682c7014e2bf46ee8dc10cd619bc99940a780b24f2c7f180111bba3704245848f1b5232dc032845d025640f204eca1b0b462512042cc171836112c60e4059813a020c02f82dd0062001416682c70dae043c042926d1726366402c80a7066a325414e8131275a030202cc00500b20cb2053c2cd0dae027402f8011023a05543fa8d870cbe10cc14c829b047237546e08cb71bba384c24783f31b69027600882cd058e0474097812d0cb21b5c0aa8dc11b0e32dc219846508d636d46d4809b891a0fca042d291079a03541008157045e0272041c083000a029a041c09b010600142028011059a1bac042838901ee14ec511837b071a36343ae871309a2130452040f78d560084078c7291475030e096903d060e429a042c2cd000a004404d8083058e49d4061840506fa02141c485470a9a038614c829b0fb5021629d86270712099c14c829b0109030e00880c301a200141c482c724ea099c0618011000a026c04182c724ea0e2409780d101c211ac8e0801a81c3099c8e08f490035034623790e8818700141c482c724ea2244008809b058e49d400283890186020c14c829b0035031e7208e51091a3352061c0c3213630ea04dc0c701360b1c93a800507be0cb41a682472545026e374803101360164063c2cd05f502ee80a935681370b1c93a80d90022001404d80ba818711a487440bb81760d9416392750dd200c4008851b000a030c3a582d481870fec1b280c306de0f2c0e040c386ca20d205dc2c724ea1ba406c80310022001404d83fd07f60ecc41a83c481374f2c79f91a707120a6c448826708d643a2041c0310022146c002840500a6020c04d80bb07862acc375853b12d62ae41de8688817700c4041809b058e0954002840500a602ec3a582da81770044018808301360b1c12a8005080a014c16686eb0a760e2431380bb139a24c436f88348177101402981711a723fac942409b800a)))) (q (q (q (ReplayFast.packedGroup 6 0x43f409882310341029e1bb81cc81270aa4580403980aa16045b28f330446092a013c055000a009c4aa813d000a009c0498954804f009c02a85810072000489b856f017d00e6124803901260e041c240938416015201cc055027a4cdc799803902f2029c4ab893b06be024a053c039014e25142a2831c814f00e41bc92290d3900e601c86830d0a009c4b989410c7a09ec6e6403980aa3ccc14080390166029c4ac89730c7a4b2a053c0550b0200e40958ee9074a087487e859d05020014056840503a2072c25d80a6815b01542c0803902563ba41f290fd050200140d5825f242a1c9c07540398072476a049c15b12b501d613282c11c59011e72a8c5b0582392a01cc0550b3a16041408027025a04bc45e80ad21fa08747748ff720ae0e941ea83e5007201d44bc838900561da40238964804f01542c08005004e04b40978093012e43f410e8ee921f20e941ea83e501da0e2401592ef050644a44bc4027853e01542c08249000a047413a8b65093e02f4342868301920e2401586ab03be252c0b48e551bb6316c731802704de391448d8e0083bf01542c0913703be11749e14275853e015409e8390845b0eec1bd912881170f245708a8115ba288c13a863d045a022c9648aa1028602cc34f439180aa3ccc1c88541080a252c4bc83bb02f20ddc8944391853e0e3e02a859d070f19f4425429f80aa092414f838504171b3c140413585a230b2063c0c7026a082a177c6cf04d9077e177805523a22d3c04481df04390bbe02a90fd0e1e04ac17743818d9e097a124c66703273ccc12540c98b020f94857821b032603220efc12d049208020c7c18f12aa18ec0ef4209800a035e06b820914b50dce19a8c2c86e30e2c3138c5686df22f461643699d6e3a749d58d548483090464443619d9a0a4c75e410382063a2c75e82d9190d040e0818e8505aa31a2081c24d01523202043c0550ade040c19f80870b2a02841b28360810f01542b78103080a0da4677808686cf0e6c7a84363857a046a19fc36300aa15bc08184050b3a0d9c1b78087882635e445e8f870bc6021c19f817686df0d8c1b4c0550b3a0bd41b3c6850d9d0d8e02a859506c637041b282d7025a3754814826c86cb370416c8c3886c701542ca856f06c336a46e08cef117a37541498c3885ff36a46e0829b1b690b7e00d935e820701542b7853d06fe0b7c0c8810305fe078c19e859d0202414482d82f485ff015429e81910aae15541bf851103c64714033915e85eb0bd417f42ad855a0d846d0829b1b5d0d8616b82bf1b350d762b8805486b73f9419f8bea81f30dfc16e87c3073603e2156cdab1b3a0ab46dc430f861e234c7998772861f044c487428385060f047f040f585920c3c07a8d20834f14ec0d342e994360ba44b9435783ee30a21a6cd8b1b1a0b04613434b85e228d21a2cc2b054e30a21a1d34f03390cee0108d8f0d6a1acc6e1402f805e107a19cce831d420abc63f43359b720bec6ce4331986230ac15f8c2c865b31cc14d8c7c864f09ec61843238a7a3c92154c6a51595015e31680570be20aa43dc430d9fe20d3a184d34d06f228d217fcda10646370a17bd24b0b6a0ae2179cc8b1d820b0475742e984f60e62172c603096210c413ed3a3026109b68538fe2845b0f241168371029a0bcc8b8424198f2123c60841d3911a21f41728888839b091c0408b6c836f1b3c5b2415b8c7a041a045c08b0d8d05066fc910b2422080209bc1db03ba0d540ad40fd87960f244aa40d39122442c7ee40b587762eba053c53d0245023e174827b14710136026832703a6076419a837f009a02d40e6833101a61a2c9a782c704da094a026c0a7016a07340ec81d306aa0cb40418141036e03f4047827d066a0dfc026855b06621a2c17b82ff004209b41db826902d20f54378404d809a02d207ec1d9016a0734230830d083e0904355837f0caa04da047c09701fa074c0e681d9016a020c0a0832d011e0254184837f066b195419843098afe16642ad8331061218bc16743318c02371a196c1f303e206da09bcdc7026e351a193c0b503b23ef445e42c7858e36bc6e182a71b410bd619382d705ea36da193cd9f05163672191c24d1b710b1e19182c705ea366a191cdad055a367a190c59d063719f482842ab85563dc218ac4c90721065e0cb8f70861b15f423080830a210c2e2bf833886130e0c1f482f705fe0eda0a0d35521ae0e0a08fc27b04e22672053c0b50066074c2b88205073a428c0ec80c50106029a07ec1d303b2073405a811f03a607640e680b501fa160410d83e7074e0e6c01c803504960b3c84b859c81fb160410d83a521fa024407e80830281047e2c0821b074a3dc49a3811e81b706fc54240b5816a0dfc19040b581b602d41ff82168153114405443078c2e02a217dc45301510bd622780a885e3130c05442db899e02a216cc44d01510b5e22580a880f301e405442d588ae02a2168c44701510b3622280a8858f110c05442c1888202a215fc43f01510ad621e80a8855f10ec05442ad887202a2153c43701510a6e21a80a8852f116c054429388b202a2145c455015109ee30c80a884e3184c054426d8a7a0eb202cc0590ed905be225816e84d70f3c2074027804e102a0dec1ab0d4106c60a981bc825304a4198405780ae06c212fc28b00a9097608e8032834b4ea40d2416d8746) (ReplayFast.packedGroup 6 0x4bbc0e3929680e31014001837f00aa0dac08481e304760634063901900e21b8c828407180aa16740ae8143000a026c3278685015a01c42f3810c818f0dfc02a81e3031a08ec3ce83b506160dfc0f1823b02ba0644063810d2136106c8e69383037e3d42086c0550b3a11e434280ec82131014001837f05ba01541b580050a8214f47c381090596043408f8201020a10c43038132823f15041bf82dd023e17ec099c36706d9047e1bf82dd057218941cd92e503960d22086c0051fe208bc1008259208209f2084cf8705ba189c12581fd02030f8c7f8915b1f99031e7f88055000a0414218857f018e181c0808167069d0416036827c8187001402a8fe70afe030a07ec1cb0632428a024c65500173a4416b82fb18f5000e08284050006002c02a853d0a82146c011800501fa0424024863d021a07dc26c8256821b0fd410b89fa8093101402a800b0a7a000c08280fd0212008c39280488213008c00282090596042431e8ad7139a2acc50d82fd0575042652b8a4f134627dc17e8a42820f255431e897281fb075c0ec80550a7a07442a0851b0212001408380fd021a047c55984fd24621e3208fc4d903ee0a1a086ca1d04f604da083c35507b6041a084c1d703b2015429e81d10a82146c1aa8109004604dc083811f04f60b2c00b4109804600144e78995138203f413d86a50d7644243654105800601541b5838280171014005810500aa0ed458782430cfa4a2a082c0550006101489780550b3a0134342805b082618a42f1817681b318f44fb400b8006101406c800a81ff016c169809a8017008c02a804d0b3a002c20a80f380b61a1407940d98006015420280970b3a036402d86850485036606c8097000a246c2ec809b20b20242076c24300a903660118055012e167400587210ed6408402d400b801600243f981dd0f3a0e0a064c655000a194410480c88187002408280c680e335e403840bf934606044e940ad8046001410481bb031e0efc1ed832880e301c46388c85054e3192038c0711d120b3473a407181520abc753404fa2a20152013c05501863dc2001c405004e013c038812d00aa0c84038812d00aa000c047c57f207a12dc33e859a8007015409781d52146073c1659211011a025c096800506a210c42d4934f21da000c189812304d2096c7358d5d063e38e2038c0970c4e023400288bd01ee0ab47f8843104ce16a4876404f809e1014013805500e215040478627004602fc100408f809e092c2028071015a2e8c027824b080a015401380710a820014047857f02163d94063408f880a009c038804f049601542a08ff1000a164c085808f018d03267488c8f05b23b1a063c13105ca4e9a047c0270d5601c402a8595080a15040278627004600141b58203187603c4520808f018e26545078b4b1409031e0638a0c811f189c0478a2f043e3b0a063c10d142d02b602a854103b64eac085860305dd013e011840500aa009c0388541017e001433382cb015a050410080bd0cfa1a0c2ca80010d56031c02781db27563fbc1d785a9269e3e8c11f84af0191013e202802700aa01c42a08667015a008c05f8201017a165400080c70d561a0c33e859305960504002804f026212e424180eb06d6080c32a80c9987603c476e8ddb1c72015c67f404f80da0404256879d003a054c02740c78d56008c00680090fe64d5c21881db269e00f40ac815d0262048c2578269180502fe20a8d79031102f602a80051eca3f8c1728687214e411c8b540ad80aa10140388541004e1a1433d8093046a09b2049c0550cf6065203ac0751cee0b04633407585b20cb2038c02700aa101401181e3047604ec0d48071008e167402cc6850135011e8978054804f1014013803981b20152013c0550a7a167433e8685004e08ec02d878b1af1009e02a853d076a15f48df402380aa00e40119191004e101414a9189070604b41914027804e008c7999191034a06ac015883500722b740c98055004646440d5802b0712160401c802703ea0014023805900ea024c06386830ed1024e48d809280b301640b18d228127152c18993830fb9011e02a8023232206ac01583890072001432a8b19008e01d40638f87239a069a03ac055004646441c4802703ea1604002812b21fa087477483a525f64b8a023c0390046001458c919100560e240978251018d008e99b8055004600e4013800500ea011c2a0840515ba052c0fd8a5c808f0e3c02340758046011c79981a5004e015401c80750a820e1c60c40918d5600843f380f080eb10140158834808f092404982ea8047064c01381f50072001404893a3025e02f402a858102123ba41d5821d21fa07bc79983a700460f941d290ad008e3f9c9c683b10efa16a458393e901fe22d461d814f0109011e01c809100aa42b401381f5000a4e8c09781090b023ba41f280bd04d20eac10e90fd03de3ccc1d380230d56083410083390d0a167458393e9008e04cc0428655029e01d4648409180aa16040848ee9074e02b409883f9012215640588218817b01542c081091dd20f941d2821d21fa009c0fa8005017a04bc1149057015a4bbc09140bd804e07d401c800500aa042409893a3017a160477483e5074a087487e90ad00b6083c58393e90976048a05ec0550b02042477483e5074a087487e802703ea1a142ce8b0727d2151c17b8122815b)) (q (ReplayFast.packedGroup 6 0x2bf4165838907160cfc01c8077025e00dc2cd82e90d0a1b7c53183bf07d602743b0827b0e7232b41158dcc8073015400181ab011a0e2429d838b067e00e487491408073015400181ab011a0e2c00f8201007214ec04e8081064d007e00380550a76000c67788bd2046105420980090b52117c00f8afd059609643f3809c803f015429d84132396023405690231af20b9c22f85a90b8e105400f90ad117a33bc0038003000a02f40458d6706de020403c81ad04661c8c7a387a9017e0a1467280b71d7d02fe28d8369016e32742848cde816f08841448955016e051424e408b80aa14ec001808b05260afc05f85091816123c06a40bf981e123c638408b80aa14ec001808b048102f602a853b1a1a34441498c14815b000c0d5838a811b001c02a853b0006023467788bd1f0e35e420a8413239642b400485a90bc602f40b880bf18a6308416880ac817f0a4c606848f18b102f60018afd059609641a08a07029a348a046c00700aa14ec00280bd15fa02340978d8d1b12328c16b829b1b22362c5318681199237c2046c0550a76023205ac0bf016a0b6416b8c56817b015429d80bd011902fe71e8c5305f6393a046cc27011a363205ec12f1b1a36242468ca2816b31441498e3e815b142472440078cce001c125408d85b23622045cdb901820b042848dae805b0df400140078116000c1be866700aa14ec3138003011602041838007035637542ca802d011a117c01b8371012f080401cc42d007100de00181ab00aa04bc1188036811b199c313800301020c1c28d8005186236e445e821f02ea1c2452a402d8cce015429d862701160c1c0018081000215f4016812b025e2c8c34d85f3113500b602a810b0d363cfc8788262800f199c02a853b0c4e022c183800301020a9428d81ab000a04741bb802d011a0e34618875f025a04bc1188b7f258e1c446798cad1ad634440e18221000d023600181ab01122d3c1b8816520e500b6001808b06ee199c02a853b0c4e0c1c04082a50a3604741c68c310ec21d7c096812f117a1ce43888cf3195a368413981c5038600b411086d88117015429d8271004e199c31380030356067c732808587120e2c19f914080e32524038899c80eb296c510897703160f1c0e6407187b620d202bcda105b20cd201cc571040d009e511837b0005002e0058013004e0b2c0018023000a00e2024c71923c500e61df923b06f626ac4db831d13cd009e00580130072002c16584eb0006001402a802701162972013ca81266a1c7c38993a08017002c0018005004e25e452e88610e2a1e2495740278016000c011837b077e2ebc49b85a30005002e00585b70005002e0058003004e0124550804f86f602d2024c0270016000c002804917922922024c003004e0dd4024800514b901261dc8bae804f002c01c8325004600144df89ab051a267a005c00b00aa084c0a18f8b1e05002e0448023000a002c05f81c90649002e02a82130286022400180050f5e035a001c0490016000c01380130649009e0058055061e000c2b79117004e2c02024c00b004e2b9a01cc02313a9002e00180550cce002c01c8593036d00e602a93cb0005009e001801388fa01542bf93cb0d0619f48d3812b0971002e02a8fbd00071014001807100160154009812b004e0b2c897402780aa00e42ce40138092013c02a8005004e015c096805b01363f446fc80750caa048c00281e9002501d6041819103c617a41ad841480af01542ce802700730c6c12540278596042c09880970072009a024c0550b3a1a140768626802725045028a1d13ee1e4c50d400b80aa101429e854100e2000c005801300ae0b4c0244057880a000c038800b0026015429e80fd02460634046854100ae080405e80c880af015429e854104ee3f9c02b401380aa14f407e812303a2072c0c6808d0a8200148748013040202147f8938d029e16a411e8c3a8027023402a85410826178c2d491cb213643a429e81230025002e202800300e2023402a853d0a82002c03a90e90402426c20a845f0826472c00481230b52178c009c0ad0596096400940ad80aa14f409182091bb101d6202800300e2002c024406d80da0a6c1608c6880db31d416c8e7880af01d474f8c7d055e3a02024c05507ae023429e857f1eca3e84259812302161954161824b0cf6080484d801383d2288a005c0550a8202b42b8800b21d23f8a005c055015a19542b88005040607b42a0853d05a63fc4046804903ae428c102812b07360e7c1d187f90c0e10c42bf8f6500261a442b684ab058a092c333868303d2002a024c055015a19542b880050406150429e82d31fe202340ed834f1876054c30393b70d2210c42bf8f6521f201b400081ff0956012433386830017002c6458ec105b23a32005c00b01863a4c715805719f9030e16b82fb18f9012632a82450366194402440ad80aa150429e82d31fe202340028123020a030c21885a90c0e463411e834f03ae02140f4814e811b015429e8541009a02340e788bd015a031c15683510619031e7a980db069d02b609780ad05c6455c19e40ad80aa150429e812d039e013408089111f9901c60018055080a001416e837f00e2025c04680ad0a7a073c0ea88bd01f20b2c08080b18c4e0ab2056c08d025e04b402a800501060ed4056833d0f3a0892056c37f05ba02c411383a7073e) (ReplayFast.packedGroup 6 0x35615f81388027004c14d80d4828b286c5178bc91331035616c8c2a80170054613400581aa002c0a2800481ab002c06a8c7118f60afc64440d581aa0a4c1608eac81ab3afc1688e9c811b095411d400b811a03540058c7a81ab023416c8dba811b2e0406a814702a2053c03c80550082054c871808c82a7015423e809d202a04fa0a8cbf3179a17640cc414f9b460b4c0a380d50856053c9d58d79027a33bc69881ad1ab1053e677808d811a3afa0a3c0d518ca32240a2c5d90826176420c807881ab051463280d5190a0a2c63d40d5828e14240a78d7901aa04f20a7c14709fe2c9c5c08106828f2c9c5c0813f05a505161498dba828313fc083413f80f2041c02090530b5a16a42b384e0827b101408782d2827711ac45e40899d66022476c41399d620a4c63a4137826e04e463a82b5190104e616a82cd1d4504de75e8c8705823aaa099cd3f1a7a0a6c69d412380ee19d4149816a80af005402b40fb82a21012058c6830161032e6d28dbd05ae3742058d1cb016203ec001841d0196094c01280a0819700f431391cb06e5025e04b8122818717e406e4027817e02a40418471018618a42874025821e02fc01280830196009c233850f0e8a36c2095c67901d5032e087802502660bd2012c0250006032c0268d8a804b009400180cb1b5e1adc05f810f0006032c06c82511d51032e01d80671ded012e05f812b0096032a096c133084a04b2099c6270263043c097c685015904b608780bf010602b4287812d0bb21a1480b412d817e043c041850f025a18a405f810f0106143c3a285fb025e04b435486930c4a11cc026831306220f34876412f821e02fc0ae80830a22071c008803788e600da008c5d9002104b6087819101064e3a095c09d03e63c32013c10f004d048e6cf8dad053636da08fc607068501561088054811f023c02a403f807e0152086c2ab00a9042e190805482133eec02a4107836a0152082c18300a9040613080548023004402a40fd87ae0152041c08300a903e6109805481eb306402a405d80ba0152079c25d00a903b65e5805481d71e2c02a40e1890e015206ec21500a9036e67d805481b344dc02a40d7a7960152069ce6d00a9033e5748054819b47c402a40c9a3c20152063d05100a9031685180548187167c02a40c19e7e015205fc57d00a902f629d8054816f15fc02a40b58a820152059c58100a902b62ce80548157166c02a40a98b320152053c59700a902962ca8054813b15bc02a4097812e36ac1538d9c812f0ad41268d9a811b0b54764408b9f7a0152044c2bf05a231fa042c0550afe1a6c15e821480f3469c02a40759ee20152013c02700a901c67f1805480a33d9402a403d807a014445d4037806e30bc6d682af1b3d018e7f38009218101866598dbd091a3692029c4130401014610f803d1181012e0f8801c806701540198087222d00ce02a853d0006064402581e3238a00cc99e404b80aa14f47de8191009a07746bc80f30b39011e0258033110a45a40fc889c807f15041874027832e4c943c5401980aa006400180270f7e0142013c01900061ba42b980270efe43e410280cd035e0b3a013c019043a03742c0839b04360f3c00c8d4d0276108200cc02700aa03842c08571027e06c48518205019e031409c8018804f0154001802708460e242c08027079e43e4109815702be108c0a380f5059e154c9498299008e014c202803f01a64e0c0308fb500fa0d5a029c027079e101415890f90426108c0ab815f00a60e24001804700c603d41678299184e00fc069806100f9018e0018147056101862b88ba701ed00fe025803f014a0a640694027880a19541c581bd1b290016002802680af0e2c05a4047808e018c59d928d2145011e2c090fd043601841cd928e807f1bac44e403d85b60bc457e40238046367201bc34501520b346cd4027804e39fa016c50321bd009e74e82af18f5008e61682af1b55004e61482c11b35002e16c8c32800f3acc14d8e94800b001414d82c118c9001673a82d918e1000e005800715c2000c003800b004627b2001c0050006002c00383db045a2992003c0550afa001c89b8037000e01542be801304fe0b2c0018023000a00b4013803d077e005c1f5875d0e264ad44aa863d128900b601b800700aa15f413f8003000a00b401e803f006e001c02a857d04fe000c002863d0b42255201fc00700aa15f413f8005000600dc01e802300260b2c36f8308807b4aec083403780aa001c009859d0d0619f43428dc51b7637343c5828a803f06141c54013808e001e00180370026007c00380550a76000c0118005007a022403a8071077e029c0898934807b015429d8001003e066c0098007000606ac0b1832b000606ac1c58d068027004c00fc003003e00de1be8026803f001400f80370ca100e61b9803d18520b5c6184037803e023402a853b000606ac3418084803f007c04680550afa000c0d58039006e15c42cd803f0d0a025c1c5403f806e01542be857117d100f61498056806f00dc00f808d0072006c05980550a7615f400181ab000a0e241c5833f05ba166c8748001040200f41c6875d0e261f3c9b88f6712a900f62848507000e015429d8003000a01d41658df906a60ea480a80ab01d600f401f80d50fce036201cc037003e04bc00d4037811a001c02a853b0afa000c0d58023000a))) (q (q (ReplayFast.packedGroup 6 0x12dc0578565023601a48608014802f265400b925480d7000c443824f1129018e00182ce80bf19f4028405d8006001c94480a100ba1194047405d8006001c944810a80b31fa40f04041800615a42b5856520764df40208346809b1afc26f8106807f00cc187402d806a1012010c28f1a95000601f80210c1a035461c80330c1a000417d82931d0a2fb40168033009900b60a0854680430114646802119de0d946344021808a323401f8b2f19020004016806d0bb20082016c03f013a00cc01640459b82011402c82d91b510166160803f00021764677805917c2008601980dd020e189c010811480b300cc677809d005b00b4055404585b200cc0408045009b10146bc8122808b00fc019854717f203540008140807f04dc081803f008a013476282d51919013614b828b1901011609b8103007e0d84643403f807e02fc053809d19dd00fe0648062806f4a548074015807600da005c015001601ec0bd403d8ea61c0201dc0330a8d00d605b804d006a40d404e803b08ba02a201dc0330002013401a803f08fa02dc04e80a90076151c8118b11202900ee033803a806b013405b809d1e7200f40338035008a1194054403d80b200fc01e87e680b3027402a804d016e17f42ea8e110151013600180dd01ae021465f404781461034000403b88c200ec022c033013d00fe01f8df9016e327a01fc0db0586037201ec05505420302019c0070d9e000c06b8007015a02d401e8dc0805f3aec0dc8eb8804f02f403e402189b6151a007c67b1f8d0036232846b08de02f428d80070cce0054010841f0b4e4bfc13c800f007e328c6c68d8b018a341c69c812109f20032010c46b08de199c08e800e8023001c202803f01b1003e6518d911b1a05bc6c4400d89b2052c0a6878f1259001e0138007006600bc00680f3023a4d8c38d400d806600bc0798979000f044c00383bf133e47fc92e4007800e004462386ab001a025402e81a500424954134400d801a001c0088c470d5600cc01780f3016a07940a18045001e034c010816904d201cc0f34045800e004462380b3016a036407a8033005e1a1402d909b182601ac048400d800e03d40088c470d5602cc05a80d9009a1a1400680208067004420f402f800622c4023888f188e02644554025917618f44504007804a001c056802f009a0162017c007004a0044019804d005d00ce056823520b6031a017c011000e016c04582d2804f001c0454025800e009c0088025005e016c08f8252805f439c3428102804b0094013c027005e001c0088033218a0232019c09b0076105c2f181bf033900be013802f000600ec1cb80da805f001c013809b018640ca013c007011600441694025800e025a008c0bf021e0364012801106b233bc0878033082618a40bb40258022043c098805b005e0b1a011c0b910fd004605a8023004a0794212809b08e601140084025816a020c0568095004a10749c781910256009a017c41d0049008e05a810d009a02d40c89315025a0e0a006c00700b6426c19d81770caa0c141bf805f0a3203c2003c007021e000c01780b503560034009802319de01be03c8088804702ec06d80dd00f236e409a8f36801b000405b8023027a003406b8b75161a0a4c5be8c9700dd008e01c8fe7046a008c06b905b00dd008e01c80b701ca304c45d801b016219cc07e84b88027004c0114007821e000c01780b5000203840528007019a094c03386f301963ce401a903e819b001c070867d01b9032e03390d90de6054c79c80cd0c9204a2003c10f016a001c06580d104a64d3c6de40d1821e107c0e78490819704ec07080b50195001e09d80e1016a001c065d09f01a20ab2003c13b016a043c0658007269e3fcc1564007821e02d40e780cb0276001c20f813309f236c2065c13b04a6439c9a780ca81c3076405a810f01c2427c12990e70cd9038605a80d702760bfa05dc0d720b6037203cc13905820a4c6d7400d813a04fc197912d00f2003400480ba811336ac09a8db8810331a41498e8e80df11f405b874901b900ae037814f1f8600ac284833080df00ac087806f01020c3a037c02b021e000c0a3830e8057151c037814f0056000c7e181d101ee311c0a890231fba227404480e082a3408c20a8fdd0112227207bc001005606340a790c3215a02dc0a8406f829e03dc06e806e82a3010424c9053113216b4427406f829e03dc7e1835900dd03de7678fef05a60ebc0668fa3013a1202044c363182501be1798db105a230d2015c06f0a12043c0a78fc3160e00aa03cc497239500ae015834c80df053c07b806f00f211f41ac407982a2053c044872700f102260a8814f011201e620a912d00f102260a781d101ee01bc7e1800908fa408c16984130b52486481b8c3b011103de0a78fc3013a0b4c20a841306b2002439385ad0b52074435690370bbe0222037c151029e01bc39384a680df053c00081d101ee3f0c8118b15187601bc81b85b50b523e8c829856d01661fca0a8c14f1f86408c8618041215a0be424c90530b5a16a47d193ab000205445c3903b016648640d181d10112142c61d408981e202220a8cb870a01053e0018fa90402142483e82010a123fbc7d18ff10a1a3e64000810706e64a141a5889c80170e2c005414780fa227209ccc31057e30aa06ac147027203541608c8c828f3b1475182d11901) (ReplayFast.packedGroup 5 0xd740008005022e0444003817f071500160008663001202dc00390a7096e005400280aa802b000c23280a0800b000c00080091e66001c33184b702aa02dc25c848300221014002922501d2039c02080f90027015c0098030800b00040048663096e000c60988bb004a001422e801b16320182002c0b1000900460048001000e004430686630d0a041461c84631fda0112009c0bd10390046001831680130004799800105920022007c2c9000100260458003025e002402d80010cc602dc00384050022003c23690ac8023091c2949315083d003e0009157000e1014004812f001e0044212842d002a09ac0094015800e0e2c0de8e5918aa0a4c72640118002455c0038405025e002402d891b0216045c009826b037a0042009c00300b6246c6178cab1b8635a413780228023000c20f8007071600bc72c8c551bf633441378125038100260018007014204bc007846100ce4a340568425083e1a0c00380c1080a14a42d78008801f000c0008663000e026c25b84b50141000600080190022003c4bc4011801e001c00892bb11b5004600392bb0059003e00785a3000e004461188d48023001c016400f80020064311400993ce2b740278a628003000404580030002018c324809d228a02dc23e909509360024330804701be0174007803b00de10b427f804a801f000405b8035002202f4015841e8013198433c903308d20322000c0130002001c202805d001219f40078015250a37e4161808e802b00ac0358c39004e107a005c003001605ca004c01700c6001c1c583cd0712004c000801500ba02dc33e867b0156033c2ab855d00a6007c010800902aa3ed4100402180c6005400383890716000433e80cf016e02ac2ab855d00a619ec33b8017079a0b74202805d04b2012414e83370041014e1e6823906060a440be833305c10126001806300ba0a8c3f38f6b182601aa00bc00707160e241aa80490026146c0008015080a050c97a830104b2005c0c3841f017a021c33e8070802f000402e80170cf61f9a024c05f0001004e000867d01590006001800700ba000400980eb00ea0424063835d02364c9c0b0805880732f2451140138002001c20280bd083e004c015ca230db6005c02491dc8027017400980150ff6001c03192850fce0e2c84d8301053208dc8a980f905bd004e000846301250006000812f00550006015805d00263fb4342800080270054015903300ba004a015c06300ba014c01c802b000e10146bc80650061014e02e805b082a000c08d80c6802b01742d4866100d20054029842b007603fa034c0030cc216a402e929f0c3a046c20d4015800602dc2fd85fd0966)) (q (ReplayFast.packedGroup 4 0x4aec003800112e618dc36187d50dce000c4a0400786ba001a001c3150005000600089768007000c45880010006002445d88c1006610141768bb2801302dc000809d0d9e02aa003c00101d9001617691d48003000405b866300120014974908f08fa003c0888117001607b4021803b16de1174213801d000e0152005c00302021a0c06b4007809a038a002c0010592000c00384050012146c0008663016e00140778119002603a40058355001a01dc05092ff002a02f413c84b3083e11ec01b81d300fe2cdc6538c99024e136427b803c801b00040048011000e002c1c483e30716001408c8013001a005c10080190fce0acc18080fb12d1006615b8000802f426c15b87e6801b000c0748007001a1012005c0030002001408c8011000e004c07484050012002c00b800d804600346568ca9181602f4149401780020adc942400d883e00e44cf400b800600240038405000200440028119002603a40058117014211ac9949055017a0c4c58c801b056e099c0a2400b8006001c005800d0141004e0018001000a045c0888663000e101400b801304d606f4062905521f6014432a8d8d0d060adc0a48e691bfe335c2e88dd88027000c00b835d03da00040028111023200440038405001207ac357931b244a0804009800326fa05b401492de802f) (ReplayFast.packedGroup 0 0x1f8009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27496 : (runProg 6 (evenMask 217) (s27496,get4 s27496 0) p27496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h88 h96 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4146 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R (R Z5329 u84 84) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6692 u58 58),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z7520,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z161,Z4755,Z161,Z161⟩,⟨Z1091,(R (R (R Z5541 u63 63) u96 96) u127 127),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6862 u64 64) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u88 Z2879 88),(R (R Z7745 u58 58) u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4991 u96 96),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1347,(R (R Z5859 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2219,(R (R Z7173 u16 16) u80 80),Z2219,Z2219⟩,Z3393⟩,⟨⟨Z539,Z5161,Z539,Z539⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z6330 u16 16) u80 80),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2412 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4258 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5369 u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),(R Z6771 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7556 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4812 u63 63) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1140,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1140,Z1140⟩,⟨(R Z1971 u104 104),(R (R Z6933 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7774 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z357,Z5047,Z357,Z357⟩,⟨Z1369,(R Z6000 u104 104),Z1369,Z1369⟩,⟨(R u42 Z2246 42),(R Z7240 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3463⟩,⟨⟨Z560,Z5208,Z560,Z560⟩,⟨(R u93 Z1487 93),Z6368,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4386,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5414 u63 63) u84 84) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,Z6800,Z1825,Z1825⟩,⟨Z2763,Z7692,Z2763,Z2763⟩⟩,⟨⟨Z269,(R (R Z4900 u63 63) u127 127),Z269,Z269⟩,⟨Z1192,Z5675,Z1192,Z1192⟩,⟨Z2042,Z6952,Z2042,Z2042⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7805 u58 58) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z455,(R (R Z5077 u84 84) u96 96),Z455,Z455⟩,⟨Z1400,Z6068,Z1400,Z1400⟩,⟨Z2286,(R (R Z7300 u16 16) u80 80),Z2286,Z2286⟩,Z3540⟩,⟨⟨(R Z588 u16 16),(R Z5247 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),(R Z6524 u58 58),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4588 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5476,Z992,Z992⟩,⟨Z1848,Z6841,Z1848,Z1848⟩,⟨(R u103 Z2819 103),(R Z7720 u58 58),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z293,(R Z4947 u84 84),Z293,Z293⟩,⟨(R u93 Z1287 93),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),(R Z7006 u58 58),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3321⟩,⟨⟨(R Z507 u106 106),(R Z5116 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1419,(R (R Z6234 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3617⟩,⟨⟨Z615,Z5279,Z615,Z615⟩,⟨(R u29 Z1567 29),(R Z6598 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z722,(R Z5347 u84 84),Z722,Z722⟩,⟨(R u42 Z1723 42),(R Z6712 u64 64),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2616 113),Z7525,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z166,Z4769,Z166,Z166⟩,⟨Z1114,Z5554,Z1114,Z1114⟩,⟨Z1930,Z6869,Z1930,Z1930⟩,⟨Z2893,Z7749,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z335 103),(R Z5006 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1352,Z5960,Z1352,Z1352⟩,⟨Z2224,(R (R Z7192 u16 16) u80 80),Z2224,Z2224⟩,Z3422⟩,⟨⟨Z544,(R (R Z5182 u63 63) u127 127),Z544,Z544⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z6340 u16 16) u58 58) u80 80),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2435,(R (R Z7434 u16 16) u80 80),Z2435,Z2435⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4274 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),(R (R Z6783 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7587 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4838 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5638,Z1167,Z1167⟩,⟨(R Z1976 u104 104),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7779 u58 58),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z380,Z5058,Z380,Z380⟩,⟨Z1382,Z6016,Z1382,Z1382⟩,⟨(R u60 Z2252 60),Z7251,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3495⟩,⟨⟨Z564,Z5218,Z564,Z564⟩,⟨(R u93 Z1491 93),Z6412,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3794⟩⟩,⟨⟨⟨Z87,Z4434,Z87,Z87⟩,⟨Z953,(R Z5432 u96 96),Z953,Z953⟩,⟨Z1829,Z6811,Z1829,Z1829⟩,⟨Z2776,(R Z7697 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z277,Z4911,Z277,Z277⟩,⟨(R u88 Z1231 88),(R (R Z5701 u63 63) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2046,Z6957,Z2046,Z2046⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7818,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z471,(R Z5084 u84 84),Z471,Z471⟩,⟨Z1407,(R Z6092 u58 58),Z1407,Z1407⟩,⟨(R Z2293 u124 124),(R (R Z7305 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3574⟩,⟨⟨Z594,(R (R Z5257 u63 63) u127 127),Z594,Z594⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6544,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2523 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4691 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R (R Z5502 u63 63) u127 127),Z999,Z999⟩,⟨Z1858,(R Z6847 u64 64),Z1858,Z1858⟩,⟨Z2841,(R Z7727 u58 58),Z2841,Z2841⟩⟩,⟨⟨Z297,(R (R Z4965 u63 63) u127 127),Z297,Z297⟩,⟨Z1309,Z5757,Z1309,Z1309⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z7017,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R Z511 u106 106),(R Z5127 u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1423 60),(R (R Z6300 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5298,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6620 u58 58) u104 104),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2576 49),Z7490,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R Z5353 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z6725,Z1754,Z1754⟩,⟨(R u60 Z2637 60),Z7533,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z178,(R Z4784 u84 84),Z178,Z178⟩,⟨(R u88 Z1122 88),Z5577,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1943,(R Z6881 u58 58),Z1943,Z1943⟩,⟨(R u113 Z2933 113),(R Z7760 u58 58),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z342 103),Z5015,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z5974,Z1356,Z1356⟩,⟨Z2237,(R (R Z7196 u16 16) u80 80),Z2237,Z2237⟩,Z3434⟩,⟨⟨Z548,(R Z5194 u84 84),Z548,Z548⟩,⟨(R u29 Z1471 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7438 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,(R Z5385 u84 84),Z906,Z906⟩,⟨Z1815,(R (R Z6787 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z7616,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R (R (R Z4858 u63 63) u96 96) u127 127),Z244,Z244⟩,⟨(R u88 Z1175 88),(R Z5653 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2022 103),(R (R Z6942 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3060 60),(R Z7786 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5064,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1388,(R Z6028 u64 64),Z1388,Z1388⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7278,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3505⟩,⟨⟨Z569,Z5226,Z569,Z569⟩,⟨(R u93 Z1495 93),Z6436,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4511 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z5448,Z960,Z960⟩,⟨Z1833,Z6829,Z1833,Z1833⟩,⟨(R Z2784 u126 126),(R Z7707 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z285,Z4931,Z285,Z285⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),(R Z5712 u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨Z2050,Z6985,Z2050,Z2050⟩,⟨(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R (R Z7831 u58 58) u64 64),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z480,Z5097,Z480,Z480⟩,⟨Z1411,Z6132,Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z7318,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3591⟩,⟨⟨Z601,(R Z5263 u96 96),Z601,Z601⟩,⟨(R u93 Z1534 93),(R Z6560 u58 58),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1009,(R Z5521 u96 96),Z1009,Z1009⟩,⟨(R Z1865 u104 104),Z6851,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7733 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z302,Z4974,Z302,Z302⟩,⟨(R Z1330 u58 58),Z5779,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2197,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2197,Z2197⟩,Z3357⟩,⟨⟨Z518,(R Z5138 u96 96),Z518,Z518⟩,⟨Z1427,(R (R Z6314 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u109 Z2359 109),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5306 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6644 u58 58),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z7495,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4250 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R (R Z5363 u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1762 u106 106),Z6755,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2648 60),Z7548,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4790 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1133 88),Z5593,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1957,(R (R Z6917 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7769 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z5028 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z5986,Z1360,Z1360⟩,⟨Z2241,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3456⟩,⟨⟨Z555,(R Z5199 u84 84),Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),Z6352,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4326 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R Z5404 u84 84),Z927,Z927⟩,⟨Z1821,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1821,Z1821⟩,⟨(R u62 Z2749 62),(R Z7630 u58 58),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z261,(R (R Z4867 u63 63) u127 127),Z261,Z261⟩,⟨(R u88 Z1181 88),Z5663,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6946,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z7800 u58 58) u104 104),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z429,(R Z5073 u84 84),Z429,Z429⟩,⟨Z1393,(R (R Z6044 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u60 Z2261 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3512⟩,⟨⟨Z580,Z5238,Z580,Z580⟩,⟨(R u29 Z1501 29),(R Z6504 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4551 u63 63) u96 96) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z985 u84 84),(R Z5459 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1837,Z6834,Z1837,Z1837⟩,⟨(R (R Z2808 u39 39) u63 63),Z7712,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z289,(R Z4940 u84 84),Z289,Z289⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u96 96),(R Z5720 u96 96),(R (R u88 (R Z1253 u84 84) 88) u96 96),(R (R u88 (R Z1253 u84 84) 88) u96 96)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6991 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z3317,(R Z7840 u58 58),Z3317,Z3317⟩⟩,⟨⟨Z496,(R Z5104 u96 96),Z496,Z496⟩,⟨Z1415,(R (R Z6174 u16 16) u80 80),Z1415,Z1415⟩,⟨(R u109 Z2315 109),Z7383,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨Z611,Z5271,Z611,Z611⟩,⟨(R u29 Z1555 29),Z6576,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3879⟩⟩,⟨⟨⟨Z150,Z4747,Z150,Z150⟩,⟨(R u93 Z1076 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u104 104),(R Z6857 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2871,(R Z7740 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z323 u39 39),(R Z4980 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z5807,Z1341,Z1341⟩,⟨Z2209,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2209,Z2209⟩,Z3378⟩,⟨⟨Z533,(R (R (R Z5147 u63 63) u96 96) u127 127),Z533,Z533⟩,⟨(R u60 Z1431 60),(R (R Z6322 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2386 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3647⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5318 u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6670 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z7513,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4152,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),(R Z5335 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6702 u58 58),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7521 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z163,(R Z4757 u96 96),Z163,Z163⟩,⟨Z1095,Z5542,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6863,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u88 Z2881 88),(R Z7746 u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z331,Z4997,Z331,Z331⟩,⟨Z1348,(R (R Z5865 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2220,(R Z7180 u104 104),Z2220,Z2220⟩,Z3395⟩,⟨⟨Z541,(R (R Z5164 u63 63) u127 127),Z541,Z541⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z6332 u16 16) u80 80),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4262 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5372 u63 63) u84 84) u96 96) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R (R Z6779 u16 16) u80 80),Z1789,Z1789⟩,⟨(R Z2677 u84 84),(R Z7566 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4815 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1146,(R (R Z5616 u63 63) u127 127),Z1146,Z1146⟩,⟨(R Z1972 u104 104),(R (R Z6935 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2999,(R (R Z7775 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z360,(R (R Z5050 u63 63) u127 127),Z360,Z360⟩,⟨Z1374,Z6006,Z1374,Z1374⟩,⟨Z2247,(R Z7245 u58 58),Z2247,Z2247⟩,Z3488⟩,⟨⟨Z561,(R Z5211 u96 96),Z561,Z561⟩,⟨(R u93 Z1488 93),Z6378,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4418 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R Z5420 u96 96),Z934,Z934⟩,⟨Z1826,(R Z6803 u58 58),Z1826,Z1826⟩,⟨Z2764,(R Z7694 u58 58),Z2764,Z2764⟩⟩,⟨⟨Z270,(R Z4905 u84 84),Z270,Z270⟩,⟨Z1193,(R (R Z5679 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2043,Z6953,Z2043,Z2043⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7806 u104 104),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,(R Z5078 u84 84),Z459,Z459⟩,⟨Z1401,(R Z6072 u104 104),Z1401,Z1401⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7301 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3566⟩,⟨⟨(R Z590 u16 16),Z5249,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1506 29),(R Z6532 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4608,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R (R Z5480 u63 63) u127 127),Z993,Z993⟩,⟨Z1852,Z6842,Z1852,Z1852⟩,⟨(R u103 Z2823 103),Z7721,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z294,(R (R (R Z4951 u63 63) u84 84) u127 127),Z294,Z294⟩,⟨(R u93 Z1292 93),(R Z5743 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2151 42),(R Z7009 u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3327⟩,⟨⟨(R Z508 u106 106),Z5117,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1420 60),(R (R Z6236 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3618⟩,⟨⟨(R Z616 u80 80),Z5280,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6604 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4186 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R Z5348 u84 84),Z724,Z724⟩,⟨Z1735,(R (R Z6716 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z167,(R Z4773 u96 96),Z167,Z167⟩,⟨(R Z1116 u24 24),(R (R Z5558 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1936,(R Z6871 u58 58),Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R Z7753 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z5007 u96 96),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,Z5968,Z1353,Z1353⟩,⟨Z2225,(R (R Z7193 u16 16) u80 80),Z2225,Z2225⟩,Z3424⟩,⟨⟨Z545,Z5183,Z545,Z545⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z6341 u16 16) u80 80),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7435 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4275 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5378 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,(R Z7594 u58 58),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4848 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),(R (R Z5642 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z6939 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7781 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u88 Z382 88),Z5059,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1383,(R Z6020 u58 58),Z1383,Z1383⟩,⟨(R u42 Z2253 42),(R Z7257 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3498⟩,⟨⟨Z565,(R (R Z5221 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1492 93),Z6426,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4466 u63 63) u127 127),Z88,Z88⟩,⟨Z957,Z5438,Z957,Z957⟩,⟨Z1830,Z6812,Z1830,Z1830⟩,⟨(R Z2781 u126 126),Z7703,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z281,(R (R Z4920 u63 63) u127 127),Z281,Z281⟩,⟨(R u88 Z1237 88),(R (R Z5704 u63 63) u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2047,(R Z6958 u64 64),Z2047,Z2047⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7820 u58 58),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1408,Z6096,Z1408,Z1408⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3575⟩,⟨⟨Z595,(R Z5258 u96 96),Z595,Z595⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6548,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2525 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4692 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R Z5510 u96 96),Z1003,Z1003⟩,⟨Z1859,(R Z6848 u104 104),Z1859,Z1859⟩,⟨Z2843,(R Z7730 u58 58),Z2843,Z2843⟩⟩,⟨⟨Z298,(R Z4968 u96 96),Z298,Z298⟩,⟨Z1315,Z5774,Z1315,Z1315⟩,⟨Z2189,(R (R Z7068 u16 16) u80 80),Z2189,Z2189⟩,Z3339⟩,⟨⟨Z512,Z5129,Z512,Z512⟩,⟨Z1424,(R (R Z6308 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3633⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5299,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6624 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2578 49),Z7491,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R Z5354 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1759 u106 106),(R (R Z6733 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u60 Z2645 60),(R Z7536 u58 58),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z180,(R Z4786 u84 84),Z180,Z180⟩,⟨(R u88 Z1124 88),(R (R Z5580 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1945 u46 46),(R Z6883 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2934 113),(R Z7763 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z343,Z5016,Z343,Z343⟩,⟨Z1357,Z5976,Z1357,Z1357⟩,⟨Z2238,(R (R Z7197 u16 16) u80 80),Z2238,Z2238⟩,Z3452⟩,⟨⟨Z550,(R Z5196 u84 84),Z550,Z550⟩,⟨(R u29 Z1473 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2467,(R (R Z7439 u16 16) u80 80),Z2467,Z2467⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4314,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R Z5386 u84 84),Z907,Z907⟩,⟨Z1818,(R (R Z6788 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2731,(R Z7617 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z247,Z4859,Z247,Z247⟩,⟨(R u88 Z1177 88),(R Z5654 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z6943 u16 16) u58 58) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u60 Z3061 60),(R Z7794 u58 58),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z406,Z5068,Z406,Z406⟩,⟨Z1390,Z6032,Z1390,Z1390⟩,⟨(R u42 Z2257 42),(R Z7282 u64 64),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3506⟩,⟨⟨Z573,Z5230,Z573,Z573⟩,⟨(R u93 Z1497 93),(R Z6440 u58 58),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4514 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,(R (R Z5453 u63 63) u127 127),Z962,Z962⟩,⟨Z1834,(R Z6831 u104 104),Z1834,Z1834⟩,⟨(R Z2785 u126 126),(R (R Z7709 u58 58) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z286,(R (R Z4936 u63 63) u127 127),Z286,Z286⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z5713 u96 96),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R Z2052 u39 39),Z6986,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z7832 u64 64),(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩⟩,⟨⟨Z486,Z5098,Z486,Z486⟩,⟨Z1412,Z6148,Z1412,Z1412⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z7345 u104 104),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z605,(R Z5264 u96 96),Z605,Z605⟩,⟨(R (R Z1552 u96 96) u126 126),Z6564,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u49 Z2532 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4735 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u24 24),Z5523,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1866 u104 104),(R Z6853 u58 58),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2867,Z7735,Z2867,Z2867⟩⟩,⟨⟨Z308,Z4975,Z308,Z308⟩,⟨(R Z1333 u58 58),(R (R Z5782 u63 63) u127 127),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2198,(R (R Z7076 u16 16) u80 80),Z2198,Z2198⟩,Z3359⟩,⟨⟨Z519,(R Z5139 u96 96),Z519,Z519⟩,⟨(R u60 Z1428 60),(R (R Z6316 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2364 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5309 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6656,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),(R Z7498 u58 58),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4251 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),(R (R Z5364 u84 84) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1763 u106 106),(R Z6756 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,(R Z7549 u58 58),Z2651,Z2651⟩⟩,⟨⟨Z189,(R Z4793 u84 84),Z189,Z189⟩,⟨(R u88 Z1134 88),(R (R Z5597 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1967,Z6918,Z1967,Z1967⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7770 u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z347,Z5042,Z347,Z347⟩,⟨Z1362,Z5988,Z1362,Z1362⟩,⟨Z2242,Z7205,Z2242,Z2242⟩,Z3458⟩,⟨⟨Z556,(R Z5203 u84 84),Z556,Z556⟩,⟨(R u93 Z1484 93),Z6358,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7444 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5407 u63 63) u84 84) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1822,Z6793,Z1822,Z1822⟩,⟨Z2750,(R Z7632 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z262,(R (R Z4875 u63 63) u127 127),Z262,Z262⟩,⟨(R u88 Z1183 88),Z5667,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6948,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u60 (R Z3076 u58 58) 60),(R Z7801 u104 104),(R u60 (R Z3076 u58 58) 60),(R u60 (R Z3076 u58 58) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5074 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z6052,Z1394,Z1394⟩,⟨Z2273,(R (R Z7297 u16 16) u80 80),Z2273,Z2273⟩,Z3527⟩,⟨⟨Z581,Z5242,Z581,Z581⟩,⟨(R u29 Z1502 29),Z6508,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4552 u63 63) u96 96) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z986 u84 84),(R Z5460 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z6837,Z1838,Z1838⟩,⟨(R Z2809 u63 63),(R Z7715 u58 58),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z290,(R (R Z4941 u84 84) u96 96),Z290,Z290⟩,⟨(R u29 Z1255 29),(R Z5721 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3318,(R (R Z7841 u58 58) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z497,Z5106,Z497,Z497⟩,⟨Z1416,(R (R Z6176 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z7387 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3614⟩,⟨⟨(R Z612 u80 80),Z5272,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),Z6580,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3881⟩⟩,⟨⟨⟨Z158,(R (R Z4750 u63 63) u127 127),Z158,Z158⟩,⟨(R u93 Z1077 93),(R Z5532 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z6858 u104 104),Z1871,Z1871⟩,⟨(R u88 Z2873 88),(R Z7741 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z325 u39 39),Z4981,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1342,(R (R Z5810 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2211,Z7088,Z2211,Z2211⟩,Z3382⟩,⟨⟨Z534,Z5153,Z534,Z534⟩,⟨(R u60 Z1432 60),(R (R Z6324 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2395 45),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩,⟨⟨(R Z696 u46 46),(R Z5321 u84 84),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z7515,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4154,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z720 u80 80),(R (R Z5341 u84 84) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6704 u58 58),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z7522,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z164,(R (R Z4767 u63 63) u127 127),Z164,Z164⟩,⟨Z1102,Z5545,Z1102,Z1102⟩,⟨Z1924,Z6864,Z1924,Z1924⟩,⟨(R u88 Z2884 88),(R (R Z7747 u64 64) u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z5001 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1349,Z5874,Z1349,Z1349⟩,⟨Z2222,(R (R Z7188 u16 16) u80 80),Z2222,Z2222⟩,Z3408⟩,⟨⟨Z542,Z5178,Z542,Z542⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z6336 u16 16) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4266 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z6780 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7582,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z194,(R (R Z4825 u63 63) u127 127),Z194,Z194⟩,⟨Z1148,Z5620,Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R (R Z6936 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z3009 60),Z7776,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z366,(R (R Z5053 u63 63) u127 127),Z366,Z366⟩,⟨Z1378,Z6008,Z1378,Z1378⟩,⟨(R u60 Z2248 60),Z7248,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3489⟩,⟨⟨Z562,Z5213,Z562,Z562⟩,⟨(R u93 Z1489 93),(R Z6392 u58 58),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,Z5426,Z936,Z936⟩,⟨Z1827,(R Z6805 u64 64),Z1827,Z1827⟩,⟨Z2772,Z7695,Z2772,Z2772⟩⟩,⟨⟨Z275,Z4909,Z275,Z275⟩,⟨Z1200,Z5693,Z1200,Z1200⟩,⟨Z2044,Z6954,Z2044,Z2044⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7807 u64 64) u104 104),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z460,(R Z5079 u84 84),Z460,Z460⟩,⟨Z1403,Z6080,Z1403,Z1403⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7302 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3570⟩,⟨⟨(R Z591 u16 16),Z5252,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6536,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2521 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4620 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,(R (R Z5498 u63 63) u127 127),Z997,Z997⟩,⟨Z1853,Z6843,Z1853,Z1853⟩,⟨(R Z2835 u127 127),(R Z7722 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z295,Z4952,Z295,Z295⟩,⟨(R u93 Z1299 93),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z7010 u104 104),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3333⟩,⟨⟨(R Z509 u106 106),Z5118,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1421,Z6237,Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3619⟩,⟨⟨(R Z617 u80 80),Z5281,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6608 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4187 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),(R (R (R Z5351 u63 63) u84 84) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1750,Z6720,Z1750,Z1750⟩,⟨Z2628,Z7527,Z2628,Z2628⟩⟩,⟨⟨Z172,Z4775,Z172,Z172⟩,⟨(R Z1117 u24 24),Z5572,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1937,(R Z6873 u64 64),Z1937,Z1937⟩,⟨(R u113 Z2927 113),(R Z7756 u58 58),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,(R Z5008 u96 96),Z340,Z340⟩,⟨Z1354,(R (R Z5970 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2235,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2235,Z2235⟩,Z3427⟩,⟨⟨Z546,(R (R Z5186 u63 63) u127 127),Z546,Z546⟩,⟨(R u29 Z1468 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,(R (R (R Z5381 u63 63) u84 84) u127 127),Z894,Z894⟩,⟨(R u103 Z1809 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),Z7603,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4850 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),(R (R Z5646 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3049 u124 124),Z7782,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u88 Z385 88),Z5060,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1384,Z6024,Z1384,Z1384⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7266 u104 104),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3500⟩,⟨⟨Z567,(R Z5224 u96 96),Z567,Z567⟩,⟨(R u93 Z1493 93),Z6428,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4470 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z958,(R (R Z5442 u63 63) u127 127),Z958,Z958⟩,⟨Z1831,(R Z6815 u58 58),Z1831,Z1831⟩,⟨(R Z2782 u126 126),(R Z7705 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z282,Z4923,Z282,Z282⟩,⟨(R u88 Z1243 88),(R Z5708 u96 96),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2048,Z6982,Z2048,Z2048⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7822 u64 64),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z5091 u96 96),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1409,Z6120,Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z7309,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3578⟩,⟨⟨Z599,(R Z5259 u96 96),Z599,Z599⟩,⟨(R u93 Z1531 93),Z6552,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4707 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,Z5516,Z1004,Z1004⟩,⟨Z1860,Z6849,Z1860,Z1860⟩,⟨Z2846,(R (R Z7731 u58 58) u64 64),Z2846,Z2846⟩⟩,⟨⟨Z299,Z4970,Z299,Z299⟩,⟨Z1321,Z5775,Z1321,Z1321⟩,⟨Z2191,(R (R Z7069 u16 16) u80 80),Z2191,Z2191⟩,Z3351⟩,⟨⟨Z513,Z5133,Z513,Z513⟩,⟨Z1425,(R (R Z6310 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2328 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5302 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6626 u64 64) u104 104),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z7492,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4213,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z767,(R Z5358 u84 84),Z767,Z767⟩,⟨(R Z1760 u106 106),(R (R Z6749 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2646 60),Z7537,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z182,(R (R Z4788 u84 84) u96 96),Z182,Z182⟩,⟨(R u88 Z1125 88),(R Z5587 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1948 u46 46),(R (R Z6886 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2942,(R Z7766 u58 58),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z5020 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨Z2239,(R (R (R Z7199 u16 16) u58 58) u80 80),Z2239,Z2239⟩,Z3454⟩,⟨⟨Z551,(R (R Z5197 u84 84) u96 96),Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2473,(R (R (R Z7441 u16 16) u58 58) u80 80),Z2473,Z2473⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R (R (R Z5389 u63 63) u84 84) u127 127),Z908,Z908⟩,⟨Z1819,(R (R (R Z6790 u16 16) u58 58) u80 80),Z1819,Z1819⟩,⟨Z2734,(R Z7620 u58 58),Z2734,Z2734⟩⟩,⟨⟨Z255,Z4862,Z255,Z255⟩,⟨(R u88 Z1179 88),(R Z5658 u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6944 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u60 Z3062 60),(R Z7797 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u1 Z408 1),Z5069,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,Z6036,Z1391,Z1391⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z7293 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3508⟩,⟨⟨Z574,Z5231,Z574,Z574⟩,⟨(R u93 Z1498 93),(R Z6448 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4518 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z983 u84 84),(R Z5455 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1835,Z6832,Z1835,Z1835⟩,⟨(R Z2786 u126 126),(R Z7710 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z287,(R Z4938 u84 84),Z287,Z287⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R (R Z5716 u63 63) u96 96) u127 127),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R Z2053 u39 39),Z6987,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z7834 u58 58),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z488,(R (R Z5101 u63 63) u127 127),Z488,Z488⟩,⟨Z1413,Z6152,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z7372 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩,⟨⟨Z606,(R (R (R Z5267 u63 63) u96 96) u127 127),Z606,Z606⟩,⟨Z1553,(R Z6568 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3877⟩⟩,⟨⟨⟨Z139,Z4738,Z139,Z139⟩,⟨(R u29 Z1044 29),Z5526,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),(R Z6855 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2868,Z7736,Z2868,Z2868⟩⟩,⟨⟨Z314,(R (R Z4978 u63 63) u127 127),Z314,Z314⟩,⟨Z1335,Z5802,Z1335,Z1335⟩,⟨Z2199,(R (R Z7077 u16 16) u80 80),Z2199,Z2199⟩,Z3373⟩,⟨⟨Z522,(R Z5143 u96 96),Z522,Z522⟩,⟨(R u60 Z1429 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3644⟩,⟨⟨Z671,(R Z5315 u84 84),Z671,Z671⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6660,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z7500 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4252 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),(R (R Z5367 u84 84) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,Z6758,Z1765,Z1765⟩,⟨Z2660,Z7550,Z2660,Z2660⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4798 u63 63) u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1135 88),(R Z5599 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1968,(R Z6924 u104 104),Z1968,Z1968⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7771 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z353,Z5043,Z353,Z353⟩,⟨Z1365,Z5992,Z1365,Z1365⟩,⟨(R u42 Z2243 42),Z7208,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3460⟩,⟨⟨Z557,(R Z5204 u84 84),Z557,Z557⟩,⟨(R u93 Z1485 93),Z6360,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z931 u84 84),(R Z5408 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1823,Z6795,Z1823,Z1823⟩,⟨(R u62 Z2754 62),(R Z7689 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z263,Z4889,Z263,Z263⟩,⟨(R u88 Z1184 88),(R (R Z5671 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2029 103),Z6949,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7802 u64 64) u104 104),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5075 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z6060,Z1395,Z1395⟩,⟨Z2275,(R (R Z7298 u16 16) u80 80),Z2275,Z2275⟩,Z3531⟩,⟨⟨Z585,Z5243,Z585,Z585⟩,⟨(R u29 Z1503 29),Z6510,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4567,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z988,(R (R (R Z5463 u63 63) u96 96) u127 127),Z988,Z988⟩,⟨Z1846,(R Z6838 u64 64),Z1846,Z1846⟩,⟨(R Z2810 u39 39),(R Z7717 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z291,(R Z4942 u84 84),Z291,Z291⟩,⟨(R u93 Z1281 93),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z6998 u58 58),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3319,(R Z7849 u58 58),Z3319,Z3319⟩⟩,⟨⟨Z499,Z5110,Z499,Z499⟩,⟨(R u60 Z1417 60),Z6208,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),(R Z7395 u58 58),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3615⟩,⟨⟨(R Z613 u80 80),Z5273,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),Z6584,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3980⟩⟩,⟨⟨⟨Z159,Z4751,Z159,Z159⟩,⟨(R u93 Z1082 93),(R Z5533 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6860 u58 58) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u88 Z2875 88),(R Z7742 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z328,Z4985,Z328,Z328⟩,⟨Z1344,(R (R Z5813 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2212,(R Z7134 u58 58),Z2212,Z2212⟩,Z3384⟩,⟨⟨Z536,(R (R Z5156 u63 63) u127 127),Z536,Z536⟩,⟨(R u60 Z1433 60),(R (R Z6326 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2409 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651⟩,⟨⟨Z714,(R Z5322 u84 84),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z7516,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4156,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),(R Z5343 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,(R (R Z6708 u58 58) u64 64),Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z7524,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z165,(R Z4768 u84 84),Z165,Z165⟩,⟨Z1113,(R (R Z5550 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1925,(R Z6868 u64 64),Z1925,Z1925⟩,⟨(R Z2887 u104 104),Z7748,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z334,(R Z5003 u96 96),Z334,Z334⟩,⟨Z1351,Z5956,Z1351,Z1351⟩,⟨Z2223,(R (R Z7191 u16 16) u80 80),Z2223,Z2223⟩,Z3413⟩,⟨⟨Z543,Z5179,Z543,Z543⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z6338 u16 16) u58 58) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4270 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z6782 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7586,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4837 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z5624 u63 63) u127 127),Z1161,Z1161⟩,⟨(R Z1974 u104 104),(R (R Z6937 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7777,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5057 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1380,Z6012,Z1380,Z1380⟩,⟨Z2249,(R Z7249 u104 104),Z2249,Z2249⟩,Z3491⟩,⟨⟨Z563,Z5216,Z563,Z563⟩,⟨(R u93 Z1490 93),Z6408,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4426 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R (R Z5430 u63 63) u127 127),Z941,Z941⟩,⟨Z1828,Z6807,Z1828,Z1828⟩,⟨Z2773,(R Z7696 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z276,(R Z4910 u96 96),Z276,Z276⟩,⟨(R u88 Z1230 88),(R (R Z5697 u63 63) u127 127),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2045,Z6955,Z2045,Z2045⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7809 u58 58) u104 104),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u42 Z466 42),(R Z5083 u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1406,Z6084,Z1406,Z1406⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z7304 u16 16) u58 58) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3572⟩,⟨⟨Z593,Z5253,Z593,Z593⟩,⟨(R u29 Z1508 29),(R Z6540 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R (R Z7471 u16 16) u58 58) u80 80),Z2522,Z2522⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4690 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,Z5499,Z998,Z998⟩,⟨Z1854,(R Z6845 u58 58),Z1854,Z1854⟩,⟨Z2840,(R Z7726 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z296,Z4961,Z296,Z296⟩,⟨Z1307,(R (R (R Z5749 u63 63) u96 96) u127 127),Z1307,Z1307⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z7013 u58 58) u104 104),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3335⟩,⟨⟨(R Z510 u106 106),(R (R Z5126 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1422 60),(R (R Z6296 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5284 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R Z6612 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4188 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z5352 u84 84) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1751,Z6722,Z1751,Z1751⟩,⟨(R u60 Z2633 60),Z7532,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z176,(R (R Z4783 u63 63) u127 127),Z176,Z176⟩,⟨(R Z1119 u24 24),(R (R Z5576 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1940,(R Z6875 u58 58),Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z7758 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z5011 u63 63) u96 96) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,(R (R Z5972 u16 16) u80 80),Z1355,Z1355⟩,⟨Z2236,(R (R Z7195 u16 16) u80 80),Z2236,Z2236⟩,Z3433⟩,⟨⟨Z547,(R (R Z5189 u63 63) u127 127),Z547,Z547⟩,⟨(R u29 Z1469 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7437 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,(R Z5384 u84 84),Z901,Z901⟩,⟨(R u103 Z1810 103),(R (R Z6786 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2694 49),Z7612,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4853 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R (R Z5649 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2021 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7784 u58 58),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z5062 u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1385,(R Z6026 u64 64),Z1385,Z1385⟩,⟨(R u42 Z2255 42),(R (R Z7271 u64 64) u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3503⟩,⟨⟨Z568,Z5225,Z568,Z568⟩,⟨(R u93 Z1494 93),Z6432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4510 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z959,(R Z5443 u96 96),Z959,Z959⟩,⟨Z1832,(R Z6817 u64 64),Z1832,Z1832⟩,⟨Z2783,(R Z7706 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z284,(R Z4926 u96 96),Z284,Z284⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R Z5711 u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z2049,(R Z6984 u104 104),Z2049,Z2049⟩,⟨(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),(R Z7830 u58 58),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u42 Z478 42),Z5093,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1410,Z6128,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z7314,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3589⟩,⟨⟨Z600,(R Z5262 u96 96),Z600,Z600⟩,⟨(R u93 Z1532 93),Z6556,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4708 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z5520 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1864,Z6850,Z1864,Z1864⟩,⟨Z2852,(R Z7732 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4973,Z300,Z300⟩,⟨(R Z1329 u58 58),(R (R Z5778 u63 63) u127 127),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2194,(R (R Z7073 u16 16) u80 80),Z2194,Z2194⟩,Z3352⟩,⟨⟨Z516,(R (R Z5137 u63 63) u127 127),Z516,Z516⟩,⟨(R u60 Z1426 60),(R (R Z6312 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5303,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6632,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),Z7494,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4215,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,Z6754,Z1761,Z1761⟩,⟨Z2647,Z7546,Z2647,Z2647⟩⟩,⟨⟨Z185,(R Z4789 u84 84),Z185,Z185⟩,⟨(R u88 Z1132 88),Z5592,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1956,Z6903,Z1956,Z1956⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7767 u58 58) u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z5023,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z5980,Z1359,Z1359⟩,⟨Z2240,(R (R Z7200 u16 16) u80 80),Z2240,Z2240⟩,Z3455⟩,⟨⟨Z554,(R Z5198 u84 84),Z554,Z554⟩,⟨(R u29 Z1477 29),Z6350,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u104 104),(R (R Z7442 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5403 u84 84),Z926,Z926⟩,⟨Z1820,(R (R Z6791 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u62 Z2748 62),(R Z7622 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z256,Z4863,Z256,Z256⟩,⟨(R u88 Z1180 88),(R (R (R Z5662 u63 63) u96 96) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z3072 60),(R Z7798 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5072 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R (R Z6041 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u60 Z2259 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3510⟩,⟨⟨Z579,(R (R Z5234 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1499 93),Z6496,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4550 u63 63) u96 96) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u84 84),(R Z5458 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1836,Z6833,Z1836,Z1836⟩,⟨Z2787,(R (R Z7711 u64 64) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z288,(R Z4939 u84 84),Z288,Z288⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u96 96),(R Z5719 u96 96),(R (R u88 (R Z1252 u84 84) 88) u96 96),(R (R u88 (R Z1252 u84 84) 88) u96 96)⟩,⟨(R Z2055 u39 39),(R Z6989 u58 58),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z7836 u64 64),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩,⟨⟨Z491,Z5103,Z491,Z491⟩,⟨Z1414,(R Z6168 u64 64),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z7376 u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3595⟩,⟨⟨Z607,Z5268,Z607,Z607⟩,⟨(R u29 Z1554 29),(R Z6572 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4745,Z141,Z141⟩,⟨(R u93 Z1070 93),Z5527,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u104 104),(R Z6856 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u88 Z2870 88),(R Z7738 u58 58),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z322 u39 39),Z4979,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1337,(R (R Z5806 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2207,(R (R Z7080 u16 16) u80 80),Z2207,Z2207⟩,Z3375⟩,⟨⟨Z531,(R Z5144 u96 96),Z531,Z531⟩,⟨Z1430,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1430,Z1430⟩,⟨(R u45 Z2383 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3645⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5316 u84 84) u96 96),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6664 u58 58),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z7512,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4254 u84 84),Z35,Z35⟩,⟨Z776,(R (R Z5368 u84 84) u96 96),Z776,Z776⟩,⟨(R Z1787 u39 39),(R (R Z6764 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2675 u124 124),(R Z7554 u58 58),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4802 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1137 88),(R Z5603 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1969,(R (R Z6932 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7773 u58 58) u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z354,(R (R Z5046 u63 63) u127 127),Z354,Z354⟩,⟨Z1368,Z5996,Z1368,Z1368⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7209,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3462⟩,⟨⟨Z559,(R (R (R Z5207 u63 63) u84 84) u127 127),Z559,Z559⟩,⟨(R u93 Z1486 93),Z6366,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7446 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4366 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5411 u63 63) u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,Z6799,Z1824,Z1824⟩,⟨Z2757,Z7691,Z2757,Z2757⟩⟩,⟨⟨Z267,(R (R Z4897 u63 63) u127 127),Z267,Z267⟩,⟨Z1187,Z5674,Z1187,Z1187⟩,⟨Z2041,Z6950,Z2041,Z2041⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7803 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5076 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6064,Z1396,Z1396⟩,⟨Z2277,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2277,Z2277⟩,Z3536⟩,⟨⟨(R Z586 u16 16),(R (R Z5246 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6516,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2517 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4587 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R (R Z5472 u63 63) u127 127),Z991,Z991⟩,⟨Z1847,(R Z6840 u104 104),Z1847,Z1847⟩,⟨(R u103 Z2816 103),Z7718,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z292,(R Z4946 u84 84),Z292,Z292⟩,⟨(R u93 Z1286 93),(R Z5738 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z7001 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3320,(R (R Z7852 u58 58) u64 64),Z3320,Z3320⟩⟩,⟨⟨Z502,(R (R Z5114 u63 63) u127 127),Z502,Z502⟩,⟨Z1418,(R Z6224 u58 58),Z1418,Z1418⟩,⟨(R u109 Z2318 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3616⟩,⟨⟨(R Z614 u80 80),(R (R Z5276 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1565 29),Z6588,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,(R Z4752 u84 84),Z160,Z160⟩,⟨(R u93 Z1083 93),(R Z5537 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z6861 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2877,(R Z7743 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z329,(R (R Z4990 u63 63) u127 127),Z329,Z329⟩,⟨Z1346,(R (R Z5856 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2217,(R Z7170 u58 58),Z2217,Z2217⟩,Z3385⟩,⟨⟨Z538,Z5160,Z538,Z538⟩,⟨Z1442,(R (R Z6328 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7418 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3675⟩,⟨⟨Z715,(R Z5323 u84 84),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6680 u58 58),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7519 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27496 ok27496)
