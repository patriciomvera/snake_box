import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 917588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 7231862345302922264590) (lf 7047028805) (lf 7047028805)) (lf 8389566517)) (node (node (lf 13356032135) (lf 6715425574329711493144) (lf 13356032135) (lf 13356032135)) (node (lf 3557187603) (lf 11007123492) (lf 3557187603) (lf 3557187603)) (node (lf 12544308434414017740820) (lf 134151559610406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195149)) (node (node (lf 783713206178758790) (lf 100066161770526) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953542169) (lf 1130537660042870852) (lf 35737953542169) (lf 35737953542169)) (node (lf 17248821471) (lf 9076870042139403075640) (lf 17248821471) (lf 17248821471)) (lf 3178833)) (node (node (lf 101715094462613) (lf 11677859886) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 8707691939896383438856) (lf 4362592303) (lf 4362592303)) (lf 7584161895) (lf 10939990040))) (node (node (node (lf 1335431) (lf 85767544340496) (lf 1335431) (lf 1335431)) (node (lf 3020251147) (lf 828747552714588168) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 90169885884436) (lf 15772262603) (lf 15772262603)) (lf 135805928259766)) (node (node (lf 900803497552822404) (lf 711654510547943452) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740181) (lf 16846258284) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255833) (lf 135253218738246) (lf 15101255833) (lf 15101255833)) (lf 3522845)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (node (lf 105565532897432) (lf 1130538762373087342) (lf 105565532897432) (lf 105565532897432)) (lf 1892515) (lf 3318163)) (node (node (lf 51129237020685) (lf 12080283700) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926223028284) (lf 78074720927756) (lf 175926223028284) (lf 175926223028284)) (lf 16040943787) (lf 918823944785068062))) (node (node (node (lf 4630683653) (lf 11677319184) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 1130484879725854732) (lf 12684992677) (lf 12684992677)) (node (lf 1062962225558880396) (lf 101165136543766) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14020088513050675347548)) (node (node (lf 81000833945388945089052676) (lf 7527136358968959959068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857885867424645268) (lf 891802890870751259) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 8707610890496253411364) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 810733704834072708) (lf 112157702848552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 82472499068936) (lf 1564843) (lf 1564843)) (lf 15906709733) (lf 3285391)) (node (node (lf 999886538786652302) (lf 105560633098304) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 8560027917512914272268) (lf 1728707) (lf 1728707)) (lf 139104127393965) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 112155421147152) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 1130531059349127182) (lf 16040452267) (lf 16040452267)) (node (lf 5167980561) (lf 8707908120375079010326) (lf 5167980561) (lf 5167980561)) (lf 17248813248)) (node (node (lf 25840603766799) (lf 819741997224230942) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 1130538757541249062) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 8707691956389057855526) (lf 16980386013) (lf 16980386013)) (lf 3440961)) (node (node (lf 118209782210711) (lf 7527091331768779194412) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 134149546344456) (lf 8389107765) (lf 8389107765)) (lf 7449927719) (lf 3539325)) (node (node (lf 810742502000967812) (lf 13690896460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 8559955861018387841038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856946281) (lf 109964249923656)))) (node (node (node (node (lf 548871) (lf 1335408) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 16912449648) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 6789149494732342476814) (lf 13490512069) (lf 13490512069)) (lf 139104664461493)) (node (node (lf 13745036271621) (lf 7084369463003828371480) (lf 13745036271621) (lf 13745036271621)) (node (lf 16308936883) (lf 16845684774) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 130854232637496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457297)) (node (node (lf 1140957193) (lf 9298077834343338311710) (lf 1140957193) (lf 1140957193)) (node (lf 3825639449) (lf 1130534361642156102) (lf 3825639449) (lf 3825639449)) (node (lf 827427) (lf 9076843027138708570180) (lf 827427) (lf 827427)) (lf 3424597)) (node (node (lf 101715094446217) (lf 8265006135112823734324) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 1153022668803866632) (lf 4228243487) (lf 4228243487)) (lf 7047028777) (lf 783715955829489692))) (node (node (node (lf 1597579) (lf 918821190502694928) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 1130512367248523272) (lf 11745452171) (lf 11745452171)) (node (lf 7315497029) (lf 135249863294996) (lf 7315497029) (lf 7315497029)) (lf 7986913385)) (node (node (lf 9597722763) (lf 819740897712603164) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 16846323828) (lf 103916265447573) (lf 103916265447573)) (node (lf 14362935448) (lf 135255500439656) (lf 14362935448) (lf 14362935448)) (lf 3473695)) (node (node (lf 46731190542357) (lf 1135006070465789992) (lf 46731190542357) (lf 46731190542357)) (node (lf 1007677) (lf 76974940848136) (lf 1007677) (lf 1007677)) (lf 1990819) (lf 3514795)) (node (node (lf 846763051944411276) (lf 105565330604086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559295) (lf 8559964867118130970636) (lf 17248559295) (lf 17248559295)) (lf 62129722712109) (lf 10603749406))) (node (node (node (lf 11074084997) (lf 1135006070465789968) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 1130504670935449612) (lf 15906349229) (lf 15906349229)) (node (lf 7449731143) (lf 134150485868566) (lf 7449731143) (lf 7449731143)) (lf 114852565098911132447113276)) (node (node (lf 95118293049477) (lf 918820091528314908) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 1130533259848810532) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 8707691955289546227748) (lf 1663131) (lf 1663131)) (lf 3375413)) (node (node (lf 47830836387863) (lf 138546787287080) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466523) (lf 8707538817509052563464) (lf 1466523) (lf 1466523)) (lf 16443613413) (lf 3408249)) (node (node (lf 303139) (lf 9298167925027583557696) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1153011673955860492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413930401964) (lf 98966985932852))) (node (node (node (lf 2617434119) (lf 138546787287056) (lf 2617434119) (lf 2617434119)) (node (lf 16040583343) (lf 140754333843470) (lf 16040583343) (lf 16040583343)) (node (lf 7584096273) (lf 9076897045045469675542) (lf 7584096273) (lf 7584096273)) (lf 3195139)) (node (node (lf 43433863667727) (lf 10603528222) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 1130512370469748792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 1153049059096592422) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 11543412780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 6789140484234552836104) (lf 12953559221) (lf 12953559221)) (lf 16040927463) (lf 10939432976)) (node (node (lf 8412526040113556504708) (lf 138552156323916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 9076473702282449567758) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1990771) (lf 112163273179212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645106632753168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1130481580922486792) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 8560117990604973473806) (lf 13490512009) (lf 13490512009)) (lf 134706416615604)) (node (node (lf 79791760533807327459983364) (lf 83568521494552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482805) (lf 13154345028) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 108864805060676) (lf 14430134423) (lf 14430134423)) (lf 3293463)) (node (node (lf 3422724115) (lf 86868935426078) (lf 3422724115) (lf 3422724115)) (node (lf 3825541145) (lf 1130537662458789992) (lf 3825541145) (lf 3825541145)) (node (lf 1892581) (lf 1153055660595642472) (lf 1892581) (lf 1892581)) (lf 3408215)) (node (node (lf 828746454143238280) (lf 900818889037381684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 1153029265873731592) (lf 12819292335) (lf 12819292335)) (lf 128108541542600) (lf 89620667334684))) (node (node (node (lf 872488965) (lf 109955994943504) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1071941932593037320) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 8707691946493453205524) (lf 130305886871749) (lf 130305886871749)) (lf 206716105818168)) (node (node (lf 13624270987) (lf 85769423487004) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 16846340214) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 17181818990) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309861)) (node (node (lf 86321931657363) (lf 12214255656) (lf 86321931657363) (lf 86321931657363)) (node (lf 417835) (lf 6789041405042750504968) (lf 417835) (lf 417835)) (lf 7852597349) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 12214452278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 101164465455116) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792233005) (lf 138549404860456))) (node (node (node (lf 13221601413) (lf 1008906378532012048) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1130533258238197772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 7305658333195195957270) (lf 61028197523471) (lf 61028197523471)) (lf 139104664527037)) (node (node (lf 774704907278172292) (lf 85769423847452) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 828753601303609382) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 8560181053094384680996) (lf 6510321693) (lf 6510321693)) (lf 3359031)) (node (node (lf 87421443301523) (lf 138546787516456) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 90169080578056) (lf 2056347) (lf 2056347)) (lf 16443547813) (lf 3539321)) (node (node (lf 1400995) (lf 13422411848) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 9076626823570268815372) (lf 112713432342661) (lf 112713432342661)) (lf 62129856700463) (lf 100066497560630))) (node (node (node (lf 10134560903) (lf 15033171984) (lf 10134560903) (lf 10134560903)) (node (lf 12886327468) (lf 1130504671472320532) (lf 12886327468) (lf 12886327468)) (node (lf 5839167571) (lf 108862657576996) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 81605370723245044590043142) (lf 94568603549726) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1515577) (lf 1071957876786708536) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 8707755016679445807160) (lf 6510338079) (lf 6510338079)) (lf 3260741)) (node (node (lf 31337759301653) (lf 98967723868206) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 6789149491433807593480) (lf 12685058221) (lf 12685058221)) (lf 16577847527) (lf 548880)) (node (node (lf 88859811084653856798556166) (lf 123152819290190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 108861181181966) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662515) (lf 13087146062)))) (node (node (node (node (lf 1335429) (lf 10200743952) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 738675560167014408) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 1153052356020912142) (lf 128106595131529) (lf 128106595131529)) (lf 7986667575)) (node (node (lf 79791760605869320014209028) (lf 711654505716105244) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64324987297813) (lf 16845946950) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430036119) (lf 135253084520516) (lf 14430036119) (lf 14430036119)) (lf 3375389)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703129) (lf 1130534364192292972) (lf 106115288703129) (lf 106115288703129)) (lf 1876131) (lf 3359067)) (node (node (lf 1302683) (lf 9298077846437966217268) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 1153049057083326472) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 10469531676))) (node (node (node (lf 1409392645) (lf 810742494416699408) (lf 1409392645) (lf 1409392645)) (node (lf 11611234469) (lf 140747891343368) (lf 11611234469) (lf 11611234469)) (node (lf 121509793800333) (lf 1153049057888632852) (lf 121509793800333) (lf 121509793800333)) (lf 2072827)) (node (node (lf 24740957921293) (lf 9297969746852769595420) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 1130494776941264932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 6789149506826970382372) (lf 2056413) (lf 2056413)) (lf 3260711)) (node (node (lf 6641530511650192507012) (lf 1135017065582231592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 8559955857719852957704) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 3195245)) (node (node (lf 10551960982613777399830) (lf 138550679928886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 17181016076) (lf 680003) (lf 680003)) (lf 139104127639725) (lf 94568939372588))) (node (node (node (lf 7231862348606289805445) (lf 105560632983568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 828747553117241358) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302198289) (lf 9076626829067826954262) (lf 5302198289) (lf 5302198289)) (lf 9335178535360133824700)) (node (node (lf 918828892453707908) (lf 1134992876326748188) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505339063) (lf 1044926383417786406) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369933) (lf 8707908128071660404772) (lf 8389369933) (lf 8389369933)) (lf 3506491)) (node (node (lf 100615582834823) (lf 810742496564248620) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 108860778528776) (lf 4362575901) (lf 4362575901)) (lf 7047274567) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 112157702864972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 9076842996352382992396) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407344877742) (lf 918839888039215168))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (node (lf 1573038) (lf 10403102742) (lf 1573038) (lf 1573038)) (node (lf 64327135043605) (lf 135250937036836) (lf 64327135043605) (lf 64327135043605)) (lf 3178761)) (node (node (lf 86871016292486) (lf 9297969747952281223198) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362543159) (lf 1130512371275055172) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 8781695115361749106744) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 1261038683667218452) (lf 11677581358) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16980091053) (lf 1153012773199069192) (lf 16980091053) (lf 16980091053)) (lf 16577781927) (lf 810737553325326360)) (node (node (lf 127005875364007) (lf 917582) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 135249460641806) (lf 40136939708425) (lf 40136939708425)) (lf 8389566579) (lf 138549404860500))))) (node (node (node (node (node (lf 90117) (lf 15033720928) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 16912449620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899512329) (lf 7305649321597894688782) (lf 4899512329) (lf 4899512329)) (lf 7852433461)) (node (node (lf 7305658333200028598407) (lf 7084360455804573614104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7717953587) (lf 16845668388) (lf 7717953587) (lf 7717953587)) (node (lf 12544308438262509764628) (lf 135251071254566) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3244301)) (node (node (lf 9346855575561) (lf 105563719991326) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 1130538759554515012) (lf 4362543157) (lf 4362543157)) (node (lf 17248821469) (lf 1153055657374416952) (lf 17248821469) (lf 17248821469)) (lf 3211601)) (node (node (lf 10268893333) (lf 7084369478396991160372) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 8781478916191355863048) (lf 4362592287) (lf 4362592287)) (lf 7584161893) (lf 10201096216))) (node (node (node (lf 1597575) (lf 10469212176) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 1130504670667014152) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 101165002326036) (lf 13758980235) (lf 13758980235)) (lf 135805928128694)) (node (node (lf 109961364447366) (lf 9297870667660967264284) (lf 109961364447366) (lf 109961364447366)) (node (lf 99517816152213) (lf 15973179502) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430052505) (lf 17181491270) (lf 14430052505) (lf 14430052505)) (lf 3359007)) (node (node (lf 46730922074131) (lf 864790088797028392) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532881048) (lf 1130538762775740532) (lf 105565532881048) (lf 105565532881048)) (lf 1990891) (lf 3375457)) (node (node (lf 10478164998020038606868) (lf 1135006070466281524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028280) (lf 6789041407241773760524) (lf 175926223028280) (lf 175926223028280)) (lf 15772246187) (lf 89620801552414))) (node (node (node (lf 4630814725) (lf 918833285130780688) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 10403020812) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472097464460) (lf 127553416003606) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 14020088513050675347516)) (node (node (lf 95118293049483) (lf 864776897878818844) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 891802894427799588) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1153012775078117412) (lf 1728715) (lf 1728715)) (lf 3440941)) (node (node (lf 810733705035423876) (lf 13690830888) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1564827) (lf 6124994647185017716744) (lf 1564827) (lf 1564827)) (lf 16443580645) (lf 3482023)) (node (node (lf 999903581552459926) (lf 12885540928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 8707601870102859120652) (lf 1613893) (lf 1613893)) (lf 1135037413930598604) (lf 918829992434565166))) (node (node (node (lf 4764803079) (lf 13690830864) (lf 4764803079) (lf 4764803079)) (node (lf 12819226791) (lf 1130533258372415502) (lf 12819226791) (lf 12819226791)) (node (lf 6510190609) (lf 9076843001849941131286) (lf 6510190609) (lf 6510190609)) (lf 141304157438144)) (node (node (lf 43432789811215) (lf 963857187447570462) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 140748629696550) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 8781478932684030279718) (lf 15101304989) (lf 15101304989)) (lf 3473729)) (node (node (lf 6715326495144419672198) (lf 9297978762848117375020) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 135249057988616) (lf 4094009373) (lf 4094009373)) (lf 7986798663) (lf 3383707)) (node (node (lf 1026919682631049378) (lf 1008918474234003532) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 6051207674188580175886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211053) (lf 13422362691)))) (node (node (node (node (lf 155659) (lf 917571) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 698134917183275016) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1153012773601722382) (lf 128106595147973) (lf 128106595147973)) (lf 138554908754148)) (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388627) (lf 12349300792) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 134152767569976) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3277077)) (node (node (lf 1224988445433233416) (lf 112160789856286) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953443865) (lf 1130533264412213352) (lf 35737953443865) (lf 35737953443865)) (node (lf 843843) (lf 1153049061109858372) (lf 843843) (lf 843843)) (lf 3490133)) (node (node (lf 10268876937) (lf 9298023803242437673012) (lf 10268876937) (lf 10268876937)) (node (lf 12953575607) (lf 7305793433487435923464) (lf 12953575607) (lf 12953575607)) (lf 108807456308923179341512744) (lf 810737553593761820))) (node (node (node (lf 1335443) (lf 1008893184392282128) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 1044920334828765192) (lf 15772016811) (lf 15772016811)) (node (lf 5167947789) (lf 7231862348601457147924) (lf 5167947789) (lf 5167947789)) (lf 7986913337)) (node (node (lf 11476770955) (lf 864776894657396764) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 16509747227) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159665246360) (lf 135255768875116) (lf 123159665246360) (lf 123159665246360)) (lf 3522847)) (node (node (lf 46732801155093) (lf 12080021544) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 6789032397843495747592) (lf 516147) (lf 516147)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 990878240020267148) (lf 7527172402059630149686) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559225) (lf 8707538819708075819020) (lf 12953559225) (lf 12953559225)) (lf 68727060930637) (lf 94568939094056))) (node (node (node (lf 13221568645) (lf 12080021520) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 1130512367516958732) (lf 15906218125) (lf 15906218125)) (node (lf 5302181903) (lf 135249997512726) (lf 5302181903) (lf 5302181903)) (lf 141304224719085)) (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 1130537657895387172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956932425629850) (lf 8781478931584518651940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391797)) (node (node (lf 47832447000599) (lf 688168) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056371) (lf 9002686722688942260232) (lf 2056371) (lf 2056371)) (lf 15906676933) (lf 3424633)) (node (node (lf 319523) (lf 12885819456) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7231952416195958210572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9298226494919463764140) (lf 1135006073083625524))) (node (node (node (lf 4764917767) (lf 688144) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 10403086356) (lf 16040452239) (lf 16040452239)) (node (lf 12396716473472877428808) (lf 91270471270436) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 3219847)) (node (node (lf 81604190059559036492267526) (lf 7527046288075924013086) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9076626847213796245654) (lf 1044936279022436408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8560172056890246201400) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 7896026205551489900678) (lf 9298167914032467279916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559213) (lf 8560027915313891016712) (lf 12953559213) (lf 12953559213)) (lf 16577798375) (lf 13087146000)) (node (node (lf 1368103) (lf 7516880974) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 90169483231246) (lf 963880284776317062) (lf 963880284776317062)) (lf 7986913395) (lf 13691543628)))) (node (node (node (node (lf 1106053) (lf 83565568262160) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 1130485978969063432) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 8781478919489890746382) (lf 128106595147913) (lf 128106595147913)) (lf 138554908639412)) (node (node (lf 79791760605864921497911300) (lf 1134990677303214104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 16845930564) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 127556503011396) (lf 14967038151) (lf 14967038151)) (lf 3375385)) (node (node (lf 5570207763) (lf 10603839518) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719541) (lf 1130538761970434152) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 1153056760107286632) (lf 1925349) (lf 1925349)) (lf 3424599)) (node (node (lf 237595) (lf 109963242962996) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 8560181037701221892104) (lf 12819292319) (lf 12819292319)) (lf 128108541542600) (lf 89620667564060))) (node (node (node (lf 1409359877) (lf 5637472272) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723173) (lf 1130534357481406472) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713566560397) (lf 9002839851673342902292) (lf 112713566560397) (lf 112713566560397)) (lf 206716105719864)) (node (node (lf 7453250302387237781643) (lf 10469310492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 2097307) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 135256305746036) (lf 1827037) (lf 1827037)) (lf 3326245)) (node (node (lf 99516339626131) (lf 12885426216) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 8559928836122088685576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7047258181) (lf 3211625)) (node (node (lf 1302559) (lf 12214501430) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 129751768203276) (lf 565315) (lf 565315)) (lf 110016824881924623630630988) (lf 1335336))) (node (node (node (lf 11074183301) (lf 12214255632) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1130537656284774412) (lf 1433647) (lf 1433647)) (node (lf 7583948877) (lf 9076545764274534137878) (lf 7583948877) (lf 7583948877)) (lf 9445872513900345131228)) (node (node (lf 918820095354028164) (lf 1134992876326518812) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669491) (lf 1130504672680280102) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820749) (lf 8781541981979301953572) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 87421443301511) (lf 917544) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 91268592222216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15369543845) (lf 3187075)) (node (node (lf 1466531) (lf 1135017065582559304) (lf 1466531) (lf 1466531)) (node (lf 1026932878649893058) (lf 1153022669072302092) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13503521126143666995278) (lf 1135007172595253302))) (node (node (node (lf 11208302727) (lf 917520) (lf 11208302727) (lf 11208302727)) (node (lf 12886327468) (lf 1044920335634071572) (lf 12886327468) (lf 12886327468)) (node (lf 14430134419) (lf 127554355527716) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 96217938911371) (lf 783713204097630238) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558581) (lf 1130537659237564472) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054863) (lf 8781541992974418231352) (lf 6376054863) (lf 6376054863)) (lf 3293509)) (node (node (lf 31337759301641) (lf 100067235512366) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 7305658325498614562824) (lf 12685058205) (lf 12685058205)) (lf 16040911047) (lf 1597456)) (node (node (lf 88859811120682653817520134) (lf 1135030259721961550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 127552879132686) (lf 1646665) (lf 1646665)) (lf 16577880275) (lf 639011)))) (node (node (node (node (lf 1597573) (lf 711654505045000208) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440712) (lf 1130493675550572552) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15638012041) (lf 82473304375316) (lf 15638012041) (lf 15638012041)) (lf 13798700558169410289718)) (node (node (lf 83572078723204) (lf 6346391615862070296604) (lf 83572078723204) (lf 83572078723204)) (node (lf 93091568025198314593337364) (lf 15570526312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 17181474884) (lf 16577650839) (lf 16577650839)) (lf 3391773)) (node (node (lf 12013723795) (lf 1008893185466564638) (lf 12013723795) (lf 12013723795)) (node (lf 864792845495992472) (lf 1130537662727225452) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925351) (lf 3391835)) (node (node (lf 1269907) (lf 112162266251316) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 9003074032256896827400) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 774708756708950046))) (node (node (node (lf 2483134469) (lf 864785690750451728) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 140754333794312) (lf 11611234445) (lf 11611234445)) (node (lf 130305886822541) (lf 1153055654958497812) (lf 130305886822541) (lf 130305886822541)) (lf 2056435)) (node (node (lf 42333143965709) (lf 98966515908636) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759956) (lf 828752501791981604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 7231871364596804927524) (lf 1810587) (lf 1810587)) (lf 3309863)) (node (node (lf 702645114753925252) (lf 13422362664) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548443) (lf 8707529810309797806088) (lf 1548443) (lf 1548443)) (lf 7852564549) (lf 3244397)) (node (node (lf 10551960982613777399822) (lf 918839882334961728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 6125057699778824273932) (lf 1614019) (lf 1614019)) (lf 130307900154029) (lf 94568939421740))) (node (node (node (lf 1105927) (lf 12885426192) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 1130511268139532302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096335) (lf 1153022669743390742) (lf 7584096335) (lf 7584096335)) (lf 141304224555201)) (node (node (lf 1171471) (lf 10469900316) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1130531060959739942) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1153049058962374692) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 118209782161559) (lf 810742498443296812) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389140541) (lf 127552476479496) (lf 8389140541) (lf 8389140541)) (lf 7047274535) (lf 3441021)) (node (node (lf 88255274414891845003001860) (lf 1135019264605536332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 1153049057351761932) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040935598) (lf 12886237248))) (node (node (node (lf 13355835527) (lf 810731499300388888) (lf 13355835527) (lf 13355835527)) (node (lf 1573036) (lf 16845553686) (lf 1573036) (lf 1573036)) (node (lf 12544308438262509879364) (lf 17181212708) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3211529)) (node (node (lf 95667109314694) (lf 98966650126366) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772715033) (lf 1044942876092203076) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101321375) (lf 9003056044246666379320) (lf 15101321375) (lf 15101321375)) (lf 3227975)) (node (node (lf 1261038683667218440) (lf 11677630510) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16980091037) (lf 7231952413996934955016) (lf 16980091037) (lf 16980091037)) (lf 15503777959) (lf 819744752580083736)) (node (node (lf 127005875298439) (lf 16912449614) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047028807) (lf 17181032462) (lf 7047028807) (lf 7047028807)) (lf 68727329415253) (lf 1335380))))) (node (node (node (node (node (lf 155653) (lf 15033172035) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 14362214486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8560027918612425900046) (lf 57729259970569) (lf 57729259970569)) (lf 68727329169461)) (node (node (lf 1122313) (lf 7379508360984463310872) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 11141341222) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 17181229094) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 1140973581) (lf 918821190637289502) (lf 1140973581) (lf 1140973581)) (node (lf 31339638497305) (lf 1130531063107223622) (lf 31339638497305) (lf 31339638497305)) (node (lf 140752589668572) (lf 1153056756886061112) (lf 140752589668572) (lf 140752589668572)) (lf 3244369)) (node (node (lf 10268893321) (lf 100067638165556) (lf 10268893321) (lf 10268893321)) (node (lf 4228309039) (lf 9002839845076273135624) (lf 4228309039) (lf 4228309039)) (lf 7584161865) (lf 734173611149213724))) (node (node (node (lf 1204363) (lf 774706000279355408) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 882790748243132424) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 129752305074196) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1112522164304265398)) (node (node (lf 109961364447364) (lf 86871887822876) (lf 109961364447364) (lf 109961364447364)) (node (lf 134702322573477) (lf 16846274670) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101141145) (lf 129757942218856) (lf 15101141145) (lf 15101141145)) (lf 3408159)) (node (node (lf 46731190509587) (lf 900818886352863272) (lf 46731190509587) (lf 46731190509587)) (node (lf 516157) (lf 140754334679156) (lf 516157) (lf 516157)) (lf 1925315) (lf 3408225)) (node (node (lf 10478164998020038606860) (lf 12080513076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223011896) (lf 6051198665889813790732) (lf 175926223011896) (lf 175926223011896)) (lf 9224444023324234301610) (lf 1134993975837745182))) (node (node (node (lf 9463472261) (lf 98961281417232) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 16845471756) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472097415308) (lf 129752439291926) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 14020088513050675216444)) (node (node (lf 112710479093899) (lf 105563585773596) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 1044925283906158628) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 7305739405685070168100) (lf 2056403) (lf 2056403)) (lf 3457325)) (node (node (lf 1237015) (lf 639016) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 6789077433839769534472) (lf 2056383) (lf 2056383)) (lf 15638241477) (lf 3252619)) (node (node (lf 999903581552459918) (lf 1135012667535818816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943860034904130) (lf 8781388846397831544844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1135037413930598572) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 638992) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 1130537656418992142) (lf 11745419407) (lf 11745419407)) (node (lf 7583932433) (lf 1153049058022850582) (lf 7583932433) (lf 7583932433)) (lf 3162371)) (node (node (lf 43433863553039) (lf 86868935114782) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010591510958326464662) (lf 140754334040102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 9002839861568947552294) (lf 16980353229) (lf 16980353229)) (lf 3506497)) (node (node (lf 7895918115861830975622) (lf 94565516820524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107757) (lf 17180983304) (lf 8389107757) (lf 8389107757)) (lf 7986798631) (lf 112161125400592)) (node (node (lf 1026915284114751620) (lf 123158993305676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 6789077437138304417806) (lf 127008023060679) (lf 127008023060679)) (lf 7584211049) (lf 13423370312)))) (node (node (node (node (lf 286739) (lf 16912769148) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 1130480481410842632) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 7231952417295469838350) (lf 110514274869385) (lf 110514274869385)) (lf 1135041812513980596)) (node (node (lf 40133852274697) (lf 918817892102406168) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308953267) (lf 16845832248) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 135252279214136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391)) (node (node (lf 1204243) (lf 963857187447881758) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 1071984265065775208) (lf 4362543145) (lf 4362543145)) (node (lf 942147) (lf 8781695123058330501190) (lf 942147) (lf 942147)) (lf 3539285)) (node (node (lf 12416393365) (lf 105565196386356) (lf 12416393365) (lf 12416393365)) (node (lf 12953575599) (lf 8560172030501967134728) (lf 12953575599) (lf 12953575599)) (lf 128108541542600) (lf 864780749122306076))) (node (node (node (lf 7158066364012550996100) (lf 10603446288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1130531058946473992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315496973) (lf 7305649324896429572116) (lf 7315496973) (lf 7315496973)) (lf 7986815033)) (node (node (lf 13624254603) (lf 918820090991149084) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 16510050422) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034024088) (lf 17181802604) (lf 15034024088) (lf 15034024088)) (lf 3178789)) (node (node (lf 46732801187861) (lf 864791188308672552) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 8707493781512778776584) (lf 516123) (lf 516123)) (lf 1876069) (lf 3195235)) (node (node (lf 990895282651873428) (lf 9298077847537477845046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248559293) (lf 90169349013516) (lf 17248559293) (lf 17248559293)) (lf 68727060930605) (lf 98966985670696))) (node (node (node (lf 10000375941) (lf 864791188308672528) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 1044920335097200652) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 17181098006) (lf 6375989263) (lf 6375989263)) (lf 141304224719037)) (node (node (lf 112711552835717) (lf 85769423798300) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 140748495478820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 9002839860469435924516) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 47832447049751) (lf 14362001448) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 9076473698983914684424) (lf 1400987) (lf 1400987)) (lf 15906676901) (lf 3449251)) (node (node (lf 1351843) (lf 138551351017536) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7305739392490930634764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1135037413527748780) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 14362001424) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 16845537300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644405983100600336) (lf 101166076067876) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3293443)) (node (node (lf 81605370651179753903570950) (lf 774706004842872862) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9076653869361651826838) (lf 1130531062167699512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 8707746009480191049784) (lf 6510338135) (lf 6510338135)) (lf 3195205)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 8707601867903835865096) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 138549404860432)) (node (node (lf 30239724216359) (lf 688206) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 91268994875406) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577896691) (lf 13690830915)))) (node (node (node (node (lf 1138821) (lf 810731499300257808) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 10402988040) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012101) (lf 9076626824669780443150) (lf 15638012101) (lf 15638012101)) (lf 2023543)) (node (node (lf 79791760605869319544422404) (lf 10201186328) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 13288824902) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967038103) (lf 129755526299716) (lf 14967038103) (lf 14967038103)) (lf 3408153)) (node (node (lf 10134659219) (lf 1134993975838146590) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 140753058881640) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990885) (lf 1153056760509939822) (lf 1990885) (lf 1990885)) (lf 3490135)) (node (node (lf 253979) (lf 918833285667848244) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 1153030365385375752) (lf 12819226783) (lf 12819226783)) (lf 15638249672) (lf 1134996726765027356))) (node (node (node (lf 2483101701) (lf 123151745089552) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 1130537656016338952) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1153022669609173012) (lf 130305886871693) (lf 130305886871693)) (lf 206715971502136)) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 2097403) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 17181868148) (lf 1810643) (lf 1810643)) (lf 3162407)) (node (node (lf 86321931657349) (lf 109956397858856) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 9002650693891923230728) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 3309929)) (node (node (lf 10551816850382935736334) (lf 9298167919530025418806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 130851279847436) (lf 581699) (lf 581699)) (lf 110016382146554406048989228) (lf 810742501865848876))) (node (node (node (lf 13221666949) (lf 105558753935376) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 10403037198) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231057) (lf 7305739397988488773654) (lf 5302231057) (lf 5302231057)) (lf 9445872513900345000124)) (node (node (lf 918828891447050372) (lf 10469670940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 1130511269750145062) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369941) (lf 9002902910864219226148) (lf 8389369941) (lf 8389369941)) (lf 3522871)) (node (node (lf 100615985504407) (lf 16912449576) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 101164197019656) (lf 4362575925) (lf 4362575925)) (lf 1892455) (lf 3219847)) (node (node (lf 1351717) (lf 13422690376) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 8560181039900245147660) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040935654) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 16912449552) (lf 13355786375) (lf 13355786375)) (node (lf 1425580) (lf 1130533258775068692) (lf 1425580) (lf 1425580)) (node (lf 1089988771729391762) (lf 129753378816036) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3514795)) (node (node (lf 96217938911367) (lf 95668115193886) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825655861) (lf 1130538758749208632) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 9076689898154307928120) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 31337759285257) (lf 918829986730311726) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 8560036922513145774088) (lf 16980091061) (lf 16980091061)) (lf 16040911015) (lf 734172511369134104)) (node (node (lf 88859811120685952352403462) (lf 15033172046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 130851414065166) (lf 4899528773) (lf 4899528773)) (lf 16577880243) (lf 1335374)))) (node (node (node (node (lf 1138823) (lf 810733698323546128) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 747682759421771784) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 8707538824106122330132) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805189939383)) (node (node (lf 900803497552822404) (lf 6641539521041959993372) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593222676) (lf 16846225512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 127556637229126) (lf 135804116066455) (lf 135804116066455)) (lf 3440925)) (node (node (lf 14161207443) (lf 1134993975838375966) (lf 14161207443) (lf 14161207443)) (node (lf 864792845495992472) (lf 140754334613612) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990887) (lf 3440987)) (node (node (lf 1269899) (lf 12080234548) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 1153055654153191432) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726091) (lf 810737553727979550))) (node (node (node (lf 4630618117) (lf 94563234840592) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 698136016963354636) (lf 15906218155) (lf 15906218155)) (node (lf 1062970472097464516) (lf 90170020102166) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2056427)) (node (node (lf 42334217707533) (lf 7084369465202851627036) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 1130504672546062372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 7305658340891777351716) (lf 1827019) (lf 1827019)) (lf 3326247)) (node (node (lf 810733705035423890) (lf 112155421147176) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 2056381) (lf 9002677715489687502856) (lf 2056381) (lf 2056381)) (lf 7852564517) (lf 3309933)) (node (node (lf 105014031999119) (lf 112163071557696) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 7231862344203410636812) (lf 1630403) (lf 1630403)) (lf 139104127590573) (lf 1135001675037114412))) (node (node (node (lf 1006706695) (lf 109956397858832) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 1130512367651176462) (lf 11745452199) (lf 11745452199)) (node (lf 6510206993) (lf 8560172038198548529174) (lf 6510206993) (lf 6510206993)) (lf 17249042656)) (node (node (lf 17043571204107) (lf 138548935098396) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802102669479) (lf 1130533259983028262) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 7305739406784581795878) (lf 8389369885) (lf 8389369885)) (lf 3375425)) (node (node (lf 100615985488019) (lf 9297969755648862617644) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 129751499767816) (lf 4094074925) (lf 4094074925)) (lf 7986864231) (lf 3473789)) (node (node (lf 88255274414894044026257412) (lf 13690847308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1153051256375050252) (lf 1630279) (lf 1630279)) (lf 16040902830) (lf 12885450816))) (node (node (node (lf 11208417415) (lf 819738698689347608) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1130511268676403222) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 101166210285606) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3293449)) (node (node (lf 95668115988618) (lf 819741998834958366) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825655849) (lf 1130531062973005892) (lf 3825655849) (lf 3825655849)) (node (lf 14967038111) (lf 1153049060304551992) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 1261038683667202056) (lf 117659421818926) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564735) (lf 7305739390291907379208) (lf 1564735) (lf 1564735)) (lf 9076870068535266164902) (lf 918823944382414872)) (node (node (lf 819750800901554310) (lf 1135030259721961556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528713) (lf 6125057700878335901710) (lf 4899528713) (lf 4899528713)) (lf 68727329415221) (lf 688195))))) (node (node (node (node (node (lf 286725) (lf 15033983072) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 15033303136) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 9002749776382260445198) (lf 7047028745) (lf 7047028745)) (lf 139104664576181)) (node (node (lf 13745036271623) (lf 810731501045317656) (lf 13745036271623) (lf 13745036271623)) (node (lf 12148170899) (lf 11141079078) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 127555697705016) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 1140973577) (lf 918821192918990878) (lf 1140973577) (lf 1140973577)) (node (lf 3825639465) (lf 1130533262130511942) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 8560181070686570725444) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 12416393367) (lf 864790090139303988) (lf 12416393367) (lf 12416393367)) (node (lf 4228309023) (lf 9076626821371245559816) (lf 4228309023) (lf 4228309023)) (lf 7584161833) (lf 774708756574732316))) (node (node (node (lf 1335435) (lf 819741997224149008) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 1130511267736879112) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 134150351650836) (lf 1679437) (lf 1679437)) (lf 135805122822326)) (node (node (lf 1006739467) (lf 810733698323644444) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 16375832692) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034138776) (lf 130857453863016) (lf 15034138776) (lf 15034138776)) (lf 3440927)) (node (node (lf 29139004497941) (lf 98961684070440) (lf 29139004497941) (lf 29139004497941)) (node (lf 499739) (lf 140754334695542) (lf 499739) (lf 499739)) (lf 1925283) (lf 3490145)) (node (node (lf 121506572181645) (lf 138550545711156) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575609) (lf 6789077436038792790028) (lf 12953575609) (lf 12953575609)) (lf 1941613) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 98961684070416) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 828747552983023628) (lf 12684992653) (lf 12684992653)) (node (lf 5302214671) (lf 130851950936086) (lf 5302214671) (lf 5302214671)) (lf 14020088513050138345532)) (node (node (lf 112711552835723) (lf 918820091125661724) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 1130531060825522212) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 8560118002699601379364) (lf 2056395) (lf 2056395)) (lf 3408175)) (node (node (lf 30238650343447) (lf 7516880936) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466539) (lf 7305586267904576503816) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 3309943)) (node (node (lf 8191210140077751713934) (lf 12885590080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 9002749775282748817420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1067481769849749676) (lf 819754099167117364))) (node (node (node (lf 4764852231) (lf 123151745450000) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 1130538755930636302) (lf 16040452263) (lf 16040452263)) (node (lf 7583899665) (lf 9076870023447705403414) (lf 7583899665) (lf 7583899665)) (lf 3187075)) (node (node (lf 25840603750411) (lf 1134993975837786142) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925158) (lf 1130511270958104632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 8707908129171172032550) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 7896026205551489900690) (lf 11543363628) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107741) (lf 6125057697579801018376) (lf 8389107741) (lf 8389107741)) (lf 6912794663) (lf 13086867472)) (node (node (lf 1026919682161262724) (lf 13691125836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007083520135) (lf 8559964868217642598414) (lf 127007083520135) (lf 127007083520135)) (lf 7584194665) (lf 112155421147171)))) (node (node (node (node (lf 548883) (lf 16912449603) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 698136016694919176) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012103) (lf 7305739393590442262542) (lf 15638012103) (lf 15638012103)) (lf 138554908754100)) (node (node (lf 40134926082057) (lf 112160387203096) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929043885775664726162) (lf 13154607172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134471) (lf 17181376568) (lf 14430134471) (lf 14430134471)) (lf 3277079)) (node (node (lf 1543675923) (lf 1008893184392675358) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 1130534363923857512) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 1153049061244076102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 12416393353) (lf 900818886755680308) (lf 12416393353) (lf 12416393353)) (node (lf 12953575583) (lf 8707745983091911983112) (lf 12953575583) (lf 12953575583)) (lf 15638249700) (lf 89620667285532))) (node (node (node (lf 1089541) (lf 100059182333968) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1130533257969762312) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 8560027921910960783380) (lf 59928551661581) (lf 59928551661581)) (lf 7852597305)) (node (node (lf 11476787339) (lf 85767544438812) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 16509788278) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 135255903092846) (lf 761939) (lf 761939)) (lf 3195173)) (node (node (lf 83418980840614172431630340) (lf 100060793061416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1007679) (lf 6051171642093026263048) (lf 1007679) (lf 1007679)) (lf 7315726437) (lf 3309923)) (node (node (lf 990895282651873420) (lf 963870381587415094) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17248559289) (lf 91268860657676) (lf 17248559289) (lf 17248559289)) (lf 62129722466349) (lf 109955995164712))) (node (node (node (lf 11074117765) (lf 100060793061392) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1130531059214909452) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 9076536757075279380502) (lf 7449731087) (lf 7449731087)) (lf 141304224653501)) (node (node (lf 112711552966797) (lf 10469621788) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 140754334023716) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 7305793448880598712356) (lf 8389402717) (lf 8389402717)) (lf 3522869)) (node (node (lf 84023517546404981246148614) (lf 15033172008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056363) (lf 1153003977105915912) (lf 2056363) (lf 2056363)) (lf 16443547845) (lf 3506553)) (node (node (lf 1368227) (lf 918844282663174216) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8707691942095406694412) (lf 125907840344261) (lf 125907840344261)) (lf 1957999) (lf 12080144436))) (node (node (node (lf 9597689991) (lf 123152819290128) (lf 9597689991) (lf 9597689991)) (node (lf 12953444525) (lf 1130493676355878932) (lf 12953444525) (lf 12953444525)) (node (lf 12396716463577138528272) (lf 107763145932836) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3326211)) (node (node (lf 81605370723237347941498886) (lf 9297933719155262193694) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653868811560468630) (lf 1130533261190987832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 8560181064089500958776) (lf 6510338127) (lf 6510338127)) (lf 3227973)) (node (node (lf 13745439023113) (lf 138550008840236) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123837) (lf 1153011673687425032) (lf 16980123837) (lf 16980123837)) (lf 15638257831) (lf 1335312)) (node (node (lf 88858040197222780681601030) (lf 14362001486) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 101164599672846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662547) (lf 117653516173379)))) (node (node (node (node (lf 1204357) (lf 83568521052176) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 16845438984) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 9076842997451894620174) (lf 13490495625) (lf 13490495625)) (lf 7986798647)) (node (node (lf 79791760605869320014209030) (lf 10201464856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325255864341) (lf 13288562758) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650887) (lf 134153572876356) (lf 16577650887) (lf 16577650887)) (lf 3424537)) (node (node (lf 12013707411) (lf 10603888670) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 140754334580840) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876163) (lf 1153056760912593012) (lf 1876163) (lf 1876163)) (lf 3539287)) (node (node (lf 1286299) (lf 918833287546896436) (lf 1286299) (lf 1286299)) (node (lf 864796144030826654) (lf 8707908112678497615880) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638233288) (lf 10940022812))) (node (node (node (lf 4630585349) (lf 327696) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 1130538755527983112) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 8707908119275567382548) (lf 130306960629957) (lf 130306960629957)) (lf 1024123)) (node (node (lf 24740152582155) (lf 7527082315773431414812) (lf 24740152582155) (lf 24740152582155)) (node (lf 6936804533563976614036) (lf 747687708499165220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 17181884534) (lf 1810635) (lf 1810635)) (lf 3211559)) (node (node (lf 99516339658901) (lf 109956800512040) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 81372987424776) (lf 1548467) (lf 1548467)) (lf 7315693637) (lf 3342697)) (node (node (lf 10551960965571011592206) (lf 12214730806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 135249326424076) (lf 614467) (lf 614467)) (lf 139104127639757) (lf 864785697394393132))) (node (node (node (lf 13221798021) (lf 1008911876090232848) (lf 13221798021) (lf 13221798021)) (node (lf 34637770711055) (lf 16845488142) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583948873) (lf 8707691947592964833302) (lf 7583948873) (lf 7583948873)) (lf 9445872513899808129212)) (node (node (lf 918828892453707914) (lf 117658213859356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015777091735) (lf 1130512369261789222) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 9076689887159191650340) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 118208171548823) (lf 7527082324569524437036) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 107761266884616) (lf 4362575917) (lf 4362575917)) (lf 7449944167) (lf 3391869)) (node (node (lf 29140078370853) (lf 1008918473160114252) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 8707908114877520871436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407344877742) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 702645109988229144) (lf 10134610055) (lf 10134610055)) (node (lf 12886327468) (lf 1130537656821645332) (lf 12886327468) (lf 12886327468)) (node (lf 64327135158341) (lf 134151425392676) (lf 64327135158341) (lf 64327135158341)) (lf 3547567)) (node (node (lf 783713206178758790) (lf 810734799982854174) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558553) (lf 140754334187576) (lf 35737953558553) (lf 35737953558553)) (node (lf 6375989279) (lf 8707908139066776682552) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 1261021641035644936) (lf 95665028448302) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12684992669) (lf 8707610875103090622472) (lf 12684992669) (lf 12684992669)) (lf 16577781959) (lf 774708756306296856)) (node (node (lf 100617059360903) (lf 138546787516494) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 134149948997646) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 639043)))) (node (node (node (node (lf 1204359) (lf 85767141687312) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1130494775062216712) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1153003977911222292) (lf 5302231115) (lf 5302231115)) (lf 135805928259798)) (node (node (lf 109960357789828) (lf 7526983236581629083676) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 15838961772) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101255881) (lf 129755660517446) (lf 15101255881) (lf 15101255881)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 10604118046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040857240) (lf 1130537662861443182) (lf 101717040857240) (lf 101717040857240)) (lf 1892547) (lf 3490139)) (node (node (lf 33537050976269) (lf 1135006070466052148) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441187619047702584) (lf 1153056753664835592) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726059) (lf 819744752982736926))) (node (node (node (lf 2483200005) (lf 11543085072) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1130481581190922252) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 91269531746326) (lf 990904631520952460) (lf 990904631520952460)) (lf 2072701)) (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 882795697320525860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 8560036937906308562980) (lf 2056415) (lf 2056415)) (lf 3457321)) (node (node (lf 810731505810817156) (lf 112155823800360) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564851) (lf 1153002877594271752) (lf 1564851) (lf 1564851)) (lf 6778560549) (lf 3162479)) (node (node (lf 855771350710796430) (lf 105558754050112) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 7305649320498383061004) (lf 1663171) (lf 1663171)) (lf 130307497500845) (lf 11544059948))) (node (node (node (lf 1543577607) (lf 13422362640) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 1044920335231418382) (lf 11745452175) (lf 11745452175)) (node (lf 7583948817) (lf 9076689879462610255894) (lf 7583948817) (lf 7583948817)) (lf 17249042624)) (node (node (lf 17043571204103) (lf 810734797835272222) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802102669463) (lf 1130537658029604902) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 8560118003799113007142) (lf 15101305037) (lf 15101305037)) (lf 3408193)) (node (node (lf 100615985488007) (lf 98967589650476) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 130851011411976) (lf 4094074909) (lf 4094074909)) (lf 7449927751) (lf 3506557)) (node (node (lf 99517413499013) (lf 1135019264605585484) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 6051198666989325418510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407344877742) (lf 109964249645128))) (node (node (node (lf 13355901063) (lf 864774695634141208) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 1130512368188047382) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 127554489745446) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326217)) (node (node (lf 95668115988614) (lf 819742001116659742) (lf 95668115988614) (lf 95668115988614)) (node (lf 3825655833) (lf 1130533261996294212) (lf 3825655833) (lf 3825655833)) (node (lf 193520556818524) (lf 8781713129760258621496) (lf 193520556818524) (lf 193520556818524)) (lf 3342663)) (node (node (lf 84122774184073) (lf 123156980039726) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 8560117987306438590472) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 89620398899224)) (node (node (lf 1035927981531652258) (lf 138546787516500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 6789140487533087719438) (lf 57729259986953) (lf 57729259986953)) (lf 8389566549) (lf 14362632278))))))
set_option maxRecDepth 524288 in
private def p20052 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce63aa87389c8b06cc0b246858ea61a12708c5451c21390e28d858e85a70dc415f427183960b0c169831303ea094c13840998a820262720c55f08a20f8271fc2c51c2538f60c58e3b808e02721f6c3bd0ada104c1f64e39839e35d271bc04701350f661dd83d89c4b0964077c3e101de1a1c37d441988323892346c7530d1938d616281f287af0eec02883d69c67097c1a942a985520a841a942d98b3216d2169c2d305b2091a718c10f029d37be2b683bd081e37ba717c2651b2938b628f85210059381e12980fa9b4b381c37e43d788760f5a21cc4390866132a11ec25f047a02bc11642e385c20b8c1a9472d8eaa1cb428746518b86171c3288da49c5715ac2c74e29839e080a713c56d081638962a285929c470abc30840998b36171a04bc0970002026216ec2dd040538861d980370795363e0c08d8e9c3f15a42ec4e118776384270ecdfd0b85386e325860a9b8708ac1a946ed9b861bb270cc1cb0aca0b240f94e178bda187a708c0551c2138562b7858e9c27072c2b381f29b2f15bc6cb4e11882a0f62707c18f01451cae00980230e55091e123823b06a538366bb86f89c17004c00f8e09855e04fa703c7210d75381625e843c9c07092c21d80d4892b125424884ca9c0336bc3984dff8b8a37f6291860a9bf702046c04df98a9e36d26fbc3bb0e5537d62b1848707c537ce04a867d8e4219f26d4c1851b510bb62bb807507dd0bae175833f05d937c602286269b3f07246cf46878e8a1a1a6f7c49907dd1d06009816487d30ef41f4468f8e821a3a160c41b01450af61608337057935d60408d749bdb125c1f4416b808a026c00e80d482cf05ac00f81669bd737ac6f68c730426321a6f6c217043231b26f5cb5b16aa08545a84613839a013c0f045cd86220c3444145978b2e184a062c025018a34ca2e4c5cd0a2617226f4c4df0889379e3ae86c58e861b124e2c6010c0627120e2c33b066a13ec0e24de587220b926f1c11502c9275e22f846908ca275a39bc6db0e6d07660e4803b046a07626f0c115027d377e05480fa8c4f02a406a46238c46147431346d38e9a1b4a445c619111506be0cb81ae9bbb02a40694ddb815203e26ecc1d1044a00b26dec0631b79375e2b485d49bab094c2ec4dd3804214aa6e8c56707c1373e13385750bb10f861da83e09b9b0ed403683e29b9709ac2ed4dc9850a0d4a6cdc1851b35371e02a813a9b8b177433c4869823a124423a484990d221242ff884690d3180430188688d5f1abc6e1c7550cf537062ee87309b7f36bc3804dbd876a0f8404986f78dee1d4c33c4dbb880e0fec514485d8896217253bcaf3052629da6dcc47b1b6f1d6c384c74d0e1136d61dd841700960f622f9c52b0c7617cc2654db38ad2163a6d8c72509fd1d2e3ad86310ce719cc3a543c987660f226d7c7530ded36b625d84c9087d36ae0e481d88c8718dc3214da980e20272320c6370c81368631d8da09b4715243258da30b89369e1d9853308020f226d2c23d06a5368e32f826f0bb536862f784ca9b3f0a4c29a803f03b5036608a813a81af035c00a80d89a5b0e4c69647278e4e1ca437241c38332070a6cec48d0caf35bc353414389ca195a09ec6390caa195c2f685490a55002e09e801702850016005800508560302052c1cd0092154415681e68147029400980a29b3701c4051466b80aa0f52334c0110cd619a234bc74d0d2d366629a81d89b2f073c16d82029b2b073c2b782009b27150c2c7428d851a0d4a6c8c28505cd363e08a81688e7f1d4c39f4d8d8aa6015c1eb46f38e421bca6c5c7550d5d36262b68d829b0f045c1a946b380a60ad409f46718ce21aca059c19d01653616131825d06a50fae1de83ea9b070ef41f64d81877a360a351cd810d45360e2bd83ec8d3f138c34f4d818ec61c8a1f8c3bd07e135fe1de857b07e135b60cb8d6c840b073c2bd82048d071d143414d6b832e35aa345c7410d151cee3a2873a9afb17b430546cf89be10fa33bc6770d9d35ee27083751af318e432b4d778eaa1bb26bac57b040535ce39d87450ddd35c6391870f8ec61c3a360c7590d811c5639487149adf19cc3894d63832e358a6b6c4e71ad70db40d74d1d89ce34726b4c6cd0e9a1a726b1c4e91ac5359e37687550e6535960cc819d01f1358e1bd81ae8c1f18041b086448b2f145430745958b2a14442cb4d618a3a148c2ea4d5f8a22144c2ea4d5d874a1d7a6adc5710c4134fe1b18d3e9a9b0d7c6a64d5985de355e1a3826c9aab032c0d74d5383a2074c1a94d518c720de42e086589a5f18dc6974d4f80ee03e26a6c63709ba18043224d4b8dbe1a6e3ac869a9a9334dc1ce46cb8eb21b2a6a3c3bf0782132a6a2c47108fd350e238848c9a8316b411b4d3f89ba16b43234d3d850a34ee111837106a534e60c984dd034534de3ab86de9a6b0dcc09b81ac9a6706bc0d58373027d34c613f82cc9a5f13743224d2d833205540e14d2b8a861632395c54f07b11ad635685dd8ea61ad207fc0e901fd176e2ed851b0bb903fe2e88bf481fb03f400e80fe8dcf19dc37346678cce1cac2874d29872a09da693c38d0cbd349608a802c9a4706640e247578eb21d5a690c6dd1a3f1d8c3514d1d832e033c34fc377035d19d61ac8193074202e437281a5074b19d434f41ad832e06b21d1c3a5064a0e8a68dc4210879346617b837f0745) (ReplayFast.packedGroup 6 0x1a1c35e866f082e2ef401c8270800b00142088cbc800b30041d983c3030a01c41f981cb00ca10446688bbf033e029c01e8685109e2f8c616810d041e00140b48cc5008e0b7c3948cd6980310446004271814e03b20b5cc75049605aa073c32104e20c8a01ccd7700ca072c0d9816502ce378c08682c303ea039c3348039177a01045d24039958200e46154bc1875e09e2427c3b300ca072c42749af875e09ea486c90d028e26ba337c0710e862f0405380ed036605946f1810d185e00e43374c2d80ca072c0d980e902ca059c08682c30cda1aec0fa42d185a205a2603c0690b3d1a161d980a7158200f43758685002203b40868e44980731b42cf8c3c9803105c6674bfd89be10f25f1c1cb17fa2f8c1d98cce97c7029c032819f17fa333c01e8be297fb019405381050896384c70d86fb05861a1c0b381b301d92f8e56086eb0bba00440f9810d17bf0b0c0b4484f814e00f442740eb81d6028a560c03d1c11211629d83ca888f12f4282419f8ab6159c66840eb958206840758447033e011442e8be317fa300c0c58bdf031e2ffc4228595180921162b3806b041e167c31788450d6e17746038d770e6237e460080411c7e114c6d34ac18342111c0cf80eb0b2a011442e818f15812b0e1b681ac958330f46368c6b058a31b46398c6b041e156c03281f30d761bf47098c70908b0b1470d4447888e211242ec073013d111e0cf8045088e15141ec4419808a027a0cfcbeb033e211420c484f9cee3822422c1a118e20fd463746d9807a38242ac8e668d0701cc3b145078dae1bba0cfcbeb033e10660d08e750831070627d81c0895701940e58c21175a30f40878039014e19a220cc85d18e1068603a83ea833f2fac22380eb089a01d4039818b031e37e473a84190ad215ac17582bd18da31ac0d0819f0896213a0d0cbbf185a334c66a8105089e0682226c04b013d111e22380751be9111e1f58df484af108c0594255872235620d0c2971089067e16282c7189d044e21583c882230f2428383e081d701c46d48017030a05940b483930956348a002c44b088e11346688ac115862efc6678c2d197a029c1d98e090396019437586ef00221a1434181130222001407581a1033e095412b86d89cef00443754e7597d604145d64e739ace38fa738ce3f0a6601043998d77079539be2ac83e09c7f14cc2c54cd799aa18a466b4e1b9b3e36944344e098856369a699cd331b3d37d663983fb18e1368e6b085709b3304546f181691aab0e4c6a0c4fb1a4534fe27181aa9a671bfc35e81f08ec7099c2ba82008eb315ec1f746518a92194208ecd4702391d562a48e1a8ea7065c699474d8b36368a3a2c3651a811d0e022809a8e5f01bc04d4729831a3822390c5410b1d1c6e1da8df48e3301b471f470b839236620d1c193034506d60ca81b4837706540dd470589ce3552324c6370c9107760e481dc83b707240ed41a5832606921e2c3b307890f1e1d983c6879b0ecc1e641b9832a06e20dbc195036d07d60e581f483df072c0f743e3876a0f8a0f8c1cb03e11ba631b8d3e8c1f18dc30746458c6e19121efc3b507bd191e31b86468dab1ba436a46ab8dd21aaa350c6e90d411b6e394870a8cdf1b6c337467f8db619fa336c7210cd91bf639086fc8d231c8434846bf8e861afa344c7430d111b363a686cc8ccb1d6433243338eb20cca258c76309611b463b186d08daf1d1438246818eaa1a02008c7530021143e397850e89631c6425846658e3612c2199c6d70665004633280108cdb19b4008466f8cde00426ffc64b0a9237fa720c5230b89384e2b3806d08960f82705c0671c8137460c68e0a90d301b470941d98a7207621e0c3c110d1367e0368dd0828718e40a1469f842a367a335c3bb0cd510960cb869e823f066c08f422d83a208b2100c1cf040107fe0e781fe877f0efc21241a9832e06a20d5c197035506c60cb81b083d307340f441e7839a079a0f1c1cd03c507960e681e483fb073c0fe43d587760f521edc3bb07b5169631e85a48cab18e432a46538c72194a1f7c3bd07dd0a3e0e9828e88eb0f0423a41e1839a07820e0c1990381071e0cc81c6837f06640df46598c721962697c3671a5d0f4e1dd83d2893b15dc24e4d9780fa365a11ec1d1047938be03c8e2e840b02041024d8d877636326a8c4e51aa139b60a8802c8e3f10446c146d989620ccc36c871e9cd700940684e698ae6360a6c0c41100ea3602176c411077a125c1764e679c1a0f82732c07301350f5e2a583d69cc709e469d827a895713ec2554d3d872234f236cc7290db13986148813e85bb01cc16e46bd8db61af272fc3af0645167e107859e9cbb108c2214e5b859e0d4a72cc3f31c1d394e0378e528ae315c430f4e5580e239526e0cdc10b15395e02584171b5139560b4801701351c4e20f84b10e261232729c09b1ca3005407d4e019c02162a101c1cf040608041678d84818b139c06242dd839e0b726f6c5771bd9393e39287078eb21c1a6d0cd4b073504766d084cb023a11d271ac2651bbd35fe0408d7e87970ecc1e541f3839607ca2cfc1cb0ab638d211ec59f0479393616d83209c97040c0494d75839e35d238ec4b10e271c4c3a6871c9aeb0b6c6ba42dd8af20b72724c5ed1c8f15e430f47378cfe1cdc2c54e3b831238ea6f7c07f1bdd12761de807f093a0fba160c18f0581)) (q (ReplayFast.packedGroup 6 0x14bc108858a820306740cc80790201366626e83670c8d333e690839e954729545218a9515462a1405384490abe019c7124c2f810230ba430c4070a6a085c6cc483d89ba3a8240fc81f107a02fc4304a3d947a04140838a0a947b283c0848a3c8cd30ff466743c78b36387a092cd770cd204941e341e980a607a2077c0a701dd28962038401144937566ea81f087c7018c1f142b58336065c029813a82830ad40a04e2d833606747164edf84b225d255fcabf00ae012c50c4abf944a012455f4edd890a0b0c718c05f02de38c276dc383073d06de0a481b6977715ec0408bba9db30ab40f146099ac6013476441e9856a07a2303c6070c1214aa76bc39309fa05840e14ed58a3a14443084ed3872605540df415789fa055c0e140cb8a9e35641ec80cb03611a8e35184fe86c70d8c05c81a49da30dec32a4eb389d23aca764c4e91d913b3e5b68cd9042233020f4c55103d13b2e2748eca9d830dcc7604ecd89c634d2765c1371d930dec0d646c98da21b2275dc4e11d753b1e1c682748d530dbc32d86a886330da418c83b09d8b01e40fe4ead9d5a1d6a33bc6770c693b0e1ae81d7060e0a72760c13703513afe2a681e49d2b048474a4ebd8cb619546bc8e678a92399c2e34ebb8cb635e226cc4d90c8d3ae62a681e29d6f0db41d84eb5843e08da759c37b1af13abe36086cb1d5d3ac6090847c9d5f08dc198829a8cef19dc3a84ead8e1211fa755c7611d193aa614282ba9d4f152c1ec4ea585361b2c7004ea3828a0baa750c39d1a6e191a74fc4e3084a06b402680c3026200b2366c3610d991b4e36986a69d3b15d40ff4e9b89c606b23a7cd491d251b6e23f86db0e9d1c36350870c9d331b9c3a846cd85361b343ad86449d2f358c274824b1af13a562fb82ba9d2713543074d2d89f634b2748c12703453a3e26a85ff0c893a362ff8d2e9d17138c5614e898aa2078a743c75b0ce618d2742c69b0d293a0e2a4860d0a46170a740c05303c135ae2a381e298a3138c6b54b7389c606ba5a3c07f07d51aa61c5831707611a2634486a8968731445a3806d00d62d0a5a3cc5116e601a45a34c5180be01840318c509cff05fc6f14e7d8a8e39ee02481e49cf305d45f186af012d39de08a8183009a04fa08ec4b50239349603b8d248d8f159c0f843858a6a00d433d86791b16177438581db088a0d7410f825a8667042404b425b8ab6018422281f304fe0e1419986c704b5392e22f84651c9539a603d8e68908b11e44224e738a8e36ca733c5230c21398602781e49c970f24724ce0d1b3d369e2a98da699af014c66b459f8a7e167a722c4fd1a452eee2a98057177538a60298551056a079a70dc05107a9382620483d89c0f154c02b83da9c031b7c1cf45a1847216841164df7806e02526fac5230a2618426f8c03100ba392a6e8c49908121d626e2c2ad03cd369e02b83d89b3300c42ab81090bca1cde39b80928927124c24784ca9807155c2f284491805356602a8df699af151c66ac2ab03cd334614a8cd099a714fc1e44cd18a7a076a089c53f0225333e2af8031021211246de4cbd8842169265dc28505d131d6040820298e31584030810704b2024c6e281f08b2715b4207859298df30f4101851103ce079414f82391b0a0d4c16a81fc987b090415381e0985f15ec1004c2d84720d4a615c05d1c161bdc048424d854e0932610c0730141300e70083e098030f246b3858a895701bc05484aa97c7010414981da97bf01a416281f2979315440f34bc78a22360a5e2c04900e62ef25e1c54703c92efe37a867103b5093612681e0977b15bc2a38bbb9c5208040f38d3d03c92e962a981e6909f154c0f2470384860792380c04903c11b666c582f503b51af66c581da8d0f04dc1b984e703591a1602185350b161ccc6bb8d8b079236ac213822f1be119be1358dde8b3f010c73081da888b156c10881f08883110425b84448a0f17742558869004a2f7a255c56700da177470381f0878739cc56042df8ab21ccc3988d771b5e369c22a83e08007000c5f54111807a10ac08842dd89fe1994392411188de1c0c3808d771b5e0442138c285056d08ae2bc820081d708ac2954065823e00b2001c00301d60194138841b0896019c1f982dd18f2158c1f086f91aee01cc6398417031e31bc5608743175909c600180eb083631b4639862d0c5e31e47248c76833f36fc1f041859c1a382a0b5c51b0b8503c6055822c81db357c6d940e78ad21c82001cbeb01d6106c075800300ca03b46358c7301d6105c1f98e130dfe1af437c856700ce0ed407881051cea31bc61e816b008a1d0c2cf801f18da1ca407340f181d60fcc70986f91aee112c03386ff0d7a105c6378ac10ace0ed40788c6d02d6011c04d8dd101cf2a045418bad18ee18a463c8c7b075e039a0b5cd77095630840208da7084e10a40b5410d8852369a078c20f1c360bfc40940ed98d6019c1f98e130dfe1af40c78c0318e50196075841118e100e66d380058a0e11ba001c0eb07e601c40c287431cea0014225806700ca000c65f86d91775000e07583c300ce112c1da80710e8639d41f981cb0ace384c37c86fb0dfe35dc34386bd0cde00e4299868501da03c400182591b4e0f2c5e284291786129c6cc8ba508f22f243a68bc680cb019420b8cba80cb019c22583b500e21d0c1f981cb0ace384c37c86fb0dfe) (q (ReplayFast.packedGroup 6 0x3bae5a9820716a13ba61518352850f0a1c1a94ee7842a31aa770c07102d12dbe5b7820b17313b660b48287022a0ada322c35b0c891cfe36e83a28ba71cfc2e944db86b2136a768cab51aa53aee0c381c29cdb0e0c6ed4e43861a0e8a0a9c1531cd90e260678e4283770e240dd40f589ba0d9c75d81a281e703d40794dd381c20e246e94ebb9aba34ba100c07d04013a7e30582ba9d2f35cc2da41b59a4206d274acd2107413a461c1830f199e2a12741cd21037503ce079802c9cff0ae415d8e7980a60792725c2870059390e27381b0826704cc0164e2b835a38ac0d740eb9aa603ac1a94e35809e2f0a715c04d01a9388e6a583a285130a241a94e1f8386348c03b80fa9c3b026c20e4c2d86e20a7c6164e0980a20f6a701c02502d137ce03981fc9bdb02bc1164ddb81c613dc0dd4dd5853e0d4a113c2271979374e27a81ba9ba30e4c1a94703809e1c0a54dc14d09ea06e2373c6e71535130e261843c89b316ac26c46e98dd213746ae83628bf717ec3964dc184a2088c13c4dad86e606b26cec4671c950476261811c85bf0fd416f411187ea0442515c3fb145531d62ad8e1e980715ec63a4a3187f6300a1e1c4010785031600a80c48197153c065453d8a7a28c2699c0631dc106de27a81b699a70de474b4be386be3a42089c03b02250b4608d82d0977f01447014a5f86ce297a586c0791c692bee0218cd28d8f01b43634af18aa23b62422c04110892bae0388e7e95c70154704424d809e093256cc07f1ba12b461de8dec8e3701ac38d4acd871e3502382c1970e0929362a78a4c909f015c4274ac586de3aea55fc4e91da11d66040875895770e3c0ab4ab786ce137434d875703463a546974aa789aa04a41b381a281970f4c27380ca94b3135c1b144db89b62962551c3771d3d2a6e18783a2951736740dc4a8589ea05240dc4a8182aa0e4c1724a7386b63a3a52fc4dd0349050e2e0814294b302ec0d24437886210dc265444580c211122cfcd8b0b3d293602a83da8c3b010c29f83ca833b066c0ce861c948f152470e4a318532076a515c06d180528966e081f0943b14fc0218a1c918f01b44634a1d908a0a645df4a198ace01b42ee8dd4941f010c66984271c39282e021853f1b5526be0118dd2902b20540ba8df30d61231e2b38d32903f14fc73c48158a7e2f8a408c811102a04a440e4811825a04ac40846b58d5a1a340a746618d6a1c2a30ec1cd009e00b225dc44b1b790d3629983c8849f013c1274343875e197a19dca8104122a12080c0571d7d03be54f803981de132425d833b0686153475f8245009e015c21f861d03aa040401c41d5954e28ac50e820f144100e61a18ebf00ae013c017801300a609140ea833b01de1d8c1a680390cc22bc410c8b0c8cc3207c2278660903f297c10c8a588cc328f426484bb087e065c02e866115d6293457d8a73014e10ac1d9840302ea1f9c4638091024a19ea330ca3d099212ec21f81970432207c5234039947a00bc55f8a0f141628c4215844f145617945128038869b153470a4343867603bc1a1834d14422a8c53c8a2a869b03bc19d8343069a29e456c434d81de0cec1a18a7915150d0e55b8a19143a081c510433b81de13241a184bb069206644d78a9b0a8238ac2ca858f01ce105428e851b0ade2b14125843f0b860cec716834d01fa01dc13782ef064212943308aba869b0d341a1826d04f20ebc55d433b869a0cec1a184bb002601646b28e2304da2f0432a4ac58a82039c2c7856f0b2a10541a68197068606740cc861d04ea36b413680d10026376a4d7c4c9067612ec2a68ebf048a013c76c8057087e26bc32a85c895372a6c50a4abb94722b341048ae28c3b390c30e4aa7954e2b1255bcabb0426083455b4abb95a2082455d4a9b9502085c54d4ad995d6085c55d4a8b84322a2a562caeb04222b42553c219041a2b62551c21504322862545ca2b04262b12535c17f0135093e2a6824f03c903be55180ef14f22a12077c0ef1516081c5354aa381de2a2c54d821514d503be0c780ee94f315bc390440d881a027a535c995150103be4ca80ef0336066453c807102c60b6c54081dd1dcd26560248ebe83bb106c2ca40ef954600bc0258049008a011c07785130a36265411785bb0b72290c5408a8f0a7e10ac53581dd0d621bcc6698ac107e6164454d4a6b94d60a4414c8e83154d26565518045008e012402584c9097610fc2e4833b0692290c5408a8f14d610ac559864b057e265455340ef954603bc264804b09760114023843f00920cec1a48ee9075e1724191864b057d18762a085c681df2a8c00980490c3a03bc137820101462a0420d8ee681df028c1f98013008a09e41298a430822106c54a8a9b1aca01ac2ac8a5508960414077461d8c3a0ebc559461d8a222a8c022804b04f218746d685c28c3b2a8c0238049028a0cec260834309760d241918321057e07e432582ef0a0a18742534aa39546026a774c33b097617242e385490ca914960cd819d0a4a149c0164aa381460fcc39780731d7e0d341a18ee901ce09b413a824b00ea01cc5518a43020a2952774ca811dcf2a141058a9a9d7f091475f4dc58aa23712772c5470b21210e357869e907320e405f88429dc71ad46d54ee187f20f8204bc21902e6025a080c26502013a861048092932b0a6423c89949c4b129425083e89c3f) (ReplayFast.packedGroup 6 0x36346e6c4c7097204046e684429ed318ec5808f6916052c06316862915ce0ab458045b58b3217842da4f7d9ef22c8c5134f7988023de27bdcf6d146d3de67bb8403145a0fcc65f4f77839a151c6b44f7580be05cc57a4f73955218bc5464f4f806e043239cc63d0c760ef47a745fb8e7217ec2d94f718dee0f7a7b7c49b15c318ec7234adf855a2b7c7b6862915c13db631d8f6896eb18ec5ba4f6b855a28d27b4c577092e187a202c533080a38826eec62919552c863148b208bbf18f42ef42ad8c7618e41568ddc9ecf126c30f4d698c7a18ec1de8d688be7013c121862686a318f42638351097e12e45818af9077a17ca7b2c63b0c72182a0a0c05702813d8e018810901253d8621783c89bef18f431c82451e412c8e1f98da695eb10146fb4af395e62bd43178b2295e718b45794b278c5a2b9a57bcaf70c5a2c9a5a3c499168d3d7e1fd840115f1177e2b985de9ebb144430f4f5b8c5e2c6a579c62915e532f61b78cbc997301cc65c400187ea10a429b83e100020f22512c55b144931ae5a98217042231aa099c12902663bea6f3c2f91bcd334627d838f03850f2e01b853707951abe3578cd09eb310842214ea180de027271ac0351d413736121884e9993090c71a4c7d8ace3732636cc6d18fa08245aa44199ea21062660ccc116da2e041038b7699833324109820d19813326664820919c13cb600f8f2c997b196c32a474b89c606c2322c74b0c8916de2db8cbc9d5b3a4c3028eac97ff01e46ca4b2f965e2ffa77fc3791dfd123627a848c8a7b00fc29e4f578a86385212dc21104b50e161088384824b0ecc0924ebd89c23af2283c0770a0d283e2a48a0e9d5f0d7475741a586b206926d0c33505d106966d081a49eab0e0c5424f5380fa378a0ddc0e103753d4600e801301a13d3e2bd852a998f10ec6634f4d89d219627a5c41d07760f3c2954f49815e0d4a6e8c1991ba1056e0ad8ef09bfb35f415c45cb8a9237f42e54e839cfe14743054e7b8a86151c15c460786ea181c32c489b8176226a704c54d1cf5321e6438c6c9bab1c1c23d4cdf949a0ae2663c54b1c112fbe5f7810517612ca60828107165132fe03a8cb98092027a351c4f10d4606e244fc0bd0172227a5b5c3831d052da61538dd490fb21f417c887e96cf2dac65c8b690416085c5b34cb996d608641078b6696d32da41088cb896d72dac65f820704262d9a65fccdf04122dfa5b5ccc7197e08345b54f1b8a9e182a39fcd1f0e7d392e1b981971aa6392c1a94f179a6e0e8a788c51d0a22182a5bcc1cd03a62de2786c35b1e1a19125bcc5290a322de26a4ca7306b6352274fc2bb0bda380e78b8e9e891313b424446c9803a380a14dc6c905353ae64278eb90c2611023afc6030ebd05660ac81f705d50b861708d849ddf05247774ddd8aa218325e9cbd302122e2240ac037102900a679c80290a5500960128f109823032409a81a8957f01bc55f80f8980b01146ee49af802a3c6a07bc04901350096012801f01ed00a64d7802901ed2cbe597821918092ffe5ff8c11042e2cba604cc0917fe082c60846d3870e1b4a1c4c37707113d1e76383b084430d5414d40b7844202dc11b4f45849609da7a1c355074117ce2bb85f29e830054012813e9e7f3b24304813e82870de40a14f3d86f20d4a79dc54f0c21170e2a685c28ebf0d7c3af8be29e73009c01080f68c63186431845d58a42149c2ea4f37804a034a366c60509aa04ac3664d5d97c63574749475f825a1d7a79ac28b05d10e9626e83a49e67038c0db4d698ada14aa099c1330d3935362a381e6980b084c60243a5874a35325f1c35f09ae04b40d14139808e04e254dc3871535046e08d828e974b015c5d246d3829a13d416686d303711d7e6b4829a874b1d7c1d28be29e63005c00f809a9df3009c00c80d2990f3be46434f2f862609ea157c375055e0ec2796c01302753cae15d805305713ca6022885c9e4f012c2204e6186e63982791cf2300920ada760c3f315f5398609b8e611d813c962c38e8f0bfe3a1a6f3c37f073527d64fa845f140d1d4634b86a68c9316b432446d58daa1d422bcc5790c49190e1b285ad0e8a379c3214f23856e3c5c0f24f218a9a17126e1c63d1b853c7e2a0858f1e3b146c2e2415f82be057401642898c760a225a9cb5b16a6082c5a84f1b802603ea55fc01501350abe1578abe9e331d0c022801d01a11c1609081768d0f1a9c099c69702f103161b9819709ce1a1c38280c5026636b2730cf171cc20ada78bc2b70aa20aea78ac39305cd19261b282371bce19226e8c2851ba11a261b28e8e82171a240854f13808e04ea788c07702c53c3e188808b02f9352e1d08d4b1df53c3669b83a09a5f34dc6974f0989ae3c22785c42915f53c2609484828d4304a43504f07862205ea5bac5770c41123630c8471029a12325b3cb7116ce08545ba4f0582122cc2157c2af1d913c0e30c8a8b88e213d45454e859d0a05f277dc4d71df53c061c883209dff13a46b1824b0cb13bf626b83591df704a40d14ef9841631f277bc1291a893bd61c783b09de712f406180b29ddf3bbc3534d3986ce34e2163cc85058e323a778c28505c93bbe34b817a9ddb070c03b8d229d57026c3a1804703512de630582b896df011404e4b3396de2de2597cb2f1662085459946a186ce34e43508eaa9dd73bac109820d18d5)))) (q (q (ReplayFast.packedGroup 6 0xf3623c83cc8bbf0b5472d45cf8a22146c2e345c38256049c4574573924e229c094887a8ae301cc71d455d80ba041c203809288df017c23744a38a6a162a237c03502e6084c04a43518a6e29fa176c3f51c923c2a156c4e11979071e1b3883c814302846e68e068143071c0e688e1014228ec7bb82ed055a30bc2bd80810e7214b42a8876304ca37ec1f8849709460d447b485e708523d3c37786d708de157458f844f14c915762ae844f164115763148a6688df24f4237808b11190d4657e8b11161e298458983b3006e10a41e485990aba113c2f586f30fce143a156c2ed14763ddc05088e1038e07341a88afd15b600dc29b8429039601841e486eb0dea19fc2b88093041a2bb41568b110ae62c3c2e785610b8515ce1de863d0c7615cc6af852a8b9f298456d834f068a2c3c1368259089e25d22e1cafd0a6e0ecc2e18b0f0b32199c2f58f6d1625170e13585de8ae328ec7bb80a111c2041c0848a610be6293a1a8c3511ed228ea1a8c2ed0bce28ec05081c71e9e35dc3998c7506a2086456f8ad286a30bb42f3842911c22502176ca3b1eee0ef405088e1038e18f431d81cd05da2ba457f8b0b006e10ac528804f06a22c642b9852b0aa22c6c2b88add042201842f9824314c6078408380930cf635dc422862f14ea0aac577457195d228ec1a88b1907bb02043b1435195d228ec7bb8b0b039a0d4456e87390aa22c6c040857b07e2125c6ee435195d20bb457f842b14a228ec7bb8b0b014200dc47081c7042231c42f98a6285db28ec7bb88e10ae223844a18a3b0142238410c85c315de0ab44e740a181420f747bb8a291cfa08bc57c854711c2071c31e81cd0b861c0c5838a4b0a6e10a453f86ef0e760bb42f189d885db18f431d82d9161215a43f4852a81430f7454c88e106a2173c05085c3145d02861ee81cd1066012447081c7068a0d2c20882ed01421c7c6d48e39085629ec4d58a8905922ac238fcaa1049e29122e7c35111c215c62e18b0a86a30d4454e8a9300920d141a585711c72028603a841105da02846d4818f05d115c621485e7151223842b8820f128115c603a8049082202840c78a8c86a30d441de863d0c7607345168a330ae614ac2a88a350c523dea1a8c1c70b32178c1a88a2d144e14bc2ab84290b9e28341e18ac10dd61bbc39d86d70b6615c4508871f143e0994617471f944e0ecc0e5820f0cce288c2fc8f6a8ae3178c2b845cf944e10a42e788e1069e0d1438185f30a2215445088a35089e1c7c1f88081143e09b476f471f892e20ba1a8c71f06a115c62278a5c86a315c402481e504860f740e6835100920794117852f00ea10a42da873d0de62b0408680411482104471e45718092178c2cc81c715fa14dc214871f03ca1c0c1178571149d1c7e03a85110e3d0d0e31c8342947f01c45354a25842201845124a3b87ba2a624eccdd71611273e58d86291eda32aa419caff0a9a0d4658083508ae33a5c53f43dd8c7a2b546eb8ad515260f74214842b11c2170c5288d5f0e050f7656a8a9311c20f742e18b0b1b96296c56d8537038e29846af8e130e061be45278d7714fd0f7656a88e107ba071c31e863b067a18e41a58833139e1074024857104d6294c03785d7013614440c58e0303cd15c61ee81c711c220cc4e7841d00922b5431c85db1abe276438181e5089609bc51f865f0ae120ce56a8a5b11c2170c41986390bce2b7458e820f06862bba2b8c63d15aa373c5498ae715821bac6bb8daf0e66071c31d8ae518fa121451d857115ed28ee54985330ab2071c5348a5314752ba647085c295cf019c225810502212b5655288e10b86112454988e1154210a44ee4a5d885a04142374a538092063c3974a4980ce112c7374833952623845738832927f04346b38ae8906729244708a5d106624fc2e18ad5161524fe215893f08f22c6c58280e7162120ce4708a5d149220cc215893f08f237dc58d48339492238452e8559038e294c23c893f1ce211944194ae98ab2179c71f4a539636093c5294ae78852250a53fc03d1ec1170e31e86390b8529265738ae9085210ac53f8a4895ab151c3818a5094ff014c2a387031d7e2942524c42b085238a453f8a491c52093c5778f5b161529265248a530c5e293a53fce2907ba071c31c892f0556153458d8ad514fe1072582cb1f089224f2573cae715d323844a14ae7885210ac53a824f14812b5e031803302ea025251dca3b0b152b5649c89370c0a249253fc0490556062453ecf31027d29762a88f6494b718f46e74a3b94760844572492f80a633520e3cf81038d238626384b9087e093c21e41c7838e2a72417c629146d071e6c68dbb1b1a0fcc0248f7f11c235340e38b05014601cc038882f14fd071e4708ba5009235347bf806f00e201cc0e383f71539071e1f984bf068a0d2c57e8ad514b629f470781c715cd23861f980a31b1a3e0c4708f81160923867bf80711b1a29fc039882f95ae01bc52e84bf068a0d2c0e3818f15d1071e0e382f1041e0b14172882f11c2038c4974f839efe0d14038807306963e0c1fb8f8705e20b947c58f89067a0d2c7c28a7c9f170cf41a58ad51f0b062c7c24f89858a083c4984f87867a0d2c0c7818b15ce3e166fc82ba9f072a747c0c3f30b293dfe0248f7d87e6027a7bccb0507ea2bf26c6c3f31b1a32fc7be4d8d9ef23ddc1f9840715fa) (q (ReplayFast.packedGroup 6 0x1eb600c802701a209ec0cb8519039e00640e880210a52074c0e6838b06da0c5c1898353013618e45418a89142e18341048aa90f5a18043d8415582aa1eca536cb6b07451df619a82e48eef17fc3e4415594ee05521cdc38b06da354a0aac39b0a42073c29481d30efa3b5c1c98a6d02aa1dda536c1cf003200840e981cd14fd1df61cd8a710eee0c5c13d4777817a0064010809b1e5e0c8c1c583ab0eee022c50b8a151aa51dde05a8a6d1ada1df21cdc019004229ec3cd8a710736026c3bb808b142e28543dc8a6f0f6d1ee61c583ab1aa50e6e18a83170f6a1edc1c1835507361b7468f8ddb0f7129ee0e780190042074c0e68a7b14ff31b4540809a94f70e4c76b8521039e14a40e98a7b02ab055430f82ee94f7066400c802101361ddc0458a171aa60eac13d4a77839e006401081d3039a0bc4775809b150200840e680b5004e29dc01081cf004e081c08280f917d929de07c8e7494eb0e441364a71816a008401380f917dd29be1cc827a94db1dd405c877692cb11a422e896494d702f405d88b48e3b0e3c27d8eed19a22b340cc863906de2b1432d83b1047a1c72534c14d05ea18641c38d308373333c0dc46658c6e135433241bb87063a540dd4a67872a350200dc395003529961b684e316e629840d64a6389da248a530ccd114662b32520cd4514822a1252ec1210d3634e200dc4fb1a82006c0e14a5b87061a1e34381b894a70c3c1ad897494a30dd432a4a4f86b2352a453c4d7025a229a525c1491515290638486a6947b100c3764a3b85b637ca0f9c0350412018477181f2946702a4026801a931f213c704844086c7388c1b1495d89c213ec1bd81ad16e618246a081c30152006a35ec03f0b1639c4399812b0d7924fe0b7895c927701ec1f5493597f2041c5b14923899a13fa442c57504ce177c0ff487f8a66155c2f0842f18011b660288cc707b6153c32c459d8b3a02b41df401b80363492303c01b0c0d189e00d8e4a82bf006c0af41538036054a062c01b018903ce00d80f281d7006c075419d80360672295c01b1545131600d8dd8827b006c09e44bb803614aa016c01b005911462018f0a869f156c0308213006a0d3c0f9845105fe0252228c5350db219ea1a7c0610a6a084c01a86b70d76362c33e81db061202521a1c24b0c4d0b7e0308385144d0a6608384ba852f014c5de41918ace01b46ce82df094501961a1829900ca064414b8b47052e0d141a582e516ea0d3c491845108022c0a228c40112462c9a1a7c297068a0d2c1728b7515e50a5e1a58dbb0afe21fc6fc804b068a36a41728af30c7618842888db483230d0c14c893b00cb01941a1834506960d3c1a184c508a20a6449a829703223dbc579419181420d2c19e82b7032229ec4428a1702de29b249ac0a106960cf415b8dfb0afe18ec31c860d124624d2262c45106860a646fd857f014218ec19e863906961f8426282b91ab2182c49ac5491bd6028454c8a83142e2a4c5508035127d13161a182990c72165c7b9445180ca0d0c14c8dfb1b760d141a5834f80e6366c4cb406586860a646fd81cf0afe0d3c263834b098a099c132845100e63ca471e898f0166019443f44519b7615fc0508a99154a295c6f584511269263e050833d069601cc71e82b7131e2a34541829314d9019600d8e57009601924c7c98f15322a942288a56934711c426a8eac9333012c1ea499784560ba40fe495d806a017c04a493b927602844cb895d1579265e0508215041e2ae24aec21504162b4a4adc95d132e255c2d5895a932f16c42d6899692bb26644ae85af13450a662ca8a9c852f028414c8abd15960a5c537429994ee0a5414c8a70945315042e246ed82261bb47b14a2780c238d2511c0a10422085c55c49238c7618e478d434386862ad243fcf5f1ef121ee30181da90bb27bc4be85d114091fc62b5861e82ff18ec1a2834b05ce0b942b58f66813b011c038817f01391f86023885c8fbf06240514301860225d23b3cc4116aa05bc61145c38b8621fc181887a8b870c2418789228ae7170c2b94741998e3cec32c43f7802e1d0200dc76700360fda3b9c3591bcd006e252877300361f7c3f084590fe11f7e22f84670fbd284668f8f54941b0d54180839e902b084c40a44b98972201e25f85048ecf1d9c40349cf8716273a4ecc3131b21273e1898cba93572ccc104821719d11f9e3f38c7a8e3b0b441a9451f87f6101c5c5451789aa11c40958eac877b0e4c0e143bb8e3a350a011c0230776344c3158cfc877718a43178d048047340c68b862d1a21006e28f8517077a008c00d83bb0b1e387226cc35b09b125d67aa8d211db51dae1ac81328ecf1dac22d84690ecd250677d81291d091c9e393839e927b0c4c1d848e1824e05e2457c6031a89229e5f1870d08fd223669b8eda907b3a6431a41b186f606c2419c61918b120be1b4882e85770dd415d46d384fe0bd430c86d28e9f0d843a7482f850a0c4c15d47e9850a0c4c1c582e48fcf2d941048c848fcb3bac636476b8ed611743f8473d9aca28f239cc38f1c891c7e31c865e8a0712cc0d6447d9c9e11f21fbc7e5077a1c7c1fb850307ea2a521fbc3bd15320fdc39c8a9c8a07140c39e471f87761c7a39ec3bd0776326c1fa8ca28e730fcc28f85170b191c7e5498c9b151e140e28185011a8d17ae34e870908f911e62fb812101e9) (ReplayFast.packedGroup 6 0x20545db8435946630a21e6c01307d50e861bd8f4c802f005c009816886cb0d9478b8646870f0e1c3cf430186aa0c021cfc0a117750a5e0508296873701041e6439784323dd21c2c52f0b690df60238a3e86c71ee44ae433587162762195c41b0fc10b9e1fd8a48858f02845e242bf886a1672113c5bb044d09b60508ac884b3028450d41d381422b1a0e3c0a1159d06960308384824b010409241a386de3af20c4c0a118590606109881e82c70284637416181422da20adc37b1aa2170406783891c5237020abc72709fd055607a87da823b18e479e409f84a6149c29085d9013e32c2015c7db039e32141be83350a421464010802b0a52074c0e6835b0f8a0e541c88621196e182c65a87b116f20afc1788121073e1b7c34d8d390f2e04dc0b18c4d05921dfa07fc09b0cbd027e2e887f481371dbc04d809e81a702e44b2409f900611743fa409b81a6026c3dc809f023a0e541c882e706fa03fa08ec09b02aa04743e2415581a6027c04d87b906fa1e0418780ff82b60e8a04fc0d30732026c3dc809f01fe0e5477f827681ff034c04d809f01fe1ee41cc83971dfe055207fc09b0f720e4404d8ecd0f9a1fec069809b1d9a14a41bd809f09c219642d38ec91ac602d43a087b906fa180c1aa8ecd0eea14a429086210242073c0e68c8b192e32cc63b8c81073e06240c0853f0aca1b7c5b08c4905923abc0f940d381a6196c3ed40d38fb6026c1bd87b90c72149c29085290736068c1c686210bae3ce40d2409f8a3214a476686108137034c04f86390032074401081d302c203fc1c5836f0d520d4c04d873c81ff008401380f90baa071c0e881cd02aa03fc1bc82510b82055a0e3c1cf03a229d20abc021004e03e40e38ba10176055c3ec41c78baa073c3b280bb175e2ed412c87c482c314a429086210baa008401380d301f2073c0e881c704da0df41c687db02c21e5a0e3c5d50042009c06980f90c72055c3ed865b06de06960e78ab317f632dc6588c851aa609641d382c70f81055e2ea8021004e03e4538816101fd034e04f84e10c7207440e9819909f6068c28280d3034a0d4c1be839504ee1f6c6a881570f2d06960d1837904f5068e0cc86390ef1055e1ac83a10dbe1a6c26d87ea81a7066431c81d103a60734325864d04a234a41a9409f94de006401380d301a2170431c84e10cb60de46a881570a32074429481d3087a13241a986110346129404f87b28347006401581d3039a04ec15b8f0104f1055e280815682c30d641d0815b8dba347c3cd41578032009c0698519004200ac2948df907b2127c23a84391aca29540838a14823b13ec3dc838f09d2094c31c81990a4e009c2c882771a3a3bfc1df84cb0922047207fc7930f121e1407f878e81eb055c0d2879702b620340d180f502c2071c3df416182c20b9e18782f90ef505860e781cd05ce0cd4778816106c503d6406815701ea1e5a0d1c80d02ae1e5c07a880d02b61a543cb416186fe29c40b087d482b70bc40ab87970f220e8a0abc1a502b61e5c195831502ae0bc41ac85190a52182c3af87f909ba0e7c36f869b0eae068c09084790f7619d43b4475f8a3214a430581a502b61e5c195831502ae0bc41ac84d7073e1b7c34d81a3024211e43af87bd0cea1db23afc797034a056c19582f1062a35240abc37d02ae1e2a195c2f10f620d6419587f90f920df41c181570f450cae1ac87730f962f8c3af869b065638023b9c3590f9235741be838302ae1e720adc15b034a1dcc3cb477586060be43e34773901a1dcc1be838302ae1e9a3b9c4dd0f623c320adc80d039e06945bc833502b6055c3c58797039a0d8e26e835907420d8c78647658f861e8407087648d2b0dc417340f58eee1dd407a447983a6073416943638bee1b7c52e82bc85cf074c0e682b908f20ada0d2c797034a14a4290861f101a0d8c0e781d305e20c0c17387d30f990d8e26e81d1039a071c3df83630d361d5c52f8d990c1e02d42d38a0d0f990d8e1ac81cf03a61a5436f8edb073e1e9c1be8d2d05de1e040a2817b0ede022c3d941c789ba0d8c3b741a58a52148430f879706b2074c0e6880d0ffe1f5450f84dd06fe18643b981a5038e1f2436f85f70c021a6c3e68d3902420afc1b887bf046a31e250fc2f90fa91da63b68e8d0ed128361b88250911b082c50f464589aa17fc32247d3866a2de23e8c35b0606223430746cd941a0cac36647c99a5e0e7a3cfc14d1e051e4636f869b0f023bf43fd478b87060dfc3cf477f8fa235243e947758f161dd43bf478b8f161e443e441b189d206c23bbc6010eed29de2008c008ef30e3c1b78d528eeb1de409687748f23049c3c84a45839e008401581d302ca3c540b4459189f6008401381c103860e5407d409f8a4214640e780190042073404f859105291e6e52287a6852b31ac5a98c7f041231ca149cc7b191e0a4c14a47958b5a1e6a3c3c7950b5a1e1a538c3830f4d28367498d3714190a5614a80f48f1704a4095878a94b713d40a48a5a94df006401380d102863be2522c76f1bb61fd2521c5d504d91ee60cb863906f6354a3d8c7b10eee1f2a3d8c60110191eb63da86010f790e6e0cb839a82ab1ecc3d68155039e00640e981cd004e1ec406880d5032e139c13d838b06da2b0c1728d53147e3bac54647b1839e07345d68baf040e2ec23d6c1550f5a291452187b904f5))) (q (ReplayFast.packedGroup 6 0x25c5ff8d95185e2fe402d80731942112c5b183f907be1be46bb845100a1025e04b810f86562d8a06dcf571965025e02b8cd718f2025c002c107006632642018267195e113c02884291e16178c00240578b2a015c2078ca080af0fcc0198c9900ae2d8c01b8c8d0ade018c06d8bff04022fe46258173126a08ca06dce2f191a015c5b1810307e6036a081caad1562084c63c80531786353413182a31a75036e5fc8b6300c600cc64c8037126a112c7b8809280af0df455682c718f2312c3f083f3082632840358057012f38bc5fc40578066326422583df0df235dc785805194f232aa019c033012e015c028841716c501460198051012f3844654405180a2036c7038c7880a3014464181031942015c1f9808500660f3c06d8c79021e24bc03c807d191a2fe449a8c4b05ce1bdc04b40db80a2320c0818ca10ab2085c01a825b17f201e4087405180ae036c1e78141006601444978c7880a3014433c85dd088a094c33d8d8b0282084401a870b045e32dc1d7827681b7084402b84091c0e32840c48c7880a3015c1f9808500a231e451380db126901460a0805100650506108805707e600cc646834f18f205040d28bb7048607a40064141806619e42ee8c070c5e312c6598115149a07a468e8140834b01841f98f62821f00cc02a8aad021e086410b8c8d02c631e2087c10f0ec632ba087c1031942018c51886690a5e2edc6638caa8207102402bc0331ab232cc3178103191a043c5b181a51906015c1ff82de80af069464181cf00ae00cc6ac8cb300aa063433583d91d4e24dc2888513095a137c2ff86031272181c49241a5821e2d8c203803300aa3a9c655810f16c601842ad803500ae00cc6ac8cb30a62036c2f389350e6d06262ad80350a1d043e3ef803280af00cc0878c8d00a231e410b820b16c615c464140518aa624ba019c231195200cc646805100ae043e10a810280af00cc6468231195200340288057194200cc6468231195230a46fc8b631b4e0ffc56b884318f1014602b8ca100a200cc6468231195230a41f9841716c608640318ad70cf619e433e8d8b1b5e1cd434f8e6f0c5e31e42248cb3196e32bc087852f195609146ff410f8b161d342ce40578812015c081cda718f1015e0198c8d046232a402b82a516c5015e0198c8d046232a402b8c8307ba0d3a02bc4091bf501460198c8d046232a46148aad0ab2156c2ab8ca1190632bc204839f15b21d64341826718f2312c2428b63040a1a7c02f816f021e0b0c35a4033846232a4019803f8ab20f146504033846232a46148aad1562014464181a516c600fc0198c7900ae154c61e839f02c61c0c0f28ca100f201f45db823907fe2fe46258885020605bc14c403f80a2320c0d28b63046232a429a821703b21d8c6578189007e10246508063146106261188ca9034a101c5b1403f80a2320c0d28b6303b21d8c65782311952085c0c48bb707ae32ac2cc85e10a6a30a401f81c90f5e128c3998d8b0e5a14f40ed85e919660a4479d41d9846232a410b8c29007e01e40408bf904b632820d2c04b082e063c610418980a2320c61481a5196637e45b183dd03b206220d2c051190608c46548c290a7a1ab434681a509220fcc1ff8ca11aea38e43ac8edd18950696614853d0d6219f40288c83089a2d8c0c4c93f066632dc625816d075e3932028c231195230a40c48c790416136c2268b6300c2069400a801300a22edc2c88cb30a7a1ab435885dd0cfa07c46f8825301f62fe22c8c1a500a22edc0c48c79046232a410584db089a2d8c0308f6303b308c46548c29007e19ec6c5870b03b2153e1178cab1bfe32da0d2c18918f208c4654820b09b611345b18061185200fc5558aaf0b222edc2da8cb30a9e0f642048ca10cd2096c0d28f628b6b01841188ca9041630a429e86b10cfa3d8a2c8c18918f208c4654820b09b611345b180610a6a30a42c88cb30a7a1ab46c585dd0e6607c42c58253196e0ebc7a2859d8bce32aa2c8c2311952082c614803f0a9e0f642048ca10a1f036c12d8bf889b70f74248ce5916c50f7611884071951062659182311952062410884908313015c2a981e5155a079c0c483a71d7e32ac3818bb71b8a32cc1188ca918520f74248cb63089b105c70743dd8a620f74199867d0e6a179c2c543dd82da05bc19082d718950f162ad855719060f7465741bd81f606f47a442df9bf6328214ccc2b195d096e1fe82988467112c7b88090846310542ca40db85be2edc02880a9177e32ac2f380db16c601bc7be806f00a2082c2ad85350b161cc4255840d1941036e16f8bb701522efc65585e7041614d406d8aab155e00d42038c75144a1ccc39882531b16177438581db046608c412d8a2b194201ec6ef42df81b62aac55783c516c60184203810910c20b7a1e2c06f082e1132159cbc1196d0a966fc800d8c5e32ca003c007185200346598af11d120acc1528c8d1e4604be10c8b62801b01042ab8533076617fc2fc86010c5e143c64681cb001a320c0978d75189605bc6c08b62800f38a47408cb3055618bc6464001885216642f28557080214cc1d98449092200040868afb078a1be4003804118f217ec6148e291965124622485990ba61baa1c2c683195e323410a8c79009226546558417193210a43178cb31c522f2415982a518523c8c020822f021a35cc1c244798dda) (q (ReplayFast.packedGroup 6 0xfc32782ab0e6e300c14a4109800a32a40198c99007a2d8c01b80971aee0d3421384051b1614cc2c3842b0bca04345db8caf195632dc125859b0e9a171c659854d0c06076c63c4103800a32a40198c99007a2d8c01b80971aee0d3429985590206320c10881091c7e00dc6ce84531b7904262ac80630e621cd46d7867d07c62bd4242816d0951040e0028ca90066326401e8b63006e025c6bb834d084e040c646862f196632dc0848f4f195504263258a46820700f45b18063000a32a40198c99006e025c6bb834d0a6604246578a3108560434081410f800a32a40198c99045e091463c82171415042601e8b63000a32a40198c99006e025c6bb834d084e10146c58aad156215d43b1826703fe007400982cf05aa04246558351176e091c06a41098066326401b8005195214cc5568ab10b363afc3288c791966085c43d4103976e32ac073c217049e31e204bc03d16c600146548aad15621adc37c80970432084410b8c8d190631e46fd8ca101b632bc3b180a7003a004c74e8c3d0b42177a06dcaad1c162fe413280791ca2058a060c06100be320c6ba8c4a814f0014654825304ce1114641403f800a00fc65440978e6619ec0198c99000a32a429980970b1615642ab8ca1014e32ba04bc67b000a32a42c080971942029c2f28cae814f00cc64c803d16c600dc0028ca91cd215745fc40978df219ec0198c99007a2d8c01b80631a66117c04940579aee362c57d8a0b084e08bc2e5403d806632640028ca900ae320c3418caf012e3ca45db803d10fe32ac65c8c7900e638f46148a1d014e32ca04bc0051952025c63c82150181025e02b8cb91905015e0028ca900ae083c060405780ae31e404b8099932a32aa04bc05718f2025c65f8ca0812f00cc64c80051952156c29980970b161ccc6bb8351176e1cc46d785dd00da1b1c73784ab17f203944184097800a179c6544057800a32a42ad80331932082c04b87331c7e16740028ca90416015c6508075013232cc71e8c29014f029c060ce0f1919029e0028ca90066326434f8cb70d62192c3798a0e813300cc64c8a1d1c7a30a204bc057194201d40198c9900860014654820b155a2ac46bb8d8b069a1c2c213822f012e32ac2e485cf07de2b045db804501aa035c0568ec9034e124a04bc005195200cc64c80431aee043202dc0331932010c0028ca90416156c29986f90dfa35dc6c58735069a187438581db1c7e109c11785af0522180c6558e671965015e0198c9900860014654820b0a6606444184025830a32ba002c00503ba2d8a002c0331932100c0028c8300c200cc64c802518f208243768bb700ae32bc02d85931942112446382ed04a632ac048c24b04e9016e0028c830ac208240198c990a7e00dc0e583b30a82150c6558cb308a210a42f185990dd61bbc37a86670e7619c42d985fd03b5015e0028c83004a31e41048033193215a40738db3195616542898451081e1bac50c8ca0804b151c2c98ca1004a323466b8c290a8e00146418061006632646648bb7021236cc65784491b3e044437c85e31aee163c6558cb7108a14743aa8cb2804b001464180610066326401b8aab155e083402d8c7900ae009435b86bb1aee19f437e809502da05d40b98c29189604546f786b3194232cc63e8d9f0a7613cc1e48e21083e134c23b83ba80af016c63c803319320fcc1fc8ca10ada3b92012c005190608340308033193200dc01286eb0dea36bc33f8095012605b40b98097189637bc6508c7d090a141a012c0251942015c6f78c4a80af016c63c800519060834030803319320b145ef81ef0ac2094c65783c719560d446648bb6804b016c63c8005190608340308033193200dc5568ab10e321b1c4348c4b04a60b0c04886ff0cfe015c04a8093185205b40298115027e0a8c1588025012f021449a402580ee06f40124091800a320c10686c704a61c6463e8d9f012232ac1e38caf0ba2254a048c4f30066326401b8aab155e14dc1e583c908e2134c389405b800a320c10680610066326402d88151852024433d8d771b16282c117803319322bec21380051906018401b86ed08a22edc655804d01320d0c6578c7117f102460028c8300c200cc64c805b102a30a410682f1006e021423780950126312c0b681151bde328449a8479003229142cf84850df231f202dc0330806326202bc3f915ad00160028c290066326402b8b630806036c04b8c8d030231e402d80411c5e33245fc8bb700ba029c21580910cf635dc34083c90182142409240db9c5e24d204bc05716c6365c625805f00663264201805b000a30a402080910cf635dc42280da80b7015c5b18005185205d40b78c8d1b2e312a02bce2f17f201cc02b83ed1941015e0028c290ade015c20d8d2b1965015e0198c9907ea21143758daf1c1601463418cae800b043c0198c99155a021401b840300a2312c02f800518f2335c14b8e29191a01e46598173126a14ec048867b1aee0f24214842b1956093c5db400580a2312c02b8c8d1c5e2fe400282b280af00cc64c853f080600dc109805708de32cc33d8d771b1611442a78daa80a30144242856f00fa016c1f88ca080b72ab403e829718f2365c646856f0402040c08a80331932100c01b8085039e018c51e8479176e24d402680930cf6060c2cf405788de084c35740518066326402b8cd718f2) (ReplayFast.packedGroup 6 0xba087c0ff021b039c3fe41038e1a3bea07fc1030fba203c07f87fd09ba0ecc1dc8e8d0bfe36e207fc0db01fe1ea2084c4fb09c61412081c7dd01b61ea432d836f071e33441d88187093e1c7207fc06b0f3103e60718a6c81eb0d6c76d40e787660ee42ff84d51b7229ca06dc4a50f06127c0738707100213d406d87170d563d5407a87fd07661f7415685f7018a3c240908e8b0f3103d624f80e7100213d43fe819507720edc332880e81e717fc26a847a81cf127c07384f709ea1fba073c7111002036e1dc83b50292122a069c3691b91031624084af0905030606080e501c22442060c97701c623ca059c2c903e5029e11f8160814b0c0c366409f850a0aea04dc2f905fe0bd44414099809a3cdc09d409789f6017c0e14095845202ca049c0531a9901ee19f8d56801b0034519401b801a006a03cc00d14c101ae0068a6480d300346b44061801a3d2a02fc00d02bd016e006815280af00340624051801a03ca024c00d0a550106006813c807f003425d402d801a00b201ec0691c3100de25981c2805f1864000402b9d9e00ac6738209172d00ae10b820b16ed00a61ba8610804f332c5c1820919c500864d58b331986084466d401d9a32051c0da40198d2e1b841d1400d9012003404d880c801b026c006865f001a1dbc04d801902aa11a44fa40198136003400c819706ee027c0158ed08033003404d8277003a00a4129801903a20084013802f0b5a00dc0158ab50c4d00de28c85290c1a1eb465a4033872a13ec75d402f8a32149c2e28cac8053003407f401d801a026c3b78019004e034400e866301ea1edc374878c803b00a407a801c8053146429385c50f6e1e342d680b917b9007628c85270b8a27d46568bb901a61e1a006c09b001a0dac1b68369075a0eac28c85270b8a073465685ad0f0e0a4c3da400d803a00bc6a984bf001a00a40138e1f0f4d00be01481990f4d0036014809b0a4e146413785c5001a06643ca8a9e801b026c28c852704de171400e81cf1aa600343d9802f04da2b741038aee801b026c28c852704de17141d7800d163a16b43d54029805200740d98021004e03e40e781d1148500a60d9801d0ede149c29085190a5200a43e280e114aa295c6a9402f8b5a1efa00ec5290a32149c1c78521071a00a41c583a90ede073c3ea87a70f8a1ecc07081ed181500362908519039e2b940e3820b0b1e2c5a003c4e50cb1001621583f515f6383438d4001806632640028ca9080200cc64c80051952001c5b18037005e3234000867b1aee0d347a78ac1084e32ac5db8cb704961724325800c800300140198007007a107464c8b63006e0004654855d17f201ec01f8061190615ec00e403f800a00f40198007083a2d8c0178c8d193232a41cb8c4b093200dc000855d17f202547b1816d02ea2edc5228434805f001401e8033000e107464c8b63006e0004654803f018200bc39987351aee19f41a68f4f1582024c2138cab176e119402b8934805f001c5b18005007a00cc20e80c1007e32640008ca91c7e17942f38caf195632dc1d7802f0cf619e46c585dd021e029c139402f800a00f40198007083a32645b180370002024c7b18935176e01ec33740258a06070a00ec05f07e212646254007800200cc64c8005195214cc0038cab0bce10a400e858b14ee0f0c398802f0082010c5db85dd185231e4121870106fa0aac6258c8d180e062c7328c82803b0014654855b0aae01446414007932a31e40038caf0d06320c02d8005195200f42088ca105ce372c5fc4007806632644ca8c79000200f40028ca90a66155c003858b0e6236bc1e18bb70d0a2fe470584111941001e00285e51951000601e8005195200046558007195e00745b185e50049007600e8c83000a32a45568ab10432085c646809718f100960008cab003a320c01e8007195e00146548033193201cc0128c79042a3234208818f19421d0c2248bb702262b9c3758bf91b5e09947378a3b00d6312a012c00101310076002801d1951001e0028ca9000e320c00ec21104162d8c4ca8c78800f00146548aad1562009404b868318f2085c5b14001807a00cc64c8005195214cc0008c830422082c1078b6318f2323402480a5031e10443978cb319422fe42f3842905ce2b9c37c8bb71aee090c309839b055630a2000c03d006632640028ca9000e31e410b8b630d06104465780011941001e01e8025006632640028ca90a662ab400e8763195e17842cc8163009e2edc1a8842f0dd61bbc37886f31b5e1cec34582d90b6608bc00380db194100960028ca9191a0e14097401d800a32a40198c99155a2ac400e801300f201cc0408bf916c6328410c8c8d187a039c1218239176e2214012835081cf30f40f081e5053e14442898d8503fe08b42ef40978a9a091475f81e3002a004c153829f0406361428d822d0bbe07f202bc033193200146548533018217cc1a18af518f2013435e8c28807b32dc01e8b63006632640028ca9006e025c6bb834d08562edc0868cab01ce042421384050a66040c65785570b161cd433e855d17f2015c2f98c7880af362c0198c99000a32a429981db0c0632cc325805681cf00140738ca8820700cc64c803d16c600dc04b8d77000a32a40868cab0212040c65084050a662ab45588e690e9a2fe449a8cb300ba18bc42285ff0c06323461489d31322))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa20e6c1cd0b29098e1318f26836b06d41bc438193d604a4466423f86d208fa05dc9970fd102e605d80b912ad06d60da817502e6307a1bccb4f171205c459f43758c32214a006c4e7158600340d743659a3a09d21adc619137107ce0f9845d08b621ca1a8c8950d4227b20f9c1f310c90d3e17c834e84af188c00089730c3225f2112c22504ad0d3e30c8644869b121c651434382420e2210cca690daa18c20f5c1eb1d4508361a1820d041e08645bb420d99ce08345cb434399ee2e041088ce0868301fc0b2433f822a371a16fce43061a0b7a19cc4f30c32350a199c3370ef90cbe18982851cf6163c70a856b06690cb61878a5a86530c54194432b9daa364a194c2851cc1043e238810e864f138432d8504839711c40e542ed8c0a229a114c339045238aa173c3790b7a150c32c42df8b0e20f216ec5c3060e173216cc88f112e119440c42d58d321c3c6a142cf862609c2163c08b1e0d0b160a58149104d0aee1ab835512bd0ace6f08f35027d0ac60cd813e855f18640c042a78c3224c2152c61912010a8e0a5814912010a6647685b112390a5e1c88dc8817f206c05f882485270c8c64785c3060a1732146cec90c720db40cb838b01a6066c79f4289843e192205ec0bd113509ce2d585af11dd09b62d585af12c503a618488e081cb03940744151861e05420e4c2b10391034e1c580d284c701bc3a141b9870606e212dc16d0ae509061c0838311e903a6420882d01d2219211fc38b127908ce0058c26832306442c640b38aca02ca0dac1b518b508b61e8841c82bf0e2c00d40dd81be03740af42178c062452109ced50b1d07fe2598e0481cb039407081fe81cb244c07288f4840b321c101c203041e3b9a101cc73040e31fa0b5c51102d5066e0cd8d8683ff038c4bc41fd896a130a0f9c46913f107be30089a083db0e047a141c7838e031c01641e99022208440b8127108d078e2dc8df50741026e0f4809b03c507a604d830f060622020f1c8890612260a0f0c9c5131617fc4c341d985fe24b20e8c28505dd073e2df85bb007d071e0e3802c839b105422041cb8bfe11fa0e4c0a11dd1071e26282568193030c06441bf86823bb426241bd803e004c09f41b582de30d20d9c04714f906c603584a6834f0c3c7118efc834b0e541b141938516091a064c0c90059061e05e85af046d0546301812b0441016e17185f50af100961ca822306ee064c012818700a2016c7798d22804b05440988024832b1454720419386ee30420c5c587060e18d20c2c23904820d4a0c0c2ff18b100761c1801c82c7028c5b3401b8c760a32008c4e300350026004801082c30024333415f801219b20abc377012d053e7358164828321b4502845f13dd0446144861e81e717fc7438e8c81cf161c76183070ced036e4e78f530669025e2718b73035a01341c9809701523502007c65b055d00260b1818b00121f743fe80e7101e06543e780f302c613441d983b9124605040ab872502420bc417c87070fae027c23d4009801e00243d48abb02c203cc0b184d103260ecc1dc83b5076e044416e8ed31522061454b400f81e6058c3c187fd0252062c0a04009801203cc0b184d1065e0692004c15f02c603cc26880db07660ed40d286a315222a5c24b8409095a121455783b5152e003c004816d0302053c1648dfb150d06061da8a970a1a142c34887470c360b0c1648e39150d057e0af8180813f17dc04f418182c61f740c0880082bf058c27880f309a2069419786a3028a13fc391870f07720ed4400815f091218543fe87d7032a273c3e7416182c2058a0cac0f30772043a006c38f09fa003439c410d86aa379a065c1910b1d01561bd8055019604340d841918a8615041d041898b5a0d920b0c4ed0321015602a8d591d4e0e820a0c3b30772133423e8922821b331c1d040f381b6201407984cd0ff903ce0798799021a203c0a0879907720edc0b081890f52065427882dd09d218e40cb83b3076a358c7648a91152e124c21984090cd5062627e8739071e358c764800d801a070a0b0c7dd0f32062427481a7061e05820c4c189034f062c0ab418986061f3a0a0c0f310010436400816303121ea427e84cf0ee204343ee838f0ffa3bb40a087cf00ae118c3f641a587720edc0ca84f105b9064627787ee831713bc3fb418989e206540c4415f87720ed40af4189876e0ee431b84cf05b9061e1ca8051037d06063fe84ed07660ee426689230302055c392862b1ba9055e1dc83b709fe055c3918329064e12c2079c0f30ff90616204893a82af0ee41db8157065a0cbc16e411386f613a436c81b100aa29341ed854b074103ce3cc8113101e036c079880483030ee41da84891ae2298a079c4ed12461c9438380f282270ecc1dc84e906f6058c27684cd02261c1c6d8416381b62012062c12b0189050e32d814281e70ecc1dc80f282c334d43c141118222200206dc80b01b6115c3fb40c58c0603120afc14d1536195c24541558cd6386c3a5401b86ee109406181ad0192006a0a9c3d507a6004c5e3414187660ee474986051b7104f6311800081b7036c3f1412f879a0f52092c7150dc9044e75881ac81ff138c1bb8425001a06b206dc4a501b603fc3c1410f8c06229a07fc0ff0ffa0ecc1dc84d7025217ac77e40db821e127c06d87a90f32203c4008363072604463eb802f8c46) (ReplayFast.packedGroup 6 0x4e66118b551e6204e210cc5111e39085e10b8c1d18ae05d45a44217842e30c40b78b80842f05cc0b88b3a836309cc47585ad121106ae14c8906831705240a588fe80d70d2c05082b6801b01ac00683b480373a1c320400d803601ac006818a831b0aac0d5401b8282006c0d8418b93ae063422a818a83e7112c0f041e386b23a420f0c1f308d9075e0f9846a831b07cc4f8418b83e6278a0c3c1f3140d056645288d71eaa21e20a6c07f00e2107209bc84903d230ea02fc05f1a9d04d627a8149149629043158686826318ec31e803e824b138c6d6410d821a23dc2ff88f8821b180410b40e781ce2524300892681cf17fc30189288187006c2508140806f006c0a08025894206ea00dc01b018600941c683191d963b3432e402583e6006c766802506520e1c0f9810d0036030c1ca8d35006e0514012832901ce3b3414883b9136a25ac4f989fd0c320dfc17c835709e6350c092839c821b07cc00d8ecd13ea006c766802506520432012c01b1d9a0dcc0618223004a04dc0f6810d84820eea073cecb003501261df86888037012400d89a508be2672024c01b109500ce25281ba8037006c06181bb00923a2c090806b0066039c1b08601134626cc48b827f05ea0a6c53440e7860e2482024ce8b026204d41c6865b055a1ca475b40339d160484354826f062e165c1d98601134628044a581d712d1006e0dd80330c7e197c08480e70036012430c8901076e26ca024c485003604f2019c0e7090a006c31181bb01860c0c024865f021a26e430c8d0500662482086c35509ea0532024c0c3034a04344808049122d043636989b710a6117c4d840e780360e7c24286230376030c0f081a5120626a410c89c680930e5c74c810c8037006c31f865f0b2e180465a401b837634b4024891f0092006c0dd8d2d02b22484764812111e223a4073891682b3030c1c88d2d09c6065c1bb82231a3a06b409089170606180c0ac87490d961c1c11088af04fa134c08e890882b3180c0c588e88093006c1818355009221cc76d86dd1a3e39b44fc4049803609ec06183910376138c0cb8377044634740d6812102b2180c024827d023a0d4c32f8597164905661e2886a80930e0c18183550c063a9200dc27b0376138c061804906ee06b44e68485032e0e441bb822300363bfc76a861f031a0562073c60301cd030e0c381bb1d9a25c40dd81870186078c745812118a202d476689a1134a17fc26a81cb05121c244af875b1a3a19042d5899a83c706ec06181870786078c766806b05e5078e76686a9134d030e0dd8ecd030e0aec69680c306ca26841a78984818709dc0c381bb1d9a269c0dd8049057613ec21280c31dda0d1400f8d1d090a138c766819703c6087a1b2c1bb030e0f1a179c8fb1ba61a9c6b782f313410aee0dd818707860f1c1e481bb1d9a061c47d82bb06c90f260dd81871a3a3b34252899b08c2264a1e3cecd13190f0e0dd8ecd030e212a1dfcdb703950e1e4fa81f310ae0e1c43341bb83e606ea1ddc1f310cd0ee60f989c91d9626221c3c1f3069e2142120c1f313ea20ac1c38850837727d44384187837609040c3806b0cbe0422120c18700d6068c12041e18cbe165c0f08d168483061c03582771d9204c46b184e30c72121427d8291032e078c061821f877e132c23a85ef1dfd06ee0dd81ed83e627d20ddc841037607b41da41bb830e0ed4035885a830f06ec10f818704820c0c3a78916837713d410f8241030e0d8418183b9037635244bd43b9830e087c12083030e9e21aa1dbc4d50fa1087e10f83b70786061c7458121134625ea10fc3b9076e0f0c0c383bb030e0f1c745812118a202d44d18969043e180432143c7878e0eee50083bb1d150f1e68e8e8b0242268c1e2c46513c10f0e1db818704ee271c2718377035a0eee09089a2877321041db818707723a2c09089a310d50ee61db818710aa135442c84e30c1e268c3ae81210d8a34fc0d680b506ee20ec10f8744876f07cc0c389f503e6180443788671d261d6c339818b10690ed60f9887086cb13d40dd4187830e2604420845f12f1061e0c38365076a20b448f845f12250ed61aa84f5037607b6439886b060607b430186e10ce618d42c284a510bd0d960f9818706ca246c415845f121d0d960f9835509ea06ec438418786ca061a1d9c96f1412280c30180e712a90d7622f845913a90c564fc886508ce27420d1cd1d04ed061e0c381a3062a27a42298a08862b0a4418a865b158a0ab46698e66862b07cc503845f10e1068e4de84531395061e18a89c313da27ec1488ec90242068c0f98871140e27944bf896d09a60d7410f81870d861c24457431593da270c4fd8315122608644d8431583e611c476486a91dfe048450389e5129e17dc26986db0315056e137815a826f065c09b831504e2028414b407b9216114c489405b80b601ea1cdc39b11ad0e8603881648357184c74081aa866f0cdc6d0439f8c3226a2176c47105d90cbe1b4832e839713540e5405b95c2016a112c4d71ded06160508184801b0db400640c7818e089202dc34700b501f603e8d94860f280c10c89b885e712344c241d7860e075c2c38ccd1ad633ea10cc60305ea08620a6c9a713720bcc0a643978c060e5a1cdc619117d0e5e17a8630817b02f444f88ea829b05340dc43899afa39fa1c2c903114a069c48b437981b2)) (q (ReplayFast.packedGroup 6 0x82c1fc410b9d16065c1548eb6810707b4061805718a2090c07f80e1047634740d58e8b009a138c1b6800d032e0ea41d785010106042c078408382820a8c31180828217036c22b87e9022239941dc40ff9a3a3a2c628804d001a03fc08a816502ce37841a0832f08ae1072070c1ed0186314402b824304de02d47458119001e0db4006810b093e0504070825701b60a14189818b860e37f2085c1ed018606ac6288e8b0232127c0268141029206cc0c6405783da030c0d58c511d16046400782550282015c0858149031606cc026818d9bc22d020c5c36d001a036c14283130711016e6d1805a8217065c006836d001e04640f68c511d16138c061825500ae042c18983af0b2e06cc0868b9c82170e2c7a3850101e2036c142838881c303840858dd280af0954061800d02ce05040f681ab1d1631440268119032e09d41c6862300ae0ebc151818b031907265a28b4d06220a9a0c6c001168231041538e65083606cc0e482028317097461f800116823104153841b041e310a041c2af1201015e12a81ed0c4609d41c680c3001a059c0a081ab1d16138c1b681971d6e063418f82a100ae12e41548d8504be09841fc80830582082c0c5834507f9082e61f86231886082c15d408382ce020c11e840f0041015e18f838d02320db400681971d56015c11482a914260d1451b4255893e07b2061c0c303d904660f68119018606aa08cc08d093e046211ec6230575046608c86230282022c153800082330234045816d18a23a2c02684e3001e0db400681970716127c0a0823d07621404078828501b60c1c6be8703057103c6026813f0566378408c811705ca2b8417184cb1b0a091c2d180f0847b05b4189859701ce37844748149189102ae27c8c511d1601342718197099602ac13f400f87b20ed40dd80c3047a3b1c007831f1d6d08f676484e906da19540dd80c31ac63acc2a48639032e08fc14686111cee09d41a38261047a17b412a43d999a60ed632d81ba81630f641f040a9816202a4367418789420ed41f1818686c321cc1b3886b06c220da22cc623073a000222bc28506260da466f81c488271d6420940ab832e0da41c5828501a6091c0558e2a860706ec006830288a336941f0434f87c60d3c4f3444d87da0c52223c44f08922fc20c4c4d5031110d65ab83db16b510be21783dd07b62dfa217cb7b069233aa216c3dd1925100e187873f1ea90fd61aa8974879b0f745cb4317862e22e21b9cb6519360f34651426d936e09b44d685ad12c100a628e85110b9e00a2185c30b07e90bee2018a0485ef0bdc45582fb11790bde18582f711510ade15b842d06e510ae094812b113910a64698127084b267c09488b8883f0ecc45a44138fd2127419a43cb8826324c1e58c9c88270f6c1e88c9081d31a5c0744407811a05ea158c223072234f4158429b81460a6a202c4490896304a1cbc00b072d0a6e2ca829a880718644db43df80ce112c1ec83de81f703f407d807719a10f666df81e08027004c1ec4389860e0e22200cc8916be05cc62343ff8622165419e808f16fd0efe09483be87fb344c2f28d14829f0fdc7a8814e87f7213c5fe824f0d9d0fe60018b51020e2faa03ec07d1bd50fd60478940877f0efc74743f38a4637b208ec11d04f50fbe19e83c311c907861f981e087c30fcc1f043df87e60f7a0ebc3f303ad0d3e230834e87db115c1a743e388ce0d3a1eec403069d0f6e200834e87af0ffc1a743d587fa0d3a1e8c3fb069d0f361fc834e87970fd41a74349880e0d3a19ec589069d016e1a4805a81770c4c05d405d87fa01720f9c3fd03e508a611182288307060c19f400f801e06ea035c33d00d509f613e81ba852705b414943c989c634fc0238752878b2d6c0838bf2805335e4014865283630f14439408d811a0d3a0d5c8971032117c44a40bf836206aa040c57b010213e41f840b9817202fa1bfc37f1e0a2e8a1e3c34516890f1643285d1108105960388ee11aaa05921e1c585069d0eee76a8d82877315ec2b78364876f13840dd43b3824e04a44ac41ef8bfe07ba1cec37510d90e5e2cb825b01ce30ca1c3c6c9002e03420ecc1d906220c3417e888883b3076443e437f820e0414595408f811e0d3a1b9c2b708522f2a1b2c41d05370a6c1a742d585aa3bea1b0c3111e490d3e42f89d508be274212acd8504a90c0e13c801104f502fe40e8a6b116d02e605c8838817b02f405f882880a3014412f8dd1002d0b3e27d832681770a141c580ba838b0da416741c389c634fc0d68b6f00de07120dfc303134905761c98dd1038605740df43458546222a096c8df025a2262194c8d5025622ea18cc149029623f2152c2a512310c5e30188d2860f14547ae43038c02180c4ff40eb826203aa143c9a5024e0a1a09bc597001604da17cc597001607a44248c3282df31945cc816f18710bd617a8cff0bce33e217ac5e30bca33da0f9c55f00b9067e2df83cf1bd1017602e844b033e0ff40f941a1882206820ecc30f03b10b9e27082e685370a6c200851e85e731145ae816f18490aee00082a712990ade676842b179d0a6e14d840307ea2e4a14dcb8d07fa341a14cc4b7088d0a262888e82850f269409588d084ff11cc09f427d89c22942139c1d501a509062e889b0844318042ff895880a3066412f828700a1087e3f28d951bd501f66a6807d0fc9) (q (ReplayFast.packedGroup 6 0x102c2a3803f02c7108468d824f02150536439825705e902b6056804b0812023c13d40d7878e2e1a056c04b0812032c047823b084212f475c8241035635fc0f681411e421104381804f0a220c1c05683f1066a0034026814d073a0b14040408f848a090c220404b82c632fc025824107fe06aa025c04b02c60ebc65f82410356023c5b2404b82c616540258dfb197e035c1208ad1168e0bac0ec842e81af06e41208b47064237ec56880d682c716546fd81b904822b445a3818702c60c8406bc0d704f1061e2ca81b9048203846fd809b0272058a06bc1870722035a0dcc2410951012e713804a82730ebc055404b9b4e37ec0258294824f090416c894313360c14026808b1196049c09c824105b20bc446589431336022c1af894113c106860df807517ed00ce2e0865e804b009401981d1037206842ca80330795074601281410342097c6da830703a1097e04d8203087e10f4019803704961062123c59501fd01a62ca8068848300cc0dd8314815f02bc12f80fa8227000442e861905f609044b9402f93da219401789b10226244c02689f9119e091c1b48313047e0a141da89fb0dd22adc4b386a504de374c4bc41138226003410581ab119e1a844fd402f890a0b0c017426986322432123c8cf13da043c4ce41c38706244a04ec1c3008e027475081108427091c1098d5081033164631862f18d21544381407f81020fc403f82ee84b335244354257861a0bf442641d183a200020e5c9f713d60e044668aa70e1a072a12ac2fb0001094612b825104aa27e212bc86313ce117c4ee425588ca2192128c45308aa21ca07fc0ff07aa0d2464e406980d210d20f7c367128107a65c883491a15076e06483bc83a30d3462641bd850e0f8c0f4416f850e054c2d6841e82b70e3c0b34153884a0a440958428825f05b40b382c5073a06c4633403b8b2a1054097824b007504de0b68136825f080c08540dd84ca0702034c349085900f60b7803d07aa2e6201ec3d102dd00ee0ff809b015500c61e784408027004c5ae8595193e0f5c65240138b2a004c1ed83cc8057037435d401382a600ec034812f1bf6325400980311b4e00aa018cdfb19ce2a7c0ad8b4715a2318465582c9007a1adc35c8d8b0d1e074424280e1091e38c421c8da7186e2f5c66c8ae3006214b428881db1b060a440de4013802632520a9c153192901a65858aff0a8a01a2097c03b171e2e5c009c5450026362201dc349171e074424c803b0cd60bcc097403b83a2369c5b6853509322d2424b8cab091e0384517857f153e10e45968dfb00762ddc015803d0d6e362c0ed82910c522e6c39583ba83a30fac0e883e882b700940ad83eb03a31444009412f85b2009409741b9882e26620b7cd0f06922e5208ec3590371035e19181d1064103060f7831680830edc0204085810a0d240b74075818221ca025c04b00ea1032068c11d0cbd02b606880d7015a083a0ddc3ed06ba21ca054c0a90375091e17381ba847b35ec0dd423b87f606ea07dc0fb0375050e0a181ba82af055c0dd4081810206ea114c3c9037505960b281ba841f2ff40dd41c3838606ea105c2cf0375080e14c81ba833f067c0dd4125824a06ea0f6c3270375004600881ba834b06940dd4097812e06ea084c109037507261b181ba80f301e40dd41c194ce06ea0d7c4b9037506b674581ba833733440dd4191855a06ea0c6cacd0375056e71281ba82ab2b140dd413f98a206ea08bcd410375044e69681ba822307040dd410b8d9e06ea070c4f90375033e28081ba8197127c0dd40c989f606ea055c5050375026e26f81ba8127018c02bc4490abe02c2029ce9b037500d6425830110b5007e00f826f006e00d406581bd00ae024c029405783760ddc11184e30e3e349c0d7819b0191014e0dd801100ae00dc01a8595093e059c137814101360c6c070801f06ee014c06782d90156188c061405384460944390856b03562f4c0614035837609bc01b805701360c6c070801f06ee088c1178253006a02845d28245048611043a582b7037a3d0402989e7005a0bd4134819a806b165c5b380e7199a2e1467d8ce5006a198422240e1837600dc1bb84e3036606b206acc5d1a12121c68340cb83760ddc74d401f803e00dc7988f3e803f056c00f811306ca0354065401f803e035676a8efe81870dd41628c58803f06ec0618037093e0fc400f8f3e818700dc02b826f063a026c0ad81130186064421740c3822600dc18e809b0ada10ba02bc0570c12015c01b83770c72065c1588ec900ad02ae055845508ca26944e083f5122102ae4f3845f13b6241452989ba810709644468a2c80af3474137803705b2197c149404d80ae030c254805703da030c08c800d01c2028c2ca8083014606ac08c8b41028e013468e834e809b028c08c8a171d163144026800f032e042c2e480d516ba02b4055826c8217028c2ca8b5b142e13e4085848f07b610e45ab410b8146165407fcb5b07a22d62070c05703da3a2c04e8c51018604641b68a1709c6065c24c8495053610cc0aa408387de2d6a02bc1ed093e03840f68c5100ae090c06181ab1d16013408c800f001a065c0a080ff0106165c09f81b3021a045c5a58a35048e0e2c1514083810607b4061805718a2090c07f8141047606ac745804d09c60464006823f0546188c403810b074e0724732872f0836) (ReplayFast.packedGroup 6 0x97413781f903ee099c4278061026210842d285b70a4a034c21d813f012a00b414580eb075a0eac09b8b29165d00e600f8033048200c40d583cf0006009c025822d013609d42ed8143044e182c03081fb1c5a00e458680fd01f6032472e8139020237aa01cc2750bb60e2c0138003031a071c1458185007206c40728c19075e2cba01cc18d01160f14000862901ca2cd2019c01f048200c406581ab004e000c3118033007609bc2ed8ec50282063401c812e807700cc00f80310196188c12081ab0006012c213827504ca099c0c68167007621b4162837518ce013c5f4403b806609d413282670062032c31182410356009c001803981160f140008b5f0bca0bea019c01f0062032c3118003004e012c019826f109e00865b383af004100ce13a85db044e15f4030401f803e00c60138003009603fa013c595003e165406587f10462026c019832b0322009c1d7813903fe00ec78f40278b2a032c019832b032208c401c82410356000c04d803f0716009c01882eb066e38bc53c81cd03fe03c40d68217008a05bc3b38b3702e6306a022c32b032203b413784010bc60682018c033007e009c195819104821654065803100060fdc02b8721008a086202bc033048200fc013859501960fdc6f081ad0062000c0e6814f008b09bc03e40278b2a08c401c82410062000c04d80c90606066c0c6800b078238bc054805f02fe016426582bf004e330201fc033065606442ca82310072032c0018241013600fc0648303033606341c786c9023603ec055826f075a0e1c6e18a29039900fe0c881ab02ce0114045803e808b05041ce8849058a31a2019c0ed0482165406581ab046200c4001804b0136109c197804510da0e7402b81390066059c1628c5f18ce024c5a6405790da109c06481ff02ce0b1453c8c5f18ce2d0c02b4045846200c4001809b008a0ebc09c81ff14f21f9a022c2410b2a032c0d5808b065e00c40018033007f059c0a0831101ad00ce1b4819b031a01dc76c4031800609042a382310b2a163c0658cc9011e007c0e681e51cf208640d58191076a082c1fb8af10369009e2d381ff0006026c3f28139003f090400f832106460a14001827904f60e4401880331cc6009c263810b0496083a019c0030136132407785a7142a110c121833a804f09e41c882851cc608c4041401f8006009c13c827b0062007c11881d516ce020c69e8ba4803f009c13c827b0062090401980630006012c1b28039019605fc0a08d3d003e0b7410982f90116117c449889110ee0bb444340318722099c13281f903ee089c06381cf007e00c41e780cd0072083c01684c7032500ce1208033062206aa019c0270586000c0258b7d00662df413c826b04ce094c0228b3116e2112c2b3845103e9009e001824103b209e413d802716aa000c133805b01da2d9a02dc04b0006099c02d80cb04d6109c121808f048a067c053837f0462356c2aa8873041a0e7402e85e7182d016e5be8cdd041208446628e7319dd009e13d824103b2000c025802716fa33cc02d80638356022c439405b8bca178c6778cf1048a29e4662820919b9009e12081d9000600cc01381aa806709ec13c8427170611242af804507c21bec36b81d70bc62e040198b88808b01b40338b7104ca2cc2013c24103b2109c031808b008a009c2028c1301620f7c2aa8563090a189468040278482076413d827900060994013808f048a08c40a640458116018c21380568007090402280a31e62000c72980cb02ca0442022c0450482028c20b8003013602ac10181ff0122042a022c0450482000c72981dd0bb603945fa85e517e5011602281410482000c729804b10e601d40d58279076a01342ed8bf117ea11240e540458482001606580a28007090405180cb0006070412080a30836090403780f704ca02b4102400384822afc1208f31074202b4051841b082e0114039826701ee1d0c71b80031c8e09040d5804b084e050402d8005020a21cc2c380d51d821bbc36b81e10896113c6864005800a08545f0817117cd001660a8c0d17ca0014607405b80b608545d38bcd090e2f4202dcbd91752121c5ea40458482011413780a308363cc41d080ad009602044c780c305d63794199805a818706ac31183111812050408380c3020a112c1348ba6810306ac79883a11e3201340a081ad03661fa4311839d058a030c6298081040e313a022c2410146105c20d80ad01a20114732827b011e0812083cc55068a33d2068c2410146105c08582030482028c20b810b098e11044ca8039083602b4798822904f61d5478981cf0492081415e81f9051e3612056c2411e62028c04d841b082e032c01c80ad04de0e3409c83af097a12fc064810b07421d0c78c8073009a06b443981b305521fa41308623073a0ff2056c2410146105c01c8321064602b413d4039899200e410740ad84460a141c88d3b01a206ba027cb4d18be041c0f9404b8096103c0258411009e012c06580ac8107020c51181d304122b6a056cd7f0529029e04d803f039e3d62027c04f0812012a027c04b030e02b40e8851107ca0f9c0278163011e2bc413d81911e41013e4978441041e07f4027819d0846079c0f28241005a0a7c053811f05ae056c19041d18096061c0568163007e153422080cb07e209340478eb90556014c7a841638136058a0c3c09b0ada)))) (q (q (ReplayFast.packedGroup 6 0x12c01d891700a201a6065805d801e113448f405180760504007830f07461b7448089130e1e052c19c404b806200ee0d281a28073006c4624031801e240a00dc01b0072069c01889ec8073006c01889c2800b05b4002402d8cbe00da00dc9cb034e2802007c02d0036003c4e5402d805a008200dc039001e008400d80510d42280201cc251006f026c017400f8062003a00dc01b001e00c446d401b801e06ec01b80cb0036050201bc00f006200dc0d5800f007613dc03e89ca805b003c01d84f700f9003e01c8021009a270c007863f07320c3c20180f50cbe05043708697019601a402e400f93f600b4007802d00ea012c0a08403138501f61878a6c80eb27e4037c0cb0899012e4678037035500e601688ce801f003c467402d80de01f412083b50072004c0a2804b0d3a1a5c0d5802d13d9012e03a804a8073032c4f68021007227ba025c9ed0096259a03ec07504f501e62ca83ca80eb01d44fc802b13b901d612081ab00f2032c0a080750072078c4df407980ea008403c844d138101e61c18a4f089a27aa03ac14300df27ec120835080d30514037401b804205240348751003500b6036812902ed001e016800680e7049c003406f880e001a026c04d000d01b60468006804f009c0ae40699e66001a033c2c7000d0196787800680c702dc0034061804e3bb2025ca59000d012637480068077038c0034035810e001a019c08b000d00c622f8006805f009c055402b88ca001a012c19b031a00341b48313015e3744263806b030601e4085401b800e046438281ac800f0944003801b004a032c018824110d606ac411803b106d00960128007003611641c981db0392051412081ab0056208a012c875003609044398025102e17fc16f8812804b009441f8d1d06c2208a012c01b048206ac439830f10ea0624435400780360e640198141009609040d5802f10d600945278d1d000e20fa019c033090a06e2019c82d00360904065886d006620fc0d5802506860cb2019c357006606aa00dc06510b6012406582410356006c11f803500c1006e013886b048206ac425830900350126013806310da09040d5886b00b2208c0d68d1d0242012441f406590b6009c12081ab10a60bfc22c80cb10d6006e00d806383da21d200dc8730786006a030c3b510ea032c43983c310d6006e2ff84d501e6006c41185ad1a3a20fa02fc49b00250176065801280570c3c015405b82da0e5a014c3b7005101661b383be80af090406d4055831e397a028c3b51411013e1ca8050809720b41c1885a808b05140ed403f94e61b9c3b04025905a208c012886a80673a44416402f8356216c416830f0706096443a402d805e0a4401681530b2e09040058603184d00be01689df08ca27fa016c3a511aa181409582910b2e0904119402781c2009c01080c9005e27e4067803f10e6247c01981491e6608fc35389a50d2e0c24016817b0232236a01fc0e1140900d61888836805f0384017886d004e00840678459047e212c01a88750a2e21aa01ac027005e038422c838b019e08fc43284c102aa06441b78549106e161c3088ed5065635840af85ed0be201fc65380af088d00be070802708be00bc4f7402d9e66052407486a6804f090401f81ab01c205040a48027019200b40b38623006a0c3c620403593520e7c0c0402d805a06ac187802d03560c44499402d835600fc01380e1028200b442d8873106e0cb452982df006a048404f8874805b03840a0803f03560524022808b005a05ec07186931422270a022c03f09d6251407c8932807f009c07081410192240c0d5882d061e00fc48f83a30dc61b8435f8697008a23a41638587011607ac10d40458192247c1d186e10ce61854319858711d100fe0d580c901c2059c3118901029620ca013c0c9008a245c067803f01c2050445289030356043c1ac88fb004e17dc2ff827d1241011602280c9007e0bc407081410356052402588c502b21a9c34b82c71165012e0708141029213ac01c811d138d011601f82f101c2050442d80450356208c0a4802a808b0324416403f84f63474128403d9e620e8201dc359061500ae3b5886a803b032c0184007800e032c0dd400790ca0e6411788cf000e069413b400786f60c3c1d186e10d2e001c05a81a902423c3c4a240078c72065c1bd825113f200742d380070bee0b7c4a2401d8386244c18783a30dc21a5c36f86cb0d821b7436887f306ae3ad411b8979043a0cc40a8899d052e26c40a3801d059a0b2c163817b02f2037c30b81f10112048c015403989ea052409484d7026a0c9401381330c560b52019c62304a900961c18a4e8027004c01280a30027004c019834907b62e442bf803d048212a424b8b9f1b061cac01c403380260d242bf803d0aee019451c8b9f07b62e4401980398c522e72019c5110a3a090476a860b09520f4c1db823d0862124a009c0130b2a2e62009c59507ba09040f4801305b219ac042401387ba07a41208c4d09522c5401e806501c2125c24784391b4e344c21b8bdb19b637ec0098ce90a7208d4059403182120034120809d0cbe0154034402d9dde06da013c1030449008612081aa803f048409240038006012c0138365004e000c00f8033005a0084041884f174a08e41898272805b00c40658e47003e00cc1c58241006206ac1e78003004e012c116803904ca) (q (ReplayFast.packedGroup 5 0x760078c3b1a22161c0964005803600140018019001220bc00b401b82da3cc40048047009a04ea00cc0050012006c31185ed0032007472387e8803b002400d80190c46000c0b6807115d603dc0e240199daa006200dc00302da001401e80090006001400b89cf0b2e0edc1da802e8033165c6fa836f076a010200bc13d001e0a9200ac00f00062284350891c8007002400a820b001a001c0b68009031a394c397801506120a44105800d0136098c017826f032a000c02a805a802b00240cd818d041605b400a80a30e5e032c1318e551ca600941378195000624aa00ac009031a0034602820b02da1cbc00a85c9002e256c05c8bb2802f00240c6816d0146066c1be872f071e018407b81c50196005a00ac0150012063413780fa802300244d2802b00e50026007801b0032004448b8009003a003c18783a30dbe1d5c53988a3003e003c18783a30dc21a5c03288e6803b00440184009801e004448b8019021a240c007830f0012134c01f891d11f20e8c095844d0dbe1c1c45780cb028100260078009123a02944d24009801e0c3c1d182df089a1b7c37086c10d961c1c3ab86970ce629cc31a87a511f216042c1812b018a05441aa829d02fa0a041418ec1008600d437586f5001205843388dab0b52018a008c0110032197c08440118022006c45a801d00720c3c016818911a900b600d801911b9007600c801b1186234446c830f1e2e1a22008c019005a006400d801100760c3c02288d900de0072022c0451192234478b84d8808b3c5c539403b80360044461802b1181007600881990032006c00e839303b6045c01d85971e22291c1b88285004e011413882db1b263704602804b0106398a025c8b1005622b2022c01102da02646e0403b83b605141c98061002205b401d8371050a011416d802700960b4a013c3710142077c013404b85e20dc400c801b02da048404c8e37055605e46e0869702d61c843708295074622aa022c2851e560de201dc0110032006c060865f196900760258011803200440ab801d0cbe188c2ed81131961006601d8303001e006448f800f00f500ee00d88c50036236c18783a30dc21a5c226803b0196006c02581db028a019c459403b801e0e1200cc01b0076014c0288075118a05b4005830f0032050476b831d037a308a00cc01b090a0064022804a80eb006c065804b03b6051401c8019861e0064194817880a7003c01d838480a300ec31c805300da006c0b680a300a20c8417b8b5480a306640284053833200ec31c80cb009601461c982851cc5012e00d839b027900ee007804b061e0dec01d809707461b8434b805302420194474403b801e) (ReplayFast.packedGroup 4 0x3c4474f82e9066a0034100803314423612009c013001100560048311002a003c184831111bd00560068013876a08fa006c00f0012002c48b81ad11321a84473400b8016003402e400b8196002400983b5001a002c00c800900260034005801700ae0c1c1428313002a0da41da816d1e5a35f46f182b90fd20ad4170822a80330da41a580a10196005c189818b00ad002e004816d009a002a006c00902da0034005800903360634006816d003226bc06c40198012066c0b68115031a01dc00c8169050a0c4c1b48013076a09bc02780dd051218ec30f83348033032c004819b022a063403b800d000605b400c833f0036165424c8364800b18b4002401b801205b40b4841300f10066004800d02da002a009c16d0026002c00ac04d0011004e004804d00260054004831302da3cb46c7819b002d005601b816d00120da477a80131e5a378c00a826f0176005a00ac01302da026400483691dea3cb46f18015032200a400b8e1700ad00560078003017a02fc2e48bab165a05cc5e74013802a032c6ac8003002612641b94015819600542ca805f004500560048191019601b400182f10b2a2e64002c06d07860cf4458895103de251a001c00f0006245c00480190322006c0d6801503ba0014086801d003e0c442c3805519f5007e007800311d1))) (q (ReplayFast.packedGroup 3 0x66004800b035a03040248220802b165c004800b035a322c06081bf18460ecc02481528027165c004800b035a096c0738c26802300241c580611dae066c0c6819902da0ebc1d582d1035e38cc13a4007801e0034004820b001606b40098243048a2e9422080070021004e75c8250801f00240068ed7033606341058199001605b41b48313038a0a1403580d3009e009c1f98e02801b003c48b8009001606b4001800d00260054450889d1132161c3018033167a0cac59c4015801e004c0058003166e01b401980cb11be043c4714013801e002400581ad0855003600a80090716002c0018369105e0c4c142806b0026) (q (ReplayFast.packedGroup 2 0xc002893b048d0016004800d0336126c105800b035a1654000800500da000c5ad400d80d2005c003c00f001200341c580611dae066c0c6820b033205b4003801106d609bc00983af05a206bc05783528027000c10f801280230024006820b001e165c00580030022005418489a5134e00645b08175184d) (ReplayFast.packedGroup 1 0x420024006820b0006032c0a08007001606b4311800107360d6c30c80591365000e004800d031a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20052 : (runProg 6 (evenMask 217) (s20052,get4 s20052 0) p20052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4691 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z1830 40),Z7085,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z130 65),Z4979,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2160 u44 44),(R (R Z7420 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3373⟩,⟨⟨(R Z352 u103 103),(R (R Z5257 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1425,Z6560,Z1425,Z1425⟩,⟨(R u108 Z2467 108),Z7728,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3689⟩,⟨⟨Z594,(R (R (R Z5583 u63 63) u120 120) u127 127),Z594,Z594⟩,⟨(R u29 Z1555 29),Z6834,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 Z2633 60),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4761 u72 72) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1050 29),Z5986,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),(R (R Z7188 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z191 u84 84),(R Z5069 u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1336,(R (R Z6332 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u108 Z2275 108),(R (R Z7459 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3458⟩,⟨⟨Z459,(R (R Z5312 u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1464 u84 84) u124 124),Z6696,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2514 113),Z3756⟩,⟨⟨Z689,(R (R (R Z5637 u63 63) u106 106) u127 127),Z689,Z689⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6886 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2720 113),Z4218⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),Z6036,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1973 u104 104),(R (R Z7296 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3179 u64 64)⟩,⟨⟨Z269,Z5139,Z269,Z269⟩,⟨Z1359,Z6365,Z1359,Z1359⟩,⟨(R u109 Z2321 109),Z7496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨(R Z510 u106 106),(R (R Z5386 u84 84) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1490 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨(R Z772 u80 80),(R (R Z5728 u103 103) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6953,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2780,Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4868 u72 72) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1178 88),Z6148,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u40 Z2043 40),Z7383,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z308,(R Z5196 u84 84),Z308,Z308⟩,⟨Z1401,Z6444,Z1401,Z1401⟩,⟨(R u109 Z2358 109),Z7583,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3616⟩,⟨⟨Z557,Z5445,Z557,Z557⟩,⟨(R u29 Z1507 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2588 49),Z3879⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5801 u63 63) u106 106) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1788,Z7047,Z1788,Z1788⟩,Z2841,(R Z4576 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,(R (R (R Z5871 u63 63) u120 120) u127 127),Z992,Z992⟩,⟨(R u108 Z1846 108),Z7096,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2990⟩,⟨⟨Z152,Z4991,Z152,Z152⟩,⟨(R u93 Z1287 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),(R (R Z7440 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3395⟩,⟨⟨(R u40 Z366 40),Z5283,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u60 Z1429 60),Z6588,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2494 49),Z7757,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3710⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R u29 Z1567 29),(R Z6838 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u60 Z2648 60),Z4134⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4775 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5996,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1936 40),(R (R Z7200 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z221 65),(R Z5076 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z6340 u16 16) u80 80),Z1345,Z1345⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R Z7477 u16 16) u80 80),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,Z3464⟩,⟨⟨Z472,(R Z5350 u84 84),Z472,Z472⟩,⟨(R u29 Z1472 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2519 113),Z3763⟩,⟨⟨(R Z718 u80 80),(R (R Z5662 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u88 Z1641 88),Z6926,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2738,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4836 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1136 88),Z6060,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u40 Z1983 40),(R (R Z7304 u16 16) u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3183⟩,⟨⟨Z290,(R Z5158 u106 106),Z290,Z290⟩,⟨Z1380,Z6384,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z7517,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3563⟩,⟨⟨Z519,(R (R Z5401 u84 84) u106 106),Z519,Z519⟩,⟨(R u93 Z1494 93),Z6774,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2553 113),Z3859⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z6958 u64 64),Z1735,Z1735⟩,(R Z2784 u120 120),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4887 u72 72) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1183 88),(R Z6168 u64 64),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u40 Z2050 40),Z7395,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3319⟩,⟨⟨Z320,(R (R (R Z5207 u63 63) u84 84) u127 127),Z320,Z320⟩,⟨Z1409,Z6500,Z1409,Z1409⟩,⟨(R u109 Z2365 109),(R Z7622 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3620⟩,⟨⟨Z562,(R (R (R Z5493 u63 63) u106 106) u127 127),Z562,Z562⟩,⟨(R u93 Z1527 93),Z6795,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113),(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z934,(R (R Z5816 u63 63) u127 127),Z934,Z934⟩,⟨(R Z1812 u103 103),Z7066,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2893,(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4733 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5960,Z999,Z999⟩,⟨(R u108 Z1853 108),Z7122,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z163,(R (R Z5029 u103 103) u106 106),Z163,Z163⟩,⟨Z1307,(R (R Z6311 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u108 Z2219 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3428⟩,⟨⟨(R u1 Z414 1),(R (R Z5288 u103 103) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1433 60),Z6664,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2506 113),(R Z7841 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩,⟨⟨(R Z612 u80 80),(R Z5613 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6847 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2677 u84 84) u120 120),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4789 u72 72) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z6014,Z1102,Z1102⟩,⟨Z1956,Z7243,Z1956,Z1956⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5084 u84 84) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,(R (R Z6344 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u45 Z2312 45),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3495⟩,⟨⟨Z486,(R (R (R Z5362 u63 63) u84 84) u127 127),Z486,Z486⟩,⟨(R u29 Z1477 29),Z6737,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2524 49),Z3793⟩,⟨⟨Z722,(R (R (R Z5686 u63 63) u103 103) u127 127),Z722,Z722⟩,⟨(R Z1655 u80 80),(R (R Z6935 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2754,(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4844 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,Z6084,Z1146,Z1146⟩,⟨Z1996,Z7323,Z1996,Z1996⟩,Z3202⟩,⟨⟨(R Z294 u72 72),(R (R Z5174 u106 106) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1389,Z6406,Z1389,Z1389⟩,⟨(R u45 Z2333 45),Z7533,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3572⟩,⟨⟨Z539,(R (R Z5413 u84 84) u120 120),Z539,Z539⟩,⟨(R u93 Z1498 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2557 113),Z3864⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z6990,Z1751,Z1751⟩,Z2797,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6192,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u45 Z2084 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3328⟩,⟨⟨Z325,(R (R Z5221 u63 63) u127 127),Z325,Z325⟩,⟨Z1413,Z6518,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z7700,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3637⟩,⟨⟨Z568,(R (R Z5520 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1531 93),Z6807,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2612 113),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩,⟨⟨Z959,(R (R Z5828 u103 103) u120 120),Z959,Z959⟩,⟨(R Z1817 u103 103),(R (R Z7073 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2928 113),(R (R Z4636 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4750 u63 63) u72 72) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,Z5974,Z1009,Z1009⟩,⟨Z1860,(R Z7169 u64 64),Z1860,Z1860⟩,(R u60 Z3009 60)⟩,⟨⟨Z167,(R Z5057 u84 84),Z167,Z167⟩,⟨Z1327,(R (R Z6316 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u108 Z2224 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3451⟩,⟨⟨(R u65 Z441 65),(R (R Z5302 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1451,Z6676,Z1451,Z1451⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5623,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R Z6873 u64 64),Z1606,Z1606⟩,(R u49 Z2682 49),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4800 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1122 88),(R Z6026 u64 64),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1968,(R Z7282 u64 64),Z1968,Z1968⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z261,Z5125,Z261,Z261⟩,⟨Z1355,Z6352,Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z7490,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3503⟩,⟨⟨Z506,(R Z5380 u84 84),Z506,Z506⟩,⟨(R u93 Z1486 93),Z6758,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),Z3811⟩,⟨⟨(R Z747 u16 16),(R (R Z5707 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2769,(R Z4338 u103 103)⟩⟩,⟨⟨⟨Z87,(R (R Z4855 u72 72) u120 120),Z87,Z87⟩,⟨Z1167,Z6126,Z1167,Z1167⟩,⟨(R u40 Z2037 40),Z7351,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3209⟩,⟨⟨(R Z299 u72 72),(R Z5188 u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1393,Z6426,Z1393,Z1393⟩,⟨(R u45 Z2337 45),Z7552,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3595⟩,⟨⟨Z546,(R Z5436 u106 106),Z546,Z546⟩,⟨(R u29 Z1503 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2578 49),Z3875⟩,⟨⟨Z906,(R (R Z5792 u103 103) u120 120),Z906,Z906⟩,⟨(R Z1762 u106 106),Z7025,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2836 u103 103) u120 120),Z4518⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4920 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R Z6234 u16 16) u80 80),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z2156,(R (R Z7409 u16 16) u80 80),Z2156,Z2156⟩,Z3351⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5245,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u60 Z1420 60),Z6536,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2409 109),Z7719,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z5565 u63 63) u103 103) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1535 93),(R Z6817 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2616 113),Z4070⟩,⟨⟨Z980,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z980,Z980⟩,⟨Z1822,(R (R Z7080 u16 16) u80 80),Z1822,Z1822⟩,(R u60 Z2947 60),(R Z4666 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4706 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5852 u63 63) u106 106) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1831 40),Z7086,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u60 Z2962 60)⟩,⟨⟨Z139,Z4980,Z139,Z139⟩,⟨(R u29 Z1261 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2162 u44 44),(R (R Z7421 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3375⟩,⟨⟨Z354,(R (R Z5267 u63 63) u127 127),Z354,Z354⟩,⟨(R u60 Z1426 60),Z6564,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2473 108),(R Z7731 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3690⟩,⟨⟨(R u108 Z595 108),Z5587,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1556 29),Z6835,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z2639 60),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5988,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R (R Z7191 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5071,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1341,(R (R Z6334 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u108 Z2277 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3460⟩,⟨⟨Z463,(R Z5341 u84 84),Z463,Z463⟩,⟨(R (R Z1465 u84 84) u124 124),Z6704,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2515 113),Z3758⟩,⟨⟨(R Z694 u16 16),(R Z5648 u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6890,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2726 113),(R Z4226 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4829 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R (R Z6042 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1974 u104 104),(R (R Z7301 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3180 u64 64)⟩,⟨⟨Z281,(R Z5144 u120 120),Z281,Z281⟩,⟨Z1360,Z6367,Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z7500 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3530⟩,⟨⟨(R Z511 u106 106),(R (R (R Z5389 u63 63) u84 84) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1491 93),Z6766,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2550 113),Z3830⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,Z6954,Z1712,Z1712⟩,(R Z2781 u120 120),Z4386⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1179 88),Z6152,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u40 Z2045 40),Z7386,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z309,(R Z5202 u84 84),Z309,Z309⟩,⟨Z1404,(R Z6446 u64 64),Z1404,Z1404⟩,⟨(R u109 Z2359 109),Z7584,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3617⟩,⟨⟨Z559,Z5452,Z559,Z559⟩,⟨(R u29 Z1508 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨(R Z931 u84 84),(R Z5807 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,Z7054,Z1789,Z1789⟩,(R u40 Z2843 40),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z993,Z5954,Z993,Z993⟩,⟨Z1847,(R Z7106 u64 64),Z1847,Z1847⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z158,(R (R Z5001 u63 63) u127 127),Z158,Z158⟩,⟨(R u93 Z1292 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),(R (R Z7441 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3417⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5284 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1430,Z6656,Z1430,Z1430⟩,⟨(R u49 Z2497 49),(R Z7758 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3713⟩,⟨⟨(R u108 Z606 108),Z5606,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1580 93),Z6839,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2651,Z4138⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4779 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z6006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1937 40),Z7205,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z226 65),(R Z5077 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,(R (R Z6341 u16 16) u80 80),Z1347,Z1347⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R Z7481 u16 16) u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3467⟩,⟨⟨Z475,(R (R (R Z5351 u63 63) u84 84) u127 127),Z475,Z475⟩,⟨(R u29 Z1473 29),Z6720,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨(R Z719 u80 80),Z5663,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1643 88),Z6927,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2748,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1137 88),Z6068,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u40 Z1984 40),(R (R Z7305 u16 16) u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3195⟩,⟨⟨Z291,(R (R Z5164 u63 63) u127 127),Z291,Z291⟩,⟨Z1381,Z6392,Z1381,Z1381⟩,⟨(R u109 Z2328 109),Z7518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3564⟩,⟨⟨Z522,(R (R (R (R Z5402 u63 63) u84 84) u106 106) u127 127),Z522,Z522⟩,⟨(R u93 Z1495 93),Z6776,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2554 113),Z3860⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z6982,Z1736,Z1736⟩,Z2785,Z4462⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1184 88),(R (R Z6174 u16 16) u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u40 Z2051 40),(R (R Z7398 u16 16) u80 80),(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z3320⟩,⟨⟨Z321,Z5213,Z321,Z321⟩,⟨Z1410,Z6510,Z1410,Z1410⟩,⟨Z2382,Z7691,Z2382,Z2382⟩,Z3632⟩,⟨⟨Z563,Z5501,Z563,Z563⟩,⟨(R u93 Z1528 93),Z6800,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨Z936,(R (R (R Z5819 u103 103) u106 106) u120 120),Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z7068 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2895 49),(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4735 u72 72) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z5968,Z1003,Z1003⟩,⟨Z1854,Z7124,Z1854,Z1854⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z164,(R Z5034 u103 103),Z164,Z164⟩,⟨Z1321,(R (R Z6312 u16 16) u80 80),Z1321,Z1321⟩,⟨(R u108 Z2220 108),(R (R Z7447 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3432⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1440,Z6668,Z1440,Z1440⟩,⟨(R u113 Z2507 113),(R Z7842 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5616 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),Z6850,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2678 u84 84) u124 124),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4792 u72 72) u84 84) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,Z6016,Z1113,Z1113⟩,⟨Z1957,Z7245,Z1957,Z1957⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z244,(R (R (R Z5087 u63 63) u84 84) u127 127),Z244,Z244⟩,⟨Z1351,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1351,Z1351⟩,⟨(R u109 Z2313 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3496⟩,⟨⟨Z491,(R (R (R Z5372 u63 63) u84 84) u127 127),Z491,Z491⟩,⟨(R u29 Z1483 29),Z6742,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2525 49),Z3794⟩,⟨⟨Z724,(R (R (R Z5692 u63 63) u106 106) u127 127),Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6941 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2755,(R (R (R Z4310 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6092,Z1148,Z1148⟩,⟨(R u40 Z2033 40),Z7330,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3205⟩,⟨⟨(R Z295 u72 72),(R Z5176 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1390,Z6408,Z1390,Z1390⟩,⟨(R u45 Z2334 45),Z7535,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩,⟨⟨Z543,(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),Z543,Z543⟩,⟨(R u93 Z1499 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2558 113),Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5784 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u106 106),(R Z6991 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2808 u63 63),Z4506⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z6210,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3333⟩,⟨⟨Z340,(R Z5231 u120 120),Z340,Z340⟩,⟨Z1414,Z6524,Z1414,Z1414⟩,⟨(R u45 Z2393 45),Z7701,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3639⟩,⟨⟨Z573,(R (R Z5531 u63 63) u127 127),Z573,Z573⟩,⟨(R u93 Z1532 93),Z6809,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2613 113),(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨Z960,(R Z5830 u103 103),Z960,Z960⟩,⟨Z1818,(R (R Z7076 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2933 113),(R (R (R Z4645 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4751 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u24 24),Z5976,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u108 Z1864 108),(R (R Z7173 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z3025 u63 63)⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z5058,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1330,(R (R Z6326 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u108 Z2225 108),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R Z5303 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1460 u84 84),Z6680,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5624 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6875,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2708 113),Z4194⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4802 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),(R Z6028 u64 64),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1969,(R Z7291 u64 64),Z1969,Z1969⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z262,(R (R Z5126 u63 63) u127 127),Z262,Z262⟩,⟨Z1356,Z6358,Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z7491,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5381 u63 63) u84 84) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1487 93),Z6759,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2530 49),Z3813⟩,⟨⟨(R Z748 u16 16),(R Z5717 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6946,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2770,(R Z4342 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4858 u63 63) u72 72) u127 127),Z88,Z88⟩,⟨(R Z1172 u24 24),Z6132,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2038 40),(R Z7352 u64 64),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3306⟩,⟨⟨Z300,(R (R (R Z5189 u63 63) u120 120) u127 127),Z300,Z300⟩,⟨Z1394,Z6428,Z1394,Z1394⟩,⟨(R u45 Z2338 45),(R Z7556 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3613⟩,⟨⟨Z548,(R Z5439 u120 120),Z548,Z548⟩,⟨(R u29 Z1504 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2579 49),Z3876⟩,⟨⟨Z907,(R Z5794 u103 103),Z907,Z907⟩,⟨(R Z1763 u106 106),(R Z7026 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4939 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R Z6236 u16 16) u80 80),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2157 u44 44),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3352⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5246 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1421,Z6546,Z1421,Z1421⟩,⟨(R u109 Z2412 109),Z7720,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3645⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z5571 u63 63) u106 106) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1536 93),Z6829,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2617 113),Z4074⟩,⟨⟨Z982,(R (R (R Z5837 u63 63) u103 103) u127 127),Z982,Z982⟩,⟨(R u40 Z1824 40),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2952,(R (R (R Z4670 u63 63) u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4707 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,(R (R (R Z5859 u63 63) u120 120) u127 127),Z988,Z988⟩,⟨Z1834,Z7089,Z1834,Z1834⟩,Z2965⟩,⟨⟨Z141,Z4981,Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u40 Z357 40),(R Z5277 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1427,Z6580,Z1427,Z1427⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7732 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3691⟩,⟨⟨(R u108 Z600 108),(R (R Z5597 u63 63) u127 127),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1564 29),Z6836,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z2645 60),Z4122⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4769 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R (R Z7197 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5072 u63 63) u127 127),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1342,(R (R Z6336 u16 16) u80 80),Z1342,Z1342⟩,⟨(R u108 Z2286 108),(R (R Z7474 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3462⟩,⟨⟨Z466,(R Z5342 u84 84),Z466,Z466⟩,⟨(R u29 Z1468 29),(R Z6708 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2516 113),Z3759⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5649 u63 63) u120 120) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6903,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2731,Z4245⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4830 u72 72) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R (R Z6044 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1976 u104 104),(R (R Z7302 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3181 u64 64)⟩,⟨⟨Z282,(R (R Z5147 u63 63) u127 127),Z282,Z282⟩,⟨Z1368,Z6378,Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z7513,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3531⟩,⟨⟨Z512,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z512,Z512⟩,⟨(R u93 Z1492 93),Z6768,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨(R Z774 u80 80),(R Z5736 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1733,Z6955,Z1733,Z1733⟩,(R Z2782 u120 120),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),Z6160,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u40 Z2046 40),(R Z7387 u64 64),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3317⟩,⟨⟨Z310,(R (R Z5204 u84 84) u120 120),Z310,Z310⟩,⟨Z1407,(R Z6448 u64 64),Z1407,Z1407⟩,⟨(R u109 Z2363 109),Z7585,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3618⟩,⟨⟨Z560,(R (R Z5484 u103 103) u120 120),Z560,Z560⟩,⟨(R u29 Z1509 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2590 49),(R Z4014 u72 72)⟩,⟨⟨(R Z932 u84 84),(R (R Z5810 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1799,Z7057,Z1799,Z1799⟩,(R u40 Z2846 40),(R (R Z4588 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4730 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z997,Z5956,Z997,Z997⟩,⟨Z1848,Z7118,Z1848,Z1848⟩,(R Z2994 u124 124)⟩,⟨⟨Z159,(R Z5021 u103 103),Z159,Z159⟩,⟨(R u93 Z1293 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2212 u44 44),(R (R Z7442 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422⟩,⟨⟨Z406,(R Z5286 u103 103),Z406,Z406⟩,⟨(R u60 Z1431 60),Z6658,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2502 49),Z7783,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3715⟩,⟨⟨(R u108 Z607 108),(R (R Z5607 u63 63) u127 127),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1581 93),Z6842,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2675 u120 120) u124 124),Z4146⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,Z6008,Z1091,Z1091⟩,⟨(R u40 Z1940 40),Z7206,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z227 65),(R Z5079 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R (R Z6342 u16 16) u80 80),Z1348,Z1348⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,Z3488⟩,⟨⟨Z478,(R Z5352 u84 84),Z478,Z478⟩,⟨(R u29 Z1475 29),Z6726,(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2522,Z3767⟩,⟨⟨(R Z720 u80 80),Z5678,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u88 Z1647 88),(R (R Z6932 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2749,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4838 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z6078,Z1138,Z1138⟩,⟨(R u40 Z1986 40),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u40 Z1986 40),(R u40 Z1986 40)⟩,Z3197⟩,⟨⟨Z292,(R (R Z5168 u103 103) u120 120),Z292,Z292⟩,⟨Z1383,(R Z6398 u64 64),Z1383,Z1383⟩,⟨(R u45 Z2330 45),Z7519,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩,⟨⟨Z531,(R (R (R Z5407 u63 63) u84 84) u127 127),Z531,Z531⟩,⟨(R u93 Z1496 93),Z6777,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2555 113),Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5752 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z6983,Z1737,Z1737⟩,(R Z2786 u120 120),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R (R Z6176 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u40 Z2052 40),(R (R Z7400 u16 16) u80 80),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3325⟩,⟨⟨Z322,(R Z5218 u120 120),Z322,Z322⟩,⟨Z1411,Z6512,Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z7692,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3633⟩,⟨⟨Z565,(R (R Z5502 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1529 93),Z6801,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113),(R Z4042 u72 72)⟩,⟨⟨Z941,(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),Z941,Z941⟩,⟨(R Z1814 u103 103),(R (R Z7069 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2921 113),(R (R Z4619 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4738 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z5970 u16 16) u80 80),Z1004,Z1004⟩,⟨(R u108 Z1858 108),Z7126,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2999⟩,⟨⟨Z165,(R (R (R Z5035 u63 63) u103 103) u127 127),Z165,Z165⟩,⟨Z1322,(R (R Z6314 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u108 Z2222 108),(R (R Z7448 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3433⟩,⟨⟨(R u65 Z434 65),(R Z5296 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,(R Z6670 u64 64),Z1442,Z1442⟩,⟨(R u113 Z2508 113),(R Z7851 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5618 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R Z6855 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4182⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4794 u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z6020,Z1114,Z1114⟩,⟨Z1960,(R Z7247 u64 64),Z1960,Z1960⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z247,(R (R Z5101 u63 63) u127 127),Z247,Z247⟩,⟨Z1353,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩,⟨⟨Z496,(R (R Z5374 u84 84) u103 103),Z496,Z496⟩,⟨(R u93 Z1484 93),Z6745,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),Z3799⟩,⟨⟨(R Z745 u16 16),Z5700,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6942 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2757,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4852 u72 72) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,(R (R Z6110 u16 16) u80 80),Z1160,Z1160⟩,⟨(R u40 Z2034 40),Z7344,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3207⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5177 u63 63) u106 106) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,Z6412,Z1391,Z1391⟩,⟨(R u45 Z2335 45),Z7536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3579⟩,⟨⟨Z544,(R (R (R Z5417 u63 63) u84 84) u127 127),Z544,Z544⟩,⟨(R u29 Z1501 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2575,Z3868⟩,⟨⟨Z883,(R (R (R Z5785 u63 63) u120 120) u127 127),Z883,Z883⟩,⟨(R Z1760 u106 106),Z7003,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z6216,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2133 u106 106),(R (R Z7406 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3337⟩,⟨⟨Z343,(R (R Z5234 u63 63) u127 127),Z343,Z343⟩,⟨(R u60 Z1417 60),Z6528,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2395 45),Z7703,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩,⟨⟨Z579,(R Z5551 u103 103),Z579,Z579⟩,⟨(R u93 Z1533 93),Z6812,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2614 113),Z4050⟩,⟨⟨Z962,(R (R (R Z5831 u63 63) u103 103) u127 127),Z962,Z962⟩,⟨(R u40 Z1819 40),(R (R Z7078 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2934 113),(R (R (R Z4646 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4755 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5978,Z1042,Z1042⟩,⟨(R Z1867 u104 104),Z7183,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3045⟩,⟨⟨(R Z189 u72 72),Z5060,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1333,(R (R Z6328 u16 16) u80 80),Z1333,Z1333⟩,⟨Z2235,(R (R Z7455 u16 16) u80 80),Z2235,Z2235⟩,Z3454⟩,⟨⟨(R u65 Z447 65),(R Z5308 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1462 u124 124),(R Z6688 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2512 113),Z3737⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6882 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2713 113),Z4202⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4805 u72 72) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),Z6030,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1971 u104 104),(R (R Z7293 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z263,Z5127,Z263,Z263⟩,⟨Z1357,Z6360,Z1357,Z1357⟩,⟨(R u109 Z2319 109),Z7492,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3506⟩,⟨⟨(R Z508 u106 106),(R (R Z5382 u84 84) u103 103),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1488 93),Z6761,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2531 49),Z3816⟩,⟨⟨Z767,(R (R Z5724 u63 63) u127 127),Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6949,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2778,Z4362⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4860 u72 72) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),Z6136,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u40 Z2039 40),Z7356,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z302,(R (R Z5192 u63 63) u127 127),Z302,Z302⟩,⟨Z1395,Z6432,Z1395,Z1395⟩,⟨(R u45 Z2339 45),Z7579,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3614⟩,⟨⟨Z550,Z5441,Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2586 49),Z3877⟩,⟨⟨Z908,(R (R (R Z5795 u63 63) u103 103) u127 127),Z908,Z908⟩,⟨Z1765,(R Z7030 u64 64),Z1765,Z1765⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4940 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z6256,Z1254,Z1254⟩,⟨(R Z2158 u44 44),(R (R Z7412 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3357⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5250 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u60 Z1422 60),Z6548,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2421 109),(R Z7722 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3649⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5576 u63 63) u127 127),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1553,Z6830,Z1553,Z1553⟩,Z2626,Z4086⟩,⟨⟨(R Z983 u84 84),(R Z5845 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u40 Z1825 40),Z7082,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2953,(R (R (R Z4671 u63 63) u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4708 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z991,(R (R (R Z5865 u63 63) u120 120) u127 127),Z991,Z991⟩,⟨(R u40 Z1837 40),Z7092,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2979⟩,⟨⟨Z146,(R Z4983 u103 103),Z146,Z146⟩,⟨(R u93 Z1286 93),(R (R Z6299 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R (R Z7438 u16 16) u80 80),Z2209,Z2209⟩,Z3385⟩,⟨⟨(R u40 Z360 40),(R Z5281 u120 120),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u60 Z1428 60),Z6584,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2490 49),Z7735,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨(R u108 Z601 108),(R Z5601 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1565 29),Z6837,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z2646 60),Z4130⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4772 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R (R Z7199 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u1 Z195 1),(R Z5075 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,(R (R Z6338 u16 16) u80 80),Z1344,Z1344⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R Z7475 u16 16) u80 80),(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,Z3463⟩,⟨⟨Z471,(R (R Z5345 u84 84) u106 106),Z471,Z471⟩,⟨(R u29 Z1471 29),(R Z6712 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2517 113),Z3762⟩,⟨⟨Z715,(R (R Z5652 u63 63) u127 127),Z715,Z715⟩,⟨(R u88 Z1637 88),Z6921,(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z2734,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4831 u72 72) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),Z6058,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u40 Z1981 40),(R (R Z7303 u16 16) u80 80),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R Z3182 u64 64)⟩,⟨⟨Z283,(R Z5157 u103 103),Z283,Z283⟩,⟨Z1369,Z6380,Z1369,Z1369⟩,⟨(R u109 Z2325 109),Z7516,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3538⟩,⟨⟨Z518,(R (R (R Z5399 u84 84) u106 106) u120 120),Z518,Z518⟩,⟨(R u93 Z1493 93),Z6770,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z3856⟩,⟨⟨Z776,(R (R (R Z5737 u63 63) u106 106) u127 127),Z776,Z776⟩,⟨Z1734,Z6956,Z1734,Z1734⟩,(R Z2783 u120 120),Z4422⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4884 u72 72) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),Z6164,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u40 Z2049 40),Z7393,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3318⟩,⟨⟨Z314,(R Z5206 u84 84),Z314,Z314⟩,⟨Z1408,Z6496,Z1408,Z1408⟩,⟨(R u109 Z2364 109),Z7618,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3619⟩,⟨⟨Z561,(R (R (R Z5487 u63 63) u103 103) u127 127),Z561,Z561⟩,⟨(R u29 Z1510 29),Z6793,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2591 49),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5813 u63 63) u120 120) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1801,Z7062,Z1801,Z1801⟩,(R u40 Z2852 40),(R Z4589 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4731 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z5958,Z998,Z998⟩,⟨(R u108 Z1852 108),Z7119,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z161,(R (R Z5028 u63 63) u127 127),Z161,Z161⟩,⟨Z1304,(R (R Z6310 u16 16) u80 80),Z1304,Z1304⟩,⟨(R u108 Z2217 108),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3427⟩,⟨⟨(R u1 Z408 1),(R Z5287 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1432 60),Z6660,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2505 49),(R Z7786 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨(R u108 Z611 108),(R Z5609 u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1582 93),Z6843,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4158 u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z4787 u72 72) u84 84),Z35,Z35⟩,⟨Z1095,Z6012,Z1095,Z1095⟩,⟨Z1943,Z7209,Z1943,Z1943⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z232 65),(R (R Z5081 u84 84) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,(R (R Z6343 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u45 Z2298 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3489⟩,⟨⟨Z483,(R (R Z5355 u84 84) u103 103),Z483,Z483⟩,⟨(R u29 Z1476 29),Z6734,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2523 49),Z3773⟩,⟨⟨(R Z721 u80 80),(R Z5681 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1650 88),(R (R Z6933 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2750,(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4841 u72 72) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z6080,Z1140,Z1140⟩,⟨(R u40 Z1987 40),Z7318,(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z3199⟩,⟨⟨Z293,(R (R (R Z5171 u63 63) u103 103) u127 127),Z293,Z293⟩,⟨Z1388,(R Z6400 u64 64),Z1388,Z1388⟩,⟨(R u45 Z2332 45),Z7522,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3570⟩,⟨⟨Z536,(R (R (R Z5411 u63 63) u84 84) u127 127),Z536,Z536⟩,⟨(R u93 Z1497 93),(R Z6778 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2556 113),Z3863⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5757 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z6987,Z1750,Z1750⟩,Z2787,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4894 u72 72) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1229 88),Z6180,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u40 Z2053 40),(R (R Z7401 u16 16) u80 80),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3327⟩,⟨⟨Z323,Z5220,Z323,Z323⟩,⟨Z1412,Z6516,Z1412,Z1412⟩,⟨(R u45 Z2384 45),Z7699,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3635⟩,⟨⟨Z567,(R (R Z5508 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1530 93),(R Z6805 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2605 113),(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨Z957,(R (R (R Z5827 u63 63) u103 103) u127 127),Z957,Z957⟩,⟨Z1815,(R (R Z7071 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2927 113),(R Z4627 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4744 u72 72) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5972 u16 16) u80 80),Z1005,Z1005⟩,⟨(R u108 Z1859 108),Z7161,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u60 Z3008 60)⟩,⟨⟨Z166,(R (R (R Z5053 u63 63) u120 120) u127 127),Z166,Z166⟩,⟨Z1323,(R (R Z6315 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u108 Z2223 108),(R (R Z7450 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3434⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,(R Z6672 u64 64),Z1445,Z1445⟩,⟨(R u113 Z2509 113),(R Z7852 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5621 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u127 127),Z6869,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z6024,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,Z7278,Z1967,Z1967⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z250,Z5118,Z250,Z250⟩,⟨Z1354,Z6350,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩,⟨⟨Z497,(R (R Z5375 u84 84) u106 106),Z497,Z497⟩,⟨(R u93 Z1485 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2528 49),Z3800⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5704 u63 63) u120 120) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6944 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2768,Z4326⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4854 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1165,(R (R Z6112 u16 16) u80 80),Z1165,Z1165⟩,⟨(R u40 Z2036 40),Z7348,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3208⟩,⟨⟨(R Z297 u72 72),(R (R Z5182 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1392,Z6416,Z1392,Z1392⟩,⟨(R u45 Z2336 45),Z7537,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3591⟩,⟨⟨Z545,Z5434,Z545,Z545⟩,⟨(R u29 Z1502 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2576 49),Z3874⟩,⟨⟨Z894,(R Z5791 u103 103),Z894,Z894⟩,⟨Z1761,Z7022,Z1761,Z1761⟩,(R (R Z2835 u120 120) u127 127),(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4913 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z6224,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2144,(R (R Z7408 u16 16) u80 80),Z2144,Z2144⟩,Z3339⟩,⟨⟨(R Z347 u72 72),(R Z5240 u106 106),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1419,(R Z6532 u64 64),Z1419,Z1419⟩,⟨(R u45 Z2397 45),Z7718,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3642⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5562 u103 103) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),Z6813,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2615 113),Z4062⟩,⟨⟨Z979,(R (R Z5833 u103 103) u120 120),Z979,Z979⟩,⟨Z1821,(R (R Z7079 u16 16) u80 80),Z1821,Z1821⟩,Z2946,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4760 u72 72) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z7187 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z5064,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1335,(R (R Z6330 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u108 Z2273 108),(R (R Z7456 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3456⟩,⟨⟨Z455,(R (R (R Z5309 u63 63) u120 120) u127 127),Z455,Z455⟩,⟨(R (R Z1463 u84 84) u124 124),Z6692,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨Z688,(R Z5636 u106 106),Z688,Z688⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6883 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2714 113),Z4206⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z6032,Z1127,Z1127⟩,⟨(R Z1972 u104 104),(R (R Z7294 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3158⟩,⟨⟨Z267,(R (R Z5137 u63 63) u127 127),Z267,Z267⟩,⟨Z1358,Z6362,Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z7495,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3512⟩,⟨⟨(R Z509 u106 106),(R (R Z5383 u84 84) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1489 93),(R Z6763 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2532 49),Z3818⟩,⟨⟨(R Z771 u80 80),(R (R Z5725 u103 103) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6950,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2779,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1177 88),Z6146,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u40 Z2040 40),Z7368,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z305,(R Z5195 u84 84),Z305,Z305⟩,⟨Z1396,Z6440,Z1396,Z1396⟩,⟨(R u109 Z2357 109),Z7582,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩,⟨⟨Z555,(R (R Z5442 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1506 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2587 49),Z3878⟩,⟨⟨Z926,(R Z5800 u106 106),Z926,Z926⟩,⟨Z1787,Z7039,Z1787,Z1787⟩,(R (R Z2839 u103 103) u127 127),(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4941 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z6260,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),(R (R Z7417 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3359⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5254 u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u60 Z1423 60),Z6552,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7723,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3651⟩,⟨⟨Z593,(R (R Z5580 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1554 29),Z6833,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2628,(R Z4094 u106 106)⟩,⟨⟨(R Z984 u84 84),(R (R Z5848 u106 106) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,Z7084,Z1828,Z1828⟩,(R u60 Z2958 60),(R (R Z4690 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20052 ok20052)
