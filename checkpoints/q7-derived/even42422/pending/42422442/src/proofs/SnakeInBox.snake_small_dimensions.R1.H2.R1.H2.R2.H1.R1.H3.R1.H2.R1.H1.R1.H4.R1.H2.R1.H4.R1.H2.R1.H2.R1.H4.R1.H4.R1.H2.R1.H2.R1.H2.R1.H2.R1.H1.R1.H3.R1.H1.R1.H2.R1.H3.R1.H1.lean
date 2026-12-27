import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 1153052356020912142) (lf 57349)) (node (lf 237593) (lf 918813493921284112) (lf 1153052358839484472) (lf 237593)) (node (lf 4362575917) (lf 139654889193596) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 1130533260654116912) (lf 7852597349) (lf 7852597349))) (node (node (lf 13356032135) (lf 3260741) (lf 6125057705276382412822) (lf 13356032135)) (node (lf 97318390292621) (lf 10201235480) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630343) (lf 9371954901322555981888) (lf 1630343) (lf 1630343)) (node (lf 132507057823949) (lf 17181139024) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9346855575561) (lf 3375485) (lf 792723699739787300) (lf 9346855575561)) (node (lf 11216124826914795126800) (lf 12885426204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972369477) (lf 137998105083916) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395719213236274) (lf 8781442887394336833544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838675991) (lf 131954482479132) (lf 9003074048749571244070) (lf 5838675991)) (node (lf 34638307581975) (lf 1144031961552699420) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728667) (lf 85222218039318) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 9002839847275296391180) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1138823) (lf 3490079) (lf 7305649324896429572116) (lf 1138823)) (node (lf 303139) (lf 139647641436176) (lf 972886377069412422) (lf 303139)) (node (lf 4362592303) (lf 8855355984270085161004) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 1062950677531951160) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 3375445) (lf 1153012774138593302) (lf 684626317392527492)) (node (lf 8707709976289488486564) (lf 6641611576436974796824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 9298240000213807661152) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 1130534363923857512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473609) (lf 878285499884830736) (lf 891802890871013412) (lf 3288473609)) (node (lf 1080969475564880016) (lf 1080958476085461020) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151126) (lf 140747891376140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 1107960283043332104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026202252887867526) (lf 15033720928) (lf 9076689893756261417008) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 112161863598126) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980386013) (lf 891802896575283236) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 8707836057283482812428) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 1153018271562596372) (lf 2483134469)) (node (lf 1026915284114751620) (lf 8265006115321614434320) (lf 1062977062656868432) (lf 1026915284114751620)) (node (lf 1581121) (lf 8855355985369596788782) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 138004682096708) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3408225) (lf 1153030366324899862) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 8264961083723387158552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 828747552714588168) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718383) (lf 1130538762775740532) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422740499) (lf 1135014318145765392) (lf 1153030367264423972) (lf 3422740499)) (node (lf 31339638464533) (lf 1008905279020367900) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 1130531059349127182) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 7969660049559096819724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759285257) (lf 1008905283517022260) (lf 9076843016143592292400) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 112162400469046) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321753) (lf 1130504672680280102) (lf 6510321753) (lf 6510321753)) (node (lf 141304358772929) (lf 6493992582353198022670) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 1071938082557263892) (lf 4764803079)) (node (lf 11745468587) (lf 810731499300290584) (lf 9076861052532334362712) (lf 11745468587)) (node (lf 581699) (lf 9372080995515052818484) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 1107994370387132486) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 3309935) (lf 1153056754604359702) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 1008889885857841176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130856783528078) (lf 1130537656016338952) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419363565) (lf 6124994647185017716744) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801187861) (lf 1144021517937393688) (lf 9003056033251550101540) (lf 46732801187861)) (node (lf 134702591025301) (lf 1135012667535654940) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 85222083919892) (lf 761939) (lf 761939)) (node (lf 7852597305) (lf 8707601870102859120652) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007049) (lf 83572547584016) (lf 972878680488017976) (lf 119309428007049)) (node (lf 1548459) (lf 131955086458956) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 7969822180245194080270) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 7305586274501646270484) (lf 155655)) (node (lf 204817) (lf 1143993478645252112) (lf 1098987168514752580) (lf 204817)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 1130537658700693552) (lf 7315693637) (lf 7315693637))) (node (node (lf 9739988966106397196292) (lf 3211591) (lf 7305649325995941199894) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 138548666662936) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564253833) (lf 8265105227498765598796) (lf 14564253833) (lf 14564253833)) (node (lf 132507057627309) (lf 1130531064315183192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140973577) (lf 3473789) (lf 8781442902787499622436) (lf 1140973577)) (node (lf 97318524526737) (lf 15033171996) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995510293) (lf 137998105182220) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 828737103596027912) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 13087637548) (lf 8560118009296671146032) (lf 5838921751)) (node (lf 101717107957927) (lf 1135039055815114780) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1044920335768289302) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 972854491232108556) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1204363) (lf 3195173) (lf 9002749779680795328532) (lf 1204363)) (node (lf 1400995) (lf 8855211853688846254096) (lf 1098987168514834502) (lf 1400995)) (node (lf 516151) (lf 8265105209906579554348) (lf 516151) (lf 516151)) (node (lf 7986864231) (lf 140749837656120) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885804043) (lf 3359063) (lf 8560081966206000955414) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 7895990173451506008088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246155) (lf 96767426125872) (lf 15772246155) (lf 15772246155)) (node (lf 13503584177088541540398) (lf 1071986464089030764) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 79724190736521) (lf 13087408144) (lf 1062939679261229092) (lf 79724190736521)) (node (lf 12282405043) (lf 819750793317302300) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 1130493675953225742) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 8781713103371979554824) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 16912769148) (lf 1062946276331094064) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 137999715794980) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887615) (lf 9076842996352382992396) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 8707691946493453205524) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 8855355968876922372112) (lf 140753058463824) (lf 10847144912193109418018)) (node (lf 141300197744825) (lf 864790090139303988) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908841) (lf 138005219033156) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 1107967979624726550) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 864774696976515096) (lf 105015240155303) (lf 105015240155303)) (node (lf 129756131049612) (lf 1130512367248523272) (lf 129756131049612) (lf 129756131049612)) (node (lf 62129856946257) (lf 639585919246123016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 10939990040) (lf 1071946878650286116) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 864791188308672540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401625) (lf 1130534357884059662) (lf 5973401625) (lf 5973401625)) (node (lf 1144050111280365750) (lf 6051207673089068548108) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5973155865) (lf 1135007172595253302) (lf 9076861030542101807152) (lf 5973155865)) (node (lf 106115288703129) (lf 131953610063926) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474265) (lf 1130512369261789222) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303419248833) (lf 738668409583337486) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 8560262109091584475156) (lf 2617434119)) (node (lf 15772016811) (lf 83568521084952) (lf 9003074085033454960744) (lf 15772016811)) (node (lf 1728707) (lf 1008906378532257846) (lf 1728707) (lf 1728707)) (node (lf 62129722712141) (lf 118757658394704) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154255887) (lf 3482023) (lf 7305658340891777351716) (lf 3154255887)) (node (lf 1450033) (lf 8265105198911463276568) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 698136016963354636) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363505) (lf 8707538817509052563464) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840614172431630340) (lf 95668450738204) (lf 9076861023945032040484) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 1008918473160097820) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844770111562) (lf 1044920335634071572) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693418338862825528) (lf 7969741114352389636108) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 972878684850667656) (lf 7084234350616960499728) (lf 140749837041720) (lf 972878684850667656)) (node (lf 1564843) (lf 15033172052) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 828759098861748272) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 891790796914212878) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 8707538824106122330132) (lf 286739)) (node (lf 794641) (lf 100065222246416) (lf 135247849717828) (lf 794641)) (node (lf 8389107741) (lf 8855247897879028072492) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 101165472186424) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188963496839159812) (lf 3342663) (lf 8707601875600417259542) (lf 1188963496839159812)) (node (lf 103915728511117) (lf 7084324427007554584600) (lf 103915728511117) (lf 103915728511117)) (node (lf 14497136776) (lf 9372026965513663807564) (lf 14497136776) (lf 14497136776)) (node (lf 9298240007368016167116) (lf 1130534362850115672) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435957263) (lf 3383707) (lf 828752495953510436) (lf 5435957263)) (node (lf 106114751766673) (lf 783720896249823260) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 1062934733606715404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566579) (lf 74772159954952) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615582834823) (lf 12886237248) (lf 9076626843361478115376) (lf 100615582834823)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321693) (lf 1130538756467507222) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 9076689873965052117004) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3162407) (lf 6789194534027151147028) (lf 1597587)) (node (lf 10773348927599370608674) (lf 810727103401459728) (lf 1153049061244076102) (lf 10773348927599370608674)) (node (lf 1040447) (lf 9372026947921477763116) (lf 1040447) (lf 1040447)) (node (lf 7986798631) (lf 16844980292) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3211609) (lf 1153018271696814102) (lf 13624254603)) (node (lf 61026184060967) (lf 7084360455804573614104) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 698136016694919176) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 1108015261108060268) (lf 16175194343) (lf 16175194343))) (node (node (lf 792713258540826760) (lf 819744752043212816) (lf 140748494766116) (lf 792713258540826760)) (node (lf 16308953267) (lf 1008901980485435420) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 137998239301646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 9076897037348888281096) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 918828892922937388) (lf 140749300170800) (lf 3825410071)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 1062939682415673380) (lf 1040479) (lf 1040479)) (node (lf 9445881521099733975230) (lf 1153051256375050252) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 1098959680724041748) (lf 10000375941)) (node (lf 100617059360903) (lf 1134986279256752144) (lf 140753326932048) (lf 100617059360903)) (node (lf 141300197695665) (lf 8855355988668131672116) (lf 141300197695665) (lf 141300197695665)) (node (lf 131957033582820) (lf 138001997496390) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552835723) (lf 3309929) (lf 8707908120375079010326) (lf 112711552835723)) (node (lf 131404458762415) (lf 9298023787849274884120) (lf 131404458762415) (lf 131404458762415)) (node (lf 13624729743) (lf 1130522262853320712) (lf 13624729743) (lf 13624729743)) (node (lf 62129856716849) (lf 6493920521460625080328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161436819) (lf 878307490654584856) (lf 8560262117887677497380) (lf 14161436819)) (node (lf 101716973740181) (lf 1008906378532012060) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 738675560972320788) (lf 6510288921) (lf 6510288921)) (node (lf 9372058511608756486326) (lf 6125057699778824273932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094462613) (lf 112155823800355) (lf 1153052358302613552) (lf 101715094462613)) (node (lf 105565532897432) (lf 12885590080) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589668572) (lf 1130522264866586662) (lf 140752589668572) (lf 140752589668572)) (node (lf 1157564758318907584) (lf 8781388847497343172622) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9003056024455457079316) (lf 10134560903)) (node (lf 24741897609229) (lf 1134990677302804504) (lf 1153056760107286632) (lf 24741897609229)) (node (lf 11953940565910645915652) (lf 9372026953419035902006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 129752774836304) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3375481) (lf 8707610890496253411364) (lf 9731956875)) (node (lf 35737416622097) (lf 9371954879332323426328) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513262256791060496) (lf 738675560435449868) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 141303419314353) (lf 6493992579054663139336) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 810731505810817156) (lf 105564055535644) (lf 792724799251415078) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 117653516222492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1071941933398343700) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 792710505600253964) (lf 1024123) (lf 1024123))) (node (node (lf 1946329101) (lf 8855121781696298680336) (lf 9076770962947600744504) (lf 1946329101)) (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 1130512369932877872) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 140747018469390) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 6125057704176870785044) (lf 1138821)) (node (lf 6509797401) (lf 117657408552976) (lf 1099008059235991620) (lf 6509797401)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 972878684984377400) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432581) (lf 3211601) (lf 1153011674626949142) (lf 84122371432581)) (node (lf 130304812884133) (lf 8264916047727113371672) (lf 130304812884133) (lf 130304812884133)) (node (lf 15571026056) (lf 1135039055815114836) (lf 15571026056) (lf 15571026056)) (node (lf 9298226494919463764140) (lf 140751985139800) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361882121) (lf 3506559) (lf 8560118002699601379364) (lf 44531361882121)) (node (lf 864788446912544912) (lf 918828887084204060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 1098963530625744908) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 972852292208951304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 13691805772) (lf 1071953475719954480) (lf 118209782145159)) (node (lf 135802102669463) (lf 131952938975276) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369933) (lf 792723704772952100) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 1098955282677628940) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 8707655917696434176020) (lf 1409359877)) (node (lf 99517413499013) (lf 9297978747454954586128) (lf 1044953867785797712) (lf 99517413499013)) (node (lf 12819292335) (lf 9371810776238875213870) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 138004279394372) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3440987) (lf 9002839852772854530070) (lf 1155085)) (node (lf 34637770711055) (lf 9297969744653746339864) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 738675560167014408) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 1130537662861443182) (lf 16175194287) (lf 16175194287))) (node (node (lf 96766755192968) (lf 963877532305375248) (lf 8707755005684329529380) (lf 96766755192968)) (node (lf 64325255864371) (lf 864790088797028380) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 137998239399950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 5534689831825006821388) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 48932092846103) (lf 1135001675037114412) (lf 9076770958549554233392) (lf 48932092846103)) (node (lf 3825655833) (lf 131953475846196) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 1107975678689460260) (lf 1827031) (lf 1827031)) (node (lf 141304359002337) (lf 6051207674188580175886) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1153030366190682132) (lf 1105927)) (node (lf 1035927981061849222) (lf 9298239956233342550032) (lf 140753998102608) (lf 1035927981061849222)) (node (lf 1153027620231151792) (lf 8265105214304626065460) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040960235) (lf 1130533262130511942) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3309933) (lf 9076861016248450646038) (lf 112711552835717)) (node (lf 131403384971407) (lf 8855355973274968883224) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040845455) (lf 1130533257969762312) (lf 16040845455) (lf 16040845455)) (node (lf 62129454063665) (lf 8707529810309797806088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801122323) (lf 963877532842246168) (lf 9076770951952484466724) (lf 46732801122323)) (node (lf 103916265447573) (lf 105558753935388) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1130504671472320532) (lf 14564384921) (lf 14564384921)) (node (lf 7986815065) (lf 7305649320498383061004) (lf 7986815065) (lf 7986815065))) (node (node (lf 119309428007063) (lf 1080987066810892384) (lf 140749836943416) (lf 119309428007063)) (node (lf 417835) (lf 138551351017536) (lf 417835) (lf 417835)) (node (lf 876645) (lf 1130533259983028262) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 747675608838094862) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1153051256911921172) (lf 11208351879)) (node (lf 59926403915789) (lf 98966247473176) (lf 1153056760375722092) (lf 59926403915789)) (node (lf 1468229558381068294) (lf 1135012667535818816) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104396091627) (lf 134150821412944) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3506553) (lf 1153012775078117412) (lf 11745222795)) (node (lf 62126769446957) (lf 11543085084) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731804336) (lf 6789194527430081380360) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 98966046916740) (lf 117660831105052) (lf 1153030367398641702) (lf 98966046916740)) (node (lf 31339772698647) (lf 139646433132572) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 738675561106538518) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 828739302619283468) (lf 2056435) (lf 2056435))) (node (node (lf 188431) (lf 783705503086903312) (lf 9003074058645175894072) (lf 188431)) (node (lf 2056347) (lf 138553498501216) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 1130522265537675312) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 9003056021156922195982) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 6051207677487115059220) (lf 90117)) (node (lf 237585) (lf 79170474573840) (lf 9076897063737167347768) (lf 237585)) (node (lf 4362575901) (lf 7527055302971760164908) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 1071953478740197424) (lf 7047258181) (lf 7047258181))) (node (node (lf 7305658333200028598407) (lf 3293509) (lf 6493992586751244533782) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 117657945423896) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503909063) (lf 1008918473160163404) (lf 15503909063) (lf 15503909063)) (node (lf 132507057823917) (lf 17181925456) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973581) (lf 3391869) (lf 7969786163542802956324) (lf 1140973581)) (node (lf 11216124835161333678096) (lf 13690830876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734814781461) (lf 891797947766325260) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 9076590792574226530312) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 138551552344092) (lf 9076861025044543668262) (lf 47832447000599)) (node (lf 65424633159703) (lf 1080987063388209180) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 891797948437413910) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 9076626823570268815372) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1204359) (lf 3244321) (lf 738671708118220820) (lf 1204359)) (node (lf 319523) (lf 6420241635954756255760) (lf 1044943972181082182) (lf 319523)) (node (lf 532543) (lf 9298077842039919706156) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 1130533261190987832) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3391829) (lf 7305703369191469744150) (lf 1138699)) (node (lf 8707655931444491223180) (lf 7084333434206809341976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 9372081019704308629600) (lf 13758980235) (lf 13758980235)) (node (lf 13503584177088541573222) (lf 1099005862830047336) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5435957257) (lf 89619861569552) (lf 90165322743844) (lf 5435957257)) (node (lf 1080969475564863632) (lf 1135001672419213340) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441748119) (lf 698139315632504846) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754100) (lf 140746615816200) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 963870386017198214) (lf 15033983072) (lf 1153030368069730352) (lf 963870386017198214)) (node (lf 135801968320663) (lf 11677630510) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 1130512369127571492) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 9002983962463372509196) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 828743699860488212) (lf 4630618117)) (node (lf 1026919682161262724) (lf 9371810759746200797200) (lf 1071984262045827152) (lf 1026919682161262724)) (node (lf 4362543153) (lf 1008901980485746734) (lf 4362543153) (lf 4362543153)) (node (lf 16577781959) (lf 134150821412932) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3490145) (lf 972859988790345750) (lf 42334217805837)) (node (lf 97318524510375) (lf 8855256894083166552088) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 85221278515208) (lf 130306960629901) (lf 130306960629901)) (node (lf 9372026984762366017710) (lf 140753998405750) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5570224147) (lf 1144003925214478352) (lf 972867685371740196) (lf 5570224147)) (node (lf 64325255864357) (lf 1080962874132037660) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603545) (lf 1062934733740933134) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323383) (lf 8559955859918876213260) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48929945329673) (lf 1080962877555081268) (lf 1153049059767681072) (lf 48929945329673)) (node (lf 106115288719541) (lf 12214501430) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288977) (lf 91269867536422) (lf 6510288977) (lf 6510288977)) (node (lf 141304224686305) (lf 6789140487533087719438) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1098959680724140052) (lf 1543626759)) (node (lf 11611234443) (lf 819738698689249304) (lf 9076870059731589120088) (lf 11611234443)) (node (lf 614467) (lf 7896071254737473241142) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 1130538759688732742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3342703) (lf 6494001601647080685604) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 1080947480969510936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130856783495310) (lf 1107970729612066824) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192107185) (lf 7305586267904576503816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122309) (lf 1335324) (lf 9076843009546522525732) (lf 46732801122309)) (node (lf 103915996881045) (lf 1144019866924613660) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 137998642053140) (lf 761931) (lf 761931)) (node (lf 7852466233) (lf 8781388846397831544844) (lf 7852466233) (lf 7852466233))) (node (node (lf 828746454143238280) (lf 6346364587667236257808) (lf 1044936275599687736) (lf 828746454143238280)) (node (lf 1548443) (lf 138552156323916) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 1107976778201088038) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8560117990604973473806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3162391) (lf 675621313334919188) (lf 286727)) (node (lf 532505) (lf 94567664025616) (lf 140750776483908) (lf 532505)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1107982275759226928) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188959098322862084) (lf 3227975) (lf 738672807629848598) (lf 1188959098322862084)) (node (lf 103915728511141) (lf 139648178307096) (lf 103915728511141) (lf 103915728511141)) (node (lf 15637995657) (lf 8855446073854818779212) (lf 15637995657) (lf 15637995657)) (node (lf 139104127590605) (lf 1062968269717995608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854089) (lf 3506557) (lf 9002803831672416895012) (lf 26939175854089)) (node (lf 106114751783057) (lf 16107044892) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 972862741059141644) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 7969822176946659196936) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 11678277678) (lf 8707691961886615994416) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 1144046255204073500) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 1062934734277804054) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 1107962482066489356) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3227941) (lf 747678907372978196) (lf 1335435)) (node (lf 1466531) (lf 9297933711458680799248) (lf 1107994367903793222) (lf 1466531)) (node (lf 8523341879) (lf 8855446056262632734764) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 108862053597252) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033287691) (lf 3424599) (lf 8707655918795945803798) (lf 5033287691)) (node (lf 1433647) (lf 8855220865286147522584) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 129752774959212) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 1130534364192292972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015053) (lf 783715955024183312) (lf 1071946878650187812) (lf 97316511015053)) (node (lf 12148170899) (lf 918829986595848220) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 747682759824424974) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800691) (lf 9003074032256896827400) (lf 8523800691) (lf 8523800691))) (node (node (lf 13745439023113) (lf 16913031292) (lf 1071953475720052784) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 972867689868099620) (lf 794719) (lf 794719)) (node (lf 140204310388927) (lf 1153049057351761932) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9002839851673342902292) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9298077826646756917264) (lf 1071986461069115472) (lf 10847144907794593103878)) (node (lf 141300197744817) (lf 8265006135112823734324) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621357445551800420) (lf 17181139012) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 81000834017453136398098436) (lf 3178857) (lf 140747555340310) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 7896071238244798824472) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 85221278613512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946225) (lf 1152999579059339272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 13087473688) (lf 1098968476817162276) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 918834384642424860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 1130537656418992142) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280234678) (lf 675616915288408076) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48932092846089) (lf 918841539252813888) (lf 1153051258790969392) (lf 48932092846089)) (node (lf 105565532897460) (lf 138550679928886) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 91269867634726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124345056) (lf 7969732108252646506510) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 8707836061681529323540) (lf 4764917767)) (node (lf 15771984011) (lf 963853888912588824) (lf 9076861061328427384936) (lf 15771984011)) (node (lf 11953940565911115702338) (lf 8265105215404137693238) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 68726792478797) (lf 138003205521488) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154239499) (lf 3359091) (lf 747687703466000420) (lf 3154239499)) (node (lf 35737416622125) (lf 8855401009271242670104) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418129) (lf 698139315498287116) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347177) (lf 9002686722688942260232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840616371656237060) (lf 98966985670684) (lf 9076897052742051069988) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 1080976068271767580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 1044916485665652756) (lf 1827037) (lf 1827037)) (node (lf 1693418338862694456) (lf 1153012773467504652) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972878684850651272) (lf 684626313834856464) (lf 8560262128882793775160) (lf 972878684850651272)) (node (lf 1564827) (lf 16107044948) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 96767425675312) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1153030365788028942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 9002686729286012026900) (lf 548883)) (node (lf 794689) (lf 105562780467216) (lf 17180524612) (lf 794689)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 138001057873976) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432583) (lf 3244363) (lf 8781388851895389683734) (lf 84122371432583)) (node (lf 130304812916909) (lf 7527046284777389129752) (lf 130304812916909) (lf 130304812916909)) (node (lf 15570878600) (lf 9372081008709192351820) (lf 15570878600) (lf 15570878600)) (node (lf 9298240007368016167084) (lf 1130537661385048152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44533509398543) (lf 3408255) (lf 7305739405685070168100) (lf 44533509398543)) (node (lf 132504104607917) (lf 810742494416699420) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726246480931749908) (lf 1130533258238197772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 1098953083654275080) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879239) (lf 13087801408) (lf 1153022671488221232) (lf 118207768879239)) (node (lf 135802505339063) (lf 112161729380396) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820749) (lf 140747891458070) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 1153030365653811212) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7305703368091958116372) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8264952072126085890064) (lf 9003074066341757288518) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 9372080991117006307372) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 118757658394692) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3277145) (lf 828744799372115990) (lf 11476787339)) (node (lf 61027123601455) (lf 810731501447970840) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710733) (lf 698139315229851656) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192058031) (lf 1108015258960576620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 864780748316999696) (lf 891802891542118436) (lf 79724123619464)) (node (lf 8929043885775664726162) (lf 1080959575597105180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 891797947900542990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 6051171644292049518604) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 918841537910636588) (lf 8560262124484747264048) (lf 5972893719)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099197104318) (lf 1153052355886694412) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 140747421024276) (lf 11074117765)) (node (lf 819750800901554310) (lf 8265105194513416765456) (lf 1108016358136594512) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 9298077846437966217268) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 1044943975603830854) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3342697) (lf 8781695096670051434518) (lf 95117487743109)) (node (lf 131403519221903) (lf 9371810764144247308312) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040681615) (lf 1044920334828765192) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695761) (lf 6789068426640514777096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 8707836070477622345764) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 1135007169977434140) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691792317210438565912) (lf 747682760227078164) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7986913385) (lf 6493992581253686394892) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280507029) (lf 1080976073842098252) (lf 1153055656837546032) (lf 119307280507029)) (node (lf 105565532881048) (lf 117660629778496) (lf 105565532881048) (lf 105565532881048)) (node (lf 140752589668568) (lf 1044926383417786406) (lf 140752589668568) (lf 140752589668568)) (node (lf 1157563658807279808) (lf 9002749776382260445198) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 1153049057888632852) (lf 11208302727)) (node (lf 26941055082509) (lf 1143997876691763224) (lf 9076870070726705397868) (lf 26941055082509)) (node (lf 1630279) (lf 963875879145603136) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 138004547862608) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96216999387271) (lf 3408249) (lf 8781397866791225835556) (lf 96216999387271)) (node (lf 62126769446959) (lf 9298239960631389061144) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884082704) (lf 747682759690207244) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1153054011731837160) (lf 738665111048454152) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83572884127876) (lf 107215269134364) (lf 9076590809066900946982) (lf 83572884127876)) (node (lf 9002857885867424645268) (lf 123151745450012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1130534358286712852) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 7969786150348663422988) (lf 1040507) (lf 1040507))) (node (node (lf 4093878293) (lf 9371630615761105649680) (lf 9003056044246666379320) (lf 4093878293)) (node (lf 2056371) (lf 131955757547606) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 96767425773616) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 8560262105793049591822) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 6493992585651732906004) (lf 1204357)) (node (lf 4362313745) (lf 123154966773776) (lf 1108015258624950340) (lf 4362313745)) (node (lf 16980091061) (lf 918828887621337132) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 1130522266074546232) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 3244369) (lf 7305658333195195957270) (lf 9731907717)) (node (lf 130303739076749) (lf 8855211858086892765208) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 9298240007367613317292) (lf 1062977065811017832) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288473613) (lf 3539327) (lf 8707691955289546227748) (lf 3288473613)) (node (lf 1080969475564880044) (lf 94563637493788) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65426915254295) (lf 1130537656284774412) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 1062924286098538504) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819738705199775878) (lf 1335380) (lf 140749300072496) (lf 819738705199775878)) (node (lf 100617327796375) (lf 138550008840236) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529086) (lf 1107962482066587660) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 8781442893991406600212) (lf 2483101701)) (node (lf 125906229502117) (lf 9371765723749927010320) (lf 1062968266563715152) (lf 125906229502117)) (node (lf 17114325175) (lf 918829987132964910) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 129752774836292) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3490139) (lf 82468741349398) (lf 42333143932939)) (node (lf 61026049777679) (lf 9371756720948718764056) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 1108016360619688046) (lf 17114718443) (lf 17114718443))) (node (node (lf 96766755176584) (lf 1008895936393117712) (lf 8781541981979301953572) (lf 96766755176584)) (node (lf 29140480991253) (lf 918833285130780700) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 972862741193359374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 6051198665889813790732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677893641) (lf 1144021519279570988) (lf 8707908134668730171440) (lf 1677893641)) (node (lf 4362543157) (lf 138550545711156) (lf 4362543157) (lf 4362543157)) (node (lf 17114587351) (lf 140748495478820) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002305) (lf 675618014800035854) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 972858889278717972) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 10200776728) (lf 9003056061838852423768) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 9298167918430513791028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726059) (lf 1071965573368102982) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 3162479) (lf 1153051257046138902) (lf 774698310208405636)) (node (lf 131404458746023) (lf 9298077831044803428376) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528134) (lf 1071941932593037320) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510992464) (lf 9002677715489687502856) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 1153040262869221412) (lf 29139004497941)) (node (lf 134702859493557) (lf 963875879145439260) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272217) (lf 85222083821588) (lf 15101272217) (lf 15101272217)) (node (lf 7986815033) (lf 738667310071709708) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094446217) (lf 1080987068958376032) (lf 891813886658396216) (lf 101715094446217)) (node (lf 11585104751533025017898) (lf 13690896460) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843843) (lf 1071947981182058534) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 792711605111881742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 1153052356423565332) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 100065759117336) (lf 1153056760509939822) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 8265105220901695832128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873101) (lf 138005084799056) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222791) (lf 3539321) (lf 6789194542823244169252) (lf 11745222791)) (node (lf 62125695672337) (lf 11677319196) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 828747552983023628) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597586608) (lf 792708306576998408) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 98966248267908) (lf 123156241842204) (lf 972868784883367974) (lf 98966248267908)) (node (lf 65424767508519) (lf 1008923970718318620) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 747682760361295894) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 7969822179145682452492) (lf 2056427) (lf 2056427))) (node (node (lf 516111) (lf 810727101253779472) (lf 9076861034940148318264) (lf 516111)) (node (lf 9224227824150015983770) (lf 139653010145376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 1044931880975925296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 9076842997451894620174) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3424531) (lf 6493929535256949604372) (lf 155653)) (node (lf 532509) (lf 1008885487810871312) (lf 1153055657374416952) (lf 532509)) (node (lf 8389140541) (lf 783720898799976492) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 1130534360165761072) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122313) (lf 3342661) (lf 6789140491931134230550) (lf 1122313)) (node (lf 95119232770189) (lf 123155503644696) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036103) (lf 1080976068271833164) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091597) (lf 1044953871208480856) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854093) (lf 3416479) (lf 8560081973902582349860) (lf 26939175854093)) (node (lf 11216124835161333661712) (lf 688156) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610181) (lf 1130512367516958732) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 1153018270757289992) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 139651063988252) (lf 828759093828583472) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 1135030259721961500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 85222218137622) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 1153022669072302092) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335431) (lf 3277089) (lf 7969732111551181389844) (lf 1335431)) (node (lf 1351843) (lf 7527046280379342618640) (lf 1062958370958999622) (lf 1351843)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 1071957876786708536) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3424597) (lf 792716003158392854) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 7527055291976643887128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 9372081028500401651824) (lf 1925323) (lf 1925323)) (node (lf 110621361578709332567834670) (lf 1130537662458789992) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44533509398537) (lf 107212047613968) (lf 972867685371641892) (lf 44533509398537)) (node (lf 1466419) (lf 1144008871808172060) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 698140415144149006) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 9076770936559321677832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 963870385950048390) (lf 16107462768) (lf 972874282441506864) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553499295948) (lf 90170356006948) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304358953183) (lf 9076770938758344933388) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 828743700665794580) (lf 2483200005)) (node (lf 1368103) (lf 7896125277042280857616) (lf 1099005860212703312) (lf 1368103)) (node (lf 11806208975238779568176) (lf 9371954891426951331886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 138005084799044) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 1062931982679932950) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 9297978751853001097240) (lf 97318524510351) (lf 97318524510351)) (node (lf 129757137707210) (lf 137997836648456) (lf 129757137707210) (lf 129757137707210)) (node (lf 1974385) (lf 6493884492663606050824) (lf 1974385) (lf 1974385))) (node (node (lf 10109185075051545919507) (lf 1144021517400522768) (lf 1044925280483409956) (lf 10109185075051545919507)) (node (lf 64325255864341) (lf 1135006070465789980) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 1130533258372415502) (lf 6510288983) (lf 6510288983)) (node (lf 140204310192311) (lf 9002677717688710758412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825410057) (lf 1135006073083625524) (lf 8781713125362212110384) (lf 3825410057)) (node (lf 101717107974297) (lf 117659958689846) (lf 101717107974297) (lf 101717107974297)) (node (lf 12986944728738600517712) (lf 137999849914406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224686273) (lf 738668408778031118) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 1107966880113098772) (lf 2617368583)) (node (lf 15772000427) (lf 864774695634042904) (lf 9076897081329353392216) (lf 15772000427)) (node (lf 1630403) (lf 9371810780636921724982) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 140750777180230) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 3375473) (lf 6789149506826970382372) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 1134990677303263256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 1130538755527983112) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363561) (lf 675614716265152520) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 83417800140907063963435012) (lf 1597468) (lf 1153049058962374692) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 112155823800348) (lf 134702859460757) (lf 134702859460757)) (node (lf 680011) (lf 972862741596012564) (lf 680011) (lf 680011)) (node (lf 7047159865) (lf 9076536751577721241612) (lf 7047159865) (lf 7047159865))) (node (node (lf 972861642219094152) (lf 6641512492847125954576) (lf 1098979471933440056) (lf 972861642219094152)) (node (lf 2056381) (lf 139651667968076) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 1130538757541249062) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 9002839848374808018958) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 7969669061156398088212) (lf 155659)) (node (lf 794649) (lf 95667175669776) (lf 118753162035268) (lf 794649)) (node (lf 4094009373) (lf 810742496564248620) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1130538758212337712) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188963496369373188) (lf 3260743) (lf 7969732112650693017622) (lf 1188963496369373188)) (node (lf 97318390243469) (lf 6420241640352802766872) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143113) (lf 9298167931624653324364) (lf 15638143113) (lf 15638143113)) (node (lf 139104127590573) (lf 1130533263338471512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898505) (lf 3539325) (lf 9076590807967389319204) (lf 44531361898505)) (node (lf 132504104607919) (lf 16912449564) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632900) (lf 1044920335097200652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834835) (lf 12080930868) (lf 8781478938181588418608) (lf 100615582834835)) (node (lf 135802102669491) (lf 1144052852273938460) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321741) (lf 1071941933532561430) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719037) (lf 140746884153356) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3309861) (lf 7969741118750436147220) (lf 1597579)) (node (lf 1351717) (lf 9371720687753653223440) (lf 140750776565830) (lf 1351717)) (node (lf 516143) (lf 9298167914032467279916) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 138001997414468) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3490135) (lf 8781442895090918227990) (lf 9597722763)) (node (lf 26941189349415) (lf 9297942723055982067736) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 698134917183275016) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 1099008061853302892) (lf 16175194347) (lf 16175194347))) (node (node (lf 97316511015049) (lf 878297594512916496) (lf 1098968476817063972) (lf 97316511015049)) (node (lf 16308936883) (lf 95663149137948) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 792718756098211854) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896951) (lf 9076861008551869251592) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945346069) (lf 17046986878) (lf 1098975073886928944) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1044925283906158628) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 9003074034455920082956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 81369229721620) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 9371864802941729341456) (lf 1099008059235991632) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 9298023803242437673012) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145191) (lf 17181925444) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743115) (lf 3211625) (lf 8707836062781040951318) (lf 95117487743115)) (node (lf 131403519221927) (lf 8265006119719660945432) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097464460) (lf 137997836746760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913489) (lf 5534689829625983565832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 878296495538143256) (lf 1107975676206120996) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 100061195714588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 1107970730014720014) (lf 53332287332377) (lf 53332287332377)) (node (lf 1112522164304265398) (lf 9076473701182937939980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84628054252196339615170568) (lf 1008911880586788928) (lf 9003083061446384140336) (lf 84628054252196339615170568)) (node (lf 864792845495992472) (lf 139650191573046) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095064) (lf 137999850012710) (lf 123709958095064) (lf 123709958095064)) (node (lf 1157564759124345024) (lf 8560027918612425900046) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 9002983966861419020308) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 1008889885857382424) (lf 1153051262549065832) (lf 8633859947400709554314)) (node (lf 11953868503918561476612) (lf 8855401025763917086774) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 59930564993069) (lf 127553751547984) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 7969741127546529169444) (lf 9961448974183116652550)) (node (lf 26941189365777) (lf 9298122867041077215256) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192721) (lf 1130484879725854732) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 9076473698983914684424) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190675) (lf 100066497314844) (lf 1153055656032239652) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1135019264605519900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 1062934734143586324) (lf 1810643) (lf 1810643)) (node (lf 1693418338057388088) (lf 6789194529629104635916) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1269907) (lf 7895891089861657165840) (lf 8707836081472738623544) (lf 1269907)) (node (lf 2056383) (lf 16912449620) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 138000521003056) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 972855590743834638) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 9076473705580984451092) (lf 77978150488493595035746308)) (node (lf 1946361873) (lf 112159850332176) (lf 1071984262045827140) (lf 1946361873)) (node (lf 12953559213) (lf 9371756731943835041836) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 1130512370469748792) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907719) (lf 3457357) (lf 9002749780780306956310) (lf 9731907719)) (node (lf 130304007577741) (lf 774702704428941336) (lf 130304007577741) (lf 130304007577741)) (node (lf 127557845958792) (lf 1135030259721961556) (lf 127557845958792) (lf 127557845958792)) (node (lf 8855504637150434525356) (lf 1108004265991782488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140957193) (lf 3441023) (lf 828752496758816804) (lf 1140957193)) (node (lf 132503030833297) (lf 819749693805658140) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1071941932861472780) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1107960283043233800) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 13690830883) (lf 96762392510512) (lf 118209782161559)) (node (lf 101717107859607) (lf 11543412780) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 140754333909014) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 972854491232206860) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3227943) (lf 792714903646765076) (lf 1089541)) (node (lf 10773348927598900822020) (lf 9297969740255699828752) (lf 9076861042636729712710) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 138003205521476) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3359067) (lf 828744800177422358) (lf 13624270987)) (node (lf 61026184060943) (lf 7896017195049270280216) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132727140421) (lf 1130484879457419272) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114734831) (lf 1130538762238869612) (lf 17114734831) (lf 17114734831))) (node (node (lf 792713258540826760) (lf 918841536031588368) (lf 7969885242734605287460) (lf 792713258540826760)) (node (lf 1482805) (lf 1144009971319816220) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1130512367651176462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 6493893502061884063756) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 1008900885470511148) (lf 8707836077074692112432) (lf 31337759301641)) (node (lf 3825655861) (lf 12080283700) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 1098968479434702884) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 5534689832924518449166) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 891794095449096212) (lf 11074183301)) (node (lf 1035927981531652258) (lf 8855401004873196158992) (lf 1108019656671526992) (lf 1035927981531652258)) (node (lf 9445602264933595545776) (lf 1008905279020630068) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 1130531063107223622) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3359083) (lf 1153049058022850582) (lf 112709673787525)) (node (lf 96218744414351) (lf 918817892505059352) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 1130531058946473992) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695729) (lf 666607517010395144) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 89620398899224) (lf 8781623046772594769956) (lf 1220629)) (node (lf 134702322573477) (lf 1144014369366392860) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272279) (lf 792718756500865044) (lf 15101272279) (lf 15101272279)) (node (lf 7986913369) (lf 6789140486433576091660) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094462601) (lf 1144026468625399884) (lf 1153056756349190192) (lf 101715094462601)) (node (lf 499755) (lf 123158187999296) (lf 499755) (lf 499755)) (node (lf 140752589652184) (lf 1130531060959739942) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162371) (lf 9076536752677232869390) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 9003074038853966594068) (lf 13355786375)) (node (lf 59926672416805) (lf 94568200896536) (lf 9076897092324469669996) (lf 59926672416805)) (node (lf 1468229559387742274) (lf 1008911876090396736) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 68726792233005) (lf 130852286480464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956871) (lf 3424633) (lf 9002758795676143108132) (lf 9731956871)) (node (lf 62125695688721) (lf 9372026936926361485336) (lf 62125695688721) (lf 62125695688721)) (node (lf 1513271053890756624) (lf 1130494775330652172) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1085498367919587504) (lf 7305658325498614562824) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 98966248267922) (lf 112163272884252) (lf 9002839861568947552294) (lf 98966248267922)) (node (lf 1499191) (lf 131948912214044) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9076590794773249785868) (lf 2072827) (lf 2072827))) (node (node (lf 4093878285) (lf 9663905808) (lf 9076843020541638803512) (lf 4093878285)) (node (lf 1400987) (lf 139652339056726) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 138000521101360) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 9002983963562884136974) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 6789140490831622602772) (lf 1335429)) (node (lf 6510092313) (lf 131951059927056) (lf 140753326932036) (lf 6510092313)) (node (lf 16980091053) (lf 7896125292435443646508) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1044936279022436408) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778629) (lf 3293521) (lf 747680006884605974) (lf 10268778629)) (node (lf 130304812884109) (lf 9297933715856727310360) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328511995280900106) (lf 9371954913417183887446) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1957999) (lf 1130533264412213352) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1597475) (lf 9002839860469435924516) (lf 5435957261)) (node (lf 1080961229026328720) (lf 963864884028997660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426780905495) (lf 1107970729880502284) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1071931485487497224) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963853893275631750) (lf 1597524) (lf 891809488611885104) (lf 963853893275631750)) (node (lf 135801968418983) (lf 139649520484396) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 828752501791981604) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 140746884251660) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 9002803822876323872788) (lf 4630585349)) (node (lf 810742502000967812) (lf 7527136352371890192400) (lf 1098997064119550032) (lf 810742502000967812)) (node (lf 17114325167) (lf 7896125293534955274286) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 138004547862596) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 3318163) (lf 140747555242006) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 819738700702728216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 792718755695558664) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1130538762373087342) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 1080953530431176720) (lf 9002902910864219226148) (lf 1204243)) (node (lf 64324987412517) (lf 98961684070428) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1130522263255973902) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 6493920523659648335884) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825410069) (lf 918829992434565166) (lf 8781695110963702595632) (lf 3825410069)) (node (lf 3825639449) (lf 139650057355316) (lf 3825639449) (lf 3825639449)) (node (lf 2089183) (lf 792724804284579878) (lf 2089183) (lf 2089183)) (node (lf 141304358904033) (lf 1153003977508569102) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1044916484390387732) (lf 1543577607)) (node (lf 1400875) (lf 774702701744455704) (lf 9076843038133824847960) (lf 1400875)) (node (lf 1153027620096901296) (lf 9371954894725486215220) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3244399) (lf 9076870023447705403414) (lf 918813498284261508)) (node (lf 131403384938639) (lf 9371864807339775852568) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059348295822) (lf 1130534357481406472) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488510795824) (lf 9076464691784659927048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190542357) (lf 1080971123154092056) (lf 8707908128071660404772) (lf 46731190542357)) (node (lf 101716973625493) (lf 1008911876090232860) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687640) (lf 137998641954836) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986683961) (lf 7969732107153134878732) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280490633) (lf 1135039058432458864) (lf 9002902921859335503928) (lf 119307280490633)) (node (lf 1564861) (lf 117661435084876) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 1153018271159943182) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 9076897043945958047764) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 105563317338136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761479) (lf 8855401031261475225664) (lf 1761479) (lf 1761479)) (node (lf 132507057873069) (lf 135250333057104) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783705509597364358) (lf 3187075) (lf 792723698934480932) (lf 783705509597364358)) (node (lf 62126769446929) (lf 12080021532) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 8560081958509419560968) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 123158389325852) (lf 1071947978161913894) (lf 1237015)) (node (lf 65424767508503) (lf 1080981565829988380) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 792718756635082774) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701))) (node (node (lf 4228046863) (lf 819734300642738192) (lf 1153051259327840312) (lf 4228046863)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1130531061630828592) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 9003074035555431710734) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 675621312529612820) (lf 90119)) (node (lf 794653) (lf 1134986279256293392) (lf 108857020432452) (lf 794653)) (node (lf 4094074925) (lf 7895990184446622285868) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 1098975076504469552) (lf 7852630117) (lf 7852630117))) (node (node (lf 9739988966106397196292) (lf 3162439) (lf 738672806824542230) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 131951596797976) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143175) (lf 1135019264605585484) (lf 15638143175) (lf 15638143175)) (node (lf 139104396091565) (lf 1044953869060997208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898509) (lf 3441021) (lf 8707655926492527198244) (lf 44531361898509)) (node (lf 106114751783085) (lf 14362001436) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 85221547048972) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 828737102790721544) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659591) (lf 11544059948) (lf 7969822198936891752496) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 1144037459110920220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 137998776270870) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 891789696731480076) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597575) (lf 3178789) (lf 8560027921910960783380) (lf 1597575)) (node (lf 1368227) (lf 8264916043329066860560) (lf 1071965570347958342) (lf 1368227)) (node (lf 4228309039) (lf 1008900880974118956) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 1130537659237564472) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3539285) (lf 7969786155846221561878) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 783709903683698712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 85221547401228) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 1130538761970434152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5436219409) (lf 10939924496) (lf 1044925280483311652) (lf 5436219409)) (node (lf 3691421747) (lf 810743593928343580) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 738675560569667598) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908639412) (lf 8707908112678497615880) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1253401) (lf 16107724912) (lf 1044931877553176624) (lf 1253401)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 90168208523300) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 9003056020057410568204) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 7969822183543728963604) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 8265060158517142978576) (lf 1108013059601662032) (lf 10846928735012479320070)) (node (lf 106115691389105) (lf 8264961099116549947444) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 135250333057092) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 1071939182068891670) (lf 81000833945388945089052676)) (node (lf 131403519221931) (lf 9371765728147973521432) (lf 131403519221931) (lf 131403519221931)) (node (lf 120960038027404) (lf 891797947497889800) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856946281) (lf 630578719991365640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 107212584484888) (lf 1062939679261327396) (lf 10134659219)) (node (lf 64324987297813) (lf 1144013269854748700) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348761) (lf 1071941932995690510) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280365782) (lf 1153002877862707212) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5972893705) (lf 1008906383028650038) (lf 9003074054247129382960) (lf 5972893705)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345490649) (lf 891803996086911014) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304224555201) (lf 7305649321597894688782) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 140747421122580) (lf 4764852231)) (node (lf 11745452171) (lf 918817891967795224) (lf 8781713156148537688168) (lf 11745452171)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 140754334302278) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3408241) (lf 747687702660694052) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1143997876692221976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 140747891343368) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 7969669054559328321544) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980732527781374738436) (lf 107213926793244) (lf 9003074047650059616292) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 963882476215304220) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 1130522263658627092) (lf 1007699) (lf 1007699)) (node (lf 1693418338862825560) (lf 1153011673955860492) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 972878684850667668) (lf 6715299469142098378768) (lf 1107986671322398776) (lf 972878684850667668)) (node (lf 1564851) (lf 14362001492) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 140754334040102) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 9076626824669780443150) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 3408153) (lf 8559964871516177481748) (lf 548875)) (node (lf 532497) (lf 98965710602256) (lf 134148203872324) (lf 532497)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 140749300785200) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188963496839159814) (lf 3293511) (lf 8560027923010472411158) (lf 1188963496839159814)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 15571026118) (lf 9371954907919625748556) (lf 15571026118) (lf 15571026118)) (node (lf 139104127393965) (lf 1071975468972752984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288473615) (lf 3359103) (lf 1153018272636338212) (lf 3288473615)) (node (lf 132503030849681) (lf 17046683676) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762089264516544363790356) (lf 1130531059214909452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 9002839845076273135624) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 12215148598) (lf 9002839867066505691184) (lf 118207768879251)) (node (lf 105015777091751) (lf 95669054717996) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 1107970730551590934) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 891789697402585100) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3326245) (lf 9002758786880050085908) (lf 1335443)) (node (lf 10773132750418740527108) (lf 7527055287578597376016) (lf 9002983994349209714758) (lf 10773132750418740527108)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 10402529348) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3178841) (lf 9076590800270807924758) (lf 11476770955)) (node (lf 26941189316623) (lf 9371729699350954491928) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 1130480481410842632) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 1130537662727225452) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 97316510998665) (lf 878300893047848976) (lf 1107975676206022692) (lf 97316510998665)) (node (lf 12282388627) (lf 963865983540641820) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 85221681168398) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1153051256106614792) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910025) (lf 783720904101576748) (lf 1107982273275887664) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1130531060825522212) (lf 778327) (lf 778327)) (node (lf 9445881521099734106302) (lf 9076861010750892507148) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 972858889278619668) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1080943082922999824) (lf 1108015258624950352) (lf 88859811120685952352403462)) (node (lf 141300197728433) (lf 918833285667848244) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175145189) (lf 108862053679174) (lf 16175145189) (lf 16175145189))) (node (node (lf 112709673787531) (lf 3228009) (lf 9076770944255903072278) (lf 112709673787531)) (node (lf 105015240155279) (lf 8855301930079440338968) (lf 105015240155279) (lf 105015240155279)) (node (lf 129757137707148) (lf 972862740790706184) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129856913457) (lf 6051198663690790535176) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 864780748853870616) (lf 140748494864420) (lf 14161207443)) (node (lf 101716973740197) (lf 963870381587218460) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385241) (lf 698140415546802196) (lf 5973385241) (lf 5973385241)) (node (lf 1144050110474928310) (lf 1153003977374351372) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 9076870037741356564528) (lf 84122774184073)) (node (lf 101717040857240) (lf 112163071557696) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564942040) (lf 972868789379727398) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124213952) (lf 8707601871202370748430) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8707908119275567382548) (lf 9597689991)) (node (lf 1417261) (lf 1080947480969052184) (lf 9076897090125446414440) (lf 1417261)) (node (lf 11953940561512599404548) (lf 9371954895824997842998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 138004279394384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387275) (lf 3252619) (lf 8560036937906308562980) (lf 96216999387275)) (node (lf 62125695688749) (lf 9371909843336049639448) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756684) (lf 698140415009931276) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419347121) (lf 1153003977105915912) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516071190661) (lf 107214597963804) (lf 1153056755543883812) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 1144026463994478620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 1130533258775068692) (lf 1810635) (lf 1810635)) (node (lf 1693417238545760312) (lf 792710504794947596) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269899) (lf 8264825971336519286800) (lf 9002983986652628320312) (lf 1269899)) (node (lf 1466539) (lf 17046683732) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 891809493645049904) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1071934784022380558) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1153003977911222292) (lf 1106053)) (node (lf 4362313753) (lf 9664364560) (lf 140753058463812) (lf 4362313753)) (node (lf 16980123837) (lf 8264961094718503436332) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 138001057972280) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778631) (lf 3178833) (lf 9076536757075279380502) (lf 10268778631)) (node (lf 103915460010125) (lf 7895981166252251250712) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845958792) (lf 1144037459110920276) (lf 127557845958792) (lf 127557845958792)) (node (lf 9298240007368015970476) (lf 1130538760896692312) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 26939175837705) (lf 3473791) (lf 7969822192339821985828) (lf 26939175837705)) (node (lf 132504104607889) (lf 864785690750451740) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426915254343) (lf 1130534357749841932) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 891787498379329544) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 13691543628) (lf 1044931877553078320) (lf 118209782145171)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 1044912086343876620) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3260711) (lf 8560081965106489327636) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 8264961079325340647440) (lf 1153056757825585222) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 8264961095818015064110) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 127553751547972) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7969822184643240591382) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 8264952076524132401176) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 698140414741495816) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735727) (lf 1099009161364930670) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96766755192972) (lf 107212048072720) (lf 8560181053094384680996) (lf 96766755192972)) (node (lf 31339638579237) (lf 819754091852234780) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 85221681266702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 639588118269378572) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 48929945346057) (lf 1080971124496269356) (lf 9002983982254581809200) (lf 48929945346057)) (node (lf 4362543159) (lf 123157382692916) (lf 4362543159) (lf 4362543159)) (node (lf 17114603743) (lf 1130537657895387172) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002353) (lf 6051198666989325418510) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 738671712145571973) (lf 3424565) (lf 9002902902068126203924) (lf 738671712145571973)) (node (lf 1035923583015338118) (lf 8855446040869469945872) (lf 140753863868496) (lf 1035923583015338118)) (node (lf 1153027620231151800) (lf 1144013269855010868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 109412288176133265261412394) (lf 1062958374113345606) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552868493) (lf 3244397) (lf 9003074039953478221846) (lf 112711552868493)) (node (lf 131403384971431) (lf 7896125281440327368728) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 1062934733338279944) (lf 16040648847) (lf 16040648847)) (node (lf 62129722499121) (lf 7969660047360073564168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46730922074131) (lf 107212584943640) (lf 9002983975657512042532) (lf 46730922074131)) (node (lf 103916265447589) (lf 918839882200645660) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 828747553519894548) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986913337) (lf 738667309266403340) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280507017) (lf 123156241842260) (lf 1098979471933341752) (lf 119307280507017)) (node (lf 516147) (lf 131954281152576) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1062940781927301158) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1153011674090078222) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 9076861015148939018260) (lf 10134610055)) (node (lf 59926672416781) (lf 95667712540696) (lf 1153055660864077932) (lf 59926672416781)) (node (lf 1468220762288046086) (lf 1080969471202066496) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 110016382146554406048989228) (lf 138004682096720) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745239183) (lf 3449251) (lf 9076545771971115532324) (lf 11745239183)) (node (lf 35737416605713) (lf 9372080980121890029592) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078755344) (lf 792718755963994124) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1153054011731837104) (lf 747672310303211528) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 810731505810817156) (lf 13086916636) (lf 140748628983846) (lf 810731505810817156)) (node (lf 31339772796967) (lf 138546787287068) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 140747891441684) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 1153018271025725452) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038557708) (lf 774698303697944592) (lf 1153049060304551992) (lf 10478164998020038557708)) (node (lf 2056363) (lf 131956428636256) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 972874286937866288) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 9076770939857856561166) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 738671707312914452) (lf 1597573)) (node (lf 10625756967207180632080) (lf 138548129792016) (lf 140753863868484) (lf 10625756967207180632080)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1130531062167699512) (lf 1892455) (lf 1892455))) (node (node (lf 10268844169) (lf 3342673) (lf 9076545764274534137878) (lf 10268844169)) (node (lf 6936768500368374268044) (lf 9371720692151699734552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 9372026971011221946454) (lf 1679563) (lf 1679563)) (node (lf 62129856929839) (lf 1071984265065775208) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 44533509398541) (lf 734170311808974864) (lf 9076626836764408348708) (lf 44533509398541)) (node (lf 8855301943827497320592) (lf 1008900880973791260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 1130538755796418572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138554908754148) (lf 1098953083654373384) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 963870386017198226) (lf 14362632278) (lf 7969885249331675054128) (lf 963870386017198226)) (node (lf 105015642742935) (lf 105564793733166) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 90170355908644) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 8560262104693537964044) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 9076590799171296296980) (lf 1409392645)) (node (lf 1026919682631049378) (lf 864770298930003984) (lf 1108004263508508752) (lf 1026919682631049378)) (node (lf 1144019871287656622) (lf 8265060175009817395246) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16040911047) (lf 130852286480452) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3375457) (lf 891795194960723990) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 7896026202248525037592) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 1130500272620437512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 140753461534830) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 1080971122617221136) (lf 9076689887159191650340) (lf 1543675923)) (node (lf 33538930286629) (lf 963869282075574300) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 1044920335231418382) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 666609715228344332) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972893717) (lf 819754099167117364) (lf 9003056039848619868208) (lf 5972893717)) (node (lf 4362543129) (lf 105565330604086) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297)) (node (lf 141304358904001) (lf 6125057700878335901710) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 1062930883168305172) (lf 2617319431)) (node (lf 3154485291) (lf 783709901133414424) (lf 9003074076237361938520) (lf 3154485291)) (node (lf 565315) (lf 9298239976024551850036) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 1153052356557783062) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 963853888913047576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855441318030) (lf 1098963530357309448) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192107241) (lf 1153002877594271752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801155093) (lf 1135014318682636312) (lf 8781695104366632828964) (lf 46732801155093)) (node (lf 134702591025317) (lf 1080969471201902620) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 891797948303196180) (lf 778333) (lf 778333)) (node (lf 7852597337) (lf 8560027917512914272268) (lf 7852597337) (lf 7852597337))) (node (node (lf 119309428007061) (lf 684626310076760080) (lf 1153030368606601272) (lf 119309428007061)) (node (lf 1548467) (lf 123158993305676) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 1098969578946330662) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 828740402130911246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 1153055654958497812) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 112160387203096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1892551) (lf 9371909865326282195008) (lf 1892551) (lf 1892551)) (node (lf 139104127639757) (lf 138005219033168) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3219847) (lf 7305703376888051138596) (lf 1187857)) (node (lf 11215908654132681342992) (lf 12214255644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1089988771729391762) (lf 85221546950668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 8707655911099364409352) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691192343) (lf 131952334995484) (lf 140748629082150) (lf 3691192343)) (node (lf 30239992635415) (lf 1135024762163740700) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 828747553654112278) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 8707691942095406694412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1288081174635397134) (lf 864770297587531792) (lf 9003083065844430651448) (lf 1288081174635397134)) (node (lf 4362575925) (lf 139654083887216) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1062946279485440048) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 9076861011850404134926) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p37631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x408c80d86d917ee0864543423183e23d6c7a986d9268d003e11086051e7a08c44138829105620b43eb87db0fba1f7c443884d0ff6220c00781f1008a3cfc7b7c45f08dd3cfe7c5934f1f0d003e3028f6f1e7e046c0648305001e1b64237904c9e7f4d2479f4f6f8082012479f4f3d8c0a08847b78237008a010479e4f6f904e20b43eb87df110e220c7b7903f20664d3e311934d88c211d27b7c1f1008a4d247b7534391fa221a99fc201166141a62b98585098d41760688e870f521ddc30c86e10f121a44349906920b91f8e3f188848467088411950698c320a641fd870706aa1c8282ec29f082a4bf43e9504f82363e6a4f6c7710f0127a60f889f48987045409181211ee1130610289e881a33a1c3d386190dc21e24348869301b2130406884c30e0a1e9c0f6871f0bd617dc2fc80330ca227b4816c06f00ea13724f6c48109251dfe3b8877e93cf27b40c489e69f2f01e47a04f899f1232dc0d48cb29f1306ec0d78d4e9ed31dc420587809d0f032c37086190f121a4c34887cb0b8e172474381ed03de0fac1fa8585098e0a5406c871f0bd617dc2fc86c3006603ec16f8f4181021372743c7890dc21f2c2e485c725fa186426087058e3e1de499f40cb8dc218643c4869101961f2c2cf93428197186437087890d221a4c3d387a30f52032c2b985850b9a131c3e980d7052a1c9c1f1845325720d8438f85eb0ca21c147438e6d0eb239f2743c5c31d0e38dc9a58d689d0f170c3ac934d2696391a382ce691bee3a1436c81271439032e3d487a70eee1b8430c87890d261a4406582950982130c144829d0b9a161c1fd87d30e0a114c1a9872081971ea43d187770c321b843c486910d2609bc255870f0cca4d142f585f90e0e4bec2c4859f0fa61c9c20a833525460fec141828708a64ae41d883610786194412a8f9720ba032c82790691e8240b4812860300864d3a065c0cb0ede3a1c7cf88f303e21f9458689030efd032e06581f11f123da47ae8603008e4d3e9a4822325a208c2065c0cb1ee61b6458540cb823a00fc06587fb0fba20ac43f9349224a08be110822ea693117c301846ea0bb416c8bd91a51f2a48348a182230236010c0f8822f01964ba44154f97a6924d3c2e1854b0aa23e5c82e81f114d14d3e542854f17d14d263ac93490b864d340df934b14da07c47c5534da07e1b645fb534b837e141c57053499f36419490881f1037e141c534534797d6057454353458f12186438f53438f964d062da85cca67f1c142c3533d868218140228234a677098405980fc81cb051c0b940e181c2006407245bb8eee16ec3a287b0a673103c33a8784a66b16dc99a533784c20c1c172528d8b3219bc94653358eee1f04999c4370f654cc6969881ea65f082453747958b461e52996c4a50ef616f435d87b307d2198a0bdc7750f261e5438186190bf505d60ba801b02f5003600680050972031a22ec225009e18741af824288b711741ee845aa65700543ed87d8a63f4a1c45f530d860e4aea7f3c6490c8e4c347f38ff71fc214bc1d1874d0ec21c0c7fa4fe78c8e1d943af8fe71fca4706297931ea36746cc8c4875d2381461e99591870eb646e2995c7650eb24642994c43d0f694c9e45987f2a64b18141195323844e0e5412c5321844e18ec12b531f87464c0298ec6f12637185432853198c864c5e38183990e990cc619883faa62b0ca41d35313a62647848f1875923cd4c4e98992390eba491a989c7650eb648fa988c02903394c3e0a381a09ff74c347fd8ff70eca3f9a986d30d1fe61d6c7f0530d8eba1d647f147b58eee1ed2985c8df10c94c2647f8806a60f232c46dc8fd11b5351e6a48d470b0d4c1645e8882a60723fc41453018e061d3297fc335079905260a483fa905f1f8c41740b783de02da164c2c905860fea459c8df11654bf62cf92fb893e131a97cc02903494bde3228258a5eb089c12d52f3828e066a978c5f10e414bbe3bb85bd0d821eca976c2270c8e096a975c87f25d323bc3fd52e7882e1162972c80902d14b8e44088df1011235e47788d6a5c31c0c38f52df8b3e131a96ec7750f294b6e47f887ca5b3191c12c52d791ae23bc43f48a9922222a241fc905107d4b564548911120122b646288aca5a71f9c455485f915a231442f52d1910622f441652cf882a4ad2458c87d11fe22c240ac85711ee2052940d28110f51ebe3bb87aea59b21f447f88cca5971c542058782a583196434946dda5821b72964c26105c14b1e2ef8748a58b205c48552c38c7a1d22960c90f12222392953c40d254d4afe9438900a57b244c94592b2a577105422952b388124aca95cc3c925054ade114822b07f54ad613082a4a5371dc494d52b38ee2167438a878290272414409529fa53e1112958c46708d2161a957c7030e454ab62a084f90a214aae27c8520a55319c413e52a78b3a19c43c252a586524a8e130841907f54a863b883bb0e2a11143c0929fa51621d227fc4ff0b0d4a761938386a53716743c15299904e4a5e47e883090ef246c22287eb8fd621da463c7d7118e1772948d2910f3d4a560c881e8a5270b04948c917109323a4424484592222112947c14700654a3636e878511ce4a2e48289029037244440d5289923220864628820a50f2444487528587be0e9a941c41308a54a0647e88c6902f1fa440b527f8942131293ec4a509b5) (ReplayFast.packedGroup 6 0xf49cf914b0c2a1d3a0a0c375090e450c0e582270c7211943ae8763229e45348a583a3073a0e8430a870321164ffc2fd805d2202023c3f787f70fda23fc43988fd119221f4471880b0282176c0a1818b275a501a0a1c7031b52369409e813f20461e2c0a1852b0a5a161c33083fb06ca1e3439041438e0611943a387a5094a13fa0a0c653229a452c3818615229e18e46d48da528121454295852d031600440a181410f16161c32e914900261b2c6d385dd0e0223b448289130d4e1a8c15985b10f391e2e3c5871ea8131d1c3cc87a322921b2c35154078a8211c48915405844618c41c1824ca7e71cac2ee53efa266451403093ad01161fd445e883927e60dd49fd90eb0c761fdc439889108c24fbc845938b229a500c3159149229e1e8c37286510bc611dc28a8746a8074eb49aa53ef80c24eb404587f5117a20e49f9837527f643ac9f7914d280318bc9aa53ff8c761bc432853fb844618cc12653f380c24eb404587f710e622449f993faa7fb18ec99153fba4ca43aa9fcd3f321d54fde8a493f58f46453a9f9c63b27e3089c12c53ef8c76089c1d18258a067088c0da83792066023a9f6c6e5229d4fae157824aa7d311841118633049a11ec1ba85150e994f9e44793c304954f9632a9148a7c71fdc9f0c873112249929efc4610c5e145c23d53dd859a4c829ddc53927754f6e1ba83d0a7b3189c0db808d229e1fdc3fa8873117a234c41c864b0d8a1b1c9dd914885030a4414083faa7af4c048a553d5a5b622229e9c07100de4f4684593cf83f23f229e6c24f0a7314e441d53cb90e622429e4c36102ed4f1e228914ea78b1d2c3a6863d26694f0e45e8838a78315dc26253bf88de4ef63eb887a9067088c22f864b0d8a1b1c8a4914f277620cc41d88ff10e6232443e889108de11ec9c586690a2a45342ee863d0f461bf43a353bb844609349c8824b06ea453415593b98c7a1e8c9b193b78be21b0a9dac03d08dd4ece3019122a7634d0c46553af873245329d6c03d22454eae1489370a7530ac412553a78446189c2ee53a58f124e8e34993a18be21c7a9cfc45f0c1a1414238453990e6224490145378a6e15d429c539d8a0e11c29cdc05b1f914e6622f806b0a3a4e5e9c5938d03154e560788136a72701740c5800501194e461c19380a71f1d943af911506c2452a9c6c37311194e2e317851d08f50eb645e87f487570eac1f383aca713012c094936ca67b088499e538184464e029c3c835100723bc40153858036005c0cd5383802e06729c0c62700d209321b9c8df10190dbe1b983df06dd4dfe2dc847d0a614b6604092d8a6fb16d42e8537b8b7a1ad43d652ef887a4bba0d1c04b0142008406f419f8346008c0cf4727844a014c11e4723893e137234dc7270bc61c8a34bc69b0bc21a5a9bcc5a10f8617429bbc27d26eb2424420c8e9108131e638a871718f102d627184db016a03f29b9c25f05814dc605680da9ff31c0c3904ff388720e927f0c5f900653e7e7f98fe09efb051c0ce4f7b9f3e3dec9b88f7c9feb177c7f1c5e10d853f867f08fe30ebe3f927f9cff30eca1d847fa4ff39fe61d8c7fc529185821dcc9484fa7839206fc8224fa390e6234a7cfcfa71f461d847cf4fa78eca1d8c7d353718ebe3e0291cc7d711953dc67b8924524721d8c8f14f719ee248f43b091e09ee31d943af91e49e6f051c0bb4f359e6a3dc479b811b1fb54dbe05680fca6db02b406f474f8e061c923a5c74b0bd61d3a8d4d1a923561b1c8d3536b844e096e322825aa65f167c9a04215a65e08541018a6ea66f10d499b53618ad64d829b4c5b50b9a4d862b784da8bab08449b045d38baa15ac2e95367923621c61ed887910e14d961c3891510bb23dc42e53638c7a1e8c3a453618412080c536535f873214ca9aec20f0412080c5324f71821e040c7b8535b815a03728d9c1ef01b93cd6088811d024e3cd28c3d18723654d66114826300654d5e90188f5011d4d5603088f8a6a70dec1265351886a114a9a7c0f502711f5e3eb9347910e480a932c6332407118423c51f1a4061d843af91f0a407480c3b29264a3d715ec26e505d88c201b423d504d8eae1d548f5503f844e19042fd5033849a3e6694b87ec9f1716d426e4f878c8201cc12b4f438fda1f5c4438478914b0ba44524a359e8628d43898a309e871c5438b8a509e7f022c414c8291e7b23fc3f7484f91de213a743c64b049635ae94b88ca913b22f444e484b91fa212a487c12702363e62481d343112d23e62308479011623d644388fd0fd9229609384c31e412046487891111411fee10389f48fd3098416f47e78e2635d23f2c06f09b91f7e28687dd920e1f6e47b88a48f4f2dd41018a4e8e1317ec3bc87090b0d1e0623082231062221c126873508f51c1e4fa80d1840a284a065c6350ca1003e30c86e10f121a443498e870eee1ea40689069001e0a4c14183fb0e0e1c7a007c6190dc21e2434880d120d23a1c3d487a30f4e032c349826f0cca41741f08287093e003a210c421088908c6483876b04331f9c47a41f58b1e1dfa007c53d09561c3c263856d0b3e1f4c393871f0882114c19a8361257217ac1d886510aba145423e84930a7602140be800f161207ce1068a5a801f003c3b788f311f21f943f48903102207d40f989ed17da057454441f59e8635ac0e681f50f022a22007c00f0462)) (q (ReplayFast.packedGroup 6 0xcd40b583612812452c23d93d5273d05ae319806d1eb6010c23090230a0e07c40b5880911be223423d8515033d51ae03683992796453415893df2292222447f887d273e452c8a794698c2a1b940655467a28a001477991330a56448ca2e8f5b0086026c04f848d22861184845806b0a32517c319847b1112223447f88df10fa201c406939f2296518c8118361079e0dd4a32c18b027a05daa31c043027e141c0f88166a8bf44cc8a1908b0a32451487582270c7609641cb853715055176899852b013e448c2469143025e04a48808fc900ce51748758633055e07e4845941f27960f3c19a945f25e6408aa2fc06708c2011c283939f2296517c23d8889110e23fc47e8807115e05aca30c2070aa5517e28a8517229a18dc98053cb8c66088c1ba8399049e453441d93cb27bd507e7e48067283d51767e4863b264607e484554558c1251548a3545b80da04bc0968f5b1f92029415d9459a406515e0768803111551563ae914f229a1bac9e15453a2021d8c3ae914f22964534a28c6f1289f18549e1c6370ca10246113863b01220962357d3c308f509a632885fb04d21abc172452b8a5644caa0dc87d11fe01b4a0d409187460242470c51900d611843b1914b229e185432886c50dd61b948a391490c561954470847a8a57445429590eb044601b4319848d22861d743b1914d229e452c31b86150ca21b1437886e52202452422182b12807092c181884b909620c29ffc1950e8d4fb61bc93fb107621cc448847b0a3212348a1485388660e941ef84528a57089c31d82590a56422c1d1914d091a1d748a1452b8c76089c12b82ab00d612348a185190ec6453c8a586150ca24ffc880844308c21b14181885310e6224423d862b27da45220a0c8fd101500168a280052806050431c91230c1214ac8a3544d86f20932a0ac57d0a61500ea0181a70282071488a8115035e06ec7ad908b2046051c028817722460d84a0a544b86b20f4aa24c5290732067aa23c2c507f550d61b083d2a80744cca0193ad286951161ac835107f550d6030808d288a1fdc8758873112250d29a9d3df11da4d4aa22c06128874f8c0465441893e13829a9c22326a550fe32a8676a8474a94191474f871a0e4c140466d849e0aac9b741418282017c02d90eb1f9250f4a01414380a24a3a0a0d42322664eb40a0914d028643ac3188223090e450c0e3808d0fea22f441c824b049a0dec88a866d0e9e451aa1ec2cb264150ee2f685ef0065508e9d68061028643ac090910127c602340e2911524ca223c45e883927f60dd4a11541988c20e0c9c593c3a7f623b69e1888e8287500c99082cb02123f220a0c6370282184ca1794028283451c0a190eb00be23b4899848722864eb40a09115038e19b40464141890e450c02f81cb02820232476c14321d6017c476914327c6071ca1c48ed828643ac02f93ad27c602340d381c5037606bc88a90232116506447654378c6611841ba839927f6422c41d851910e6224423d41438c6e36a46d28227286e44cc243914304ae09641cb839d0746448c88a908b007a072c02e808d0fde23fc43e8143273e04848a591010c2a1c0c38f841b059150de11391470c6e018412b8259072e0e8c88a908b036a50dca1cd3ad011950de15580610fee21cc44888e3286a44040858fc905ba452432a86cb0c561a9aa1ad3dd28674524a18c62b2405500e0909100800b4514a01800485070b1414180b304d950ae2d09340a82b18348a55403a8565054a01542f8dda1942a16c5d726a9500e89985d7280550ae8a38609224550a60db805d007a509e9cf942586ca0222470c88f0d4e22f44705423834e4f1aa10c6510de2453a9e3d3c707a1507e43e88ff283550760dd9022a83722249325419873206bc8455417a7c602229f2c5e30dfa19442ee86e727c93cf601480e2800b45140028f3d282b18e4295474f8e9e18e4a09c6130ca150468a484d71f9114ae309852aa81f088c02f93538c624d4a048c75d2299023e0478001012150361cb8258a817117c01e84708e9f1b7c376874f2291502628a85192116501e0e8930e9e7b451400291331e7a43ac9d693eea7e71bac32853ef8c664d529d0d3a10d213cf6309863b0a5714ac32848ed8a524c3a3d2c7030f171e2438f452b8dd6453a002d145228e4fbc2439143000a43ac02f852b222a1a8c336c7ef11fe21f4336912308be00f4238846f273e141c29684bd2296408c8a68f5b06c20e0c028908b03a23cda3a7c2b1220114b622f852c8d474eb4045466d80be088c3f787f511fe22f443e8839049a176c318914d224614b601e8471273e141c0a1914b06c2408a295c4872286017c0e5808f02831fbc47f887d0fea22f441c805f0eba1d8c8a7914d22961c0c009837506f214b4297908a8027088c31c824d0c5a4524008c7a308fa1d1a002d147090e450c31c822702824454991908b04b2095c02e81b706ea0e5c155808f229a1fbc3fb87f50fda146c47f8873117a23f4464887d11c62144405818b0026004400286390eaa452c8a7861527fe194488086c50dca448c180914908de19b431493f30d4905061139147028214ac976466181ee04e2296c6390e9a1c0c89182b3229514ae24391430c7211946d4875d0ec6453c8a6914b0c2a1c0c9b185fb04d2129433144ff89ae04e21b2cf3d10f90ace01e939e8287) (q (ReplayFast.packedGroup 6 0x1d4c8a5914f22460d8430194030d36192c3c486d5228d4fe647f887310fa234c9dac00527f2448c255845f0c064ed2a2ac0050c4e1fdc3fa8873117a234c41c945f28a951be02f805d21d6422ca36c39525b151ae3138446a8cf514c8a1800528ce4f46a35945327a201fc7be53d1a8a63bcc845805d2246500ca2f93d0a8d7514c8a18ef3034e074c090808f27a21fdc43988d328bd519e29294618eb64532a2fc00509ae448c8a4945d8c061884367864aa8ab111c7e4540d8c8a5032a29c005289319242495421a04600e4a0bc1bb0119504614483faa80700f446888bd0fea048404553f9800a448c30186230c961d4c36286d50d9e453c8a5914722924fae30c865927cb1e243484fa38fee3e8c32553e39f461fda994c6c126514f4e443835191fa1fb41a853cd8daa192a9e3c13f035a062a9d6cf99010d4cb626a8586a5030ac4a0844e3893e161a26fc4df0aee138a8a2c0ed11c323f440048dd91de2372425c2770c1212f4a1f480790960c023a7c1d928911abe11194028a5b1ef4048c5b70ba1004e488886707b500168a280050122004c03d8fc900ea3bcc03f908b010243ac31c8059090e450c296910128420424357452d890e450c0db810b0dda023c1c187ef0fea453447f88bd10fa20e422385d70a5a448a009c07f00ea0204779805900f63f248759115211606d41bc874f0c6245342439143224600f404687ef0fea23fc45e887d10724e7c8a5914f0e06004a3a7c10920651bb6111810b055e023c7cc8246812300149e980908d4710dc3df845882d304fc0d681658a0e011c0b44091a28a00140488ef311c243ac899863327ca059435191010dda01dc02c8017004606ec81193c706ea0e441c5874f078605da3a7c63304464f347e48da91b4a0aac15d91490dce0c8418d828102651a8e03b8fc900b2042c223883111fa1fb435146ed82ca01dc7e488e121d63bcc02c9133275a4f8c0848088888f088c9f541659de6422c0d7816486a30484047416591c2422c89990eb0c66088c779809108c20164a0b80ff024244040b2914d27160e0c44788bd10724fe20b2cef3282e048488081151eb603fc9d688e10106422c9f2913321d618cc0488059002e008c1a8851502ca05cc811416588c211ec44688df101a222447f8807027e062c101837502ca0cd41e743518c6e3bcc9d693e5226623848758633044602442308025002e00846d48da525024eac1a88393071a1d3c1fd80fb06320c7413684510dda17c4996874686a3009401083cf07a21d341a884470be20a041fd82c504d94a066d48da520464a043a79370a82f3bcc9d688e1226643ac02c9416a8531c0c3a353e5a26623848758ef300b24f929fcc24f229e0aac22886f106414f960d393ad28854a0631b93010e9a452c2f186510dda448c8a3850b0c1a4f949408470a7db515ca184091a266024403990eb0c664454038908b08c201649f64091a266024477948e180fa2382048d11500b2024403e90eb275a0714a214091a75a445402c908b012223848754091836a0242470c8e121154f8630986590dbe1a529cbc5d7240511de2308476a5c714741be939691c301e49e748afa04644548a5836f068a142c5da4091811a3e6404846af8c2a448ca14914a82d718cc819409186f24fea002d145000a3bcc245809081774b8ca31409182d603fc0028ef3228a44cc230809111c212340509143003600d4026804b2246408c7ad850701764ff445790eb00da18cc357847b2202222447f887d27c211b4238914b095612f42fe91470dda19442f486910f12453a05dc0051de645140b5809101fe2384050804d2046448c2469143211606b405d48e1a28a0014779816b012203fc0d381d503c202ec891409181fe445404880a1091a514c8a146af8096046c7ad4091a266123435781cf222a450c8919023012243ac319806d0a0e011c9fc851711c218dc8a653f988c211ec44488ff10fa515423848e1a22a450c04890eb0a2e453428a876322961c0c3a683750a551abe88a913321164fe424691430a3201ac23088e121d618cc35748e1a22a422c89991430c76089c12b82ab11c14fe61ba837927f151562fe9454a8a7012c7ad811b28a514ae036852b27f505ae0028ef3228a122c0b55409844e4b629f0c035273e448a9e5c04d01414d4e03693528a574f8441d416ba266001477991450a5605ac0d3940921164ff4875848d2286448c9e580a1009a06fc81153cb8c6601b40d38461013606fc8118147115e11ec44488ff10fa4f2c7ad8043273e4f248a553cb80da04bc09491011f920abc9e5819aa83f01b49fd5409891a06cc8a153af8352408a0b5d145000a3bcc295848d2286448c0b580bb03aa028402690230a0e27aa457c5150a2e4ebc0d040bba2860014779913308c2422c03585192812088c319847b111223fc43e87d9100e22bc0508035009a012c8118f5b027e141c00a8167017611b2457c51908c201ac23d888711fa22bc44488ff100e076c811813f008e141ca308166a81344cc8a1908b0a3201ac8a280051de61184875945f044e18ec12c81db06ea0e5c811914d027e4e5a0b5d145000a3bcc899852b224612348a1809f28ba3d6c021946727fa43ac319816b220204b4a2d91490c6a1b9c32886152296507c9cf416ba7fa43ac319806d1eb6010c230946b079e) (ReplayFast.packedGroup 6 0x140f082230c4a118496c847b1112223c47f88bd119221f441c88d127f6448c5418529229a1cb49a352d98526450c0f0851525b20dd439a83d1229a1c0c9e2855ca5b3088c002862525b20932743c2b10d9e3a1a37ecd6b0c9517768a791470bba18643c486fd0e3d4d1e2ee914ea5ef194c00252e38cb249f296cc0050c4a14e216ac345000a0a4c03987f5229a4b64149834503c201cc3fa914d044e408c00291331b5236943a9914b22464abc845813f27320dd412983cf07a2104c1a9843507f60b549e752af800a0a4c03987f5229a1d4c8a581e1044e36a46d2839504a609641e783d10c82104c1a9843524730fec16a84de8ca7189491c4345868a194a457c765228521960028625268d0d1688a8005226618941a2908b2246180c43290eb04461d6c8a692390c9614e41268375000a1d848a58703229e14a49d493630bbe4524363878b228d2196149834521160014038911508f25182140c12f0502068a23cc22707464bda1a2d115204644cc149813f08f245349da90eb00e60d141d0c645074111e623092e28743089c12b82cb279d0d16811813f222a44049da90eb044e22bc891939d229a191423c825911be0dd41d08865088629f41e08453082e104c1a292af229522be8119115000a44049da90eb044e110c3ad914d0c8a09642ac8375224622bc23c870311be1d1c43283c1066a1c9434d914f0c321eec3db91470daa2f5a9ecd3b10c954ed60028625283251343b0914d1076452c43988d32246180c023883390664e968a387a5229d4e761be939888f300143128461111a11e29c9c57d0a754e061ca819ea68b0e5c1e852d98eb2450a779c49f09b5228e113825904ae0e2416447f5844e50323c6c90511450a4e779878d21d6017c3c690eb28a61fd414991431de600143ac875f229a452c8a7852f0e06422c96c9023271e448c301803d27b2451c30c87890e411e36a29878d0526517c8a152d9800a00e4a2a87ef11fe21f47a1c837224522e6363864a906f117c301939c8feb1e3414991431de600143ac875f229a452c8a78703101a43ac313805f0fea422c1cc930126c6190c8a4913327ce11847e48077280e408c7a194548feb00143ac914d0ebe452c40690eb00be06dca1c8005101a43ac31387f70fea21cc45e889110724e041ba93010c8644cc23093b4901b19141cb93008f1b0a4c329d39b22850d469db87468527001477982930a2a514c292914d0a4e422c3ad911506a244046d48da50ea6453c8a5865321d64e441c18831106e23f446f87ed101a06bc9c94653844e020432392d904ae0e24164835b0f1a1a6a149d4531de64d1445c8293274a422c9a28ef3000a194c8a68753229650840ec866986c205d2329c29328a64e94845807f268a3bcc1cc941d28e10a4ea2993a5211601fc9a28ef3000a1fbc3fb87f5052623fc43988bd21d6232443e88d31072088c313824d06ea501c811803928e64534002872d0ea6453c8a591230bbb001422f860308de177432584ab0ca61b14334914727cb18649f2547380fe501c81180050c864c048a591230c024fd628593a788be11c29d2cef3274a06bca3853a5a8a600143f787f70fea23fc43988bd1192234c41c829321d6088c313939104964e048a683750c864c043a5874d22961bf4300864b27ea452434f93a708be448a149c7f710e6234c9a2945306a244040028da91b4a089c040864725b2095c1cb8389059a0b24891914d2292180c311864b0d8a1b1c3a99147229e452c30c829327494d16002911528c20d448808ef3268a017c02e805b21d6422c7e482cb04b54d169a28ef3038a51c6a1c8ef2a8db088c1265345a68a514aa26c2230c4e51329a2c7f710e6234c00287610eb6452c8a6914f0c861c0ca3691490c42448c301864b0d8e4d148a342838cb60a0aa37c45107a15076a03941ca7cf088ca1882bb27cd51b600287612296453c38194038f461d1a9ebc10101154f463cc874a84b701f411383a304b54ea6002876127ad1e9630c87a4a503224400285098c4a480a1a8cef30a124a049d483512116001428a93d1226614bca0143518a2a4f441a89132a7a7500c002539ba73600129e8c00508c21894030847b038e4f4a940c0051de614249e893a911720d44845807f28ce43ac940883111fa1fb4a2a9023280e0e64a015467844e51b21a8c8b9036e517c875928106a220c2940c0050c4e088c125946b2501517e002822725b20e5ca0154558072070c04654038eb245329fcc0f900654f4600285090a7a192424b53b58a3211ea9d4c0050a124e6e3b291149017088c9d445099de6514c9e890230a12445401c81bb101522e602f946f044e43aa405d4531de622e44a4946f011a202c3f787f727f24532405c80b011922e6a2991431de60764845812100ba023c3f787f711fe21cc43e88d310164ed48a6480ba8aa43ac113839725b114260e085092116048404787f710e6234c45c914d1016517c9cd48b98eb60012405d45521d6200611383a325b114260029461038200e4002805d011a1fb447e880b10021fdc43988d30fde23fc43e813f08e6369c394864328aa517c8758fc9044e4b64040825702160dd4155818b224616bc22f860308e203b427c8509015622ae28f8569115623dc45c53d1a8a6450c7799467222a4f44293908b00ba0014292914d0c46)))) (q (q (ReplayFast.packedGroup 6 0x44ca141c073044e0b2c12b428185460f8415441698ade138205dc157052600460088489228500469cd80bb052600448a1908b00d6122489940bb85260044167914280230a4c008886527a5004684590eb0502450c0d9908b21d60a048a1806902ae001431391230c0602ec8808e87229218fc3ac875f229a452c8a78703002102ee84590eb050602ec811838305020e4c8a14167825a028205dc0692246117c14091430762001431382231b4e04fc2838259008e220c43d8881117a23f446f88390faa202400a816902ce02ec7e480a9070203ac127438188120dfc1c083db10ce244442a875f06910e2e09680fc817701a40ab829322460a048a180050706180c03a86270cd20a4c09680bb01410e0e002806902ae0a4c8918281228601d431381db013e408c12c8883110222f446f88391012518c7ad81f91f9211f41c1838a8cd3440426b8e8722910e2e03482230cd90e0e140914300d2055c1ba8383229a190c00293010ebe452a16ac56907b621bc45d40bb8526012c16a912301763d6a16ac005006a3d0a167c48902ad0a0e0029115115e422c875828180d2055c244829284b3011c41b424d8052036a0abc24d059e069c8998293000a19a488a815722861d643af914d2296453c43283990e06238c87541578cd2445412682cf034e0014899862508c20a4c6d48da505aa1cb481186ef2202448c023874f229a1d4c12c914f229643ac22883d107a60e441c5835b07f6055c07f812f025a516c7ad8fc9229207c405286e9058e197c18d800f04de451c06282810ffe1f8c23741578cd2445400282cf034e093437791010e9e45343a9914b0526453c22883d306b60f441c5839104b243ac111872d2046448c02382d500e244cc2308da91b4a0284951828300961ba47e48f5b229250c4052888911fe055a377c24d0cd24454396902305aa0014899862508c21bbc8a68753229e452c891804704b243ac7438781229223f443d88cb08de4f3432584ab228e1b149f543538cb21a4212cc24d0cd2445414980050ea6452c8a78071059e069c6d48da5044e0e541e883cf04a60964224844d06a6190491c46ef85aa19a488a824d000a44cc312829310ca14a41cc90eb0e963a1c9fb4669849a0b3c00291330c4a0ee41d090eb0a7314e49fd43a1800a1d943779142849b0b3c845824d275d0a0e16781a7000a44cc31284611b5236941fd92b70506451c14093be849b0b3c0d383a122020e4c1269142872700143b2938f222a221c8a7424d87424404149804d21160b3c0d38005226618946d48da50cd243ac1269115283245348a78451268e0f441e9832907260fec41880ff28b6452431e86e90f46197c16386c290630a4c6d48da501424a8c03786e909bd19a61d091010526013484582cf034e01cc97280a08743422c1d090eb05aa44cc00282cf0c4a1184940887310764fec0c1847b111e22f446892af229d0e8614982cf034e00141d0911510ca45343a9866922950e8600291330c4a0e849d882d5000a1d843ad93cd22964e948a643a1a26620c41d091148fb315ac238c56f09b9055e023887d0fb211c40ab8014a5470c8495183229f0f10e4952486f918a21ba352c073044e3e1c32082d705b61a929a3c44d28950e861498865229a0b3c0d3800522661894230847b271614549c0908a859f44cc1498005059e0e848a187650eb21d7c88a914d2296453c0ed88650e0643aca1b88e290cb01cc3fa43a1859e0b5414981dd000a44cc31283a121d6093488a872d211650648a6914f10ca23f446592af220211441e883d3072600146d48da50c961b149a3942306414d1e845829325cb04b49e752af800a1894743864b22921b149dd48d390e620ea45cc7a30e95221e22883d28e5b0a4c0ee804d000a01c40a393c922961d4c8a683990a52501a126c2d5000a189423087610eb6452c8a6914f0e061e948a3824d2116513441d88731122234c23d864b0a2a1b1c96c9148849b0b5414981dd000a189403881470a52093496c88fd2292232c45c43a185260b3c0ee804d22660014039872d21160e8488a87f5229a1d4c891914b06c20f3c0bb8375027a4e621d0c72d21160a4c03982d5000a44cc31287610eb6452c8a6914f1062223c45e88d10f4a451c9e683a1220120c6002875b229a1d848a58703229e1894230847b0a2a4b64a19472d800a4abc88a86ef8eb64534322852907464ea2126c22308c220c4443824d08f60dd428a81a08d4b09641a2c38907f50b569d98004859f001489982931b523694811834505aa43ac39687590ebe45348a5914f0e064b949b188e322920754352908b220207e42288fc9079601bc096835b06a61bbc16794468ddf03f418c936f064202cc37782a6a5cb0014312846106ea0e648458519278e4e3423d48e3800a4d8c8a486a528de4402352c2230c4a118436782b11d0e092c2ec883b10e62244471847b25ca1a9297bc1f1018d4b9628a93d09067127c265472d85260d148a181e105aa43ac81191330e5a422c419914b2246142c5404281852636a46d284ab097a0a047ad52d98c7a500a419d123008e20ca743c2231d0d20ce00286032832453431292f710651cb6149914303c2408c230800500e2448c30180470e5a452c3a9850b229a11c41cc852911020f3c0d088df066a04f4972472da0460a4c8a19123008e) (ReplayFast.packedGroup 6 0x227a9fec04327fa141c813804d01c94ff622f80a509724fec9fe540381fe04bc2e18f559eaa452498653fd90f611b29fdc015027a06729fbd127204e141c50b53e7a7ee43e29ecc06527b244d447f9102a7b34d4c48291130ec61d7489e93fb27b14d4e87f90fb26a61d8c9f393d880c7018c87f8879112a14ac9ec910906ea22e488753fba2824fde9d984dea7d7232c87553e9a21e441c007910aa7cf019487f910b221e22549d99108a7b3019489f88ff22194c6684090ed0eb21d7c87b931921e94f4e3139143220644948a5d1230db2452a8a1c62700ca1d643af93d10c064f4c32588cd11964b6c94b8259224651b480d914321054f4e36686d92212443488593b3221d4f46843912f263244b29e7d2030d9a4f629e6d41b1eb544e6465901da6861e4a42bc839252e215c4658793224243ac3ad86d3227e1d848a091390f4a44f280cd1190c4e445c888901d20320964321887b0ebe4a5c88e946d0e060dd43a653c98b3e13129dfc4ab096e037c14a9152a77b1d6c8ac862728da1d8494b915722b6232c38190eb25b21b348aa53bba77640940e4901ca77706f40df9116a4cb02940219264a76b240c2794f5b80863d6a9d9c70325b14ec630693a6a75f019c47f938d21f54eae881851b22194ea62bb85d0a74b189c3199136a7470abc488539da71a3f0a9cdc6b904ad4e668468517212d42268408065211223fc8415397a5464a941bc92a9254a189c032946d1072215c3c9938f83f242229c6c3790a554e2e05880dca70f18dca14537b865e054a932d2651eb54d8e2eb8f6ea68f010c3128f5b27aa11ea99cc5770b994cce0218f5b0c4a4ef2994c07311d54c967a4908f2112421c312806700864ef47ad532389724c360218f5b09e24bb6404887ea5cb3d640f89020a59707e48464fc98b8644d27a1cf431f914abe6d08da30b0d4aa60fc908ea54f1d6c7e152a583f24202951c1f921094a6e25c8f6ea51b4e5c7b7528180e20672932c01510f548e600d819ca29f3d4425c90e6a29b4b34875514b9ad643aa8a4d11109723d528a3d0eb0c06011c46692db274d440689b8fc721d243fc46a862700ca0abc88082130d5d450e1ba9406a20344047e68fc71f7e1b64899d04d0f25440688084f5112e4a5c9a19133226e1e4c8775133a24643a40ab8508a2470194a3551158c4e092a880c8d50db243bc462852aa1d7180c325508b8c4a1b64901904d920613d2811c6d90da2457a80cd1171f93447c3ac911891db23b4a0f4f5b89724d2247ec8fd0f253d0e3ae876522c53a1e36c86d722b915d62ba857d09b936a60ab901b1f6e23fc80c4da7855e1aba6d2c7c908b5208e489928b10d11ff605281f1007e031c10f88230ff92b36088811d1e65244607693870495241603388ff8f2618cc15788fd9122234c12548f7a68216d40b448ef89be23ae16688e98c82095a471d01903e23d4246fc75b2219235687f86d9226d23262da8722918b0dd40cf48c3959a081453648bd8222049c7e04471a68216d423848bb8eb6456245bc06d27d122d63b8928c915f189c743489b8bfe4f321a8c63d06a1225631593e6801f19640074893881e4aa2154c04b0551059e0378166911f016ca35484b8d96212a441c05f088d2206309942e90fb04ac9d5487980da5062439c461271521be3a9904c90db0884992486b8ee24ce23c3c7710f0d08de1108236846b088411a446b88be11aa236c45f08d9093e111824e848f088c123447b88c211ea125c2230495092611182488f371dcc3cd47a18ee61e823cec7730f3921a63b892a690cf1dc496547838ee21e0a3c2c7710f091e7e3b9879e90c321e4430481990f220623f1c8c50fc5216646288c28f6321cc3d847ff90e61ffa3fbc8730fed215e45e888e907723a444a414591ee0512418c8f710ad1f8648287e08f6724143d9470192221c0232bc9110cad15a64888568904b244442c482391be209224ec8ef09392026477889a900b23bc41147f991fe1fe200ac8fd00291c0647587008caf235432b4569916a15a23f1c8bb0ad11f8645b8568893b224c24e43db90d60f6a3eac86d07b51ece43483da828b20140a240158faa00523d8c7e100291eb63c4861927451e5e03394308f2b1ddc9bd479380da49923c8c7750f291e3e21a930c8f031ddc999472d80fa4c8a0a9c1ed02a51c363bc870c84db08a413646ef8eee1eb2336c7770f6119a63bb87b284af089c12b4255844e0952121c225048508fe112823e848308941204253844e094a331c77b0cc517763ba87928b771dd43c844798eea1e3a199c22b066508f6112823c88eb1dd43cb446f88224a6a1d0c07d08f10e4e2de9328870701f49fe438180f250f2167c43b0b750a8e04092ec82af019c0368fbe80230fbc1f483a680170f3c20983d0800b0e04151913302ae01b4875822700ce3f24149801100e20b3c00280a101e203dc12b82530bda065c0194005800a0a8c89984610c4a0b3c28a8475111e22f4468815700da43ac149801100e211e48a687532296222447f887d11920004005804b22463d6c301846f097a1772167c381054644cc0ab806d21d600440cf8395059d0e06151913302ae01b4875801105260754167c3a122290aa609780a085470a4c2449143002200143b287590ebe44548a6914b017714bc98c40118526422c05d806b0022)) (q (ReplayFast.packedGroup 6 0x110c6d346af80ca04448819151222e0abc36c862708861aba09ec005014614f409e8acd091e01d495481f922852b3609e800501460444075910100e2028c075817d0a7a00149e98f7d159a449a462c8c5049d2b3681388ff837e141c540413d800a044407593f7012a154409e92a30eca4aa209ec0050b863d0c29e80651efa4eec80c813d150a1d8c2e988f727664582075c09f000a044407588ff091a122c87690e90b8650cc28c8517210243dc0ea90e50ec64f9c87a48ff800a044404f88ff08e65074986900291ff03aca01942090af18d430986df0ca103ae07581d503c2500c965438d813e4fda075c0a301d6123424593d882af184c06540eb80ca00140758473275e23fc8449353261903ae03280050222027c9fb93eb261a03ac24490ff274a444c89b8857088d03ae9de908c8147028c7df800501d63f2c24684891f9a4e947e38fc502ae0e3480f82a900e23ee43c98acd11223f0c469944c959b1e4c44888d328da3f5c1ba946e91c71d6c3b08fd51fa64ecc7eb438d83ae07849ce8fb881d7028c7df80050a7a170c0638fc702ae03ac7e1838d11c63ee428c81b315d2174c2288acb9596081453548e38b8601c41548f33159a3f1425c9436871b18cc0d381d503b63ee47db851908f6223445985530a0e3f12075c7650ec61d747e68fd31faa51447eb40c7800a170c29e8465091601d47e687650eb21d7c7e18fd51fa63f5c22886430e064ecc980874711ee0e641c685bd1f7213840d9857d094e230c7e2809d03b63edc0a9850713ae00ca051c00501d6028c873848d21da04442e180c71eae0254097914f1ea2029402187ff11c63df49524f57818e0014075848d014643b42e18111091643a491c94330a324202063c00501d6123405190ed0b86044424590e9013e50cc28c8517210243dc0ea863721ca1d8c87a931d21f1028e075848d000a4b943c988890ff2028c7ab9125022240940978f5d014a010c25c80c7040e50da7abc0a3000a4b9407593fd025e170c07f87931122234c4458809100618cc032943709ea12ac36291491eae12e425b8f610c26032c3288f630bd20aec34a824f06224f6a7abc0651eae029425d80ed22520aec30980cb225545269e69149097212dc99240a3800a4b943c9888b100622243fc92db00ca03ac246809f013a500c89280a3259550ce2388a52a81b185406553cda22204442e187630eba13d4896912f272f1b14a2753259ec21d7430993c31ec94b96075848b091a001489a912102224c949cb8095025e3d6405284b925ca3df49c75397a8664f32992c48b091a44d4992911303aa4e3a992c7630eba44f489f9451228142562df855ca10f425484b4f49a1de50f48764551a26e1d94889413d80ca1d9480c911281d700142a880eb281a400c95292a9000a0444002879311124b6c8438f5b027a04bc7a4413d800a1e4c44492db08e6019c4458803210e4e5c95181f9264a04f400180ed05560aec8499431213104f609e942f896e4d229cbc52b07722782801d2a5013e11cc319879311124d0c96d88cb259607740f0855b210e4aa408893972006011c9a48a1b09ce43aaa06c0eb0aa24b2c244938ea77b454488b837927794cce9a487b1a5da13ca075c551000a01c498682a9281a019c3d880eb21de4ccc7a840eb80ce03ac00247b1a1ce019c075c46100e20aa411186330f26222444888d301d61ec2a06d40d284343a424490eca81b4fac986807104460194a068489285e44daa06c065044645449fd8f5ca7d744942449120a61b075c0ea915121da445c3b0862700ca1d6c8ab915b22b24ecc8aa82bb0d9a092c94b93eb224915462a893d1261a500c95480050a7a123c03a82a9159a50347a4c1f91e91500e04f93fd800a04449fbca190a82285a986c53d0aa24f442478075000a4fdc9fe930d21dd4ff60328223055248e49fe87650eb24feca018f6528723d9a9fbc53d091e001404f81d5039e04449fb876521ca019429e876520311546a23853d08e650842a8854908e22fc2a10c00508e614f42e19420a83b14f4a0e85c30009511e00284730a7a027c08885c3283950f63b290e4a7a34f44843c1f9210d4f460be943d224e1d943ac875f27a24442a1ed1370eca1d64889913f22820754a1cc39928dd50de3c9890309e14efe283846ca04b409403892caa04b0aa40508f5d009a50dc81240a38222073c8128047286e3d748ad86f1287212dc9df915301460a5407682ab063950e63788f6f0c1218348a99157052a1eb2a1bc0470222029425c92f6a47301c491c5433a8660aa29e6cf590972029408391351f924b949e6804d014250ce038938ea79b3d6425c804327994b967ac804320424b9428380c725d611b29e6cf59014a041c3ff92e5039e4e3a80fd3cd1e653cee21d83fa827b04bc843909126920a5425581a281d74b6c0328223033a067c7be813d06ea093c075932b203e3d5c0238f3aa03f3d6c01f901ea86311443748320a4cb117c032822324c950be9fd8f588f6301c41548f5f014a06747be813d204e00fc3d85423901213da23cc5a108f14256849909927664252a10c471150950762388a1aa61b0aa47a881070b86439c7a8914f26195066034944ca81b3d6c25c940790fe20242e184f0a7fb4ff47af53fb88be02947ad804327f621ea91cd23901411ffe27880c70ffe) (q (ReplayFast.packedGroup 6 0x21947ea8873111a0dcc26f8d291a4e01cc32086a527e20dd49e38fb7009a0d640d99464837303ac46e8fc711de3ee44008fcb0a320e347e181b91505200603180eb11ba0e346948d27091a3f344718fc310ca3f543a98fd310023f5a471c0eb11ba137c24688e31f9923be1c680eb11ba3f1c0318073000a0e847ea88ef1f9612347e68ae90c824fc41ca92a695d3237426f48ef87423f544778fcd07061d747e148ef87423f5428b85c30c5e01cc477864127e20e547e181c9150523be7e886cd209a4d321c6c0eb11ba0e347e5848d03c23f347e188e309bd237e1e3845291bb237403180730c8e03ac2458fcd09123f2c00288ef1f7206cc12b88df26521ae47e086d9150d237e7e581b3000a170c47b88df15d123bea338fe691bb018c039864704ae027c075848b1f9a122400288dd1f7223bc99486b91f8235ae36c8a1c91df00147e585c311ee294c46fc51b1faa1d943fa8fc291bb07547f348bb8866115244bc04309721cce2798899112e4b6c9a1928c8d5f019c3cb82b528ad154636c86cd22110d6e322825681d7018c46e886501d6019c002807306b612341c1855127ba35ac357888b240611dc39993990a324562357c383022220246d386ae86b7001403188dd01d601cc1ad81e11176154432093f1072a35ac088806703f2423c84a908a86b72374031835b0d5f07e484681d527010d6e45d80050222018c46e886501d6019c23985c30d5e36bc6d6916311be1d5428b86a522c250cc8b2835b089a027c1e948df91de441246ec0eb00c6237424688df0e520e842a8869d25964a8c3b181f9210d237e03180eb11ba12346d0863b000a044403388df10ae3a1c89291592206454c31784b70dae4ed49014e8790ae170c743911f21f6444488d93df096e1b5ca11888a9d0f1d8c3ae916b22de1854372865091bb018c45d88dd22324414743916307424aa2743d127000a044407580670c5e1d5c901916122ca222c40488df001e3a1c8ae84b709e5237e2a880ea91bb22ec03180eb000a3d0c46e88de9e870e840fc88dd2105237e46f90fa91bb019c31286d92406222c9a188dd119643ac325913122221764300875b0d4e44b489793b322551abe84586ae9e67240c9014da38af6161426e46a7856a1a9a6d0c4730d5123be8af9023209a1e5a45dc0eb08e6018c354c07311dd154623984de84d317a434840eb80c60014075826927d622ec30186490d5236846d1848f0aa20784432913f0ea644f48a0880189be1a941ad844d07a5154636c91130eb61d8489f913d2282191438193b30e8e154489d47ff815e09b2354c0050db2180c03184890c8e1aa488b946725951aa63ad876122b2455c8ad870327661d1c8aa85518f32188415a86a9260e192a134c0630aa203ac00285c30ffe44dc31d807327e2095c21c82e9044e3ccc40087630eba44f48a0913f0c2a4e1c38186510f7e09a43de89ce9e67110c400d11307064e3a3ffc06309161ffca3392a88fff3d0c40092a88aa3018c32487ff0aa21d64432913e8fff018c32487650eb207e43ff946710ca425a3ffcf4310024212075c00501d622ec08887fe917722ec89b848d226922ee244848b22a11ffe07593eb00c601cc00287ff117643fc47582a922763ccc7ac48bb80e6122488188eb055245547998f5c8fff03ac03180730ffe23bc87f47ff80c6122496581d5074222ec88b40eb800a044403180eb21fe122c88286af8eca1d6487d8865221903ae00280630a7a01cc07582a91e92170c3ff86af271d1ffe039848b1ebe449c052804309721ffc0f890271efa4aa27a4c06300e60aa4002806300e623ac2e186491e921b3427a889925b61d943ac93d11eaa3d6c4328f649e9344ac9918f629e671b34566cf5b09721ec209ec4ad0ad103ae00285c3013e018c03988eb0a7a23dc50d40a38eca43ea031c005014622f40318fbf000a028c09e8fcb01d63f1c7e0848d1f9a1b647e28633118b44e4875413d800a018c7df80a31f8203ac7e3813d0b8644ca09ec6d90dae1b447e68fcf10ae3f42075cfc10912122c7e58fcd1f8a189c36c90eb119e202445e8da880c704f4033800501d6028c088806321c62314877848d21da439c2e18acd09ea226444b92db2686480c3cb84770bae43cc2a0885708d612dc8784acd800a1b5c36890f110ae43ca462c0670c4a1b64901888b101213d42df85c30aba43b2031c0050146044409e806701d618cc3c9889111a6018c2468acd055e231496580670f2622444698633055e222c46288091b4f369c6d4c5c309e9369e36b86d11b4e07e442b90909b4f07e48494acd8f2622444698111220643f42e19437096e441c5668d6b83f2420a566c63300ce231415d88572211018e09e8905027a0014051811108e603ac8828acd220643f4031908900e21e4c44888d31116202444492db0c66019c46282bb221235ac84a84f49ad7180c36286d3220e443c29586591ad60dd49878da89ad7011c7b793a70956142c9f2910a959b04f4239853d091d235630480a5008609dc06492eb1edd04f609e90e90912122c8778f4903f24c6209ec13d09164e3c075813d091a122c03886af9efa448489a80051f924084238934a827b028c002813d27d61abc566913721fe23549d290eb1ad6448a566c48900ea45440fc93d28d5f019408886af0912444c87f88d5274a) (ReplayFast.packedGroup 6 0x20b49828fcda4363f2e28393a69f8b01c40504f5780e2486c0248f571ec72214417823501423d460e781d51ea13d5e02493a70a0e41dc0e781769ea347ec1a090769e8700d4026804b1e86486a6d0c89524c2013c6d0926b0eca3f148fd4da1809e22546d0923500e2498401f91c91d6a3ac435486171f8a460c8fd924f088622342e1812724e6286c50986350ba61f243284da1a4c200fc8e48da1006a013c026804b243645a47a1d0771f5e141c1398da69b4322549308da11ffe1194038803f23923d0c8c1848b243649ac92786030c4e1b6432580eb119a3ebc96d80ad1eae09648b49077044a4a3a7a1d46723f6122c7a14da1912a4984073848b24d63d448c194671b410a5e14b823c9ea301d40064895912a293e7aa90d8912b22547d790d924c201bc527918300d236a491a85190c6611ec44888d326de0aac1254da980de122c90d926b1ea2493a527c06f112a3ebc02580a1015a498401f91c9044e06e49398da9246a11942458647281200cc90d926b249e1bd412b8439065e1b3c1d481db20ee049c2838a4e9b5301bc0dc9273112a3ebc02590d924c23ad4758847300d61464315847b0a6e222496d8da924d61aa490d91690c2201247b784ab26b536a6939803f2392192436786f517e5369e308823315d34b449d348958172225490d924f0992369a44ac03f02364722354c63b0c2e4fc412b82431f0e0902236c41508a6068e1f482a482cf4d9c3cd40c5822236a201fc0c502ce00fc3549182818b00fc8c181671ffe5024244848b24c249ac3b291fb072a34a201fc1671ffe11b407f924f025e3ebc0d19261112a41dc0df81f10b8600fc0628f632469031605280650f26222444591330ff2200c40286c5018a03b410f826f0556110418d446d8346498444a907715d249ac90d80470a0e122c92792350f26222496d93a708da17f430884b922d23ebc0278fc7851a09027e2c07103aa0282574c1a324c22ba46d049e99f5e41dc08189e895d3059c7ff889520ee068c7e2916915d249827e2c62724c2019402286051f8a4cf443691fb04de3f1c465929704960aac15d831d24e63f2637492789f8f192c3628fc306453f16313882726064a5c466824b0c960aac3628765064247ec7e1c45124f1068e44a90770912123490d9235249e49ac023879311124b6c98193491eb612ac7d7812f1ec2068c0f081d723f64e3486c4f6184de0a344369168912b3d8493088951f73122491a48959ec249840b38fff112a04bc9278faf1f86460c9948fb90f2e49ca7e1cf6124c22254927812f1f5e1e4c7dcc88925b6123490d8f5b24d522567b0926103ba01347dc889523053ee603980a0912b3d84930848d24d6059c7ff80670c4a480c44888d31f7201c486c944d23f6019c31292031122234c1258895055649cca1892789f733d8493081dd27953d860268f6121b201c40e780a102ce3ffc0268f6121b2073c7dc923500ce01c407f812f249e3ebc2e180a51f86460c99492730f2e222c401880901da13d415586cd264249aa7e1c067028e073c03886330f262244469819b06ea51b27dfc5b90a613ee603880a101fe04bc9278faf0b863d8a7b2d30304693d8e927848b24364c8c9354f6182ce3d560fc8ffe9e93141c6d7d41b274d0a0e050801901f9059e90d828302ce1224246923524d6493c3128dae850749847aa9077050649ac1c091832436011c2838167009e45a4308848b274e506c91a4283a4c23d848fd921b1eaa41dc7a48faf007e0a0c09685070c0609640b39147110a013c362882f24f245a4119845104de0c8a7aac04d02ce486a7a1c76524d5059e09681671e8649ac1c091830916123491a92611ec6407443d8f6520ee073c86c85370a323d547dbc3b107560de45e24f65808e141c23693a7095618449c4828d22d13d8e9278faf099212e47434f439e860a0e30f86270506460a7a1cf491e86493a7b0c76524c13d7e3b092749e933d2490d4f59859603f27a4cf5922d201bc9278f491ea23d5c8c1861f05053d66037804b249e0a3412085df0506486c7a891829eaf0124302864b119a4b6c9818f6f046612ac13793889eab076c8fd4f498db247240378f489ea3189c6d78f43025202847a890eb0db23d248e44f51919a232c96d9297203a48d4244926104b241dc0ed81cf23f6506486c4f4982521b3493982d326dd3d0e7d784c9097203ac36c91c9025a3a1e08e8a149b5f013c026804b22d241dc7d78f5b01d6221436686d9105e49cc93c91c9267a0b4c096943123f50036927921b1ffe003404d804b1f5e13240838da789722852006d24f243649847ff8217239200346d0c76523f500367ff800d03aa34a60fc90d8842f189c8a5400da436498492782a901423ebc26480ff0b86499425c8f5b14fe2f7c43f85d325d211440068217179d2ba622e88ef8ebe49d2474d21b249e1b3487548e38fde1fb49819297046a08cc125946d080e0cec12f84270f66216e42d838691bb017ca2a44cf8fa61f2c22487b4899313242b784ce911b18cc03682b111f9200602393be871b191c07b825686e70b7432092f483730b7447440eba29a3d6a063c75109fa1c2c0a94063800a03ac0dc80631f8e12247e580c711790d6619a817480c706e4031800508e6137c99488bc837303ac03188dd1f8e0e344778fb900d620047e585190372))))) (q (q (q (ReplayFast.packedGroup 6 0x12e490d4f99a4e6000c8e4880b2306031403d86391f32095a268c4d12659202e316880a9f33014400191c924e6031492786d105560c0413780f726e103160628ffe9b5f13cc470c8090fe1228e30b887d86ba090a062c00d1e5a03143cbc03d243503160068f2d00064724085927300b6200c3f693430f2e031491a40ed868603b2062c00d1e5a016c00191c90216200c93987f11012121c92792610da20312401c00d01163cb2191c4ab020318447b740ed8c1e08d2001c10122d2493c0068f2d00063ebc01b80ed0232022c3f792db24360b56308929a8203003479680031f5e040431c82d48203040492742d5a46a0454939862b001a3cb40018faf052300dc9aa4101a436040430b800d1e5a000c7d781190972132450a83150ca1062e315803702324d52080c617001a3cb40018faf006e49cc1208017031604048c1428b86520ea20c5c6170482015483b921b047e003479680031f5e00dc0c591fb06be423c93a92350c1a142c6d7418ba4e641dc90d80031f5e003479683b10382493c2649027097248d453f848703d503b60068f2d00be016c8c183811ffd02ae00681c51e59000e9279273001a3cb405591fb0316460c31d83811ffe016c086829124c2072c04787ef0fda4b6c9a188e10f2e48d40409321055603b4001828b24ea4e7c90d428b85164c6a148c00d1e5a0e047ff805b24e6486c01e808b0fda4d0c3cb8fc4831749cc0068f2d00be18b40c58fff021a0aec1258835100603b40018140831749cc316812b23f600347968123038a02b40068f2d00be47ec819808f21b21fb403b929704960aac07e40ab9f86493c939800d1e5a3ad475880ab051a0a448b4803b05aa460c31d83810706062c7ff90d9246a0434810901885ab0034796924f01560a348b4803b04de49cc02f862d06460034796805f00761fbc3f69303252e08bca36833506ea0f2a055c0ab05aa228c812887d2305228e0068f2d006a00ec120916890fb49cc316800d1e5a017c0a08fff02560c64155824b107212d61d683238246022a16ac0ab24e600347968eb51d62177c30b91690076439491a818b230605047ff812b06460a2e37892788317020445140ab801a3cb4055828b22d200ec0c59183070207f61c18a4e831749cc0068f2d028221f47ff41418c5a017c08682bb027f022c7cc824a81570ff41ee83df076249cc0068f2d1d66005c01a805300a2486c8b490770c22439491a8639212602ac8c1805f0c5a02343f788e3260605f411a83af066a0f2a055c6110442117c0068f2d1d660e049f883831ffe0dd486c805b027e02343f787ed25b64c0c99581411ede4e9c11a80ab0152062c2d781fd096a140c19d82d4a1cb49cc0068f2d00c218ac9aa920301fe043444883191ffe234c15583810496460a84ac00d1e5a045c36884b909e5423e0068f2d211e0464927508fa1260034796805f211e0222849c00d1e5a070c848c48724c1423e31c87f11012493c25c84f3210f1b143284101801a3cb41c093211ffe0aac02d80a502024fb491a9087011245143f65087801a3cb4843908d801a3cb41c1848723f6072c9305089a7ea49d2843c1af21b142161c883d085170a2c1ab823ca103191c12b50278c56018401b811911eb23d49015025870643641c08fff0c7649cc0068f2d1d6a3ac44518081246a40840848fff001a3cb480cc05b2031408600681af1e59407e14b828d04821c9c2ef85e1069e228c164802104aa09b41c783faa0331e5c47ac8f501110a5e1ab8296a0071b643254fe7823e3f5625c8f5b0db21ec27dcc80909e53d0e25c84c9172500367a1926b001a493a01fcf6f259a192a006c00d243600fc8e48fb90db243ac4658489246a3f547ebd01d23053f5601f91c90db203ac7d7804b21d6232c9a1800d00e6480c035806721b23ffc0eb812901413ee60068f4324d618947dc4fc5890e48d27a1c48d001936a60208273046523be02383410469218e30e8242808b0ca421c83a8801b3ad4758926110c645a4027804500ea3f14935800d23065024477864704ae3e1c7a148ef9f8a49ac4319169009e49844778242801b01147e2926b00ea36a40064fd38ad614d27e2c48b00893d5606b84c89ea3063c0a94f498c2e0902022c045249d3d0e12088ef8c3a23ba022d2352436011404f809510c645a40279261007e472475a8eb1091e1aa430b918304863d0c8fd89051ffe04a47d784c9039212e453f4f43a436218c8b4926108ba0d7493a90770c1a011c7a44a75a60623343254895a8ce47ea431c045013e218c86c9261249e06cc43190d9008a00fc44a81291ea9225690d822d23923ebc14084c904e612e45494863a4360114930803f239201c444a8a751f5e04a47ff8f4323f6110c0e48f5110c63f4483b81cf1f893f4602486111f960d047e7c885105e08d27e2cf3725e60cd41ba83c09ea3012430892db26063f2c11a9077066a3d4479b4f43a436493c7a191831ec7519c1c1848e9e8700fc8e48217120a49ac24592349b43110c0e4821e94eb00fc8e480490c2209cc119882d260a3dbc25c924e912b08b40229261007e4724026804b013241dc7d7828104e606fc53a4045a4c200fc8e48da122d23d0c93088951b4245a40228f578c22486a022d16900e201147ab921b028e012483b8f631f9501168b483351f8a073c83b8045046a) (ReplayFast.packedGroup 6 0x3ffa084c00d1e5a3ffc08481a086ff506c7b741a18a7a1a9c93581fd2306189c0068f2d076200e41118fff00b6000c34e8eb301161fbc3f692db252e4454a3682b7249e06841bf921b08be180c9d38f6f0a16140c256876b11e2195c38088c683433ffc353926b1f9a47240068f2d0072016c0fe918301161fb494b82230762189ca369027246a493c1ba87ef26064b6c75990d900fe076429381a10036486c9fd8603274e3ebc471850b1ec245a493a861d0481217e42f85209f9b07f48c1800d1e5a00e47ff805b1eaf042c4f191228d4f0034796803903fa460c7ff805b21da424c91a86330d4e47240858f568d4f003479680391ffe016c7e686a6a1db003479680391ffe016c04687ed252e1fbc96d81fd2306003479680391ffe016c7e691c9088e175c3199095a46a4246243921b1f9649827e6c0030dce1fb49a187ef25b607f48c18fcd0f2648d27e6d091001a3cb401c90950bfa3f3280fc00d02123cb27abc88313c720e41d6808a9007183c1a38087105208d2148c055114507f6876926b052207f48fd42919ffe34a40068f2d038a0034796901f23920a448b48fff0216200c7ab8335068241dc0a390ef1f5e0a04139813513c50a46876926b052243c40014803a436069c876926b052200347968fff203e4724085805b000600f487b92750c1a200c8fd90f122d2021c3f792db260608d41a3907703be4e7c9304803801a3cb401e800310061fbc98180ed21e543de876926b0522503400150f5827203827abc00d1e5a00ec085805b010e1fbc9818f57046943ce8b490f18c2e032a877c05102f1422684488ef22d143b67ff901f0522003479691c90216493c09c8d6a9f0f095c7c393f0a11317f430e908924350d8e02a83631e6d43a623e8a549157169c27c88aaa04f00e49aa4eb58c0a36a2758c43325710a467ff901f2392000c1488333a4d60b6e372927885230034796810b00061904148939b001a3cb402d808100fa48d486c8625036a4d5a148c00d1e5a1b1408580030c82016c75a8eb123f6409c12a940927e20b6c16b92350046005c874916905220fec1a783330bc6090a813d1fb001a3cb4362810b00061ae48134297909e0c02148c00d1e5a016c8749169052e0a447d750e98c4a43a2813c389071e000c320800d1e5a016c12b8021002e020491a8625204e45a4874c03b21cb181444a50279d6a3ac487282911f5e0a5c81342918c4a00341488f2ca1cb08f412083570bc209b41fd465f8cbe09b284ac0cb0005407e00182cd0c823ffc84a926b0dce095480f87ef2606032c00186e7001a3cb42fe85e10c2e1854361916924ea16f421d803b046608d41a1866d04de47ec228831aa12b3ffc84a901f801a3cb402d90191f5e407c8b4803b21c9407e00182cd0c8200347968eb51d62014c12b901f00fa47ec86c921b036a439e01e808ca12b00347968fff00b61fb49a18003059a190412b80810a1248d2846c6050c421b3c53a8da8a03300dc02d93d6800717647d79273000649ac310924f0d9a03ac90d4fa3822a022a7ccc05506ce218a7acc35f048523a601b862102321b3444acfa3011517660068f2d1f3248d4474805d00be43648c19467001a3cb4474805b1ffe2254001926b0bb245a4302909524e618848fd8f5923921b3c32588cd11a24c0c1d6886d267a023c137907701fe01449b84f59801a3cb4474805b1ffe02b402f918300b204ac7ac48e9912a000c93585d922d2181484a92730c420034796808d075a234432586cd249d236e2558f6e912b000c93585d922d2181484a92730c42069c44a88db0fde0eb498188d1046a192c19a86cf077a472493c888723f522567cc9235001a3cb402e805f21b2460c0e2889491b742540068f2d211a022a2ecd095001a3cb44748fff00b61764353c08b021a493a2ecc8e91ffe49cc001926b0c421fb41d6901911b623448e486cf0c961764353508f801a06ec79648e991d2014c84791c9051a4dc2847d273000649ac92786cd001a3cb41748125211d23a6474907724e6000c9358621001a3cb407f924f0d9a06ec874808e91d3014c11290951f3248d42329273000649ac310800d1e5a439c7ff80ad00f600cc0a390d900ba423404583ad11a223a2846d08d249d439e84a90ed21ce4722876c00d1e5a016c939800324d61884367810b011643a61d688d121d6486a873c00d1e5a016c84a901921cb04240455019801a3cb402d8053000649ac93987ed252e40648c182bb2229425600687971e59423e37a8a1ca11b00340918f2ca04f0a141fd5019800649ac75a8eb1051a090480f861d1ebe47ea7ccd24f001a3cb40309273000649ac06286032435031631093ce8007003479680032392048406241438c223f2a062d21b24e6031491a862b001a3cb401e9354818b031400191c924e600347968eb51d6201ec9278f990002017402f90d92306423404787ef0fe24b6c404921b028645a43548053212a3eba0a1d24f044e01ec23282d520323ebc83b80ad0285409613983009f3349cc00191c9001a3cb47cc90770072424c04387ed252e202c8c187f110121fbc96d80c5249e01ec75a8eb1243642547d7901922d2014c3545019801a3cb401c86111f9642427ccc00d1e5a1e5c00191c924e6493c368800d1e5a022c3f687f1252e213c40490191f323eba80cc4f31f8b)) (q (ReplayFast.packedGroup 6 0x1944373924f0992046425c813b142906e60d0921a836b003479680ab20ee00e40018109028a460c02f91fb0382510a0d0c50b276102ae0bb926b000600347968109028a460c02f8055114647ec0d087ed01561e5c04641a1800604240a28fd682ef00347968003021205148c1805f02ee06d40d090771f320d7493a8601243600f404687ef0ebe4b6c93093a703be1c5c53c41a182ee000c084814523060034796805f034106d60bb8003021205148c1800d1e5a017c8fd81b51f323d7a0bbc00d1e5a05dc0e291fa82ef0034796817706ba06ec83b4177834e408486c8177211e41da0bbc177044a042402a814706c6090c11e85e500664d6405682a51f860f4a0dad077034300e4a214177801a042403d84930c2e000c16d80ca828b01e40dc410982123ffc0a289e903a234a20a2c00d1e5a3ffc02d921b007a068404587ed252e1fbc98192db08be04240aa81fd2306088c75991fb05a2087c1ba83ab074e0cbca36941f048e06d40be83250652175c3139235056e0ae49d3926b090e05dc93090ef00aa14047d79169014a08d419f8144843f293c1b38109149e47ec0d381d324c206d40d0800d1e5a3ffc02d921b007a022c3f888050fde4b6c9cf927511ba4e9c084814706b228dc2a583b7043d06d6084800d1e5a3ffc02d921b007a068404587ef25b6074c930939f24ea0d640d38147036a47ec3f6929703fa460c00182470dda1d9415591c924d61b9c519832085a33ffc69482d106ce003479682d11ffe016c90d803d0342022c3f69297021207f48c183750756507c0a383c085a33ffc69481b523f600347968fff00b6486c01e81a101161fc440287ed252e1fbc96d810903fa460c001814703a649849cf927511ba0d644718a371b42472493c82d10dd21c043d4837528da1d9430f926b0d8618542f88724946f042452981788e03000c6d091c924f20b4438043678212051c0068f2d1ffe016c90d803d0342022c3f6934303fa460c0cd819f00fe145491a863308f50d6646e800d1e5a3ffc02d921b007a068404587ef26060d9c08441b5801a3cb48fd81c508823ffc02d921b007a068404587f1100a1fbc98192db021228dc5278359028e16fc10f81b503a649849cf927511ba294c0bc8367866a0d9a529c00d1e5a486c01e8fff00b6068404587ef25b63dbc981810900aa01448b48faf018608ca51bd1fb088206d47ff8d29001a3cb47ff805b243600f40d0808b0fde4c0c96d8109028e074c930939f24ea23747cc9169046a0cd4519c17900a204ca4f4c1091ffe07e486c8147001a3cb402d921b007a068404587ed268607f44f4918286b300347968fff00b6486c01e81a101161fb49a1810903fa460c527814706b227a63c983c1a46a120423e819c86b304240d08a4f001a3cb48fd8fff00b6486c01e808b0fde4b6c0e99261273e49d446e93a707820d62471c5c3249d237690d81090c223e648b4414587b6051499543c1801a3cb490d803d1ffe016c0d0808b0fde4b6c9cf9275260604242a583b514660d9e11a836722d10d662a58541146e065452941b5801a3cb47ff805b243600f40d0808b0fde4c0c08481b500aa45a43088359046906d60068f2d1ffe016c90d803d0342022c3f9930b021207f48c188dd066a06d407290d8836b06d41bc83c091bb05d408448378c0a00ec313805b0fde1fb4981929710da08d4447911528da0c9c20382b705721fe6009883d04f90cce19a82ff83be05d2084c1fd230600347968fff00b641dc01c810923f6070417f80ff010e1fbc96d83330bae18cc313923524d6121c930921b0caf00e47e543339ffe0034796805b03fa460c83b8039021247ec0e082ff01fe021c3f69343252e1fbc96d844723920ccc935921b249e1e4c91a848724c23f447e5880122d217f425c8657063e3eba199d21b249e04248fd800d1e5a41dc01c81fd23063ffc02d81c105fe03fc04387ef25b61fb494b9303267a45a422391c91eb6195c1998fae8e031ea421f42ffa0ee0034796810923f607040fe918300723ffc02d82ff249e043404387ed252e1fe4223824b23920aac380831c8ff33ffc0068f2d00b607f48c19077007204248fd81c1249e043404387ef25b6175c3198627246a424493543338fde4c0c96d800d1e5a00e418f85fd21110c7e029824085ff493c137831f088241dc0068f2d021247ec0e081fd230600e47ff805b021a021c3f8884f0666472415782fe866741dc0068f2d007204248fd826f1ffe016c0e0810d010e1fbc981822f22d20a344f4431fa0ee0034796810923f607040fe918300723ffc02d83330bae493c08680870fde1fb49819297088e092c8e482ab0e020c7c1378657045e45a2380cfc90005195e0068f2d20ee00e408491fb1ffe016c0e0810d010e1fbc3fc826f051a3ebc0528fc5019108be1a0822e8667493c83b800d1e5a04248fd81c103fa460c01c8fff00b6000c08680870fda0eb494b88d10cae1b1419991c90dce49ac353c6270c950cce0fe91831ffe000c89183328caf04248fd81fd23060034796907700723ffc02d81c1021a021c3f687ef0cae49ac9a192db0f26425232bc00d1e5a41dc01c81fd230604248fd8fff00b6070408680870fda4a5c7e6911523920aac1904109801a3cb483b803903fa460c353926b0212498446e87ef25b620dc90d41a1a03e) (q (ReplayFast.packedGroup 6 0x356c9e7c1f115f14e7e2b98585099a4e7a9e6c0350b0a15cc656804f009a133467f8d4719e24f346869389091a33ac67f8d0b0a0e306a9e6c86d105a4c14a178d06a7774eec34080351a0e1b5c0928cff27124f1e30493bf8f623dba9dec1251a0d4eee2c285730996045c13b808507c60fd41529389276f04ec51253b586ca022a46ac4bd11a9236646c93051edd4ec6656811f19952136981884ca75f049408b8d06a74b0e549c2539f84ee4e4a6bcc1ed034e07040d58d9d1af20e540cd539da7c6022a9cdc1f116314e4e25e8b92a6a70ac45c74d479a8e4d4c6884d4784e609dc6d849b193620ad41578dda936316142bd85730b0234ac1588d468d030f8c1fa82a50b0a15cc3408dff19ee4e4c2668d9904f226c425e8deaa7270f8c1fa82a527194e3e6e182af1a5d4e360f681ef27191a0634083e307ea0a942c2857309964e3c13b9392a7331f5c413538fa71e33c413a9393a71226c29c7c1ed03de0894019938913314e3612082250bca00ca4d8c1ed03de26c44d98032a7134e2425d84b719fd4e2668384bd1c5d1a061f183f5054a07b40f78d110d0200cc1128db104e6261a340c3e307ea0a9468885850ae6133471d86811b6209cc4d99381897239c29abc62526a94d4e13a8cf08d031794120467b8cf61a042fd465d8ef619742c3534b84ce0b92996c46709894c9638d871d0bf513962dc939309c94c8e108820713fd4c7607a848509bd4c662ca87190f0e1f7427c85430a214c2e20082eb26154bc630c92f10d250b9e2b284ad0a1d0b8e17383e905c53ffe07b86b9061e0b92435c58d1ffe21aa985c25f04f949960fc85208d6f1ef435b930a8e8b1d14932530f832607a2849c79d1b420eec849530d8e5e44f2985c43d0cd14c1e9458ef4a5eb16842db87b90ba144ee2d0913aa5e70c5c6d252eb8f92174a40fc327103d486e2d0921aa5cb16cc2e742558c8a0952965c58f10cd4b1638c834aa55313ec0a9431d886a0c72953c4850e45426e3e084170b42177487b92a50aae426a952c4170f8e0f02951c0c31f614a3e20b92dca2c316c4218873b22c14a3620983c908ad4a0e03c8252a4f30bbc12f867324eb030c13e5273a812137a89cd139120d49ae3509260a4cb06541d45261886216c43cf524f886e1eec22b5239894e02da91ac4350616114a36ec4e70db9452630d8240a28710d48a44819881a164c38c8819121a450a90dc7c725b947ee2f593b6a39316643c2518384be1fe28b7c7730e620c9c9b3879ca2d716843e3937ca2d308c423751638ed636843ce516183121e863d0928903fd02463e08090a2bf004c41e827aa2bb01f4129515b90ba0f6a8acc33b03ed455e8a192c503ed45562cf852ca2a31a843cd4349864e0ed41a448439086205c0fb514f921221048a2514d8b16152c2e2514b886a0c3422c514986164ae28a2c25f05de09f28a1c6750b321e1a8a0c59910d544fe24f84c4a27b13e42a08520a2771f0c9be51398fb6144289bc17d0a41447e253911ea26b1cfc3a186838d0619f42fd50d98b5a436246fc43311bd44ce07b82dea25f16a4519512d86261a8a408c4f90a821cbc28888110f3944ae35a86f6915b16bc218872f115a3bd280fc41d203d44a62cf85cca243034c890512784c20c2407b86c1087a0b92892c6a10f3d44860668032a23f03c405b511b8ba617342db87cca23315a43ed9117895a1432889d29f0f05444619390958e324252880c5b11465228e2ca876b11461e0a87cc7bd0ba543de2db87b90b9d42562059094903f10a42d781890e6a07fc1c3885d103d407e2d0901ea1e7190412a49e98b6227a2878c25101e60b7a453c819114d407e3e1901ea1db1f0c2e950d98e5e1e7284dd335086e16dc336863d260142561a58831120e1e0a529c415060e294a849c7170ed54246387836ca11f16849be50898a7a4d0283bc56d2681409e2ab93408f2f178c3cb50218b6a173a80fc68725b93ffe48588590b893f5e34480d705493f462ca88669f9b0d8434d46dd8dba1e7a7e4d37504f53f1620b8d289f87244c94588669f5f0dc41f782a09ec30fa41504f5f886e1f0422c4f2d8b2a1c4c3c14ef58e2611ba771c73124f53b8633a8b889d674afc3c14da98ed6368610c89149a530c2c529c43508b1293e21a82e4946f1cec3ce4a33885627a6398879c869b09c41a648e3864e004a2c9c4070b26030c46ec16103ed22b695f879c914708644834805915a24623eac71324bd1ea630c87210f2f17c4348470188660f0c94146ed80aa08f2280c617047d0f0621983c708ad0eae1d583c100da01ac77043c187563bd40348ee28757017402f806121350dfe3088da886e7073c7be43678c2e0d8e027824086b307044778829011d0cfe03b928e85b718cc12542d18bae092a15cc07906e5087e302803b0fde1fb4981929710da08d488a840704be00320fec03b022e3cfc75a4109822a023a006c62700be44540fe946c8007042400184d7001907f6193842703730b0442487d4836b189c3029002801b003491a40ab89d60dfa006d24f015645a40018109028a460c319800d1e5a00ec0bbc12326a902ae00181090156135c91a40ab800604240a29183001a3cb40559077007206d40bb835f24ea06e40068f2d0072017c44287f7282d05de0bb926b0c2e090c0298faf2436000c31a800d1e5a) (ReplayFast.packedGroup 6 0x4d5e01b805f01161fbc3f69303252e202c6d9837f1c7d288e08483331a1a334c7368dd31c6e4d5c74f805f022e00dc25c808b0fde1fb496d92971ede175c4418a22a6af017c08b9299806e3e8e4f1880a82e307b402a835d03be05c2357ccf31bb6371c3578d2a9cfb00dc01e8cfe983330641038b169cf318ac9aa4d8d8fde4c0c1bf8e4a9a3318ec3284ca7a532092a52ac03b006e33c2511c4d71a7d22ae05294588f4b030c51144ad9d1e5174719410982120ccc9e68fa3000e4ebc3d28ca71a16341c36c93d727b611cc678860500764f743f787f1075a4b6c40488d10c9618843118d15273e149426b8cff09ea13cc09a93a70b1612b44558a548f4b192424985850ae61e9426380070c364f3401b8333275e04242328d190cb21a446c293e50fde4b6c9f58d8d0db238bc74081a10f1239e26c6d3d11439361632484989a330ccc7d193cd275e1e9468c86d9021204ec50e4d3394fe360268cce691cea38bc3678d848f4b0ccc9e693af1f464d5c69987a51b1a34623d2c333000a1b6473e87a51b6539f619980051f4636ac9e693af26ae34cc9f287ef25b63d6c6cf41098212512269dc2dd1b2d34ce2c2857b0ae6160495781fd211a017c02d8e5b1b8e051469941098c92042424c4d1983fa423402d8e8f09ae34ea084c00706663e8c9e68d190d8a363473e81091b6600143d2c62101d6367a084c649000e0ccc9e68fa31a3239f437c86c5275e11940f681ef044a00cc02a8d851c7e356c31081090c9618043d28e42a7cf17c434c47a5800e1e243d28e470eb638441af869a821300dc46688d125b60eb40848087034e29fc9f34d8588ca00dc9f688cd11a24b6c1d693eb1eb6042404381a714fe36129f6d45d159a39d273ec6c5275e363423280370cb21b8431f93e50fde0eb496d88d11b76089430d93eb0bf6392c7ad90eb0342188c73c87031cf94fae0f681ef044a00cc02a8d611eb6356a9f3cd851eb636029f2c0370212406404581a700ba29fc9f24d8d9d6a07f4846882d00b601741d68109034e29fc6c693e589ae349268cd3af0d8a342c68393d708ca4f6c678860500764f743f783ad25b64c0c4688235036a33cc1138cff0d8a0cd4678803b0c0a0f8c2b993a728ba43ac38b8d150c3e188c68c86590dc24e7c0bd869aa7bb4c2404581a700ba4f729edd3d708ca07b40f782250c3600cc67f803500aa33ac9ed9309010e069c9eeca7f19dd4f6e3f783ad25b623440d0945d21d6346468a86230c4e196468e8cf30e0640fa9ebcd030c4a018467f803d273b4e748755357806e4d5a9e6d3d719b60ccc3678cc3195a4f3466553d98b0a15ec26d46af814a041435753d7800e339c3708cc3195a192419985850ae6332c26386d90972047c524849327a3135c09a53cd9eb612e408f87b0a77b1b8467353bb8a4a20329cfcd1d1b7207f4846806100b63aec73084d71a994c26047810927793e8e324853d09313d0e0f6805502e537a60f6817286670ccc7a18dfb000e1d64705875f279929fe0f6852703390cce7a18dfb273e4f4c01a8df719ee16142b98333009e01346f58d991aaa37cc2638f5b097222144178235267a37a40f08a7f02b62c0a199cf431bf64e7c9e99309006a37dc67b8007197a4eec7d193d1066637a29e9c6031bd50cce3f7930325b600d49e98e0b1bd60ccc02a8d550342381c381835f0e490cce01a8d9900ae0ccc11a53d3875a2344311864b0d8a1d4c7038e0f0f120fd41f187ad0d3608e414f53d1a7a21d6c70553d18ec24f3670387a51c1d4eee0f6806100be01746f78dbd1afa149c0d283a3072a382c3ad8de8a6134e7c01a8df719ee001c2fe861b0c3237ac70393bb00ae3664984882d046a03b419a82ff1bd14c269829308a777381c6cc8deb07c60fc40268d5506e2142c1a38bb4a76f1e247074fe183da07bc2fb8fe0a73f3d0c6fd800707ea07b41f181ef273e00cc11282270bce17d414f8dbd0c4e37cc67b85850ae637ac26380eb0d8a1a529cfcdf319ee16142b98deb098e4e4e25c8998a703081c27b49cd840a2732984c2d51be54bde0f681ef28753d0e0038f430013184c0048650912f184c84388969e8716142bd86350c72136a340c50717b513362438def031637ca11fc1ed07d60fc40ce81a503b20e9a004c6eb1c1d001e0048deb001233dc6ff86810c1212f411f82791b3201546aa804f197a00d47b7887f110a4ba43fb84cd022a022400392f6899b01546aa804f037632f211fc5730b0a13340048cf71bfe0f8c1fa82a52725059608f84b9144900269cf86810012335c02783e307ea0a9471d8d111a8e3d0c7384009a73e0f8c1fa82a50d0238ec6888035022e4eec6d8805500123a6c0b293571cae135c75486cf0c4203ac7384165a73e0f8c1fa82a50d0238ec01a8d11277636c402a80091d36350c80c87ef25b63d6c73840099c764eec6d886171ada045c9db87ef0fda4b6c98493430012059472b87931bae18ec32886c5112e39c20b2c4871ada38ec74593811001002630b800900c2017c02e8e571bae362c31c872d090e08fc7108e8b066a07040b253b7822e4edc0458e8b00c2121c72b53bb86fe20b498282d51ce1021e02e81ab010d4ede0e181088193029408280c8a73f0f8c1fa82a50d024eec9e682770b0a15cc9cf84cb199612ec08f93b6a73f4f3413b804d273e)))) (q (q (ReplayFast.packedGroup 6 0x15ec0f78297009e20aa14bc2270db233a4089858503da15ec0f78297105700cc23284dc852f33c467f80490c06013467582970fea347431190eb228e233446785072606213c68582350606078419a844107a50a5e0268ceb19e20f8c1f88cfb06d20d0404d8a0e82cb29dc2c285730212231411384c706660fd40f683e303de26f40b28d071cea39b436793d908ca420401982ab009e0a7c0028eb515f22e4c41580bf052d059608488c5044e16140f6857b03de05940278a4482cb0ccc08488c514ee26f42c28573044e131c1fa83e307d60a7c690804d27b2420415582e51a2a047c42680f702c9213671b8d9f1c7e40944268eb49a2b345467f4d218b0a07b42bd81ef148b00cc4e5c46509b526f61378a45137a272a522c04f271926f611389bd03da07bc3408a4508ca00cc01a804d1a2a047c13984b91b5a408c9994d159a1a345467586d90c42451c28384891a1529de2c281090af6122c26d49cb9a0e09cc00249bd9c5233fa4b4c15f2631231608483f507d607bc4b489cb118a0b849ec80fd08ca07b40f789bd131600ca4dec09915f6264e1008a76918b25a41998d211326231474c89bc948b16142bd85730b02340c13992ae939725a446289931a420ccc4e58e9912d20ccc0848d21132623144e5848b27b1272e4de89cb148a365c1588db2948b29146e9908d1bb529161588e3f1d3e1b6431380ea939733cc1588d14937b16142bd85730b02135c68192af1ca63ad441693051eb638aa4b4c3e307ea264c14f8d210666001c522896913623a544d789bd1d6a20b49828f5b271d26f669f82af1ba526be6cb82af1a4d25a652283eb07ea0b7c1f18993053e272c4d78969018641a44de49cb9a420ccc522811f07ea23141f18993053e04242c281ed0ae607bc26389cb272600ca522c3f507c6264c14f8d210666001c2c2857b0ae633cc67484e1098e33fc9f082171a1923162c2857b08e613746d7847307c60fd44c9829f1a42042419980070b0a15cc46293d91d32131c08f8a452727026c9abc9f5142a030c5054a4583da07bc019935704e629129abc11f03de36b436c935701fa1ae449e5357813e4c264a490e98402258a74cc00707c60fd44c9829f1d2b41a49f048c599e641a467f8633111a34549f08d0d0db223126d7c3e307ea264c14f8333000e16142b985e50be6131c34a86c51b5e33fc6798633111a34549f088c51a1936be1f183f513260a7c00385850ae6131c6d78d209c5309cc6cf4daf8be6179434a84730b0a15ec26d86e12726392a4c9c1090b0a07b42bd81ef044a013c019846509ba34840f781ed0b0a15cc26382250212013c01989cb0666001c4c98cf31b5e027c4b282011295256e4ad820112f936be319806d03de03f415588fc9abf215c686499383de07b4112804f0066186c6af804f1326090c1ae8d5b03e225924c9c3e307d6114c70884431325357e08f84b9126a25d404f820112a5272e232810907c60fac6818e2b097225d40f88201040a357c4a989cb03b6114a6c6c225009e00ca6b2c3f507d607bc07e84d705c13486084800703da0fac0f78a23044a186c027803304862594100820512964ae44c94a239a0e042419983f507c60a7c0028273144629160f681ef130e26240194a23809a4f3c6b0468188e64f6229ad3ef1b85072e04587ef25b650b47b741098212124c0e08006826b38fc09a8d2e838316142bd885709b504d60a28dc282130ccc08481cb1cda04d474f86d119a64ebc68681ef03da11943408227006600d471b84b906fe36b402a8d69038214d46c441c183de07b42328227006600d46868e6d06fe36b402a8d6909724ebca338e1d0382359229ac05d0356363209ac3330212072c66993af1cda34340f781ed08ca1a041138033006a16142b984c71c6e12e41bf8dad00aa35a40a2813503e228020e5c00710ae001c30981ef03da11943408227006600d432383330b0a0fd41f58573098e072ca339081090e1fd4172838d14464ebc29a86510dd63a0229ac5351c7e38cc7238d810da2146c87486eb1c9514d62bd85810a6a0fac3da8d211a163a5425c8a449a430fac2bd87b51a42347475d8d8f09721b4402e81b71b1b13cc47080889a43291425c8d1519de1b4428d90e90dd63482522ca450e5e2932511c57b0b0214d42c28573098e32b46658cc3196e4ec46678ce30972146c52241cb83de07b42328681044e00cc1998007090e288c6d786eb1a4238a474c81cb26121fbc6c692db1d02392c6dd84b900aa20046bb4daf8d02191ca0980069447001c30986810c8e288c3284d659b5e4c226abcd650396355a511c6eb19cd1a069ab8ccb195a288c232858503da15cc0f793d1044a00cc2638cc300aa12e465984870d02333a9e8c00714464f4436f86590c2616141fa83e30ae60a7c2638694a7a34d5c65d833307ea0fac1708cdb0562332c65685850ae6131c66184b917414d5e19993af1446001c9ab8cf300be39f404587ed252e202c42b8d14a04b38bc6cf86d120494eb602f93ad10154d5e19993af1446001c42b803708ca07b40f79357044a00cc02a93d100be022c3f787ed25b64a5c4058e751c7e35c425c8801090e3a3a9e8d35703de07b42328225006601546e58ddb1b86354c36884b91b5e4f3604781c3273f121c6e75357806e4d5c6e58dc31b2e0dfe1bf92d105a9) (q (ReplayFast.packedGroup 6 0xb369ae84c113bd08861f185730d2e1a5430c85dc843f16142bd902d021107ee147914882b318747ac40a987ea0f8c0f780dd01c2014c1504007800e39c2052d41b020100560f681ef044e02040194007802a36c471d86110092117c2b98585098a02946a18221000e344465581ef043e03fc1668cd700b6022c0b587ef04de4b6c98180e3274e08d402884071ada0cec0ac932b015204e417481fb0ff10b361fa83e303de012c09782a101c5087e2b98585098a38ec0528d43002a36c40038d1103fa46cc137804b19ae043402d816b8c22012479f8232814b00546d880071a2216142b981ef014a37fc09581fd04de05ac03d80fd1c76131415582d30596012430891b31d52375c025862d19ae017c0bbcca7046505ae0038d11014a37fc095816b00f2375c72b80a51bfe001c688812b02d601bc66b80151b6200ec319817682d716142bd81ef01fa0b4c26d40a5802a001c688858507ea0f8c2b981ef05d20a8405284c501c5029605280151b62001c68883f507c60ba415081fd0252335c07f80511c7635b430881bb011e1fbc1d692db11a2195c74584871d36135ca2e8ea8814b00546d880071a220fd41f182e9054207f40948cd7007603fc05281ed03de395c0b580610116375c3f6822700f24d0c01980511c76124c6b6861106b238841c18d8b028a1fd443985d882d7001c68883f5002a0f8c17482a102d607f62c28573098a03820b5c0151b62001c68880ff0252335c01d93ee814b15cc0f7801f265a038a00ac0071a2216140f6857303de089402980151bae02940198e3b098a11948d98e5701fe05ac0948cd7007a4fba0b5c0071a2207bc029858503da0294112803308ca47aa052c0071a22014c2c2857303de1314071828d1bfe05ac0528d8a82d707f472b80151bae01dc4828d42814b001c68880530ae6161426291b301fe38ec0fe8059002a05f44a58d430252335c0b584930c2e029412141fd80b200546eb80071a22014c2c2857303de01d403d8cd71a86043471d84c5007a038c137828d1bfe0abc10b808b1d361fc430b8639109e421c18040158b0a15ec7cb8014814b00f4148835f1ada3ab40d59425034100560038d1100a608942c281ed0af607bc019846509ba001c68881ef00a616140f68225006611942bd814509b5001e05c80151a8602940038dd6820f18e432840a583fa08940838cd7023200546a185850ae602e426581ed03de087c71d84b913322c0c01980550149087e01b805f01161fb49a1929700f601dc72b8d8b0c66507c0c4847a83fb041c66b8037023200546558db1059a3a6c302837f1bae017c474808b03fa087a1bfc0151a8602e4003c079000e0b2c03c88eb19fd0b366d88e3b020e335c01b8119002a350c1bf82d51bfe22141c087f71bae061602f808a820f00546a185850ae602e426583f507c615ec037838b000e0b4c09684db08ca38ec25c8107054e34849ab410783da07bc6c640158b0a005466b857b01ce137471d84b9020e122c2448e9b1d16501c7ad40a583e235b200ac0e70b0a02e42bd8015014a3d0408440a5802a039c2c2857b09c2039c2c2857b059a291426e4015814a041c02d8dd7030a3aa42ed8d8b006e40643f787ed25b64d0c00a8793055e395c6ff803712223a6c7ad8e3a922318fc37386511c7617f494d45db9bae00dc02d90190fde1fb496d8911252e51b41ba85da9223175c94d8e3a8bb71fb49a181ed0f26395c03f847d0349061615d862d1221005611192970496091c2ed81850029357e31390e49a432e4c05e8b02871707bc037838b000d34766a382791b3134569768f6e9a1717fc3254cff8b0a15ec52284da99e34e747174ce997aa29061028b08826b290409a4ce79be639d44058dca995b1674208878494ef062439d8d8e929f08044a74a4581024202520c20504262812511c11513ea288c1038a1a94471b844dec57b0ae61742462c5850af613820b5cdd71b16395c0b58e208383042465e88c5196201e44de83e307ea07041528cd7195a09dc5118a41195a335c13b85850ae6332c26586d709763082520c6e519cd288e65d8cbd07ea0fac66d82e126a507064de8109118a32c403d81c0900f0ac4403880a937b04244628cb100f6331c03c8cbb0c6632b465e8cd319961b640758cc2918b04244628cc700fe26f2462c109118a01f44dec1f9196d252e0738da2918b32ec0848cbd0c6632b4052811500b24e8a08ac109118a33dc08a8103197a01bc69648c58242046c0878cad00de33a2199c201123d05960bf80bd19dd04d69918a40821304244628227026a341c0b2833303da07bc0a28d37020a26f4027803312ca24a404f894b133a05747a18d60937b04d451148ab8972010c139884d8c220a5e11992d11edd04d6522884d118a0594320825705560ccc14b811f0d3a09144de8e2b026a189403388aa937b07bc0f688c5044e26f4019833302ca051414b811f0b0a15cc26384b9026e24d24dec3330b0a15cc08484c7052e047c1fa83e31379291619988c50b0a15cc0848227098e0a5c08f83f503da0f8c0f78465006626f6027829f2725213600388c50b0a15cc0848227098e059442b814506660a5c1fa81ed07c607bc71b84b91b461194019804f009a0a7c6d68d6904e64e6a14bc165000e357c19988c502ca0514320825705560424113858503da) (ReplayFast.packedGroup 6 0x6ac699400d801a37ec4168dd3010e394c0b881210c6620e20b8c00d105a374c02f81711bf6001c0da87f51b59021e006882d1ba6017c0b88dfb1c6e00f400381ef106e005c03d8087036a34fc0458dad0fde1fb414d92db252e038c22384ab26c520de232800d02e207b40f788371b5a21b61128053006520de0b8882d001a374c6fd805f1c6e00f4043808b0fda4a5c4058e9f0fde4b6c042816b020209bc25584ff01c120b600681711bf638dc66b8465002a01440298d691b5a18440438359105a387402e8d89274a069c0ec808f1d0a1fbc96d8656905b00340b88e3719ae119400a80531b5a18440288d69007a001c045816b0fde09bc96d93031ede068411a84ab1d460cd407086190e4a1a6c2f887890d2a021427f86f8836b38dc308803d03de021c045816b0fde09bc96d88db01c5021e0928e6c801b0034043803d1c5d021e0068e2f001a335c04381b500b201ec6f9882d1b9506d6043800d19ae06d46e5805f1be6135c416cf571a6d06d60438603001a335c6f981b5136220b402d88370216022a41bc7ed075a4a5c4689115122120b66958e750d4f017c45741b59aca39d407f86210d9e372c02f8cf0810f003466b8171010e1a9c07f8465002a014c0da88cd25b64c0c67580e104de21b400246a789ae37cc256c10b1a6d021e0b88cd708ca0054028800d1ac2335c232801502e201440298603111e003404280870fde4b6c9818ceb036a135c002886d04de43d20dace7528ba37ca043c1bb011d003666b817119f620b400b805100a600340da86a70db220dc26b80870c06223ca2e90eb1b6635c431183591d7638941cb936b055612b443f8885109e1fdc4178303011e08d422081a725fd12b6a2e81a104b23adc9dd84ac911f005c46688d125b64c0c1d693a70116023c02e81a7111e353c9d28a7f1aad223e4e78d78810f367c6ad86051c7e188432588cd11a24c0c1d6933d011e021c70881a7274a360241bc6d9036a014c0288465000e223c6cf8d5b1a5e181402d808b0fde0eb498188d1046a192c1a386230c42390c72388371c7d223e36c81b500a601442328085000e29549a484ab027203841378ca90fde0eb498188d110da51748758d510c4606844474ca98116023c02d81bb1a45295644292db0fee2334045808f21d6016c02e81a70c4634946a683a32709273e0af8234911f36cc6dc8db5106f19643818619207d1a9e41693d302e2014c6cc8deb19ae33ec0da80511aaa001c0dd808f0fde4b6c98181a1046a381c19a93b70d3506d607f8125021a37ac69684d71c06188436690eb119a4b6c9818a55139e0382006c82d002e335c00680ff024a04346b28d2c801b05c44168051002e33ec66b800d0116023c02f805d034e354c6bd8a7f0386373a006c171105a014c028801d19f6335c05c83ad11a21a9c0da805f001906d61d688d10fde4b6c23280071b7a370c4888d530db2196431f81a121d6377c31186191bc61c0c2fd400d8c0a1fbc981823510da101c1d688d10fda4a5c0da8d5f222a32a4366825f106e0032353cd9f1b32365c30186d90d4d20b667d8cd708ca05c40f681ef002a20b42558d0d19fe341c04587ef0fda4b6c94b8a552692367c6e18225111e00cc03d8d2e9a0f07b40f7805900be00cc1128d9699ff05c467d882d1a1a12ac66b8465002a341c67f4d0d83de03fc09280db139e4b4452a4cff99fe022a683c4ab0fde0eb496d88d114aa4d240da8dc299ff07b40f7805900be00cc6de8dc312c61b649a4887f10124e02416ccd708ca33ec0b881ed03de038c8d9826f01fe33fc436882d075a022c0478059034e4c240194cffa36603fc00381ef01c60a6c1378465002a36646cb86d900be189c403808b1b661fb41d6929711a2223c8758cf299f705c4677c007007a00ec6774cf389ae34ba677c7f51b3d33ae25593491c5d335e042849294ab12ac9a48dea939f001c137829b10da36624a5c26f01c523a66f7935510e700f46f54839806a4d520b8c10911d2252c03c8171107233cc6e38ddb0316372a41cc109129601e40b888e9107239f4313810900b2045404587ed252e445443982b126aa37ba439c627022a4d5472d48398212016408a8dfb1a1a374c94c8e9e82e304244a5807911d204540b88e531a1a374c01b93ee82e3042402c8017022a05c441c83ad0116023c01b8039034e37a46754171822a05c43128e7d26a905c6474894b02e221cc003810900ee01e46e38d832722398431e897d1cc921ce084807700f2016415580f3139e394c6e388732229273e0848059022a273c6868dd3006e18cc09f49cf8212016408a89cf10e644546b58dbc90e7042402c811510720eb4045808f006e21ca4e7cd071b9600dc4f1911482e3001c3708109129601dc03c88e900b204540428e65139e00dc01c8a551a1a33bc6798ceb0c4a40cc67d8171092d273e08a810911d2252c03c80070dc239944e793ef1ba532ae653897d02f5329e2bd83eb07e2160438687890cd9273e312811526a925f632c87a30dc21b0a4a5c8e91b4524466e98ddb28ba370a474c48102111abe3578dbc8feb014c3fa48818c264fca439c1af19dd1fe60e780a08feb186c14d82408bb7176c102821312f9176e4b98207139d176609684dc898318ec440438b9aaa141c6f54135842204d2096c129025a04221bfc04f03f5))) (q (ReplayFast.packedGroup 6 0x72e0e58009047e32ec6638cbd000e22349de8cda847f08fc0038109012a01bc51188c4847f001c2c2857b00960034117c12909b9072e00385850af605c403981090096176400641718926021e00385850af6021c36f84da810f00242468cbd02e2021c31a9413000d05c6003816b8c2634620a1ce2f022634ba052c0050226349a046c0490c2208ca043ccc719b6223465d400d83de036c34480dc801316142bd80090286136a004c08d010e002400681ed0af615cc0f78465002a120401980a51aca03fc0e581711c5e121c0b58e3282e3119400a81ef03da00cc1128171007a022c3f692971016135c117417182e2370a0e5c57b0ae6017c6e584871b9e05ae2e685c3134102962328009002a029402f805b1a5502962328009002a021c11f81ef03da120401982251fc20234052816b1a5e370c6cf803b011611f43f68e4b252e4b6422386311c8d05ae112846500120054043803d01161fbc3f692db252e05c40b584ab02023dbc4d782d082d700242328015001a08940b8803d01161fb494b8639010e07bc071826f02d611f44d7824b048e18c41ba874d1b7105c60f78d97039605c40b540a5847e08bc0528e2f19ce00f44f1422f83de36cc71f803b02d6022c13787ef01c64b6c19140a583de1b44052826f01c612ac0e5880b1f7220d20e5cd971b86070e01d93b5020102964038d9702d6370a046c1c3010e0294084811520d201640128027000e00343098d03006e022c3f692971b4601e46e3880b1cb6196436f86350d2202342fd41c38212003403d800710ae2312052c0a51cfa33bc052c681038611cc0438007001a184c2bd86590dbe08bc3488693095609bc14d80d703961c8c14982b9024a372c0528e2e857301840b58534852707bc16e807901f908fe09284ac8397018404282931b3e04940e5422f8012070c003800d0dbe18d411f835900c203fc04587ef26064b6c239822f0c2616142bd81ef0d824fbc9aa85d70c5e137497a82b901c612ac7b78e4712fa392a15cc0070cb20f8c1f5826f053608cc6cb8db9207e0ae44be839708aa176a1acc0070cb211cc2c2857b0d8603dc26e423f83de037434780da845f18d436f86590bee17e47f0808d811a19641f18573194e1e8c0bd41c3800e003442b8061022a022c3f69297010e001c0068613038608bc31d93550c5619443758ebe838704540848079038508be23986af13620b6a0e1d3ef26aa18ac6ed408d8b0a15ec04686c2836f001c0f780dd01b612ac137829b109a3662043cdf30012021c6f7800d1bd600f40db863706b24bda0dbc22f001a37ac01e80870b0a15ec0e1823f09b6009401380070c260f8c2b986590dbe06dc2fd817b0e061a443498e07095609bc14d860d052e366211fc1c3045e37ac01e8009010e37bc03085850af63f8411f808b0fda4a5c9a188b71b7a137404380071bde08fc1c58e030c5623a21c5c2dd12fa383a11fcdf31bde01842c2857b01fe0434696936f09b60aac16e80ed1b79070e04385850af6136c0438def00c2070c6f98deb007a0d6411f8e0b0c5e08bc9aa80ff021a34b416e936e847f382c31781ed1b7a21e46be823f0a2a156423d819b11220dd4469941e86b3382c1ac810d1a5a01e403b8dbd10f235f21acd4011c1508be00681c31bd637cc00380871bde018408a8cf7099a380c31a88968387021c0428490836f16142bd897d011b03ec26e40878902119400480151b7a017c00681ed03de04240198873044a37ac6cc8611090e37dc0438d7d036e02343f792db2606040411981718956252a043cdf71be60f8c2bd83eb0ae6021c22985cd0b8633a2043cdf71be615ec2b9808703a20e2c2e685c313ad021e6fb8de91aaa0e2c0e189548013021c00680070012021c1178def002e04246f580531b3218440288d55006a00340038dbd1be6017c0b88e03028234b46b280ff01161fbc96d84870cae37da0b8c639002e04241fa83eb02e2135c16f422f802e04240438007001a01840048dbd0d0218d40b881b5855603b2004c63b0011021e043814327b106ae44084588287001c42b800c81db18cc47e4087802e042400680ed090e017c31c805300a200d400e8017003e001c3098087028635446b08125011605ac3f787ed04de4b6c94b8101101612ac9f08d708287017c0298035000e06ac3f787ed25b64a5c4058143024a06d432b8f6f1b563a3c255816b04de4f820dac053000e175c308824b1b660aac0b84143800a050c73441ab811651540928e6882e3007400f861307c615cc32c86df0bf61b0c655869101b21a4a043c05f000e356c6cf8e2f1c66021c0929455275a200c3f68e3f1c864a5c32c85fb0e06391c318888319e503b60068639000e03b409288811d0103b600680170212014c0b88487006a06ac0da83590386023c3f792db260603b470881431b3903b600b810900a2014c1f183f106d200d400380ed1b3e06844008db5095636ec37587890f5103b6003882d045e03b41378e431c961bac3d643599c6636ac70c861106b120b630888ee871b0e344f2815d13f50e360b0815f13bd06d600b800707ea0fac42b9409148a0b941c68a1713ea05740b089e1078a283a0d5c00d002e042400380510c7222046bb4171801a005c084805300a200d46e18d531b2e18446e58125279a1fbc96d8fcb273d021e0e18e33034e) (q (ReplayFast.packedGroup 6 0x1482685c6170c2a0dba683d27305c523ee3388cce90c3218447d4d0384ce48e267fd37513d933ee1b48cd3048109fe9ba827e99e7186c34945e98bd21a4a3fec7790ff9329e65382e48c8319049f84cf18b461a14419465f8166197a677c711118d33ae38192c70e3d339e12283a48e0b0db46698704863f334c18f836899c74a2c7964cdf92023cb266dc7311145334e1b4861d06d9333e207827d26ea1e1a663c36b0c3621b2661c40f1e5932f62d1868508e932ee03b819a995710dc6554cb9886e1efc9464cb78d4210bc94984ac858310bc35082c09967109c2178c6e99631cd427c854103121482655c7bf11d132a69b7801726b5275e1bb804b13ad329e35f93f105bd0d561f783550541255621389548d1b106438e868d0b7531ae3e2845a856f18dc15b8748983f11fc26f482d8d0620b42fd4b698f96116a53fc72f18d5128636083930c8a128252ac32907490dde02580a082cf0ddc0b34a3788fa288e2dc84da93f70fbc14f482b8b7220aa141c06f0505279621790d8856f178c3284167884e0dec15b816693bf18f48fd8748901f1e3440749db85ca0b7c32089d980e64fc24ebc02101b9272e3088049015526c60bf8386935f1ad437c44e580fa13924bec4050f0525a68808bc692ab1cc48a8482b905614ca252c4a50d76198a4a5c47d092124b6394913691d31ad4474491182fa078a3c8c6850f21241623e84de8e8708ac3a148fd8ef609941fd48ef8ce2097c13d48e98b7a19a246dc0fb27f123562ac81e8918b08e40b7836e91471c4c2a788a2916f08e49ad48978e3e0daa447c71f06d919de96b86769107187438f48798a16451a439c16d00650cb6196870c90db0dac1b6884d80aa090241cc9d913b617ea41bc671183d20d62cc859d16d120b625286628e870cac01946578e86195a415c57d09b51286170807905c909b625084a304d9201e2b9858503fa132a401c0531e9101e603c93f090031ad42de843b226a1ed23fec32d07f51fb62f185df0e991f9623389ca8f53028424947458d6a1bca357c07304a51ab6059826c8d0308e4140434f869e0fea32bc73f0bf517c6420930a8bb3014c7e345d78cde47222c0c241009e12622b1c6ad0d6217ea29bc47d0a6d040e08187fc8a6b044c84544ff8c4e342a173c56305cd13363129002895b10bc892421f8b4e087a24ec0612405118e21d8744888f102c4b44105820a235216ac3151fad010602082d48717118c24e42938b620a4a125c42b04950dce2da8246826b16fc09a41018092040216dc06d05b50d6620b924e8343011c0d0434780e20dca191c5a121ed0b4620292a0857347c43a9875b0eb247ba14bc41724350a4e218879c849716b451b42498b6e10ec33642478b3e172a11fc2f3084108be188845884431f14973421f8a7e4aaa0e5c4051e5906de0db84e083831a3c3c841b7a6de01ec26d41b580a23cf487741ab809218449d3414383da07bc436412d8a4a1d2a076c6192741031603680c4810f4b6c9a440158dfa092a006c0770349002600a8009001a333c2bd8573199617342e18491093218e400383e307d606ac674400d801a021c052c06f0259021e0068095045e16140f6857b03de027c984882a801b08bc00381ed03de070408491b301b60c8c255826f036e0034113803308ca0a4c0528928801b08bc0f781c10212036c1378007236612ac191800d26de35941558297010e03b2006c1c1021208bc0038323236606dc0f780db04de12ac1fa81ed07d60b7c052800d135e24ac4968032801b001c11781c102120c8c8d984ab03de036c13781b7014a00340f681b5010e11942458e371c5e00cc36c893c814b050c04380a4838308bc00a80070af6160403a8073012e01bc03885330382045419181b500c507061f583f505be28344f08a19030235f46bd82af1a4906d60f780db04de46cc2558007064606dc16880878c22091a00ac087091200520b8c0d70d21005604384650012001c0e08cbd090e332c6698cc30db2180c0b88015006a01440298cb3197208fc66f8619036a072c466945d0c96336c3118659207e1c0c67141cba5b64c0c9a4808d095609bc07041b5800e00240438cc3090e334c301846502e2005401a81c100a232cc0298cb9047e337c30c8081044e32f40f6912101aa06d466d945d119a4c0c11a83350d361c943c485f10df208820dac4ff010d05c6661848719a6180c65e8ccb0db232ec313821721d632c4465929709ae01ec65d8627197a07b466d88af056201a4124847d196e0dd40d24087810e16142bd81cb02e208bc10f8dfb1ca60ae40da8dd309ba0a4e2c2857b025a0a4c26d41b5857207bc03689051a7e04b40da80fc857301cc0378dd3120a34fa117c0170096042210fc2b9045e087a191c1ef064508be04a822f0211087e00381ef043e0c8e14d80da8573087c2c2857b045e06dc3f282b885a338ac6e189051a5d0ae60f780dd0956036c137858503da15ec2b98581057200cc1688603048e4abc002862520061b64465893f014a4dbc80e8d3b09b50b462c2857b1c5638bc6cf86250db21814325893f1196050c80e936f1b860b7426d42b9844e368c9b782ab052e181412380ed9c5603b46e142978b0a15ec2b98581255e365c076c06d01d9091e0248296836f36646f58049036d08be2c2857b045d08fe0d083471f9d) (ReplayFast.packedGroup 6 0x107c05691430f8a37fc74d888f0ab2386274dc88f0e1e0db443982071c8f25dc38989829c3316ac70c8e4702fa078c0aa8873040e25dc4c2881112f1391e10381ff104224647234e998af2160c2704e479c8e2c3a74ac5b90a653a3e010801701b53a2e4fa8a1f142e22b45104e858c8e17ea740ca13077e2782135c26b0cc520b62fd82651059052e0a581729ccb089473248b788320a8445b82a49cfb15e42c184da9ceb104c9a84e719a5a4dc2736c5b90fc939a60e289e086ab106411c88c506aa0da2234c4690bee17b43a4853a9ccb08a41504e618c361a62710c4fb1c411fee10887fa94ab065452a4e5b8e3e21b272bc6150c2e0daa729c2111251392e39a90ce99f71cc45a7435588320d52195ccfb03c60cac0d2447588364c9423a4e4795f627945834ddb842208344f044c39bb6130c08e81271d89390e2c8858b140538fe2d184c49c77178c9f34e37896e4f1a719cd2d01c538ae06a80329c530ca421d83a49c4b179c2fa86989c430cac7a84e1d833e054a70cc58f0b2216345b640198032005c07e4e07840e25c26ffc7bf171f084c5c74deb83d607a40b681a49af3163c2c8858b16ed21ce02888729a53084c1038b56991710647d74c45a82a136a5c7c2071601100e195837080af05bc02b4357880610042028b22869f0d5c1a74a0d8eee0ca479d43b794f60edc53e4a058c42192a35ec32b02da054a176c6bd05d92056109820d14f90bb65cf82ed17211af640a86bc912f17ac2ef871e911f0894115888e894310f4250488f8bf2179c44b48779ee609e488142ed85da284a386c36d0e061c3235ec6bd1419205617b82f1171d1c36669888e8d7b0bac50546bb8ada1c321a1c5af031207fa156c42510ee4362117cd79228906e65db82ad086e28141178c4517ee0ab497785bd0f021aec35e869d086e19b439489a313422c245e38b97174e102419382ef076a06e420b817b0b462fa45ef81610e2e20542c941b996122f1c5cb8ba717f20c9c213825f068606e2622c2ad140a10dc11782ad25de16f43c086bb0d7a10dc336873f17ee268c4d08b09172e2e9c21685fb08120bbc12f8e07078e0d646ff8bf8845f10541174c2b8186333a290c52110cd0ab65db8bfb055a2c224b4c3cf08b50ab62048bf7188a30ac5e38dcb0b620c9c645845b14a60ec45d389690d421cc41564c8b940a16c46158dcb178e10245cb8d3322de2fe412f84171a522e9a622cbfb140a30ac188830b17ee31143b98b97174e2f1c1938dc712262552615cbb7140a322c1d88deb0782116c20b841505d20c2c5fb8bfb172e2fe45d384310b6230ac48984ac9bd737ac645cc8b1c1638461e3845a9533080454c4e0f88661162645cbfb140a0c441858e0b078e0f0420b8c8b17ed382e7038b089af335e441e4e0784022a12645cb97174e2fe43388c8a940b35b450d49ef940a08044f74e03819618d47f143db956e08045a0434388121dc42ce86710026457c4808343194106e6177825f0812109c193877107b606e442e81f9070d37fe3b887150b3a21a43388dff1212333c4208d6b11dd37fe38a8671240a18648fe4dfb895a4afc2eb4df7a57e12b26c1caf104022e1a156d16f122a21741c282ad1b0537ce95f87849bdf0c9c6e3439d87f60e2416f42c9873a0b226f5cbb7077a2a126f4c69b1b66474a6dac61d0e4136ce6d98db518b536ce38a8db2801b008c0064de38da646c26efc3990799376e2618ec702363bea6c4c4371b11008e014802301f9375e26b848e9ba705f40ff48dd8812165c46e4da18ca212623b6cda10ed935b61018b089aa306246b64c8b9aa2322c8fe4d9d82b6367218ec31d08ad35ae203827106860cdc6b549b18ce226c2168c67105a112167e88c268107121404147098c861c226e7c57f02a5372e214843118dd371e12f84070f6526c638a89ec87670c9c1d989b09943102c3c3433da51627b441f87b3067a09ea645d2c10cb23632615c25f081e1dc441f87b3066e23ba41bc837191a30b43398ca0906f30ac33788369857322c61541c1883a07026e1c14f0b0d36f630d86909b7700ac01280fc9b731cd42a0876a857b0f641928ce70579238e21388e29b6b1c5c64a4db38e2631526d8c5bd0bf6195c35e87b490c71a1c43185ba9b5f4afc88041698ad605a2085cff12362042c7914a7f8e6229fa6d6c029003603726d5c02901b9367e23e84969b3b057c5b94d998816175a6b8c3d9064a35c26cbc1611029363e02580dc9b1b177c3614d8b865e0ea26c4c41508b1360e8e889df23a936062d78c9c9afb244c86c434b82c21c5c1a54d7b8c7217ea6bcd28709590936028824d21dd31166598c370856311232fc2d90cbd35de8c792f1231535c61d38245057d35b6215873b26ca092a6b5c871121a27b26a9c61b1aa535a613092b51acb0a846afc0531aaf185c1214d53809e090a6a8c6a12401353e9598d4da57e43626a1c161258934fe35c86f69a7716740b09094894309842504d378bbe1c82250c4a10d824b22699c59d1f86440222ac435060e115240ac8150695218e15282a100a6218a697c02b003a0372696c05300a20da2695cd2b14fe31ba695c7310e6a3272693c435061a0882692c7311b51348e3028234998f106c66384749a430db402a836a9a2300b400f80da9a1b33ec0278368991719d464545218ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c04a8cf5055236fa5eecbe50e5e2f72676c6250da643aa1bdceaf0fea346a121c61706f61fd42ec8cd91c02018401e940b024a4ed20c5c64d0f9502860c589ef08e6090c0508d731a12124c7cc8e7b0eea35d46768e729aeb185c3bd877505fe1a426b9cf991cf61dec1fb877907da1dd41128bb31bea358c30b82911ae626ac2fd863b0c6a37341708e7705622eaa6b9c77b0ef23a0c7a0864d0bf61c4c4ce4d6388e6124a5d9c4730bb2185c24940a18486062c4f780a11bea2ecc6848d39851a33f609780e09767090c4f7818b176639cc7cc8e7b0eea33b625e889b97c61c4c5ed40a1814207761ae81db02e902864f78f991cf6385c05087631cd502865d98f9900aa0774050848d1cdd028670b82e91ce60f941f687750c4a226c36a88cf109e028407f8cd388a6110c5ec8bcf0cea0c12050c0a100de01c469c81f91b0d32d60218f5097673e6473d877b0eea186c348887d1c2e0bfc3b08e6e85ff1bac741424383163e644f784730ef61dd412184b709720bfc30b8bb3111a1a4436f8e7c911b185c3bd8779044a3abc68985d91c0232d42fd863b0c6a37644468eaa996b267424685051d192ece02a86171f321dec3bc8775044a0dec3fa85d91d5e3364700860d00c200f4092808b0fde4b6c9d38e791d5618d42fd871313550dee30b877b0eea32bc689803d03f61a4467c86df024a39e468b42ff897212dc7cc82ff06f63e643fa8e231e7a3a721bdccfd1a361d8468742ff88e60d7417f848e8487062c4f78bdb04860dec1ae82fe86f727bc3ba8be30e26062c4f787751f321dec1bd8ea50c4a2ecc75787f50c361a4468d86c501d52ece30186250da6192c46688cb25b64d0c79d47e788e639f21bdce2713321dec3bc83ed07e6089430b85fb0c7618dc1d38de11d820dec5e0424393de1dd45f185950eee2f944cc84730ef61de42bc83ed07e615fc112848f0c2e0a442fd863b0c6e0e9c2988bc10e262f742158810831727bc6b1824303162f6c3ba8be31b6a1f9a121c4b7097235bc3fa8cec831727bc6b18bb30ef21dd438f8d6308e61dec3bc83e507e608941b68243003e013c02985fb196a124c676818b0c6a35ca5d9c3e50eea0fcc30d861d19a635bc6ba84b717b62f8c38c8bb2a0071d7c3b28e269fc71d8470d4fe18ef21ddc32283970e9121f602a887c9faf095c1d34fb79f6e371271ac64d17d533be677887a9bb72504337893493df160c2b884c70fea13122eac5d51bb627ba6bdc3f707ca08f4121861b054914963bc87771c6a1d6c2928e488eb71d6c3a98e131b6a39126acc2250c2e35ea3a8c7790eee190c3a848799c3e384c7138d590da621e27e7c03d285d3a163bd877908ca3a127e5cf3d1c4538167098e390ec239126f2c6d90d9a3812441c7790eea220a68fcd1f1ba236d46f08fc70ea637927e3c7790eee149268fc4650ef6160c1fc85790ae208943ac8de50e1218743af8de08a4b190c292874699e71dec3ba80031a3e0a6c6794fc39c8a1d7c71a4db58ef21dd46da4fb98c964f8c0c24db586be36d27a1c6e31e853ede3bc87770e8e1d2428a8faf86ea3e5e47688d89af71dec3bc84651af53d76029828d025704ac9b64f598ef6160c1fc85790ae2392471684650e113d5e3bc87750e3d00de01b811901153d4625e8f6e9e871dec3ba828f19e51d4629287509e830f941f687750eee114c3e648c39cfe1d6c70b4815902a230c105820116b93cfe6e6806d1ca1181e3038505096e11aa6e0cf3f1b82384c31390eb0db2385a79fc4650ef6160c3bc83f90af215c41128f3f0e1217ec31f8f410eb639227a0d45d0eb63af279fc61b0c3a226c31387611bc1226e44d8f3d8ec23aba69ec6250c4e372268acdd11bf2448c69e46018c06180472245dd896e182468a84f68467105c2ee406584ea08ca00ac065055e005252cc2751eb9292679e8a590cea292279ec6730ce2292a79dc4b70c12480c0008f6e802b189c00a4f238b3e4df2763c4150626116246cc63320b9212e25e804311b2212a11bc049046d3b1656c8a9b018629ba75fc07304ad3aee3398b9a8bbb1f1c2ee4eb7882e1f1c22c4ead87924ae4754c45b086e1f2a751c23112f91ebe20b87c50f2110f621e87ae855b0eec1564e9f8862436274dc77304be4d9c2564e6d9fa21c6489c4e5b886207fa658c5af196114d60338534868710a41a148358b1e20d2681c0f91a0538861fa80090cca0f8c1524e1980760012408c5ad1021381e215916e9a5b05f47db4c4580ee3df2439c42521251e0e103820d128d08e611c81f28e0b16e4622431f863e038a0f9c20703e516962078782863f00a40b9423984720f245c742d58b7e176a11cc23905aa136426987fb01e203d437486e10b7e0c7c5c784191cca1f1495c846d07ce0fac1f680d70b4a4ac44398704863f0b5437482390ff603c407a8b8f08261f1495c813b07ce34b418f816d111e00cc2fb85e51cb508e616a86e9047137fe1098e06847304e43fd40578472015a6f5c021002e038a195c16d1c410b565c787fb08261f141e4831702761c0409c80ad01ea0b540f58deb111e39b443942d588261fec18b813b0792114c1f38d2d027203d41f480ad0e021f146ff82d5111e156470c86eb09260cac23288729c33127c37a848726c213126ffc4130ff60c5c09d83c908a60f9c09c80f501ce) (ReplayFast.packedGroup 6 0x15e42b885cd0b862f7a0eec12f060212dc369866513de077437a866b1d210776235850b0a0a359c0ee8df907ca0fb470d845308862f3a235ca450d723212097c301096e1b4c332846513de1dec3bc8225025e11ac31f85fb0c3a18b46f084890ebe3742316c627096e1b4c2ff864b0912233446588cf25b64a5c40484d71a2a181c2798e090226352a097c301096e1b4c31684891d2204bc748830113de15e42b885cd0b86291c088811d1a923d7468b412f81fe04bc68b80430b861772316c301096e1b4c11287790ef6119431f85fb0c3a27bc2bc85710eea2f845f184890dd2172c5ed8bdf0e26152c749458185fe11943bd8779044a335466e863f0bf6187467087530ebe33947e38cd085ff0c0436482ff19aa33143108581197e18b40758cae8c5b1a744f78f5d1d31160618082ff198a12dc364869d0cca27bc174846b8dea2f8217fc3010d921a7433289ef009e0bfc23582e90dea160425b8be08b030ba42ff86c90d3a0fdc1f685810c520b946988a45002a3712314c12926b51606174866507ee0f941528d01097609dc610446b85fe160430e84891f860c044f785810c3a18a417f869d0cca15e42b887750eee122431686f308d6400c22885cd0f9d11ae18084b708be18842ff865513de1dd4749867708d627446778c868cef142c6b381dd1fc518b618084b70d9227bc5f046298d921a743328ded0dea382425b84890cd637e22c0c4650ef61de4112847f0bf50bfe02783010d9219543328e390c1212dc2c08dfd0c5209042ec826f05fe343a314c61d09123a941808e39096e182422f865513de3a24282860713a221ec33b88c70c5a18a43b18dd51d4e219470f46778a0a1dd43888c868b0338e434e89ef05d21bd42448e890b021874752866b8a0a32122c0c9ef05d21a741f682251d0a16046ea92c905623102111c61f0c6a18dc31d8e5d1cc6372432a86ff0446231a0c2c0710ff104fe1b28184822f045c02f813e8ccf3abc3a98fc7000518363ad8f58860302847288d591cde0c040508e511ab239bc232877b0b060fe42bc8571044a18743848db5118518063bd87751cc10c0673d87530ebe39fc7e38e6a85ff19dc65a42a98b0615e417f42438ef61dd46de418b8c6a1b0c16984dc818b1dec3ba861b051e1a62050c9ef014238c40628d5d1f32062c71c86250c02090c68087f51c7a1b4c32588cb119e4d0c42782a91bda049c306887d06ba177c376826f06020aac3c985091b8a016412b460d9bda0f941f6877519a6384a230c0670a110aa605082431a0227bc1468cfd1765090e050818b1c7203146ae80551c6227bc23982431bda07ec71e84bb0da62f8472686e91cf9090e05c818b014203146ae8f9900aa0ba46bd835d1c09062e05089ef0ef61dd430b818b1c7a090c34840c5814227bc239877b0eea031471e861b0d2239f43708e4c818b02840c58e390c4a38c42398493018a177c30e82a91c923edc7228e3902aa21943b08878855302840c58e390bfe189471886d30c96232c4f784730b0615e43ba877705521f9c6e282ff828a1372062c18b014238e4062875b1c910aa69a1929708c2088ca0f88d90e721cec4638c010cd62f92062c0a1031638e42ff8e310ef61de411282a90bf6191431e8dc5018a3902154c18b014238e42ff86251c621b4c32588cb13de11843bc8775135624744cc866b118e1c4438f8e44831702844f7877b0ef21dd411286170486062c72486370bf626ac4cc866f134d062e11280a10c2e090c71889ef08e61ddc0c584bb1a0217646f686d717fe3464398872f1f2e3712121c4731c9a1b9473e418b8e521dec3bc85790eea1ddc2bf899917ba17ec298855503163932050c9ef08c21dec3bc87750eee0894050804704861824154861705fe12dc5f18999132a2f947b785fb10f6187c31a86370c9a2f8436486671d7a1cac46342ff8552185c12180a113de08947ab877b0ef21dd473d850b11362fb44ce866f1c6a17ea154c2430142011c4f787750552187417f862506f639ec2858bed17b619bc8a3437ba85e4b3467642ff9cde3a9425b850b17b50aa612186090142011c4f784610ef61de43ba8777044a0aa417f8e6f096e2f8c4cc899517ca3dbc5f086670bf621ec364861f252e3a84463903f0c7a37547538737283d0bfe154824313de0bfc25b86d317c10bfe31282430c12028402389ef08c21dec3bc87750eee08941bd85d905fe342436384bd196a39dc5f18999132a2f9443d86670bf6231c31e872b1cfd0dee312824301421de43ba8df50daa0dea154c2430c12028402387790eea1b1430686250c96451c466850b25b650bc154460d8d8a090c30480a1008e27bc2398779044a39bc25b89991ede124c43f804f11ae0904137943f0ac63a8217fc6090c4a192c46692db285e32d46844243814227bc3bd87790eea090c739861b0d221b1417f8e6f0c4a0dee8a3850b05531c7c73d4243814227bc44182a919e60dec306850b133a346c74e8d13111a014c1214d1b8ef61de43ba82250fea186c68785fb0c9a1a42679c4b917b6142c75787e710ae3a92154c9ef1106028431282a9097203ac5ed86d90d9a142c7048eb91e863aba154c0a113de220c312864902aa11cc1f2877507e60dec0d0850b0ea621ec5f68bdb228e4d0c24987150d8a1b642758bb519e6285c3c9836d1fc2)) (q (ReplayFast.packedGroup 6 0x25ca32dc20b040a251a314c6290cd62502314c6290cb61bfc48092870e2218b438486da8e2349844a2470989d618b237fccad2282259a32dc8e511ce4a1c94592610cb51bb64c2897922c225ba374c61d0d4f17b42f286508cef009c00f91b3021119ae10189828ccf0c1c967465b93aa45044dd4655a57e072a316c203130118a631489d30cea26da314c66f0ce226ca30ec465091d0aa6154919e8c1b16cc299460b87d2114a300c3c91ce9177621a87e88bb30c5c22d45c38b424b922c0c78312b5149620a912c8a0309cc7d044ff862e3842279cd251465120e372845e88d7167c996445f8b6a1f92221c5b50b0d0fe61e28a54871f0c2c3804367813e12421afc5c90b8e4ac21a2c41308b10c0e35a84da86031ddc2db92b085ff012c24c42a9a3721474853428d9f2a001413991a483bf180c01e8f6f06ca077a121c38f068908ce32c865b05c9088e0af815b160908765da8afd02ba29e20efc05b021a022a0eec6050c95062e20786710b1e1e1209fc6190f123fe2032c60b00c9045e5c78ce8820b116c22984170f95032630284cc818b19646c68690814316841194015820a0054522808108d6089408280151d0a17f40508d5901920c040628e391bfa00f425b8f6f024a1b5c3d840c5844a041400a8e850c3a291415580a11ab203240428301022e0314704875309323f1c70640c59f9e22143fb887f109e00f436981250606023c10e85dc802b02840828d5901920c04062813f0da617fc0c58ded1b8a005402f8d31115e135c720418b8602028406481051ab2031409f86d31f9e4b6c46684ff1b7e347c6e0413f9c7237f46ea803d0c1212dc092812f827e3dba062c0a1020a35640648301018a38e46ea803d0c1212dc02f8f6f110a1fdc04581051ab2032418089ef021a04646a08f5d1a1d03160628117820a35640648085093214f429240c58192028418086d31f9e4b6c46684ff096e27bc5f090eb0c42379c3748ddc814304146ac846501920c044f7877b0ef2089408b80a11c7a3a7401e84b90c06344c02980c51d5618fc2fd861d1d5e04bc6ec805f028238047ae828d1a8a08f4086808b0fde4b6c0d087611ade0d7471141418c4e049436c8fb8825f028411287790ef6041423280c51d5618fc2fd861d1d5e032471e803d1ab23a741808a45010223ac0a282ab1c02351409286d900b6022c3f787f125b6213c15981a106061d4c7468d6f0882000c7e581df2689031605081051ab23a74064830107ee0fb434e86cd018a3764522812f1c021bd4172812501ee2872097c0a1020a03146ec8a450d3a110a062c0a10602045c71e84b91a2604146ac8e9d0c06032401e89ef00be05044578d451eba3802050c117020a356423280c9060227bc3bc82250fea186c06282430c021a0c742863f014212e46878d1719f233d430186a681430894082861b1ab202843068e38822f04144f783f707da089408b8e3d07f2186c062869d1d0a37b41708dc505622e8208bc1051ab2119406489ef0ef2089401e812f1d3a186c06282430c021a0c68d8e851bfa187c31f8dd51d420ac408b412f819200f404281051ab212644f787770c064d2443d92db252e23345f2812f0486120c3628a04825f0414064812f1bb2189c02f946d06ea1cc43a88002825f04141128e850c3a199a082c0c9010a124c06480a11c5a00f418089ef044a185c0978e590c1212dc7b7887f11ae041413781dd1cba062c36280ca83bb1b24a1f4105814238b4180812f1cb212dc064803d0c123dbc43d92970c2e117c3bd8779044a14047a4801f0bf618dc31d82231cc6372472f940f06be3852064c30113de028411280c90c2e35647168105025e396425b8e7d03171dec3bc86350bf6274c3728e66825f02846ac89ef04861bac7334105814203246ac81051be20c044f786c50dae090c72c4105819202846ac8cc906ce09bc7168617060227bc3bd85830af21ddc11280c50bb239646828609096e32d443f88d7020a1b14364818b1cb904163bd8779287e397431a86e713a617ea064c301014204bc7168cc91caa032472c84b70da604146828f5b10fe202408e84f2820b04144f78d38820b0c040508e2d1caa032472c804f13de37c40828d0503ba372410b86291a6907761548e7c820b1b4c301884b020a077472e81451a6903260508e2d060227bc3fa80c5048618046828df10d8a09bc02184b91eb621fc96d92e9119a032469a81dd028a517472e41dd9a7a03aa097c30113de04bc0ee82ff19b233143fa8243090632bc362862101d5120e232830113de1dec3bc82250fea186c12185fb0d8a187c31f80eb1a2d0fe6232877b0ef2089471e8e410c3618fc2fd42ff891211944f78779044a220c17f875f0eb23abc76082430c02190c34142ff88ca1dec2c183f90af215c41128e8d1d26186c3a987091d2d07760978465060227bc3bd83f70ef20fb41128e9d1c7233543fa861b018a343c74285fb1bfa12e46ea863f023e3a8417082b1145e1224241809f1d1230f45528543187504be232830113de1dec3bc822505fe16040978e391d4212dc31f85fb0c3a3a942448e890a0a3a242bc85710b9a170c641412f825e390424482250ef21dec232863f0bf618747e1412f80ea04bc522848903ba11ae475844385963a620eec12f060212dc0ee82251d0a1874749830113de) (q (ReplayFast.packedGroup 6 0x1d7492f48bb94922894514866f145522de00486651a390086010801701b922be2dc847d0e4520b60c483b50e6a10a494e42ad87fe0ab2210c2eb08411d0630a92e08cdb20b4336473d8e821cf42fd489b88fa3a52441c5b70f8210dc336437d8b6e1684336882d0cd10a6638a83bb1d450a1e143829907f50de61be837922e521e604e8097006521ce2ba937e8a1313bc4818508825f00f4097484f815a014400f482d8c7a4b7432c817a9003196431f85fa8fa3167c2e847b1831a064430e433f8e9a28343a3401f803e0cfa3d4c01f105911d600f84748e87007c3a14793803e36c22b1c01f0ac51e0e00f88da8caf007c32b4781803e2002341c01f0d0519ee00f867a8dff007c89046ef803e4d620bdc01f02f517ee00f85fa8067007c019412b852a04aa329d04d08c10776319806d0156194c0ee46ed819223349818eb4839735340e546e989f21b6e2ca8e6c86b70d6c1d482528d4f4afc14946a58d4a1a9c605866f18211a9e33a867118a11a966298c130ce6317a34cc6130d210106309804086cb18ec4ec40418dd61a4a01bc04106ca00da2f2c5e515322c7a33bc1d907a105de0bb8e728cb7177c3a3462d8822030c8ab45f38be630641028b1e8c531dd43bb87cc8c3b007c0678e2a8a9b153453e83bb14f115361de83bf17610876111821c8a8f29f41028a5a8a8718742a18be90a8e2f9a2a1c54d0a862fc230eca81150a14fc5414143803e050c08445f780364e0a2f9c20704262c5a2f2c207041a2972022c3c5008915e6397887289db1c4c2ca881085cb098418482e489d316dc37744c78ae215e42e84483887619a200fc01f09d911ae20881f6851710cc145446987864c52233c5a90959119621a83072591117e3dd878085170f0c14543f7a63e453218ec31d08b50c4e2178e9a860703dc17142d5886a0c342294177802a001413a8df480630fdc274401f803e117a016c0d7098d009e95f9140803f0b544d1801f0b3e05dc23586e126f9007e4cc8027003e00b416a89a302ee1f241898d890c3a120c2ad85550dfe08044b08959115a257a00fc2d5134618740bb802d0f920c0c2f285f30d32007a013c0270c3a05dc16a89a3005a1f242f285f70e3e391c93b921f096e495a013c61d02ee0b544d1802d0f92120c34e85f30bca119401880270dc61a6416c8ec7086616d423380e70dda155c0cd84688c3b05dc16a89a3005a13663e4908e88cf11942338f8a805b0b544d184d90905007e00f802d01c626644b292a313110c0e4cc89ab0cea262216ac7830d3a081c72981770606119404f861d0ab2124c37286e70272039c16a8e110dd917b679c84b9200d176e1e485d88b03104c3d845298c06012401f435f9be64982180c7bb25cd05de0bb86e90a524bd4180846b0eee17942fb858106be156c2ed85ed12ea260c337871f1c8e49da2f6c65b08d64bd42f2801f0bee00b4101820112be254c49089570cde111c38980e3129a030c38f8fac8bb72604100895c8b0315cc04884d8860317cc2f286650d22167c36d8009060114a62f685e508ca220c294858089db13b44d14529813e194424944ed840e259226cc55b0cb5111e18882d9882a3d7a127c0d725f905de0bb846508ce0b6412784dd0b6a213c4d1424f849e17b42f986c301ee13b216cc5ed0be61b0c0bb824f05b203dc316893e85b3119423387d909ba131c2da80d71346084449f4177849e17b42f986c305561794232846705b2111c2da859f08d6137433282dd05a6002495887750d2609bc0bb8127002a11946f88d9b1bda272c6df4177802a11946e68f3f1c6239440028633009218440bb444785b208444d142d98bda17cc36186e905b224a4232846701ee13742da89a305aa10d418585db02090b66232846705b203dc26e85b50b010b6649082011249093e2f685f30d861ba434e8465004e007c23384d9049e16d426e82d905a603dc223855b0f51111e324855b0aaa1234223801f005a037c26186291269111e2f985e50d22007c9ad88b7098624fc4a08939124224bc49b8ddb088d13a600a82a0849f1a9c4d185ed0be61b0c12784e901ee14a418587830bbb027c09c4529934611943c98878849f13642f985ed0d861ba423287cb245a4924312824f0bba4962127c465245a0aac2f684670bee1d1c3a485150b7214a41ba934d09ba432c44882dd00d6234c127917e8bbb17942fb87530e3e495a2edc1e1027113662f985ed0cee16d4361889b09b23f142ed44d98be617b433b85b511361b0c26c857b0eea22bc184841d02721f442ee86a50f1d22be2f985ed0cee16d444d86c309b2007c01680e3026e0c2c3e8489b8cee16d444146778eea17b42f986c308ca119c26e82d301ee19dc95885a11105223618385dc9107394c4d144ed8be617942338d11098e13242d1869289d313b449f84e913a513b627384ec90f308341098950909f081c4c0484b8786115a181c46508ce16f418147f98b2e1fa638b92ac8b77107434385ba8fcf09cc0fb47e5862e1a8a3d8c3c311751cae209872a8f27027c249475b8e5e4af41494751880a444a39cc40b253e3f4239bc09f03d51cae19483c306d91c4619483c30e1310cc1d244ed89da24d237fc9770402255a36dc5f30bca119c26284c7052a1a4a335d31f0b891876232836689071ba430e84830ba5196e32d89510402) (ReplayFast.packedGroup 6 0x198e00e88008caf007439e422b803a08aa30ec01d0c39007e00e801e8bf700743364475803a11d22f7c01d0bdd158e00e85628beb00743c145e7803a195a1a0c01d0f010b6600e86828583007433d42b5803a1bfa0bdc01d02f5091e00e85fa806700740194241850e0902114c0692809089651e8205140105c62e9937d09121f62012c42f2521007612382b50682007401282d9135a08a44d4841502e2258c87487c91292174c2ab899b115a267a0e9c25f0581007612381d310720ad4174830b062200744d289871352262c207825f044a265c2eb89091082224c0618962844b3c8c1a041d39072179c00e82250e12198c0e945e7848e089441c82b505d217d42f3830b0622113c22589a5130e26a44c586930fce258c338840f04be20cc65680b926ed089641c82b5111e091c1858311089e00744d28997130e26a4439898b081e175c0038901044a4a1c93589ac911f0ad42fa85e70d2a0c441234873934a265c339898690730ad418b82468ff3103c8a086751f911f9e2b88573256d1ede7598e9e8edb156c9a0475187761d4215ac2b5124d0e7e39790d90a921db21cdc39f07360fea3d4c78901d91e8619792a88b1f163c38a823110cd1e4e091808e872b0e541c481528f0f07b437f8e208eeb151c100820b16010a1e00a82868c5b166c316472582c21fe229bc2ef0a6d1aa600a86a88aef1edc2bb4185817222da026c04d0309115620a845488d310cc23442378c2208da390c6151ff10f5e2d88e5a80630f9401842bb84f235aa0b3c2bb02cd0e7621c839c857b0f5c15e46b787ae35c233cc2451a590d560b783548cdb158c3d445f9880e26c2168c2f905a117be21d87928a6f103c477434f802a0d3a1d9c42907651366219822088bf1eec336845e86fb1edc3c84333865e06347f9422b8f720df2114c333083a1362112c22904561ddc21b83fa82e317d42f38229044a0a7c0b88e648a530c9c6a84333803a091a113c611025d074e11381d285c3156c2e941d3929e25c200ec01d0f8e0d0200ec417003a1dd42fa85e7045208ac0e983fb08b215cc2bd8311251e1a544b187d105c1074e0e9801d1f8a17d42f784370d8610cc2fc89ad1316263c350852883a725fc2fa85ef0bce17e4103908f1071007615a801d12660814491401d856a248c00e8207127500763e3801d056a105c49187750bde08a42fc822b0666250c100891f254a24c43a487311d860fec21a8dbb03a624aa199c2b521360cca0e9c2ab127a17d42f787990d421b0c7d9900103e208040fc907b0ba6247c0e990de8a531d2477144d98d0e39921fec5550a6d0de623e887286d315549a042b58406258a123c963040a2642113c20512c501062db8040833716dc35b40418f7a091a017c5550ba500ae15d82b522e100960158437135a17e40158437086617bc3a484d9008210d420f8227004a00bc1b483c903360de42d8898b12921cc40bf909f055e0ac43d0437992921cc40bf90ae86d317e40158437086617bc3a484d900820f74115822506d60da429485ef0bce089c398919106f20ee4857894903a6461c22d86510f8a0ff2294c22500560f74020822b06d610d44c5898705de269463583fc89b300ac219898e81431b7c8844041805610cc4c7802b086e26b4050802b086a262c4c3898d0b62103c02040a1805610dc4d6802b086a262c0508773005610cc20f85290cf245ac26c4679a2d62712294c5290cf22702294c02b0866107c4c78773064e371c4c344d9937237bc4e440a1805610cc48980a1138a26fc8978955138213644e140a1805610cc20f85e70bf214a4050891313d102864e48725014114a648985b10a52081c897896c8a5326d429489c68cf3081c4b5452984be05de2038e068083097c703402b8bce17e401587770eea0f943c38721130e05dc22c87cb0d8a19e43ba85f5044e08946db8de11c1209d47578e25008212ac7528e450c4e14a20bbc02b07ca11644c387870bce17e401587750e4217d43e48693111e1f9c4ee81770dae19e4704488f8bce17e43ba87210cf23aba3f3c5e70bf21dd439082250ce2231c6db82751c111e1e015870107ca1dd444783c907621dd43bb89a9133626b44c38949131e103c66d43fd8bce17e438f402b845208ac015841707f60024332829706830b844b1402b80560d041fe84130cf2179c2fc82250e42261c8e9827522d90ff622c83418056258c4d48987040e19c44d087c913490b8610389a08057002495b841307fa00ac22682e107624c2470889631352263c2ce83270e2a1e1c48388311a86266a170c413131900ae015845b0bea179c11382290bf226344d487210e2a45d48c791f90d261b8417091ff0562262a015c45b0bea17bc2f382270bf208ac4b1898d1352261c656890b102e0d041de83b50d2625244c787bf00564ffc1d34341935216744c685e70bf2089438a8721238e459c1a087e6919f1f2479148c793861c544ee47099bfe27344bd41c1838206fc0e381c91da507060e08f0b037a3b5a0e0c1c50376411a06dc0db038206bc0dd900c8383036c76b81a91dcd036e0df81c703663b32015c22704561c2200ec01d0056036c0e08d2e8cf3263438a89a88cc7156c99745778cf2231c334856b0aee4b741f08662918f0f741f492dd0ade198a461c0c1017e2c923abc75723da1d548fc47578eae)))) (q (q (ReplayFast.packedGroup 6 0x2a549838a5c8d4b10c43528d4d13351a9654b8a6b15be206455a41038a8e2a14081844714e62bd456e831115de45ac57b87831202241c45487db15ce32c43928ac70e022aea081ca850a8e11048b5899f15b22b5c56e8a9314ce2b6c99a843711061f0497788690b3a1a7439485d3154a24044838ad50a7a10b417788450fb61a94288810326e5267e4cf8a8b0f82174c29e916b25de2684498c93115c629a454a8aa712c21e0c208914e9263220c39487c1086e1c4c49886a58e261a5c8b48ef50762242c22b88170826237434d86a524ed24c652f859914de29744b0893093431a5c762896124a212e490e499fa2d62bcc5388aed15ee2a744b080c3081a4cd444187c125de16bc34e8729155a2b9421682ef228a20f442288a926e607e489e451189f21442400c4f910011c1648092870b6210c4382499d86d215bc51b869d06bd009e01390d8933716648a08867151d072e21281ca93330c543de852d21f2265e35a89808be319d48a085f112112656943870493231554247498f86d215542b6856f0f62174a1cec5af0a8213e41ce498d840a29ca4c5c69b23f12626350835e92b726244ad8ace93130bcc1778a90847f49ac1ff83bb047d246e567820514dd195632a9100847f08fc48d46bba6fa1aec2b144f38e2613ca4c3c29f027604dc4a2911f009e01bc43e80330aaa38720b8c171027126163978a6a93071cbc57649818df2121c9b0497f953e2bdc55d8a7310322b9a382c5550e09179e2f382488fc31dcc27c87e092f715544a5497994ca2b240b08ab092ef126431c84908eff4a2c3bf871314d125d69458f2d15a9163e39a858e92e71ca435b497192e22cec0af8b6492e3056c0ae8c4e863f014418f4581862e16024b7c9012232241a431c3e910c51f8e239851e873b445c3f14251860e105413082df073a094400e496d8d3a05a24afc0f5012a04e2359c6b312bd25ae07780f30065259e273886a92cb04dc09c804b01c524c612f82ef199d0ac615883fa920b10446fd457d8b7211f451b890526c215f2158c5b908fa0ac448248fb889a0fea2bec57d01ce374c49847e58ce63b82356c6751949197e20b87e48563197c93e86ac855f097c17788fa80570abc0158fdb05623f624b1ca9b22822bca4b0c66f0ce62a7212dc25b0a61257e32686f88f4b1e9405f80c116211e963d289f89187230c50480c314590abe8d5917d055e3fba492c42b1249090630d82408cc747ec33142a38dae0a8a22ac7c908a9074e17781d28d2701bc34942bb8ee20aea0b3c77302cd00fe301803e843b069c10e4575920a15d431e837892bb1c4c5ac49398b7224e24adc2eb1535256652f8aad0f062aaa4abc15d189110862008420847f1fac11f48b5881e0bbc45a4953986219bc619426b895209aa331cff50cc5252600489491c41254615c925a909714c40ca82b68cbb10cc425457588fa368c23e85b9120a1e842ba865c929f1b54928493f9256226a377c6ef053d18d632c86350dbe1b0a085c10b127e04940898eca929b1054707493d860e098420a893c9293199405449478ad64f021f7c3ef02a61bba1dcc3b9077a2eba12dc25b0a651a4615289450d211e8623e87d8832f065c3d0493d8cce24f415044e59aca0a92134c5df04d10b6616c91a8846710d413084150cce2514119869085b30a8c92086cf24950a8e36586d5248505260f6814884ab1ac416c425385464a0c879825304aa139232ec65d0d852516152861b053d226e2ac889a905711f4415494385fa0bc45d444758b4611d24a0c5910b162d6249fd1b11fba0434782493d80a64d6a05ac55901690e361c68a0313d6056c518493b8d6a4d8249cc5750a7502d623e80b4833306640cb8032926f31e46268713189124d61dc8bbe926715b47e944959aae1252288c7130a2124c6268853a808b0654022492b832624aa497c9df231924ae0c7803292531c5c233d12f0e620ed46d443f787ee119a493c559006619ec98740b5816a064c41549258e624d9489741dd809218440ee492398fe1cc46314921993e1cc4636491f978a1cc45fa491d80e20692477cb0704062862475c55b2251239e473820f1431239e50c820316b523964348893a6ea224a46dd2bf1fa1180618386008cfb33ec5c045f58cde19c460e4455860e1ae437b84550df10cc63bc833086e71ae41b986ff090e1be206cc0d90be9115618686650012184c20a845504c24cdc232867d0c7601e4123877904851ff62ca871919411d463e08f228de710ec3de88e8867f1ff419f468d8912137a2fdc7150ea10c0621b83008457107411545bb8b761a1c346871b0ac617ec32686f28f771f04977473f88761cfc3da45778d5615da3cfc7bb1f89144e3ee85128e0b1e743cf87290d3a1c1246cc25f0049235e0be83d6916f0ecc42e88b688bf16f422f48c783463b1a45bc9150525223e2da85cf8b421f1c2e747df8e321f7a43cc55506d2174c439c5a10f991f863f08d7c909f15b444d48398f923b1a382c47d0e0920062b48cde8fcf027c09d47b1946e1e8c9bf4787813e04ca3c1c66f19591e063e085d2869f0a141a7467f8cfe091a39ec06d27be4f540d5470980a236ac0b9445f886e105c2d1845e8dff16d477941d983b20e641e7469382520dda00ec01d0f0d117e00e845e8d070074427467b803a21e2336c01d0f61) (ReplayFast.packedGroup 6 0x1a3c21740d582ce106c1a580d5197a1c6c38e868506fa1ebc40a817714822d7463a85b10862165c1ed8c7b065633c42b1931d0c390f6e3f0849b1c7d0ece3e285da8697035467481670f8a176c4b084f282cf059c5cb422181de4d2a0b3c16701aa045c18b87c5082e17643d7822122960c0446f83b1083e2edc5848bfb069630fc61b8c4301860c9c392434b84be1dcc2038bc7064e004c42a834b17d10e161028b40862708145bd41778d7e32020b3c5e502ee035440a87af082e1f1432f8d8307b610ac3b984f3080e452c398933f04be059a0bbc0d5102a1ebc279897301aa205418b84d881ab03545fb4167864e456c1d940d581aa2e5a099c6371101035667480d5082e48d41d8830b0602382c46f843522862f1c5fd87310526245442e8bc717f610ac398879b070a09140bb825d226503565cb8ba719d2382c09983c906b20354758841708a6107c1778bfb0d42097c5e38b090e62255420685b1125d03565cb8ba719d204cc70583c906b2256412f831319d2382c09983c906b232cc1748bc717f62c243b98955081a244c48a8917107e1ecc10c884912620c940e982bf17be039c0b385a317d2331c3878db917e21e1c19580d5019e249a189cba71c1604cc67483c906b20ba4219842d172e2fec5f4825f0d4216c49358025122a245c0fc92d310924c3415f8bf1048a0fe2099cb97174e33a441983011c1604cc1e38312906733a448281339c1633a420b83590266237c5cb8ba70627097c5fd8177976e2f1c2d8817682672e5c5d38133130a2c2420685b106261e6e5db8327178d04ce0998b96885f168c4194133974e33a47058433130a0ba43cd8b09081a027c12f86a1085e16c49358313004a245c19280e7109204cc15f866d19cd1e6e12f86a1085e2c24206879b107a24c45ef498599d20d645fd4983986a0ed461b497f8e4a310a497c025122e212415f8167125e46424b9c20116a1258e1e183291cae194468c863708d125861008b0892b31a845fd4931881a49e2496c2ef2305211668681e28f371dcc9438845002625cc3cd490588a206e221dc43b108a22a415f82451c5224b498a40458e52011246bc5b11b01235622081168fc716f407b87e2914f0eec5db44758d1611d23f1c6c128811e0e658933106851dfe04f88d48edf1cbc6d489e4881303d4019401f803e07a21a5c40906951c9620488dd0e2e365a252c8dd114e1c92132c26509491cb604980328e0b08145c246bf840a2e1a041c0f501051a960b6816f006517d61798ba68b03098c88f45758ede146c3b444f3801609421c4c5ad0e5e44f496a8f2c865b10c427642558e2a102c3db4215842a27c2128c9e10406296a0b8c9f30207080c539400b8a8e2a1400581030f9200ba081c103150a151c005916b0f3209440b8838884a30c5c3e485d312be4df42b6845b082a20e41f383e90866261c0cf874b056a054c0ba836106ba0cb41508255130105c63e4937d062e116c1d885d30a7a09442c0898102e21a7407385b10aea2bb456f84f3157d15d63c19161158909463528ab915da2a74538823315c9040e2a38103001508ce39288a70b25040e6558a8a8017151c542810300160944119425b8b421f1c2e8423395c645ac579825b046629bc77a8901103615d212dc4310b622b6435f896284a3002c0818547150a09448b58adb0b622b5412d8a930466299c5528df71de9096e8b58adb15aa1654338840f1339094600581030a8e2a148b5825b062208cc128866f151115d63cc85b30aaa11f41b485750ada039c46b853284a309442fa870512b11afe4ca89008beb1664350926b06be244c208877e84a31e642d98ae50aaa11f41288369059e1c5c2b691fb157214c438092c2859f11f49b0836884b7002c2a38a8522d6040c2d9825b061603dc09b8965016211f426e425b84b60b3c38285d6859f10442078a5c84b7258454e8a71155a08be20680c30b6208ba005c1030a8e2a148b5800b088e08cc56e8af515ee2b9c337871304a316cc28a855508fa0da49b0856d1fea47ec062937f04b61c7c96191811f5e48ca005d16b00162b6457a8af30f824bbc2e98ec50a7a24c2005c00b131e2b72005d16b001610d418587bb01ee25fc09b89650e0237ac0578ca6801745ac2fa82510f820b3c7af800b08b509464b08af7153e2abc17782508beb45ac17489611512263c128c59915ce2a7c5578a730e26097c61541038a8e2a1408185f522d609441c4cad714ce2b6c4568ad484a308cc3f18a86846745ac18884350f1e03dc99b8233111a04e435f80d3019a01cc39693f100661c04128838902ea373a3f1d16b0b6a0c4448289830fc619bc2cc87990d3a0d44001898508220d7a4c1caed14e23a7c48989150f1a4b4c5728cb10e4a2b143808ab8920b45ac3cc80c50b6a0c443f1c7e30f3216c4482899f0e02067c3a5898303121cec86490dd0da242ba4cfc5b10b32267c6fd8aa10e2a1eda4cfc40b08222982482ca6b120a2aa24cdd2890685260e53188ad15791f8e4c18aed14e22b9414985ad0862166c2a084f90fc2245424d92d30fc6136a4bac42f004d17d60818547150a45ac2fa8ad715262b6c2078e9f12ea244a2fac54702062a148b58a890d4a040c2a3878315d62a5c2fa8a6b10d2030c20785b1120208bc9438aa922020c2c3808abe8f0710c474f80271226)) (q (ReplayFast.packedGroup 6 0x1c4c450878d0fb62304483914d03ea3cb436483d508750a2e1038af915fe081c585818b1066240405c881b05161e1a09ac21f056103be19491430792104c422872b0e1a064444b8fd6808b03bc109820716c616fc2f9821f16c2103c3e78045003e25743db40458b7e17cc1098207043e2d842078135102a0114489928b0f0a062c3328b5f061e34fa022d1011d3e0a4c5a4804516b50a2e073834281df07cc209821f040e08442df83c901de007c14582e70bb20c5c95c88df07ce0b54103821f0e3a007c21682391a1a0afc0aa8b5509da2d4a173ca09140e27dc20787b70e26280a145c5bf01de007c38e8413040e1f2c1e0828b05ab081c582428b851610b415f85a91a9a2d5215fc245161d0a2e5928245162903be1e4841305aa450c077831c843f087c5c7824b86b20f240f942458312092a10fcb8f03e6081c582864522861c741d987250a2a0f2432e841b0b560b9c23a842b13ca245448b92d31092087c9868cb102fa2f24194871105160fdc436421f84be10b410385ab05de1a8401281f9057e087c12287290e7611a420e442b840e2c3a173c2070a8a450c38e842d0b561ddc5c58b6b0fc23a7c489891512321e349698859261a17140be82e702aa10aa3bbc25f040e16ac1778b0f13ca1a8448a802525a607e498646458e4a0f2420d82070b5608445048e9f122a4b4c5018a090a2a4c34658817d13fa0a2c38883290c8a50a43a3836b0e56178c4264725803e450c3fd465d840e2be22f0cb230a222c6a215c3c9085516a65a9818b1791099e07b82668947254c61242678d8205a2077c7cf0f96104c16a40cf84ce03bc25180cf016d15f64ed813888eb177c2f084748a3b06044f344e38e5e2f3217bc2f71731107e861851d244110765a6930d16a90fe60c48e4a87ef1914a1443ed92261c9448c43eb831229ea1adc4130cb90a963bb85bd09c5007e00f8207160d007e5c784130e3a007c0f983c9054a32e43fd83b30bb60c5c758845307d60fb420e8207085a2c3c1588af90b56163420791410cea24041af881b250e1a7414987290af90ac61038b0c854b07cc1e485bf040e1fec15882a506b60fda152c7fb03e60f2420982a507ef081c3fd82b11616081c2d584e707f22c941fb8b1a87f3081c21685a9161d0ac625581f30792104c21b835925720c4434b8b0d16161ddc57c866f000e139c3b8842d04be062c20788b512021a74009832505610a961a5831107f20a94229441d865608e404c809308390fe642a87fa86b7211c3fd42a587ce0fa41fc835b083e0a9200fcb8f03e6081c581801f0ff5216e09c81370126187242ac31108b5211e1888b688e5b0264396483f8d0607a2419c25f05de224c0c5441d883e10723fcc0d7062a1f9a1b3c55906cd1ece338840f13111ebe07884dc86cf11f41b347918b22162c5ba476b8b724a9a39bc0d70fcd05be3df84fe803f027c1e48737115e15640b780f1003d1cde2ac87368e4b1e341ce471d840e2bea335c66b1d3d1c6e17c8a8c8dbb106c3c846bf8bd634da35bcab91dea2aca347cb750a222e22344cef517291a1e39789228b530bbc2d446858e6a28ea340c7131609197e3ee8f2c8b5316a435086730db9158e1798b0a8a4318743c3446380964dc2125c73b0496201410f444581ae1a2426442bb880e10b415d427f8b3a1dc420380c304fe4504480890b0026205c8ac440b864e109c6e3885a867b1c543b588f111e622a49458520866f20b44308db884ff19d4061827f22810af619b82bd062e002c3e581b8857b2edc2228337086e0c5c185831105d2002c2b180e7037211445fc8b9716122e9c3b8840b085a097c3388869067a382c480881d108e004c192879b057a118c0be8bf10b5e07fa2b1c563066e111421b831706220ba4005865f0372127c2de845109c21a743d18bf9172e2c243b8840b085a097c3388869067a240442380130d6e1e6a32fc33706162e9a222c337062e2fda19bc33717a90cf6205877106790ce60c68d8a866f229c19b82e90846002c62d8405088a21d49458b411b6611ba19bc00b0cbe2fe215dc25f0ce21dc419c8337057624b232fc8a708460ba432f43398ee2457c19c827a8cbf1ce45f4427b99fe09ea300c5b11bf517d600d80170349168e78681bb2091158e0058ce906220c2c18b856305d220dc34b8bf9172e2edc5ef8ba717ee1dc46cc840f04be10b438a89010ff2004c19b898a8ac733a418b890489b301fc0ce442f81360254019441d8b0200ca1adc0d30d010d561ad83a482ef18f412340d597aa17d45fb400b92c203541aa868702ee03541aa8315083a002c67487c50766218c22c442b813e078a1edc1e906c207921bec191031a0ad21aac0d502ce0354674831100160d5422d83c903710d56674800b06fa0f6c1e480d506224ae41f38601083a0d2c1fc846d06aa107c53f8bc705262014215441f8656107c04982b488572fa46588bf0883f0334195892b04a6020c15a43f9883a1e24462836b06da0a6c0b685810066024c07a813087b7035420e8ce900160d2c18883db00e7098421a80f7111a329c039813887b70f6c05c8bf719d2035420e800b06960df41fc926b1226204c5848bb711ba2fa21fccb31186e30d44c1832712fd0f6e0058ce901aa0c443f3437d99d20354188830117f50d2e18888de82ef035c217416781ae) (q (ReplayFast.packedGroup 6 0x2e5a19dc5410fba0cea1fbc01f18a90fb600f8bb687c316b41c543b38e5e1a121a0c01f1a550c3e2ca8719096212cc28987fc8603007c5e342bf803e2e9a132c01f1435091600f8be88373007c0dc4239803e2fea109c01f17f108363b88fd10e3225ba103c77121b21c4c1f641f38cca035c333401f83e6007c3fd41f5a566238c48041e383ea19f20b7c97902de255a0c5c72f0e6a31920b7c15b02be2d620b3c30f01ee1772012c6b50b7a0d0439f82650dea193c2f7401f840e009400f81670a4a084c5804167804a007c18a809f0276034c06683b30782059c06b85dd01ce05bc5958b6f16ce10b486c8919104234a41a182d5169505be012801f062a027c09d80d3019a0ecc1e081670426062c38e816f05aa0834122416f8b1a00945b18b5b167227940f18239122624642dd878d16c205bc5ac420d8472176a0c5c01f013e009418a813b01a603341d983c104262c0416a8b0f160e10c486c891510ba20b457f4167862a098435c80f71ffe10e4683407384f6102200fc025171e0b5457f8073003e062c1b38b06803f007c5864073803e00945c783110b7e01cc3e5845b07922bf2039c43725722bf200fcb0b171e007c039858d09ce059c0f1802505aa2bfc188820d02fa0ecc58384fb1135059e0128b8f06220c045874073804a059c581401f804a2e3c03981670b560c4438e827b1606163427382bf24d6246442c85c5003e078c3f383b3167e034c1e0c4fb127d007e2a2801e857f00945c7831106020b545a38b55003e0afc5bc4073804a2e3c18882d500e50ece3f3895f05690e2e2a0857886b31e64343434b83e6382a1a4c41312c50cee2ca8510866f16b4986427f884609fa173c0f50ed50b5620a834a856316ac46b427b819a160205ac5b9016909c633d92950065087e3ab8002804b081c0128af8808b011491a41e38b5615143354025804a1fea0e9c1d310ee09dc52c41d3a2a614048da4191907e07aa0c3c09f0bba04ec05680e300a207944a585f4804b081c0128b04808b0f8402240258a960d9c012416382721a0c09d413d881e45047968c4e826b2cf45a386a71e5904160ca877e808b03dc5274025971e058c6558025171e04d40b18045040e04142d583170b1a12ac0c3871510d6027c2ee813b01ce02b40718051027a2dc412a8b78827b450448387db1202206c485813d02de09c45c08b4f07ae0f1c48841878b5616345bf8b77171a1c5c3b98e9f122624643c68859073a17120b7c7710e260e720b1c135008a12ac34b802502c616ac10387e5030e05bc273869b0e2e49320c3cb7512ce2dda0b7c58d171221ac09e84f916f904f68a089010ee204f415841638b56081c5a28967168504d65c78417026a0c5c69387c50d46237c2ec83b1004a058c103816f16e22e044948b4e82df0b5438b82e716aa1dbc5944163840e091209acb8f008a00941038337160e081c58582070b56163427385c5117e4a1c4128e9f105a10ac1ac83c715fd01161038025171e087c02281051af204d45bb8b71031609545a6816f16f104d65838025171e087c02281050d8a35e407f813509fe1efc58784f90b4e1c5c2188e9f0e5e204448989151232058c3c692d310b21434986851f229a061c399413585ce35e45a98255195604d2082cd79040e2d1459e8b3f081e3cb438987b712022d1c45487bf196213fc59b4045840e2c145838b8f043e00940c882e715fe0f1c219810503a62c2c38b8407161a2bec3b892cb008a19c4216825f121a21c419d82ef04f5074e3f18b02820b03fc2df81050616074c5874191840e16ac6bc8b4516762cf459f840f1e5a1c4c48089070f6e027c40d88a90fb62d1c6588511166e05541e387e303c61c740be8191031a10b40ff80e70a41087e1038349171e105c10f83c706b248d458280ff161e2c1c0e9c4310e2e162c2d584f91d3e1cbc4088913122a245c48c81630f1a4b4c42488590a1a4c3428f914d03f2061c39981d315f5087e1c58b4d16e20ed4193821f1aa22cb43cf8b7887170e2c1d982e7160d0ece22f8b4a87171c5c1c58b8108ce2d3a1c5c7170b5613e41738b551d3e1cbc48a92d30432027c28f876708e651221c3c435061603dc2be4349804a0cde1038afc86530c2c3304245968e2cf459f8245166d09c62b29141121220ec4838831120219d4207877108520ed419391110692004c2818271097d0b9e38b83b5066d0ac63ef9140851719c4649427f886210b461c421f8312087a125c8c3149908c6864923f0a3248aa10fc427064e169c1da85450e6a102c1c3856710bd084612f827e841b0ed41938924831715140c541f58e5e1cd45aa418b876a163a09acb81171a2d5438c83b50e6a029a022c53f0dd1009602280250b1616441068a68804b011401282111c8500960228025042635e41258940804b04d4109801f0e3a01142e0858b0b2215842af8d7912822c6c5bc83b304be27943c8872f122a0bbc35092d324ca009209ac0452286084c4a040ef8bea37ac97c80e2808b01145c740a784621692022c1f305aa1fec8a1871d085a007c022843725720ba465c83c9043e081c2d5853f026a0a2c077815503ea103c053865f0d1d029e12f877109f214fc0c5883312ce240448389090ad210ec3ed8841014e1a7c2878537071621fc08041f589f214fc2168045043e081c2d58b210bc2) (ReplayFast.packedGroup 6 0xac41509371022a282c6a3818519ed0ac61e383c9076207b40f7867b092a15642ad83c111dd005e004866507ea0f8c00b8109028602a605482a1100d094e18585730eda06e62c08264832740e40dd8efe831f3c0c0d790ae82833c740d790c681ab168c0e281bd1db1026602f803680af034c02b4083822e020c13d800b0622105422d8453086e03543e58141032624ac0c7809882830354041877e81ab0b5418080ff0b4a020c2208311082a114c21b82d506821d2c005845b0f961b1406a83e704f60ed4129813901ce03d41da82b103720504277899b146506e63528423042608640dc823884a7002c39684230426086411c83ed02da06e641a841121221eda06ac26f2322479c1828851113a13d2041c00b0106045c16a83c9195616a2041c08304a6035400591270f9606e401284210a1e2f64276875b07090b7e13080f7111a0b7c21c83ca81ab020c2c8825301aa0b5418442a385460b6436886d924cd0f061f6881f0601035600587d301aa106a184c5dd01ce108c18087830489094e1e48116819719440658c1e8107020c0c981d5031e0ad42c8813a810709ec04f83c1057a0c241e282530ab2079404186a48783027c13d813b0272034c07a83c100650fbe27d92a907de0f7c15045a98432084c1f683011a6608e22d3c3df13f5169639b85918622045a12cc2590b1f22c42a9401f803e36722c6c01f0f35035600f80d4857b007c15e400b803e002a279c01f09e5142600f85088b17007c3294581803e35b22bec01f1b6515e600f8dca8aeb007c41b4535803e14d2278c01f09e115a600f8a568acf007c6464565803e291a2a9c01f0aa513de00f84f689eb007c27a4563803e2d422b0c01f188d157e00f8c668a97007c6374545803e320a29fc01f15c1149600f8c688a43007c64a451f803e325a289c01f1851144600f8c888a1f007c63d450d803e326a281c01f1939140600f8c0e89ff007c55b44ef803e3162276c01f1895139e00f8c5c89a7007c56044bf803e2bc2259c01f14d912c600f8a268937007c60b4485803e30b2233c01f184d117e00f8a848847007c5f84421803e2d72202c01f170d100600f8b4087ff007c5b943bb803e2f7a1cec01f17ed0e2e00f84ee870b007c6404353803e323a189c01f19450c3e00f8c2e80e301fc038849285f3082c5af42f3815a04a46c742eb84162f62168c5550b6644a2156c4d30f690a66309835284ab1de43bd82468493092457c80c11605092605e80bf172508fe30b865083470f740d14141803e31bc1da8c5c826b00f43018140805b16743b8830e804b12fc46a8205026a4bd4012802d026a08fc21182d1161908fe10285b7167a150447586c504de2cec339855b167a0c8c5a286970d361f5209ac025005a04d410282f9055a2c3a09ac20515f900b60128135040a00b410692f5171108363de82e0805b00b458583bb03361ef487c852d0a7a16244338299121a1ca439a87eb049210845944135804a04d40168205041a08fc89d8b8c847f16bc156838b05d6059c5964135840a00940168135041b119c5c541358802108c09a820d02ce2cd2106c3bb05d61ce45bc41358b5e108c38a83bb0e5e1edc8b18589211100b601685b7026a08145a29379168504d6102877d0ee210045a1819b0f7a14b48aa85af164e162459d869b167a20042f88713095e495a016c02d040a2d1489d8b42805b08142008b470e5e04d2012c20d004a00b411f8475090a08145c08b1d084609541799127165d09561dd873916e10836102820d08ea2c32106c20d11a9086600f8b08841b083401685b70b5e108c38a83bb0ab6027c2e6858910ce17ec480890705d2206c10c813901ce07fc6c28574841b081411f8b0e804b08fc012801f062608145c08b7d13322c72012c01f08ea00943828025047e11d41028b89171a26645914025805a08fc23a80248133026412a4025840a007c1068b83163e2e1c00f82bd088a20d44338901104a20b40128b50841b1a6c38a8385164a2c8458d87bd22aa16bc2ca84f90a82495c1068b18870b0eec2118385224e26645ba8b330ac61ce21c2c5af0e2a2e2c5bc87f90b2a13e42a08b6f041a0ffa016c475005a08145a2402d8966007c1c28475040a2c4c20287710d362cf438985951e5a1024483890b09361f6c2a0802d16760e741ffc55b247900b62cf802c84ab0c54258423f88ea095422f83ff047e12161028b7e847f0ffc10287990d8a1f342428901250e007c5bd823f165e49849be80f712d912167e88b7087ff0eec1ff84250e5e16b415690d90716244c48a928b043212141028b76890b1c544f686d50ed1117e23a845e84ab11d412a845f89661e643978205168a101409a425588ea117c12a8484861f058427c8fd11202242c2b48817061e237212ac255097f08145834255888a16b41c5820516ee2d942cc8254890b1214233c5ad0716119a259c205167d12c615a813a890b08145be4475803e002c234c5a10ed9119e1028b7488bf16c4233820508bd119e1028b1a88bf0e2c58e443b803e303c2428c2c84d71e8c1358656857310ec4a882b923e61d74937443b8e1e21bc15c925d0ec647d2215c42b17da1c545da442b8e261c5c5dd402980520f02213d1b7024e48f220ec8db0525106e00f8de8827b04f4606440b9e461a5a204c5af0ee216544004407803e))))) (q (q (q (ReplayFast.packedGroup 6 0x11405380cf03e63adc16e80b085bf1afca1442dd9b4a0b5e394828b97fe2fac20e8bfc82b71c5414540a7861602c41c7839705be0f1c1d88045019e07cc0588729014e2be416b871522d214f42e987c904022a6a053c3e303e60b5c38a83c7019e13cc0538be102b62c2a053c1f305ae1c541d8804501621ca43e485d30a7a45a4053859916050b5e1e3830b008a10d475b82dc819f0f8c181830b008a10d475b82d708b6033c1858435008a0b5c3c7830303e63adc0588729161a2f8c5cd82931226204c2c98bec85af0c0c21a830b008a3adc1e382d709e50c0e18183e307ca0f1c2798201161d0f961f1830303e61c54022830b0f1e07cc21a8eb70d8a03647b4890b102e2c3c5ce8be50b262fba181c30307c70b2402243a9a37e1b348e64303861602c41c783030f1e0e5c16f430383e61c54058872909621a9c7b4415b82b618b2145c717193107ce0f9838f15f907ce058828b078e0c2c02284351d6e1ca41c781f306060ea414989132516080435b43a9881a0ec43948c611576228c62b430385160f1c02287c10b6e1f44172c20109e507ce14583c7071e07cc1308201151d07ce058828b072e07ca145c30b008a10d475b80b10e520e3c3c7845b1b4a1f041728c13182a0a4c489928b051611ba172cbbd17721ca4149882317750b0e2ad87e7013e0b0c09c404586060b941c7840101621ca402284e70526244c9458ef507ed0c0e022823905ca02c4394829312264a2c7e883ff01621ca4149891325164acc1724045808a0c2c708834a808b02c418587a3008a0e5c181404581620c2c3d18044874f0fb41de845e85cb002c10941f3886a0c2c89940b18162002c0f98212816307cc21a830b1d6e02c41e382dd95120b5e1008b0c847b46ec36491bc8443168400541f3816207cc1e3834a83e702c40f983c704020b5a0f9c38f08720864441823d0f922c2c0f98221161d07ce489928b05ba2be457e87151b323f447b481f316c90b762fc8cc31679088618592610d3a088407b82c905ca259216bc4f3059303dc99788c909120ca211ec219110602c41e383b1071e2c3c57e877d0e2a08f42d981750d361f4483f821d09e508f652d8b0703020b22098c23d0e4e013c09d40b1861602c402240cf8f823002058c30b08b60c2c16b84a3087248d41ef83e307ca0e9c1d482dd0162033c221834b0cda0ce43968130888704dc30e814f082f167c24f8442816310e491a83df074e0b7420a8417049612a43e480b1095b12b42588ebb17c512c6338866f172512b65f08b990cea2ff2058c30b071e16d409c813712ca02c426e84890d36087a254d235082e10541c78213080e08641f683bb10320912251c43921e10b5e16b801084971b8434b40f384de03cc1254495808612e408c93be884706ec0d7901688433b7c0d48eee867b2ee40ad833c88374d849be43f58afa11ba060c15d07ed02fe05f80c115f109662838258853f1a2c33f41a3853e354c0d143f1805a4aea1ead03703763bf21e0c9770ca10d6602d83159e6613c2188c20b126d0be61df893484ff247c11dc73509c5015e10082f8805b00b41888774805b00b420c827f013e0c5413d8499092225dc02b848104764c6c3a186a506e100b613f8083062a0c4499793410b420d640128bd9179e2f445808bd3005a2ec21acc5b5131e0d6211dc23b1b4100b62d7802c84ff156c04141ff84fe07fa1dcc56f2751098e2b79338819b24cc81340b784c6033405b84a90d210e961c28b5e873708045854385840a2c2a1acc55b06090d162ad84f2867b2ee40af8b74866f16cc2ab85ce8667472c6f191c2863b0bbc20343099a1a07aa0c5c359031631fa182c5d310e6173216ad1cf0dae494a169c34512d10b2e242800b09610b262d6872f0a920cf2074c5b101d212b465b891307aa338a161c12903210ac60c08e9f100a0cda145c7150e2630320fec58103f909f60f6833305920ce20fec1fd057d094e206884304f90946161839a83fb0c2c13241db893e16d4464866309c106162ef85e882cb167c89f4115822a302433a8c40822b19c43378c0281f7076ca1a40f3918602f45b740d989460364339828a81b31ab464840a5963219c45b6403596421f945b5401791760a5c2b284b10ce615a2004c0fb002e07b41f1843501b203fc4b580f3014a00d4084845300a218742798f89001232ec1e1821c801300246aa8d611ab61b5c71b40d981f607b408a894901b2388208ac0fb0152005c07d80090cca0f8c74785d5052e094c08a8009143a282c3388a1e81f70c2c0fe80fb002e0c2c1658307030a10d416982b102ca07b41f183f103de00cc0ce8d211fe6175438193c482cb15ec98a87b503da32ec182816505aa0804128430587c60fc473842d595fe29dc583416595162e745108b0f02ca2f32158c2d30b0a28da0c2c2d305960c2c00b858503da0fc421a818503fa0e941d38077033a14bc51141fd88a226f40dc41858616005c2ea83cf002e0c3418582d3060e07b465d858501ce07f43e382b10d264b7c167869703090ac612882b107723302158c1c5035e35fa0fec30d06160c1c1f1831c830b001c0fe880711de4e240c242538f92452a054c109028602a20c2cbc10f062f6a054c3f507c6002433280a8802f0f8c21a825308a603dc12980090cca07b40f783f507c6039c00b803300f6) (ReplayFast.packedGroup 6 0x244c9458688827b00b406c81e103fa1d4426e8115004e0ba412f813d161e239405c92fc827b19c4350813d08021654582413d8b3a1eca06cc4dd022a009c18b802d027a094c0e080d917362f8c256822e838304f40fe87c109ba30040fe813d03821f0426e8027062e0c2c01682e9173616c446c80e7093e076c9e4425389ba2c320e0c1fd0f82137408a80270d42300206cc02709ba07f43e0802d1866097c228831705d20364649859b018608040e08252827b13740fe8b0d04020b845444115822a0c5c26e8bfc822b0c5c09e82e9022a2f84013825f0cea45044848841048a2c2a09ec317005a2e6208ac1fd0b3e04f48138751062e137408a415d82ba0af209ec317150e080418b8b0a822b2fcc5ff8b0b17fa22b45f54027862e0c2c5d481fd027a1f1c1858bab027a009c0fe87c106162eb2013c13d062e07f4185802d03c20d6c08a843107761a741ff8b2b15f2009c1678b2e87ff0c2c18b802d022a07f46568901250e3a7c1ff82cf180d0ffe1858317005a04542288ba1195a242c40b859d03fa030c10081f7038313cc0aa855b013e07021ddc3bb06bd0d6e016835b15f207f42cf830b005a08045469027180a22b4603435b86160d6c1ddc59d0b2a2cb21adc4310ce207f42cf802d03c20c2c3c28901250e43645d28afb204e264a09ec1fd1e4604f21a2d27124b21b3493d413d868a0c2c5d6830b062e00b41ff81150efa1a5c1dd813d00061cbc5d2413d86160c5c1a283bb07fe1df40168697022a1ca43a581f305260d6c4898ff9251649dc389871502790eee1dd855503f90d160fe875107760d14185820115f50ffe0fe830b07fe0a5c5d543ff89ba0c5c0fe802d08150eee2e981fc869716dc8944337866e433c0d78f2486772a045418a8b151222b452d4337838e06cc77643058402281c57c8a0113f225d450441b7862e0c1413283f7036e0c96279820113e906de18b830504ca16d4186849f02ca1b8c0db92fc84db09b43ff84ca860b160446785810f920b8410484f285af11f44c842678aaa0ffa122c40d24e908b62da855b2682099c18241fd822e00b420381fd048a00b4005822d062e0e742ba82130b2a103c3c2890910820eec4988218845b002c1168212857b0cec796422d845a0e7418b8116845b00b41168671080d08b6116802d080d08b616b842d05ae09142ca802d03c21e1412f89010ee20af40098325066e0d2c20985950f0a24244209145017214dc1168901250e0f241b5842724d608e2213c3c908261b1421b84570f5a132219bc2ab0d8a0c6a16bc1fd022d0786208840f15f105de3818176837306e42d683f703aa07842e185290f02109c19b82d70199109e0dc85ad0a52027c1fb83c903c211a450e88ef02b61a6c2e98451084e15043d345298b8606e42d683c703c20ec42e28aff0a521e045874529885216c429487310f3a2c1c489833705a24a2c5868d99160517160dc85ad03c21e042e181b90b5a027c0ea83c703c20ec423485c518022f341938d3b17dd17162e28bcb0a5216fc47745c59a66080c50845c38b5a027c1e48a0f04062bf20d1c3e9034517064568a3e8b7f213c9a045bb8f424d022d1c2030b450896112821b080916e65ac820f140516b604f80d181a227d41078b0081a3080c06845ab926e083c51a45a98b6a1eba2b2c6bd26f60f2a17acbd714260bd45cf443b805a1592211c77d010610ea0dcc09f037103ce46180f2819f408c067442188461082066c5570199005e3328016888300f471b402588820092231c12908c50a6636f8298847f18ec11f45a5a1da002a00ec02d00390aee17782ba89d31ef42744321a30a462c369918886370c6c01683208b47280c1028a3e8b4328241028a428ac7080c5af440584062d5a200cb0f06be2c321f2c2010ac610041f288b708090aa615485190a2e42ba2c9d0a30552146c8d042d992b61c6a151c13904c908f615182d90b2608f22cccefb1dfa1b34780459385b21b3436991c481e703cc6124591a6ba082c2bdc20113fd15a60de81b1201d07060f581c109e5036e0f280da8acb0ad437743c18782126229dc6470c76124a297c00b0f8e116a287c88f001514260c08c7c870b0e1463b43bf877e2f5a27fcf1d037641820c9c19309fe1b2477d81bb206913fe78081bb207511d6005847522d61dd2049c093269d13ee49c853b09f601ca110c00b0371021e11085a1037100061c585091132000404344efa09606ec78743b387662862276c69b043a10ac82544e389c646421d3c3cf02ea1a6c2be83a7003e412a271cf83023e479a1dbca21142e287c0e58a1285f30be41db44dda2d6002a259c0bf16ca02f460d40db81b613ca258c18102fe2f12254c5ed20150306273851f02c2101200fc01f096613fc0b0853e803f007c060840089474014805900f201214d47da444384022d6a21ec205140d10e636c926c883b1994645407d80fa19041d0843d22b90fd694583f4871f0c1c20a8d6910ae184c1c74083810606e21ffc7c30b850fde3e482e082b7056c5dc43e38b020f8a1f2c5630e6210121f1c213072f002c13240b1816213ca1c3c261070d0e3e68c846485ab000c16a86cb0d9246ba1c3c045070d0c0e10087150e2e2dda16ed013035e3b6a053c1af1db1011602287bb014d07ce2f1865a819f154488240b182ea0702053c30b086a)) (q (ReplayFast.packedGroup 6 0x18e42cf803f221e220413184c480e301a40388ef0816f00e40348ef1007e440c87e80b722160acc282858e816f032c882803f289e02dc3a0832304ce4e1a05bc0cb220a185405b40cb807e19240348498817723b423d40a3811e04543f840758196480a034c03f220601a424591050ebe442c3ac910d0eca43ec01c90fd0176420c051901b06c206e403a80fb2796143c34d40a3835a0962034d0fd0072001401f910321fe123c051934d11124b6c034910b0eaa181c886910f0266441a034d0ff007e123c0518039000a01a4884934d1116202487e8615019e43ec0dc81110d8a1b2498d910f220e17ac3c54111800a0e2c27a84b9023222f2067c615007e440c3ae910d221e1c0ca27871f0f8602da034d0ff007e123c05190fd007200148818857220e01a488587630eaa181c87d910d10f621949a1905d21c501a601f8069091d028e01f91030c5e18ac319910d2212438c43290fb0ec6442c034d469221d016628381ad0aa500e6034803f220615242a085150072028c03180050a7e027c132811d1ea6020c2314039807e440c28a811100720164841851921fe122c77880cf21f61d8c885938706461d0202cc637007e440c02c8ef103aa43ec2e9876322161d043e1931a8073044401f91030a9244349d585170eba1d5484190ff21f6442c0e8848b0c720e0c80d8ef1000a438c01c812300be02243f8880909ea1b1498d4111807e440c2a480d9a65e13ca051c03f220615242a0853f1de200fc881854900e243fc87e8005007a028c88693ab0eba420c87d910f1ec6438c091805f011209943f8800b0272202426b84d509ea1b1426740a3807e01a4778851500b2033c0f44069807e440c2a48541220a1d648868a81007e440c05190830a3243fc32191050a2a1d7c887876522164ecc87d9301101a44241ba83c521c6188409f8069220e51b42ff86c70df9028e882803f2206036432190ff00e23bc40dc80a281b31454882803f22061d7c3b2910b262e43ea067d0fd00b2420c02e807121fe18e40d3803f220600f406780052216048ca1340cf8e064c049c386152636091c1e285770e41016606790fd007a00140d3803f2206016409180890fde1fc496d8809056613d49cb910a80b3051c02c805f21c60e8c0d240cf80e243fc87e803d000a18e404281a7007e440c0f58123262e0e0c88590e30566017ca1240cb920613d205bc22125c10286091826480e311cc042803f0921016e01e860321ce13cc3f784ab019500fe08880a1092600140888ef1016e0284882803f019e15542ad84d721fa3f040ef84ab09e606ec0d7901b210601c47be403f82223bc406c80050142441401f8fc1021a016c2c590ff21fa180c01e813d09ea227c3fb9467210606bc044413d9de2028488290e30c4e225201fc1111de2036405b855b0142441411790e3027a43fca3381c121fa420c01e81db095600fa117c1111de2017c05091050c4e001487e8603007a192c25a88d0827b04440508d6282331a4c7a941118142441424490ff0c4a02dc2aa806321fa156c00286931ea612e47ad887b268604f40a2811081b3028488280d9091243fc31290fd016e155403190fb0ab600143498f53008603ac1bd80cf0ec24fa206cd0fb016e156c06c80051de23f0408681391cd103660508ef10926028488280b70ab6001426b90fd0aa2442406c803d0c4200fa05bd0fd016e43fc2448ef1007a028488280050232233446892db075a4d24255822f034e1e4a117c4891de2076c84185270ab9076e0d784f28383188426b91088233046405b90ff0142441487e8603000a135c2a88a052211046605b90ff09123bc40028fc1021a0a8a05bd0fd000a02842398493016e018c08c8f5300961a4c094808326e104660509105097204640a2813d8aa2000208cc0a1220a3d6c43d93430c4a0446871806d240502de05084730926441487e800502323f0408880ff016e15442c541118222099205bc0a108e6124c28a90fd000a441408c8fc100ce4d1c7a9804b08c2222c404855901fe0254005858b09e21b1436984ab221e441c12587cb0f520a7405b843b0b7a1e8c27d8199074e039420141198ab2145405091050c4a1a4c7a98f5b10f64d0c9a640a18142123477840a18142001206cc4ab038a13ca065d2db1edd02860658f530232121c87f90fd0972028406c86510c3e127448184f081b3032c7a9811921fa12e401e85fd1ede045443f40cb890e43fc06c855b014243f4091813d035e07140dd908321f6406c1c1868321c63f043198359096e441c30980ca827b00f4030808909e61fc42558115901213c206cc48721fe43f401e8061010a048c132813901b2045447a40a1890e43fc87e81230141045631586332212051487140a18d8a110408a91070c56028208ac6c509ea240c24e40d99de204e409d81bb035e406c3419082805b083c5004027805a04f40fe81c10f82009c1178af8804f00b406c81fd0382078499a869d0f82137418b813d095a045401382e903b62c0c117c20105c213ca0edc25f116a4504484802f1082451412284af160e102458241c1827a036408a80270382076c1178be512622c3a117c40f0f6618042ce8b0283b720f44209287121245049358be4838300b409e80d9022a009c5c98b9d03c2180209ec0d9022a009c0fe802d0ea204f457c8b9d24d6) (q (ReplayFast.packedGroup 6 0x1eda066ca150b361044337835f0d3a285420885d712024a1c40d8293019a1cbc50c40cd840213cc149872904ca155c066817d07ae039c47b40cd84ca080406684f28567292c50380c3145505ee2bb817a855f164427942a9804e116a151c06d0a7105be2aa855b012213cc8aa808902de0aa415782a314d10abe157820515910abe2799155011208144568ad085530244565416f8ab61554048816f15950a2e217825882df156c27987c30dba156c27991550a7a44ec0448515012205bc5648ae5156629a42128d4e82df145404884f905460a2c5588ad102de1b6a145c1cb05150a8e28a809114e2072c532428b87c22ae2133ccab022d007e2be855d0a86007a12cc0270c3a04ea127c6e50f720a6412792c084a7005c34b8002849706dc6d242458b76375c167423b8552164a119cf070376410a118c231038a06f476842319df206ec818422f804e04ea116c05f1f45089601d808a8443005c01ac2030069086e1008034842b0f747b041fd8b4616e20efc4ff0d96064a0edc7b908f10756218839e838304a47f241ad89ae124a0c4c20b088504ce90e84bb2425009e099820b004e2c04100813383fa04cc2ad818883232f445e98b01094a2ec20c4c0270a8d04ce0fe932f026505c65808bb117a62e445e7823317a104fe1028b70827b0814586413389e604cc2ad81fc826707f42798027013e174c24c86f1045a0c6a052c0051c320124788406980d2248201ac03515f219cc05240a7814e06ec0d48ee8814f029c8084127a6ba15ea090c20104162d6208fc1bd037e06a485b411b804e1c0208ac56b0ada4d7c29841138402086200fc69b003e05d4836409188be13cc2cf80910b6a096c19d410f8b3e04e409d80770c3a16d424f81ed1b8503e6279839d01f202243a8891a81f308541ce85b515c6246c1ce802701f22ee43808ac304b62bcc53781039b5e3bd207cca6f15c60584279839d1236096c5798a6f2566242c40b859d0822167c0fb80b925f5033e36b8438812f256c16c8aa2811302244c68ad28113025c04440b5861a1f241b94089955e05c425f85b514e613cc26e87d115ee1f242ce8af509e612fc2cf8ae70e264bec05c80d70111025e27984bf02060b244f94089855e2a7a038c1250dae110202cc62b0da201d2020c17509d900e6118841f0a36145c85f402980520be41e8811b024e04847bc8693021d00a607f81150b0200e4044802900e201043a580b51bae1b941704041811203fc01480710b02045417480410f7a32a4810813d035900a62c082e90052128402c4029811200e42c0874b01f2025c04e80290cf5025e4bd874a8113160401c811505c216ec45c88f68073160408a80ff05d200e404483790266025c0d28f35265e36b2044c0390b02045407f80cf20ee4cbc9bf85f526b6049c07f88e70476413a01cc58101fe04540448039026606e404e80a10916047c0899312823f06e408a8ffa811303fc2c083fd11ce033c11d808905d222940dc84e3027e047c7a685191f22122c3b28fa8827f432428c922b09161d9492340cf8726033c038408981fe16041fe88e7022a0224089823b247d022607f858107fa239c11d81151fee48fc01c811f1f4900e607f808919520e4c01c40898b020454997403981fe0224473811505e64d6c028823b027e049490890c9247e00e4832413f822a3bb47928edd1e2a00e6283803881130ff42c04039822a03fc01c808917861ae40c4882b11cd04f64d7848b1275048609081271e1104665e8871317b1043e0878fde809b0a2c5dc400d801a049c08781210b02045476484710372122c08c400d8b02045499792eb01fe0034179935b1952064407082ff07920e3a006c5810b6a045483b82e10f82173c026812702360ba407f84c3038206e409e92b9082639d41f3800d0e1a4dfa09ec69b0856243a026c2e901fe04542c0813d027e049c08d81ad0372013422d87c1038316fc7ca8f4b0e9623bc28d8f9a835b0ba4261413f80a24cbc9ad413d824e043c0908ec9027a06e408cc58105d2116c3e387c1021e045408c413d8b020fdc093810f022a03fc09981b9009a0d94245878120ee3f7c7f68fd91fd23eec15b860d0a3219e2099c127021e048476441199ff633ac7cf41158ab61602088cec7082a0fa4272403f807e158a068c5e70d56120a02cc0ff00b2066c17640cf8f7a1e52065c0ff01a100b6112802d080902de07f82030b7102862da872327163e2a044cbd105e22e8a038c0ff12860bd2034c7350e5e31c202cc05905f60bf45c8405985ee2f5a01fc21b161500e65e882fd17d5002e01c80691de200fc88181c7001500e60348ef1007e017402f908321c600e47b190fa807301a4778805f21c6018487f864700ba420c01f91030ec61d7488591c12219002e87e800b0956032c882803f220602dc8868755221618540348ef1007a001401c80ff01121fc440484f70d8a0f0201cc07104ca01a40918ef0801701c40348ef109e6001405080691de243f40028111210600f4038803f220602dc886875522161d7487d803901fe002c04487f3116601647e6901a80e300fc88180b7221a1d54885875d21f601c487f90fd000a033c2798111022a0d84a15869a822b00fc03481e4822301a4778803d007e440c05b910d0eba43ec01c81d12036141c0918553264e0222067c0cb220a) (ReplayFast.packedGroup 6 0x6e429885330e82073c904836f085507f6133827903ca021c109834d0372027c04e80c3091614c42998741039e0654195836f06c60adc1a081fc86c71b9416741fd83fa16ac82b8507245d0cae1358d5685eb13dc976810084d711f413383a304d6342c0dc849084d709e4133834d0a62084c195839705ea09ac33d849085eb09e4133834d0a620bd404387410c6e0e8c1cf87490e1612440dc836f06da10641b143a384ce09e41a68533039e12421cfc267032a0d3474a439d875246b21cbc26704260bd404380cf0726030e13380c287271bac06041658fce02b409c4119823204f41028680827f04fc639401382ca004a0edc1db00250b5e16b801282df05bc009420d841a004a1c7c5bf00250346068801287170fdc00940b5816a004a050c0a100250dee2dd801286f316a4009410f821e004a1b9d2f300250b46168801286e34f24009436989d2004a1b3c75100250d7e9b4801286b73e2c0094359882e004a161c2c300250d5620d8012805f00bc00943538772004a1a6d0770025098e131801286971bcc00943418f02004a170c2e100250b3e1678012867725ec0094333931e004a12dc25b00250c9e35d8012845708ac0094323888e004a18ec76d00250c6e22a8012862f20e40094313a5d6004a187c5cf00250c3643c801286171bfc0094309a252004a180c36900250bfe89d80128337066c00942fd9106004a17dcf2300250be63e8801285ef131c00942f5a04e004a178d2f500250a5e14b801285db14b400942e7a03e004a172d0f900250b8e88d801285b323dc00942d388e2004a165d34100250afe9bc801285774bf4009428ba5be004a13cc5b3002509de2e3801284cf155c00942658aaa004a12fc5b5002509762ad801284b31f0c00942538f7a004a127c5b7002509163e4801284731f1c00942198f82004a109c5d3002507d62e8801283cb1734009418d8b96004a0b6c5c90025033e2cf801280b7016c07c40a383ce06e40f2409788ea09a202ec333019e253c924405b8026016c27981f5265e0634249405b802613cc02d8487265d016e00984f305a2024401381f5027604e405180f7012e3bec6fa9195234e043c852805d00b5028e00984f305a2009c279816d03ea04e424984d7012204ec07b80970b3212ac07f80a284234cbc00941f589e603640cbc4890026167c97d8129119105b600984f30b3e4d040b6818d804e04e407b801309e6167c7918487227e1bfc309824f0c69036606c801282db004c27985b5091a44a20b5c02702d60b8a04bc6c509e6035c04b4161802613cc1a582d10b4a0cea093c1270599045e02880e482270ecc12940c3848a004a044c69b033e28d428e90b881074df400940498092369a00fc1a920bd004e10c820108be007c2c08265004e0e5c08b8ead0432045c2c0826501060e5c04480450226121424d85010ee2104421184291a660c9c480830f0186004a089c3ed022e02242c08265008a0c04044811707c60c9c10c801f073a21a44808771081a160413284291a66004c11c80c384ba044a044c2190186020c2038581072e0afc12f830107da022410940c38b020e5c08b82bf04ca020c00f839d004e0f1c18e840707da084c06187150ce235da089c02701ee1b04527410588260dc2081c433250a237a061c58104ca009c22d83970426007c1ce80c30f96101c21b845308260fb41da82bb0602011415f40c3803e16041328027072e3aa41f840c184d2504a049c43705a5007e133801e811310443b881f4803f007c1f18219018602242af83532202244c9458ef50a89022610c8201003e0f8c04980890a7e040c2694093812603042c0810504c9024e00f82190402045c060841307c616041328027068202441e492b907ce044c480846f0e1e0db40b6809282274a1c45482930a96147c6588502820b0cac04940c1803e0f8c10c83e501820414041830f093634cc28041058b02099427984450bc9030610c801f07c6041408992b312024a1c0b080c10a49044e00f83e3043216041cb84e70ac244041fa8912820b09bc2bc83e30b3a16041328027020a139c2b091011226204c945846b195a09e413b8131001504162ce84110ee21c54959890712162434418881708d604142c68870820b0f641a64093804e024c42d80f104b1030e2558219020a007c1f182190b3a044c485881712024a1c061846b02aa063406085610936206429240c1a2020302061c0c3061e440424d418d822e104c25582190b020994013820109e60f2495c83e7061221140eb8139027602b47194113895608641f18ef52282119c10c810581060b9200fc58104ca009c08b870104ce16041cb811704ca011415f842d022608641f6801f031a065c165856701860b942c08397078e041428684a50a41065e10084f3078e04140cb82110eb614420cbc75b0a2504162c0810504c906362168581072e0c4c187821106a5007e2c08397032e007c08b84330b0209940228027078e024c22983df051603c412c818d06a9096639682588517009c09b866d06a9065e2c0826505ce0b640ba88af032e03c414542d98b020d9c1324113810616041328445022613ca047c4f511c2023a164c6af0d662762125c1b11e1100b60168a14819b033451082650f820b82066c411142a166c13280cd143a1f24172824b0792174c2ab8a19146a)))) (q (q (ReplayFast.packedGroup 6 0xf7424183690066023c655854d01a21be4326813d027e23bc0448029232504fe129808702f5024e0cf869b008210ac04990b8811f0344172826503be089412988e907ba0f9c1a586b51956023c127819b00660f441a982f106aa1384970848700320dac0fd86f881a3094c1728027132e0bb2049c3eb1505023e129808f004e44aa047c03303fa094c127808f0c9e03440198092827b094c0174093836e024a047c2530e8901cea228174809f1844574823680670e2c02780cb0065013e027838b11ce009c1618073078a0832039c04f0716239c12e82e50b4a04fc0398b8116fe2d3c32a8b5a80e708145ec818b18fe1a9c77a403384ba0b2c12e81cb013e009c2ee82c3041a0f14073834d0fce0594172838b019e059c0c380d3092201ec01986a50aca05f403981a7120101ce04781cb041a0974067802705860f140b3818708321f9c069838b05ca027c0b2826b0b1217742d281d100e6100c387897d0279023e0e5802704ba0b0c10683c5009e059c1d885dd01ce0b9404f838b0316023c38783db02fa126432481a711e21da20d3c81b0b5e07fa047c38b0396009c161820d078a013c12e82e5031616945ec809f02ca1f9c067816704d616242ee874b0172039c0d386c5030e023c4ae81f712262074149834318c907de2088813251607dc65681550839023e798808f24a909ae0678573078a014c071843f069d083601387e701720e2c02780250321072e1c5826b039610f45ec41cb84da083410281cb140508361c5820d0b4109b61c5826d041a290a136c38b0b8227fa135c25905c1074e14081d282b709140ad41d383a6282a124c24926ad013e12e894b04ba084c027847306c6123a119c26b079508c653a8234844b07cc1a587ec83bf094c3ca41d58472084a0bfc18102fe31b2075c4f3037a03aa06ac35301a903362a0854909e629440668a02812f184c1228096839b0c0c1008b3d0e262d1204bc0970ca1070617a82248327097c26d415b836e1be2098c1d51441044612282fa81ab04a41ad40a7804e09740538057091a0354088829707a6153419086d50dae478a088c0270d3610ac08886d30daa46b2088c027237e1b5c92240d580ae1234244825d004e05bc06a86fb04b2091434d83d30a9a0c4401380ff231e475c8f291f323ba2b3429a81c11f0103560b78bb9077a14f412e826500ae02140b780d5052e056c34d8095014e04441e7813117c205d419e832b096e4142098c0450866033c2648f5506e249fc4a3861d05f209b42c28583065e23ea088c02701fe475c8f282ad096e44745f08f55026103562a6838501aa165c1d240d597720e140af820b18fa14240e6880f0fd1015e12e8175045e02e406a826500ae2ee45858beb094a2fca02bc057004e04e412e80d500b6029c132811107520f4c118411180ae08bc0138139015a097406a805b014e09940ef86d70da604440c985f707aa0e9c009832301c5077e14b80270272097406a805b014e077c26b8493074e0d9c19184ac80af097406a805b014e0ed402b83170466087476a4233804e04e436b819304663c1410c83a6862f009c1e9854d044a1b5c77c4057867a015c34d815b1db508ce0138ed11df63bf4369833c84631b5c1184225873e3c2202bc29700ad04460d781bb2009019601d80651052089206ac16f004e04e406a86c5014e099412e80ff0222110418b83730a9a06bc1198c4521650c5e11783d3079e0a5c122843306a60c5c1b881b503761a6c21590508223009c09c822f07520a5c122869b0df60d4c0888371085608740da906287530f4c2a682f5188a06bc85a42f58376071482240d58d8a029c01380ff045e05bc06a8297048a1a6c37d83531abe04441b881b508563c7c78984b705ea25c476742ad896e0bd206ac25d02ea11d406a816f0d360c4427781bd1db5035612e83d2814f09740ba816f075a08bc1dc83a9077611d41d6800704ba009c09c80d5014e02b41e68ddf00ee00cc1c8814f07ae05b43e682770c520ab42c343d79e5e06ec83c43a987760eb4132825d004e0ea409c80a705ee043c056819f129a038a1ddc3ad004e0eec12283530df604e408880ad06e2038a1ddc3ad04ba0f4c06a43b9875a099412e85f7014d0ed612e817482df09740b743ad88ea12341da84890d3610ac1d643b58d3604a4215802701fe49348e3926924323f547d643ad804e49348e3923324d214d47fe43a9852e1a6c12e805b045e0ea421581bb035e41d486b80511e6d0ea614b869b1e56056c10c802702723bfc78d86d90da23c9c79483a781ee380a0b7c16f00b50e360368074803f1a5c2798175003e029c1d39011037e0cf44b890cd091a13ac868838d0db2009c85543a789e606a40d881b3209241ac246906f20f2221c34d903920ea1b640ad401f803e43120f3c25d03cd03ae27981b1039207148068ecd0912123480590090ad20e9c31283a9004e401425186d90d2603ac79c43a9a016275c79c84a91d0d0e9e0d89006874729ac0bf8b4e83af075c291814f25010e7e0de8ed4872f06ec0d48eea86df1b3436c919886db465c36892148657056c19e9062859b06f482d427987ba068a0fec5910599073e1c580c3009e11cc133848e8187013c239826704f20d341a0884b0a6500d601a88ba809f07f406181cf009e0caa0e7c48b04ce09e40f28087069a) (q (ReplayFast.packedGroup 6 0xc7a03dd0bd04ba432c09a90b1004e180c091812f09561c22009c659002501e603c90a90d9a42b203cc6d10db2434a037cbd90242017c0ae818880bf2d6c1588b6280a307841ab8bd880770dbc1b640318722067a010c1ed02121874054401d82ea10ac10e8edb207a418c814902f00be071c0e281af024a00ec83680412026076483e863113c651b2004c00901ea007420a801b089223f406982b505e60ca40138219048a001c279825f04b60084076869b1f9a225c98d83ef02361b0c063823d00d205fc06840218036112400480f5003a034c15a82f30652086400384f3004205d40a5811b00a200c41c7874b04fe0cda018c02700624a0c07a801d01fe13cc0b684d1075609940378073830208041d1406f8e9609fc09e4051848a097c12d800702ea046c224821909e60a24037809700e6126423e812d04fe33940d78d90804310540a980db020a15fca0880a680131054179801b048a001c279825f04b602b406e802119524cec02880530f1e24f4026826908ca002403d93a507e6186404e401b80f2006c1ef83e708b2009c0708a53195101e6154845b01c20c1c654401b85e6001c0568079082610540da8deb01c6006c03f802f033901fe12f825b0d36001c04184f280f30bcc00380ad00f20384071831f004e01fc22c409d820a020e0e6839705b901fe0038433270a1084279407985e6294c65480f5056a034c013845908660fa419180830ada084c00384f304be096c1e7807909ae04b44c0807f02a60d7410a80c1005e0e6c13f834480ff149c0cf4079804e020c2b6821326c2124c14c83a705420a4430b815902a61d3c19340098012098420a807880f7002412a8079848601e2037c25f25c61a64249404d853206b201ac35306b50096070831b1951005e0ed822b0d29004e30c81768023004c3fa82ba801b097404f849904ba027c01381650272003405180110d4a01ec24840118022009401387e70172001c0c8401184ba098c1a68213000e00cc3d8830c801b059c003800d032a08ca006c25d0426098c019800d263651a431c8192801b003412e816700220f1401387e7013e04e4341800700660b8c06780c101de322c2488617020d004601381670fce001c1e5866d06fa00940b8400d810e0c72003c25d018600cc008809f03720034026821306820754225844f04220b2c2b88007002e0c1c34b80e11a0619ec13e874b023a00d403f8f7f0eba000a00bc0110066084404f80070596162406188ef03aa0d04026800d05d2005c5f087a704062ccc5c48b8b085a081a00bc4eb04062db45b78b6501d22caa003c2cb0ae608440068213089e112c0ea83410186004404f81b9000e012c1798d8f014202bc16c848b0c7e0272003c211001a084c22781d5068200440dc801705b20b4c24580072625005e16585730ae20034109844f089600440dc80171a060b1405e83fa802f0d040088033002e123c006801100de0b2c061809f037207540198341002e084c225844f0ae603f4059847f013b4c4c19f809c817b19ec0a4814d03cd001e019800d017a1a5c31e80110186027c05f8435058e1d2c3a38331006a001a05fc0c300660d4205ec0c300660c1c1a8404d8682097c18780c30022027c7458a18802f122c701835e801b030c008809f037200cc22d823911de003402680bd11be10545058a1d0422285434b80e1002e02fc03f91b505de1e9205ec04d0066004404f800d143a030c0dc845b11de086411c874b0766084450a80bd017e46e40669263018a11b40018dad0cde24741fc8a38819b1b3c365925d0726000a05fc21101990136008809f001a06e473a80c308b623bc10c8239009902f610c874b017d013650f89f514421d6c507400d84220034026409da6260b7c7b8400d8186004404f81b908b623bc10c8dad01c2105446f874b001a247411d848b230d0136008809d009901fe01a8fa080ab105413c8452809b004406181b908b60864026807f017a1d2c0068054817b00440dc845b047200cc380869b1ef64f0c68c810280ff030c008809f0372116c4778219047200cc03f841508da237c1c987a90e960ae203fc0bd01e612cc0f0832d071205540be81e6809b0044061809f0372116c10c81f3009a003402a8249082a182c4a240559eea3dcc3ae8f6c809b030c00881b908b608640f985df08660ce408182711a063afa008c4990922030c0198341002207cc1e040118c7200cca0980c3009a07a403f81eb028e0694109817b089e01340f4807f059615cc2b8821103d6051c0ea803306921a6c877817900aa061c00882a702ce00cc110821e830f0944990417b818601340f4807f042207ac0a3816711de0754019817b11be0d240818415049a08fc26180cd03a505ee06181a4809b0bf413182130c72030c01983c9078e1144440940906e2013426b8e030bba22340bd404d85fa0754061803304fe0b54026417b817e038426140c3806605ec061833a82f7099c0e78d9e82cf009c161413f8296014415d41138a9e08045b840bf8472091417e8112817b0acc09f80bf017a2db209fc2b3017e308a09eceed0006425c032818e81a33bb40dd90148127038c6f59310811f00cc3ba4089806607f2014c033011e32ac014834b079900a635a8033011e32ac2a680d104a6093c0cd848300520c64173813d012500a6129824f0cd2) (ReplayFast.packedGroup 6 0x3c021800d04ca00c4246802b004e011c09d805d1abd011e24683831dee01b43198f11004e0014052822f02de04e43418ed5008e222490140478c224b6c98189cf274d010e0b78265001a124c01a928104ee051c0cf8049007b096c1e18037843a10ac34d9062805707bc0f6842f199500060078085009e010c000802b0926009c042813900ee04ec0068383006e014c7a48d5f02860d3c2249084806f0214013813b02721a0c02d863300c203fc70c88f880570004021804f008e003c0308085004e03fc85281bb2016335c14880051c32019402b90c50a762202000c21319ae010c0278047001e01840068059000200ac1e8837500c642ec84e803d006d018e00683d106ea0f4c1c8917f00c600de03080ff006d018e70c803d1c5e01761a7880280b706ec815405781fe022c3f79303004e429485d909d00ca070c046822d218a12ac13793e1218d00ae042802b05ee009c09c810f003500ae042802701fe429485d909d007a08b404581bb02821fbc8058857260600ac02b4001808e013c66b838300010166042822e809f010c0e28047216a0214013813902761a0c17a4047835e010e0b78213001a016c2798085092e1b94185403793c6507a015c33506c20d7400282350c22183c907400f801e3c5c013800d027204ec015816f02c2016a015c1af037642fc3419054801f00dc8ed802b006a05bc13b8265001e42fc0d490550092096c10c80471f9a48ac914804304fd01260068774808f00d4015816f001e42fc0d49055006e476c13b826504b608647e6874b2452010e08d842a801f00dc8ed8035005609941a3800f24560e6433b82190e95003e015803502de41549038047006e476c2469223004e4674311875324521174002822300861b3c36a9227001e489201bc02b02de09940de81b120aa0d1c85f402b891e01240159221240e013c82a8507008e012404d8095006a009c8ce8e4f001a4c841b2863b0d5201144408005244a09d401b404f8092488404a804f10ca4c841b2922b008a03ec3aa9228809f00ac024d1db006a0164a34804f0092489a02cd1db24421d8c914404fa4421d043ae922a809300d4013919d001a143c12c878900b6489436583be8057481c910804920aa00ac28292291f9a143c07d402b809e00142478035240e009c015919c8093013c002848f006a481c9108027233a141c015c04904e609d47c792250252215c375816b00562e8a027c48f240e4884006829111fe4152025c02702721a3416c40438c0a08c201bc04f066a0f4a01ac213001a009c246826500d200d401b91b12492484c31280431fe204a4622816f25023e7483381bd03e247a402c917f00da2c14285925708ba01f2021c035001a009c0738137022e00dc9099067008e039c24692490c0601a4132816f037a47a4021882710f606849d3925702be117469180628087019c31287d6806f122406a8095004e042401a806904ca123404d800d06a605bc09b92810516311401b8043242e3eac83984b900e1010e0068027026e31140a68353051603fc31280430096466c82986d9037a476402c838d22ed01660a7800d072a067a025c0271fce12e40389040808700340138137188a3e347bb8f470c06011c0de8f8500863d9c01882408087032446682231ec900d6034848d004e03fc000806b006a04a40b7804300ba189403a8f8d1eee180c02c8fb3028a3dac26688cb252e4d0c025946c80eb01741a9828b006e009c03f919b035206c403a91d900f61bb4898407f8c4a01ac07f84b9062901761a9828b006e009c90b91c31f5606a40d8907323ee01ec4559164806f009c07f86fb00ba2f8403f84b9006e485a03fcf8d096e3ec203ad05320e63f9c7a3404382de01ac01391b12492484c7ce80750c0606a4021906700fe3dbc442882f1d6a00141ae807b014d01fe31284bd24a201ec03ec00527323ad203dc61b10f900d6244803480eb06c48f4406989121234013922d2346482c9188fe71f2604a47f5806903f20002034c489091a48c401391a3241648b47f38f9302523fac10b917902de1b64132800d022e075c94083a120b248dc0de91df072a01f4164806880e307c4581404b830611ea01bc4c917c204cc56684bd24a1005e090871305d5004e00380908003432c17d821304ba099485e8037091a122486a90c10026000425b84b921b63d3c0258017216214d43498fbc802f009c14a812b01be129c1ad4013a182189412f86c50da61b6436690db2162437c971837f004e4ca484c90a103ba0a8c50c83750e6a438431e874d0e96004c3f687970f56005a01bd0bd04ba13cc7778037090e435403886d30db21b3486d90b121be009c26b8fbd021a285425c8f4f052a0382038c6031dde12547a7807b084100de77790c1092600dc03890b1004e01d47de84df021a1b9c50e407189263bbc8608061217a01c4092805921b6215c86f4075806e01841c090a10c66048c03a40378d8a01fc8588027006e436c1098487091a42f48608eef096e182401e8a150156043485083811f7900de12f8037031a15bc04382990d2e05a40c98295051e0e042458f4f2132428485e80991ddd00de309825f090e123426090bd25c63bbc1d58695052a0a3c7a78037213101fe36286d70da2436c0ab90de80f7084c7778d931b2a097403d90a10a76020417d81751f0e))) (q (ReplayFast.packedGroup 6 0x2c0008a1304be000412d82d1002628644fa8a1f142e10440ae4005861a000e0018005016a023a002c0010006001418d8088800b000401980030d7200140ad81fc800b00240658033001213cc00080330082001432480030336099409888e68013000c693824500061ae40db86f70082003c004400580023a02001c00300660bec12287748007003400186b5011e06dc12284150082004431a8487000a231c000802500a60282002c0010022010400282ff001a023c0db824500061ad431a826511de0a04012810b1d15004600284930002000c26b82ff00820994477808f048a06dc35a8005021600047454003800200cc0028011059e0d7c16c8019004605cc001401180020044014803305fe0994477935d076d0046122815b0626121c1aa400f8d6219340ad400d811e044400282ff011e000418980e1006613cc0db8cab04ca23bc261830480170004105820f13c1002612f8e3b0c26091c24392e2800b0004019828300120014244825f0e46000401982ae801300040198283000a122412f87d9048a07d2002c313000200cc004848106ee0aec0024009800200cc14182d2800b0004157400389b2036a000c003000200bc16786e505ad000e0008029001a0014279820b00060914090820100bd000e12f8001057e00a4006800509e6009c01a81390276006c5ec806f0822017c5ac4001800a000401a80270276000c09c40018012010c000400984ca00bc23e82cf071e0dec1a6826309223efc1bc80f7013606649dc4001804e000401a8139000a04ec001c01b00910006024800d000a009c4af82390002067c7be819d029a0dd408d8433008a07b4001869704d203141f8828704ae504c02580090252097c08d869b001a00142798027001e10ac10e803d00760e747a28fe720e1002634d800d000a13cc013801c800708e412f800d0002067c08d869b004e257c0ce81ed08660dd40a685f7000a13cc05381e50ae2000c09d84910162024ca33844d07f60a1400e4003801a067c08d80a704c61a6c022802712be3df400284f300060734007821d20ea418c36990708007122c7018192800308e4006800509e60004004800302ea029c1a6800b079e4dec217827b0436007a005c69b02ea13cc08f81cd01d6412a001c00d000a13cc08d800f0e960034002800b0022000a005c00d000a01cc2794003804e000c85786d7219100260008239000a1a5c134879701820e1c75f8747018a012c09480090236003400284f3001e003400284f3004e09fc25880792191002620a800d004e068c02a8d53079e169c1d7400184720014013813900160004026809700110006006800509e6005408d874b0022000200ac005001a05d405380da802313cc10081e28003009c09c82d50006063c26b86d70001002e0068005073613ca004c027027203c409d800d000a13cc4af823d0d2e03b414d829d01a6002c3a1800906d5002e0ba8082800b097c013895f001a033c010830905f24bec0b780d70c3a065c002847f227e00ac160829f0f5a002c09f814f02a20054008809c802b009c12f800b0612065c17c816f12be033c97d861d029e001489f80d708fe008401582c10f5a0a7c1688051002e04840c482eb072e0af2005c00508fe033c12f8309227e009c4af802125f6187401582c1032e04e426b848701ee05bc16884ab06b20a9400a802701fe003c12b800b006233340528e77045a3732018cde50da23a82005c015004e03fc6f6800b0b32089c6df402b8ef213f41ac400584be0c240cb849f000a064a007cbff17d60ac45f94005819e44fc42b8492800300ac247802b006205f4007806b006e00040238f19036206a490691e120b60a44002803903062194295917a800b0014006802708ee222496d9303020212ac0ba8335046e09bc18f828c808f00c40d98036806300ac1a680370002015c0188ee51d2a430c02381bf201601641488005009e4274432803902250166015848e806300ac0078f6300b245ec023805b0061016601b81bf00b100c631982a306ea00c202dc34d042600341808fbf022a0f4410c82b7091d0166000802700b204e409d86831da90166006802700b2051c08b9395085d0166007802b1ec640ac0368633240622444698027206a011c1a6821305460b6c4058375055641849dc8fbf0061015e01580370002016402d8f0923c2015c7d3405b805600dc000805b1e32015c166405b839200da02cd0b50392430a02bc09b001a0392027c00f00da18cc02b847b1122234c01b804f0a9e1cf411490ba809f015c00780370056153c036863308f6222496d804f03564842027c06d00b20dd40274059801a0f441a082b680af152401b404f8c6602ea023c02b00830c4c04740378056003406c402b82de000401580371dca011c0208265001a06a476a8175023606040c440478762092c0b7404182de3c2413280410e9609fc79040419dca06a476a82f11f9a3c7c1788027027604e400b821906ce006a01bc02b006a00dc020804384320122020c16f04ca1d2c13f84b1219100de01a82770056009c01b83b10092096c3808433048a011442983f1014e061475f403780920034013870102ea009c01a870104ee096c0b7800d007a0102018c00d033d00ae006802b006209941a3816f033e009c024852f0e0200da018c02702de058c0e0402b8002) (q (ReplayFast.packedGroup 2 0x3400d825d04220b8400481190a8248f400a923a8007002c001800700310016199800480030004016401b8002049a004c0b70011000e00180f880330024001803e802f0004473401580061ea2008c4eb0011003e1018008801b083c004400b8412002600080090016001c192400b80021c1a004c21104ba) (ReplayFast.packedGroup 1 0x58003001e00140098017001a006c12e82110002004418e808716c219bc0044005800a0b4400384f28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37631 : (runProg 6 (evenMask 217) (s37631,get4 s37631 0) p37631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h98 h100 h103 h104 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7169 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z4759 u78 78),(R Z7729 u64 64),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5417 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3637,Z7307,(R u65 Z130 65)⟩,⟨Z1124,(R (R (R Z4945 u20 20) u84 84) u106 106),Z1124,Z1124⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5746,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2772,(R (R Z6626 u64 64) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z354,Z3873,(R Z7504 u104 104),Z354⟩,⟨(R Z1224 u20 20),(R (R (R Z5077 u20 20) u78 78) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2138,(R Z6064 u98 98),Z2138,Z2138⟩,⟨Z2916,Z6825,Z2916,Z2916⟩⟩,⟨⟨(R u15 Z519 15),(R Z4176 u78 78),Z7624,(R u15 Z519 15)⟩,⟨Z1377,(R Z5182 u78 78),Z1377,Z1377⟩,⟨(R u109 Z2324 109),(R Z6254 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),Z6989,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3465,Z7206,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4798 u20 20) u84 84),(R Z7769 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5477,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z6514,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3707,(R Z7331 u64 64),(R Z188 u84 84)⟩,⟨Z1143,Z4966,Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z5864,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,Z6660,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z370 16),Z3976,(R Z7522 u98 98),(R u16 Z370 16)⟩,⟨(R Z1252 u84 84),(R Z5098 u78 78),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2212,(R Z6098 u64 64),Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R Z6861 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z562,(R (R Z4294 u20 20) u84 84),Z7658,Z562⟩,⟨Z1404,(R (R Z5331 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7017,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R Z7237 u64 64),(R u1 Z41 1)⟩,⟨(R Z932 u84 84),Z4854,(R Z7803 u104 104),(R Z932 u84 84)⟩,⟨Z1606,Z5555,Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R Z6556 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3759,(R Z7369 u64 64),Z263⟩,⟨Z1172,Z4997,Z1172,Z1172⟩,⟨Z1960,Z5986,Z1960,Z1960⟩,⟨(R u103 Z2833 103),Z6704,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4044,(R Z7538 u64 64),(R u1 Z420 1)⟩,⟨Z1321,(R Z5122 u78 78),Z1321,Z1321⟩,⟨(R u60 Z2245 60),Z6148,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3042,Z6910,Z3042,Z3042⟩⟩,⟨⟨Z579,Z4450,Z7676,Z579⟩,⟨(R Z1434 u20 20),(R (R Z5354 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u16 Z2448 16),Z6408,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3300,Z7083,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R Z7268 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R Z4908 u78 78),Z7825,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2726 113),Z6594,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3824,(R Z7397 u64 64),(R Z297 u78 78)⟩,⟨Z1196,(R Z5037 u106 106),Z1196,Z1196⟩,⟨(R (R u103 Z2027 103) u104 104),Z6020,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2868,Z6766,Z2868,Z2868⟩⟩,⟨⟨Z478,Z4120,Z7554,Z478⟩,⟨Z1349,(R Z5146 u78 78),Z1349,Z1349⟩,⟨(R u45 Z2298 45),(R Z6202 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3067 60),Z6954,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z611,(R (R Z4735 u20 20) u84 84),(R Z7705 u104 104),Z611⟩,⟨(R u93 Z1486 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z7121,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7179,(R u1 Z9 1)⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z4767 u78 78),(R Z7738 u98 98),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1506 29),Z5427,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z6484,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3644,Z7311,(R Z163 u36 36)⟩,⟨Z1131,(R (R Z4950 u20 20) u84 84),Z1131,Z1131⟩,⟨(R u100 Z1853 100),Z5802,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2776,Z6632,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z358 16),Z3877,Z7508,(R u16 Z358 16)⟩,⟨Z1230,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1230,Z1230⟩,⟨Z2154,(R Z6072 u104 104),Z2154,Z2154⟩,⟨(R u113 Z2933 113),(R Z6831 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4256 u20 20) u84 84),Z7637,(R u15 Z531 15)⟩,⟨Z1388,(R Z5188 u78 78),Z1388,Z1388⟩,⟨Z2329,Z6270,Z2329,Z2329⟩,⟨Z3195,(R Z6994 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7212,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4809,(R Z7773 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5494,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2586 49),(R Z6530 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,Z7337,(R u1 Z206 1)⟩,⟨Z1147,Z4973,Z1147,Z1147⟩,⟨(R u109 Z1917 109),Z5907,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2812 u39 39),Z6674,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z380,(R (R Z3988 u20 20) u84 84),(R Z7526 u98 98),Z380⟩,⟨(R u93 Z1281 93),(R Z5103 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2225,Z6116,Z2225,Z2225⟩,⟨Z2999,Z6874,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4306 u20 20) u84 84),(R Z7662 u104 104),(R u16 Z566 16)⟩,⟨Z1409,(R (R Z5336 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2385 45),(R Z6372 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3246,Z7025,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,Z7243,(R u1 Z45 1)⟩,⟨(R Z958 u20 20),Z4872,(R (R Z7807 u64 64) u104 104),(R Z958 u20 20)⟩,⟨Z1639,(R Z5601 u106 106),Z1639,Z1639⟩,⟨Z2628,(R Z6564 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z270,Z3767,(R Z7375 u104 104),Z270⟩,⟨Z1179,(R Z5005 u106 106),Z1179,Z1179⟩,⟨(R (R Z1973 u98 98) u104 104),Z5996,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2843,(R Z6740 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4058 u20 20) u84 84),(R Z7542 u104 104),(R u65 Z440 65)⟩,⟨Z1329,(R Z5127 u78 78),Z1329,Z1329⟩,⟨(R u60 Z2252 60),Z6156,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3047 u124 124),Z6918,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4506,Z7680,(R u16 Z584 16)⟩,⟨Z1451,(R (R Z5359 u20 20) u84 84),Z1451,Z1451⟩,⟨Z2473,Z6416,Z2473,Z2473⟩,⟨Z3310,(R Z7087 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,Z7272,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z4914 u78 78) u106 106),Z7834,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2737,(R Z6602 u104 104),Z2737,Z2737⟩⟩,⟨⟨(R u15 Z308 15),Z3830,Z7492,(R u15 Z308 15)⟩,⟨Z1201,Z5042,Z1201,Z1201⟩,⟨Z2045,Z6030,Z2045,Z2045⟩,⟨Z2875,Z6774,Z2875,Z2875⟩⟩,⟨⟨Z483,(R Z4134 u78 78),Z7559,Z483⟩,⟨Z1354,(R Z5160 u78 78),Z1354,Z1354⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6210,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6964,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4740,(R (R Z7711 u64 64) u104 104),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5398 u20 20) u84 84) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z6450,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R Z7137 u104 104),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,Z7183,(R u1 Z15 1)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R Z4787 u20 20) u84 84),(R (R Z7746 u98 98) u104 104),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1510 29),Z5439,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),(R Z6494 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3651,Z7315,(R (R Z167 u20 20) u36 36)⟩,⟨Z1135,Z4955,Z1135,Z1135⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z5813,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2781,Z6640,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z362 16),Z3881,(R Z7512 u98 98),(R u16 Z362 16)⟩,⟨Z1241,(R Z5088 u78 78),Z1241,Z1241⟩,⟨Z2159,Z6082,Z2159,Z2159⟩,⟨(R u60 Z2947 60),(R (R Z6840 u98 98) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z546,(R (R Z4270 u20 20) u84 84),Z7641,Z546⟩,⟨Z1392,(R (R Z5316 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u45 Z2333 45),Z6288,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,Z7007,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7227,(R u65 Z32 65)⟩,⟨(R Z905 u20 20),(R Z4831 u106 106),(R Z7786 u64 64),(R Z905 u20 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5505,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2590 49),(R (R Z6540 u98 98) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R Z7342 u64 64),(R u65 Z227 65)⟩,⟨Z1155,Z4980,Z1155,Z1155⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨(R u103 Z2819 103),Z6682,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z400 u80 80),Z4002,(R (R Z7530 u64 64) u98 98),(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),(R Z5110 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R Z6132 u98 98),Z2236,Z2236⟩,⟨(R u60 Z3006 60),Z6881,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4334,(R (R Z7666 u64 64) u104 104),(R u16 Z571 16)⟩,⟨Z1413,(R (R Z5341 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6382,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3260,(R Z7030 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R Z7254 u98 98),(R u65 Z66 65)⟩,⟨Z979,(R Z4887 u106 106),(R (R Z7811 u64 64) u104 104),Z979⟩,⟨Z1650,Z5621,Z1650,Z1650⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6572 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z283,Z3799,Z7383,Z283⟩,⟨Z1183,Z5010,Z1183,Z1183⟩,⟨(R u103 Z2016 103),Z6004,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2850,Z6752,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z452 65),Z4080,Z7546,(R u65 Z452 65)⟩,⟨Z1336,(R Z5133 u78 78),Z1336,Z1336⟩,⟨(R u60 Z2261 60),Z6178,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3051,Z6946,Z3051,Z3051⟩⟩,⟨⟨Z594,(R Z4593 u106 106),(R Z7684 u64 64),Z594⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5366 u20 20) u84 84) u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6424,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R Z3315 u124 124),Z7091,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7280,(R u65 Z116 65)⟩,⟨Z1101,(R Z4919 u78 78),(R Z7842 u64 64),Z1101⟩,⟨(R Z1736 u36 36),Z5704,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2749,(R Z6610 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z330 103),Z3858,Z7496,(R u103 Z330 103)⟩,⟨Z1209,Z5050,Z1209,Z1209⟩,⟨(R (R Z2052 u36 36) u39 39),Z6046,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2884,Z6794,Z2884,Z2884⟩⟩,⟨⟨(R Z506 u78 78),(R Z4146 u78 78),(R Z7570 u104 104),(R Z506 u78 78)⟩,⟨Z1358,(R (R Z5172 u78 78) u106 106),Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6974 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z682 16),Z4747,Z7716,(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z6460,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,(R (R Z7151 u64 64) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7202,(R u65 Z20 65)⟩,⟨(R u16 Z790 16),(R (R Z4793 u20 20) u84 84),(R Z7760 u98 98),(R u16 Z790 16)⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6506,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z178,Z3690,(R Z7319 u64 64),Z178⟩,⟨Z1139,Z4961,Z1139,Z1139⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u104 104),(R Z5848 u106 106),(R (R u100 (R Z1870 u98 98) 100) u104 104),(R (R u100 (R Z1870 u98 98) 100) u104 104)⟩,⟨Z2785,(R Z6650 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z366,Z3885,Z7516,Z366⟩,⟨(R Z1248 u84 84),(R Z5093 u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2198,Z6090,Z2198,Z2198⟩,⟨Z2965,(R Z6856 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z558,(R (R Z4280 u20 20) u84 84),(R Z7648 u98 98),Z558⟩,⟨Z1396,(R (R Z5323 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u45 Z2337 45),Z6354,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z7013 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z7233,(R u1 Z37 1)⟩,⟨Z926,Z4847,(R Z7797 u104 104),Z926⟩,⟨(R u93 Z1590 93),Z5541,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),(R Z6548 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3737,Z7350,Z247⟩,⟨Z1165,Z4989,Z1165,Z1165⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u103 Z2823 103),Z6692,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4028,Z7534,(R (R Z404 u80 80) u104 104)⟩,⟨Z1311,(R Z5116 u78 78),Z1311,Z1311⟩,⟨Z2240,(R Z6140 u104 104),Z2240,Z2240⟩,⟨Z3015,Z6901,Z3015,Z3015⟩⟩,⟨⟨Z575,Z4362,Z7671,Z575⟩,⟨(R u60 Z1423 60),(R (R Z5348 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6394,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3293,Z7054,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7264 u64 64),Z88⟩,⟨(R Z986 u84 84),Z4899,(R (R Z7817 u64 64) u104 104),(R Z986 u84 84)⟩,⟨(R Z1656 u80 80),Z5638,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2708 113),Z6584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3816,Z7390,Z292⟩,⟨Z1190,Z5025,Z1190,Z1190⟩,⟨(R u103 Z2023 103),Z6012,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2859,Z6759,Z2859,Z2859⟩⟩,⟨⟨Z469,Z4100,Z7550,Z469⟩,⟨Z1345,(R (R Z5141 u78 78) u106 106),Z1345,Z1345⟩,⟨(R u100 Z2277 100),Z6192,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u60 Z3060 60),Z6950,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z601,Z4694,(R (R Z7696 u64 64) u98 98),Z601⟩,⟨(R u29 Z1477 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R Z7099 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7286 u64 64),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z4939 u20 20) u84 84),(R Z7848 u64 64),Z1114⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5736 u106 106),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2762,(R Z6618 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u103 Z342 103),Z3863,(R Z7500 u64 64),(R u103 Z342 103)⟩,⟨Z1216,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z6056,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2891 u104 104),Z6818,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4168 u78 78),(R Z7604 u64 64),(R (R Z510 u78 78) u106 106)⟩,⟨Z1368,(R (R Z5177 u78 78) u106 106),Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z6238,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6984 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4754 u78 78),Z7724,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1498 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z6468,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,Z7160,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7174,(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z779 15) 16),(R (R Z4761 u78 78) u106 106),Z7730,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1503 29),Z5422,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z139,Z3639,Z7308,Z139⟩,⟨Z1125,(R (R Z4946 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u100 Z1799 100),(R Z5797 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2773,(R (R Z6628 u64 64) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z355 16),Z3874,Z7505,(R u16 Z355 16)⟩,⟨(R Z1226 u20 20),(R (R (R Z5079 u20 20) u78 78) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z6827,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,(R Z4184 u78 78),Z7625,Z522⟩,⟨Z1380,(R Z5183 u78 78),Z1380,Z1380⟩,⟨(R u109 Z2325 109),Z6258,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),Z6990,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R Z7207 u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4799,(R Z7770 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5479,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2577 49),Z6516,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3708,Z7334,Z194⟩,⟨Z1144,Z4968,Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z5868,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2808 u39 39),Z6662,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z371 16),(R Z3978 u78 78),(R (R Z7523 u98 98) u104 104),(R u16 Z371 16)⟩,⟨(R Z1253 u84 84),(R Z5100 u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2219,Z6102,Z2219,Z2219⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6862 u64 64) u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4296 u20 20) u84 84),(R Z7659 u64 64),(R Z563 u79 79)⟩,⟨Z1406,(R (R (R Z5333 u20 20) u84 84) u106 106),Z1406,Z1406⟩,⟨(R u109 Z2363 109),Z6368,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z7019,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,(R Z7238 u98 98),(R u1 Z42 1)⟩,⟨(R Z933 u84 84),Z4858,(R Z7804 u104 104),(R Z933 u84 84)⟩,⟨(R u16 Z1623 16),(R Z5567 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2615 113),(R Z6558 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3762,(R Z7370 u104 104),Z267⟩,⟨Z1175,Z4998,Z1175,Z1175⟩,⟨Z1970,(R Z5990 u98 98),Z1970,Z1970⟩,⟨Z2835,(R Z6710 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u1 Z421 1),Z4046,(R Z7539 u104 104),(R u1 Z421 1)⟩,⟨Z1322,(R Z5123 u78 78),Z1322,Z1322⟩,⟨Z2246,Z6150,Z2246,Z2246⟩,⟨Z3043,Z6911,Z3043,Z3043⟩⟩,⟨⟨Z580,Z4454,(R Z7677 u64 64),Z580⟩,⟨Z1440,(R (R (R Z5356 u20 20) u84 84) u106 106),Z1440,Z1440⟩,⟨(R u16 Z2453 16),(R Z6410 u98 98),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3304,Z7084,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R Z7269 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R Z4909 u78 78),Z7828,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5657,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,Z6596,Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),Z3825,Z7489,(R Z298 u78 78)⟩,⟨Z1197,(R Z5038 u106 106),Z1197,Z1197⟩,⟨(R (R u103 Z2028 103) u104 104),Z6022,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2870,Z6770,Z2870,Z2870⟩⟩,⟨⟨Z479,(R (R (R Z4126 u20 20) u78 78) u84 84),Z7555,Z479⟩,⟨Z1350,(R Z5147 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z6204 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3068 60),Z6955,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4736,(R Z7706 u104 104),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z6442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,Z7122,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3422,(R Z7180 u104 104),(R u1 Z10 1)⟩,⟨(R u16 (R u15 Z783 15) 16),(R (R Z4784 u20 20) u84 84),(R (R Z7740 u64 64) u98 98),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z6486,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3645,(R Z7312 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨Z1132,(R (R Z4951 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u100 Z1854 100),Z5807,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2777,Z6634,Z2777,Z2777⟩⟩,⟨⟨Z359,Z3878,Z7509,Z359⟩,⟨Z1235,(R (R (R Z5084 u20 20) u78 78) u84 84),Z1235,Z1235⟩,⟨Z2156,Z6074,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6832,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,(R (R Z4258 u20 20) u84 84),Z7638,Z536⟩,⟨Z1389,(R Z5189 u78 78),Z1389,Z1389⟩,⟨(R u45 Z2330 45),Z6274,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3196,(R Z6999 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7219 u104 104),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4811,(R Z7774 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5499,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R Z6534 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,Z7338,(R u1 Z207 1)⟩,⟨Z1148,Z4975,Z1148,Z1148⟩,⟨Z1924,Z5935,Z1924,Z1924⟩,⟨Z2815,Z6676,Z2815,Z2815⟩⟩,⟨⟨Z382,Z3994,(R Z7527 u98 98),Z382⟩,⟨(R u93 Z1286 93),(R Z5106 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨(R u60 Z3000 60),Z6875,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z567,(R (R Z4308 u20 20) u84 84),(R Z7663 u104 104),Z567⟩,⟨Z1410,(R (R Z5338 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6374,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3255,(R Z7026 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z7245,(R u65 Z62 65)⟩,⟨(R Z959 u20 20),Z4874,(R Z7808 u104 104),(R Z959 u20 20)⟩,⟨Z1641,Z5603,Z1641,Z1641⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z6566 u64 64) u98 98),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z273,Z3793,(R (R Z7376 u64 64) u104 104),Z273⟩,⟨Z1180,Z5006,Z1180,Z1180⟩,⟨(R Z1974 u104 104),(R Z5998 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2844,(R Z6747 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4060 u20 20) u84 84),(R Z7543 u104 104),(R u65 Z441 65)⟩,⟨Z1330,(R Z5129 u78 78),Z1330,Z1330⟩,⟨(R u60 Z2254 60),Z6160,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3048 u124 124),(R Z6924 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z585,Z4520,(R Z7681 u64 64),Z585⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5361 u20 20) u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2482 u104 104),(R Z6418 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3311 u124 124),Z7088,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,Z7273,(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),(R Z4915 u78 78),Z7835,(R u93 Z1088 93)⟩,⟨(R Z1733 u36 36),Z5693,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2742,(R Z6604 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u15 Z314 15),Z3833,(R Z7493 u104 104),(R u15 Z314 15)⟩,⟨Z1203,Z5043,Z1203,Z1203⟩,⟨Z2046,Z6034,Z2046,Z2046⟩,⟨Z2877,Z6776,Z2877,Z2877⟩⟩,⟨⟨Z485,(R Z4138 u78 78),Z7564,Z485⟩,⟨Z1355,(R Z5161 u78 78),Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z6211,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6970 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4744 u106 106),Z7712,(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5399 u20 20) u84 84) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z6454 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R Z7144 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,Z7185,(R u1 Z16 1)⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R Z4788 u20 20) u84 84),(R (R (R Z7747 u64 64) u98 98) u104 104),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z6496 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z172,Z3665,Z7316,Z172⟩,⟨Z1136,Z4957,Z1136,Z1136⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5816,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2782,Z6644,Z2782,Z2782⟩⟩,⟨⟨Z363,Z3882,Z7513,Z363⟩,⟨Z1242,(R Z5089 u78 78),Z1242,Z1242⟩,⟨Z2161,Z6084,Z2161,Z2161⟩,⟨(R u60 Z2958 60),(R Z6845 u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z547,(R (R Z4272 u20 20) u84 84),(R Z7642 u64 64),Z547⟩,⟨Z1393,(R (R Z5318 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u45 Z2334 45),(R Z6290 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R Z7008 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7229,(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z4833,Z7788,(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),Z5508,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),(R Z6542 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R Z7343 u98 98),(R u65 Z232 65)⟩,⟨Z1157,(R Z4984 u106 106),Z1157,Z1157⟩,⟨Z1934,Z5962,Z1934,Z1934⟩,⟨Z2820,Z6683,Z2820,Z2820⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4006,(R Z7531 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1304,(R Z5111 u78 78),Z1304,Z1304⟩,⟨Z2237,Z6134,Z2237,Z2237⟩,⟨(R u60 Z3007 60),Z6887,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4336,Z7667,(R u16 Z572 16)⟩,⟨Z1416,(R (R Z5343 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3261,(R Z7033 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R (R Z7256 u64 64) u98 98),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z4889,(R Z7813 u104 104),(R Z983 u84 84)⟩,⟨(R Z1653 u80 80),Z5623,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2681,Z6578,Z2681,Z2681⟩⟩,⟨⟨Z285,Z3800,Z7384,Z285⟩,⟨Z1184,Z5011,Z1184,Z1184⟩,⟨(R u103 Z2019 103),Z6006,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2852,Z6753,Z2852,Z2852⟩⟩,⟨⟨Z455,Z4088,Z7547,Z455⟩,⟨Z1337,(R Z5136 u78 78),Z1337,Z1337⟩,⟨(R Z2264 u36 36),Z6182,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u60 Z3054 60),Z6947,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z595,Z4608,(R Z7686 u64 64),Z595⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5367 u20 20) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6426,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨(R Z3316 u124 124),Z7092,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7282 u64 64),(R u65 Z117 65)⟩,⟨Z1107,(R Z4920 u78 78),Z7844,Z1107⟩,⟨Z1765,(R Z5732 u106 106),Z1765,Z1765⟩,⟨Z2750,(R Z6612 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z332,Z3859,Z7497,Z332⟩,⟨Z1210,Z5052,Z1210,Z1210⟩,⟨(R (R Z2053 u36 36) u39 39),Z6050,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R Z2887 u104 104),(R Z6798 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4148 u78 78),Z7576,(R (R Z507 u78 78) u106 106)⟩,⟨Z1359,(R (R Z5173 u78 78) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2317 109),Z6220,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6975,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z683 16),Z4750,Z7720,(R u16 Z683 16)⟩,⟨(R u93 Z1495 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),(R Z6462 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3355,Z7152,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7203,(R u65 Z21 65)⟩,⟨(R u16 Z791 16),(R (R Z4794 u20 20) u84 84),(R Z7761 u98 98),(R u16 Z791 16)⟩,⟨(R u93 Z1533 93),(R Z5474 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z6508,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3691,Z7323,(R u100 Z180 100)⟩,⟨Z1140,Z4962,Z1140,Z1140⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨Z2786,Z6654,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z367 16),Z3886,Z7517,(R u16 Z367 16)⟩,⟨(R Z1249 u84 84),(R (R Z5095 u78 78) u106 106),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨Z2979,(R Z6858 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u79 79),(R (R (R Z4286 u20 20) u84 84) u106 106),(R (R Z7651 u64 64) u98 98),(R Z559 u79 79)⟩,⟨Z1400,(R (R Z5325 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u45 Z2338 45),Z6356,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3233 u64 64),(R Z7014 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7234,(R u1 Z38 1)⟩,⟨Z927,Z4848,(R Z7798 u104 104),Z927⟩,⟨(R u93 Z1592 93),(R Z5552 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),(R Z6550 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3739,(R (R Z7354 u98 98) u104 104),Z256⟩,⟨Z1167,Z4990,Z1167,Z1167⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨(R u103 Z2827 103),Z6694,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4030,Z7535,(R (R Z405 u80 80) u104 104)⟩,⟨Z1315,(R Z5118 u78 78),Z1315,Z1315⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨Z3018,Z6903,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z576 16),Z4368,Z7673,(R u16 Z576 16)⟩,⟨(R u60 Z1426 60),(R (R Z5350 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2420 109),(R Z6398 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3294,(R Z7060 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R Z7265 u104 104),(R u1 Z89 1)⟩,⟨Z988,(R (R (R Z4905 u20 20) u78 78) u84 84),Z7820,Z988⟩,⟨(R Z1657 u80 80),Z5645,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3818,(R Z7391 u64 64),(R Z294 u78 78)⟩,⟨Z1192,Z5027,Z1192,Z1192⟩,⟨(R (R u103 Z2024 103) u104 104),Z6014,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2861 u64 64),Z6761,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z471,Z4104,(R Z7551 u64 64),Z471⟩,⟨Z1346,(R Z5142 u78 78),Z1346,Z1346⟩,⟨(R u100 Z2286 100),(R Z6194 u98 98),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u60 Z3061 60),(R Z6951 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z605,Z4696,(R Z7697 u104 104),Z605⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2497 49),Z6434,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3320,(R Z7110 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7289 u64 64),(R u65 Z127 65)⟩,⟨Z1117,(R (R Z4940 u20 20) u84 84),(R Z7851 u64 64),Z1117⟩,⟨(R Z1789 u36 36),Z5738,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2763,(R Z6620 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u103 Z345 103),Z3864,Z7501,(R u103 Z345 103)⟩,⟨Z1217,(R (R (R Z5074 u20 20) u78 78) u84 84),Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z6058,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2892 u104 104),(R Z6821 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4170 u78 78),(R Z7605 u104 104),(R (R Z511 u78 78) u106 106)⟩,⟨Z1369,(R Z5178 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z6242,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6985,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),(R Z4755 u78 78),Z7725,(R u16 (R u15 Z732 15) 16)⟩,⟨(R u93 Z1499 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z7161,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3405,Z7176,(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z780 15) 16),(R Z4763 u78 78),(R Z7731 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1504 29),(R Z5424 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z6480,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z141,Z3641,Z7309,Z141⟩,⟨Z1127,(R (R Z4947 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u103 Z1809 103),(R Z5798 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2774,Z6630,Z2774,Z2774⟩⟩,⟨⟨Z356,Z3875,Z7506,Z356⟩,⟨(R Z1227 u20 20),(R (R (R (R Z5081 u20 20) u78 78) u84 84) u106 106),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2150,Z6068,Z2150,Z2150⟩,⟨(R u113 Z2927 113),(R Z6828 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4188 u78 78),(R Z7635 u104 104),(R u15 Z524 15)⟩,⟨Z1382,(R Z5185 u78 78),Z1382,Z1382⟩,⟨(R u109 Z2326 109),(R Z6262 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z6991 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,Z7208,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4804,(R Z7771 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z6518,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R Z7335 u104 104),(R u1 Z195 1)⟩,⟨Z1145,Z4970,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5871,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2809,Z6664,Z2809,Z2809⟩⟩,⟨⟨Z372,(R Z3980 u78 78),(R Z7524 u98 98),Z372⟩,⟨Z1254,(R Z5101 u78 78),Z1254,Z1254⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨(R (R Z2996 u106 106) u124 124),Z6867,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4298 u20 20) u84 84),(R Z7660 u104 104),(R Z564 u79 79)⟩,⟨Z1407,(R (R Z5334 u20 20) u84 84),Z1407,Z1407⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6370 u104 104),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3243,Z7020,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R Z7240 u104 104),(R u1 Z43 1)⟩,⟨Z936,Z4870,(R Z7805 u104 104),Z936⟩,⟨(R Z1628 u64 64),Z5580,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2616 113),(R Z6560 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z268,Z3763,(R Z7372 u104 104),Z268⟩,⟨Z1177,Z5000,Z1177,Z1177⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5992 u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2840,Z6719,Z2840,Z2840⟩⟩,⟨⟨(R Z429 u13 13),Z4048,(R Z7540 u104 104),(R Z429 u13 13)⟩,⟨Z1323,(R Z5125 u78 78),Z1323,Z1323⟩,⟨(R u60 Z2248 60),Z6152,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3044,Z6914,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z582 16),Z4462,Z7678,(R u16 Z582 16)⟩,⟨Z1442,(R (R Z5357 u20 20) u84 84),Z1442,Z1442⟩,⟨(R Z2456 u64 64),(R Z6412 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3305,(R Z7085 u98 98),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R Z7270 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R Z4910 u78 78),Z7830,(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5662,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,(R Z6598 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),Z3826,Z7490,(R Z299 u78 78)⟩,⟨Z1198,(R Z5040 u106 106),Z1198,Z1198⟩,⟨(R u103 Z2029 103),Z6024,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2871,(R Z6771 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z480,(R (R (R Z4128 u20 20) u78 78) u84 84),(R Z7556 u64 64),Z480⟩,⟨Z1352,(R (R Z5158 u78 78) u106 106),Z1352,Z1352⟩,⟨(R u45 Z2306 45),Z6206,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3072 60),Z6957,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4738,(R Z7709 u104 104),(R Z613 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),Z6444,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,Z7125,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z7181,(R u1 Z12 1)⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z4785 u20 20) u84 84),(R (R Z7741 u98 98) u104 104),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1508 29),(R Z5436 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6488,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3647,Z7313,(R (R Z165 u20 20) u36 36)⟩,⟨Z1133,Z4952,Z1133,Z1133⟩,⟨(R u100 Z1864 100),Z5809,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2778,Z6636,Z2778,Z2778⟩⟩,⟨⟨Z360,Z3879,Z7510,Z360⟩,⟨Z1236,(R (R (R Z5086 u20 20) u78 78) u84 84),Z1236,Z1236⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨Z2942,Z6834,Z2942,Z2942⟩⟩,⟨⟨Z541,(R (R Z4262 u20 20) u84 84),Z7639,Z541⟩,⟨Z1390,(R Z5192 u78 78),Z1390,Z1390⟩,⟨(R u45 Z2331 45),Z6278,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3197,(R (R Z7000 u64 64) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7220,(R u65 Z30 65)⟩,⟨Z883,Z4812,(R (R Z7775 u64 64) u104 104),Z883⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5501,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2588 49),(R Z6536 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,Z7339,(R u65 Z221 65)⟩,⟨Z1149,Z4977,Z1149,Z1149⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨(R u103 Z2816 103),Z6678,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z385,Z3996,(R Z7528 u98 98),Z385⟩,⟨(R u93 Z1287 93),(R (R Z5108 u78 78) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,Z6122,Z2232,Z2232⟩,⟨(R u60 Z3003 60),Z6876,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z569,(R (R Z4310 u20 20) u84 84),(R Z7664 u104 104),Z569⟩,⟨Z1411,(R (R Z5339 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6378,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z7028,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R (R Z7249 u98 98) u104 104),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4875,(R Z7809 u104 104),(R Z960 u20 20)⟩,⟨Z1645,Z5606,Z1645,Z1645⟩,⟨(R u100 Z2660 100),(R (R Z6568 u64 64) u98 98),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z276,Z3794,Z7378,Z276⟩,⟨Z1181,Z5007,Z1181,Z1181⟩,⟨(R Z1975 u98 98),(R Z6000 u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2846,Z6748,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R Z7544 u104 104),(R u65 Z446 65)⟩,⟨Z1332,(R (R Z5131 u78 78) u106 106),Z1332,Z1332⟩,⟨Z2255,Z6162,Z2255,Z2255⟩,⟨(R Z3049 u124 124),Z6930,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z589,Z4534,Z7682,Z589⟩,⟨(R Z1462 u124 124),(R (R Z5362 u20 20) u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6420 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨(R Z3312 u124 124),Z7089,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7275,(R u1 Z104 1)⟩,⟨Z1091,(R Z4916 u78 78),(R Z7836 u64 64),Z1091⟩,⟨(R Z1734 u36 36),Z5694,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2744,(R Z6606 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R Z323 u39 39),Z3835,Z7494,(R Z323 u39 39)⟩,⟨Z1204,Z5045,Z1204,Z1204⟩,⟨Z2050,Z6036,Z2050,Z2050⟩,⟨Z2879,Z6777,Z2879,Z2879⟩⟩,⟨⟨Z488,(R Z4142 u78 78),(R Z7565 u64 64),Z488⟩,⟨Z1356,(R Z5163 u78 78),Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z6214,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6971,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4745,Z7713,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R (R Z5401 u20 20) u84 84) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R Z6456 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7145 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7186,(R u1 Z18 1)⟩,⟨(R u16 Z788 16),(R (R Z4790 u20 20) u84 84),(R Z7755 u98 98),(R u16 Z788 16)⟩,⟨(R u93 Z1528 93),Z5442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),Z6500,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3675,Z7317,(R u100 Z174 100)⟩,⟨Z1137,(R Z4959 u106 106),Z1137,Z1137⟩,⟨(R u100 (R Z1868 u98 98) 100),(R Z5845 u106 106),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨Z2783,Z6646,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z364 16),Z3883,(R Z7514 u104 104),(R u16 Z364 16)⟩,⟨Z1243,(R Z5090 u78 78),Z1243,Z1243⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R u60 Z2959 60),(R Z6846 u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z548,(R (R Z4277 u20 20) u84 84),(R (R Z7644 u98 98) u104 104),Z548⟩,⟨Z1394,(R (R (R Z5320 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2335 45),(R Z6292 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z7009 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7230 u104 104),Z35⟩,⟨(R Z907 u20 20),Z4836,Z7789,(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),(R Z6544 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7345 u104 104),(R u65 Z233 65)⟩,⟨Z1158,Z4985,Z1158,Z1158⟩,⟨Z1935,Z5964,Z1935,Z1935⟩,⟨(R u103 Z2821 103),Z6684,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z402 u104 104),Z4016,Z7532,(R Z402 u104 104)⟩,⟨Z1307,(R Z5114 u78 78),Z1307,Z1307⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨(R u60 Z3009 60),Z6889,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z573,Z4350,Z7668,Z573⟩,⟨(R u60 Z1417 60),(R (R (R Z5345 u20 20) u84 84) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6390,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3263,Z7037,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R Z7257 u104 104),(R u65 Z69 65)⟩,⟨(R Z984 u84 84),Z4890,(R Z7815 u104 104),(R Z984 u84 84)⟩,⟨Z1654,(R Z5633 u106 106),Z1654,Z1654⟩,⟨(R u49 Z2682 49),Z6580,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3801,(R Z7387 u64 64),Z286⟩,⟨Z1186,(R Z5022 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2021 103),Z6008,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2853,(R Z6756 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z459,(R Z4094 u106 106),Z7548,Z459⟩,⟨Z1342,(R Z5137 u78 78),Z1342,Z1342⟩,⟨(R u100 Z2273 100),Z6186,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3055 60),Z6948,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z599,Z4620,(R Z7687 u64 64),Z599⟩,⟨(R u29 Z1470 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6428,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3317,Z7093,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7284,(R u65 Z118 65)⟩,⟨Z1108,(R (R Z4937 u20 20) u84 84),Z7846,Z1108⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5733 u106 106),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2754,(R Z6614 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z333 103),Z3860,Z7498,(R u103 Z333 103)⟩,⟨Z1211,Z5053,Z1211,Z1211⟩,⟨(R (R Z2055 u36 36) u39 39),Z6052,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2889 u104 104),Z6809,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4156 u78 78),Z7585,(R (R Z508 u78 78) u106 106)⟩,⟨Z1360,(R (R Z5174 u78 78) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6980,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z685 16),(R (R (R Z4752 u20 20) u78 78) u84 84),Z7721,(R u16 Z685 16)⟩,⟨(R u93 Z1496 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R Z6464 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z7155,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7204,(R u65 Z22 65)⟩,⟨(R u16 Z796 16),(R (R Z4795 u20 20) u84 84),(R (R Z7762 u64 64) u98 98),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z5475,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6510,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3694,(R Z7324 u104 104),(R u100 Z182 100)⟩,⟨Z1141,Z4964,Z1141,Z1141⟩,⟨(R Z1894 u39 39),Z5856,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2787,Z6656,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z3910 u20 20) u84 84),Z7519,(R u16 Z368 16)⟩,⟨(R Z1250 u84 84),(R Z5096 u78 78),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2209,Z6094,Z2209,Z2209⟩,⟨Z2990,(R Z6859 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z4288 u20 20) u84 84) u106 106),(R Z7652 u104 104),(R Z560 u79 79)⟩,⟨Z1401,(R (R Z5326 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u45 Z2339 45),Z6358,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),(R (R Z7015 u64 64) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,Z7235,(R u1 Z39 1)⟩,⟨(R Z930 u84 84),Z4850,(R Z7800 u104 104),(R Z930 u84 84)⟩,⟨(R u93 Z1594 93),Z5553,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),(R Z6552 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z3756,(R (R Z7361 u64 64) u98 98),Z261⟩,⟨Z1169,(R Z4995 u106 106),Z1169,Z1169⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨(R u103 Z2830 103),Z6696,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z406,Z4034,Z7536,Z406⟩,⟨Z1316,(R (R Z5120 u78 78) u106 106),Z1316,Z1316⟩,⟨Z2242,Z6144,Z2242,Z2242⟩,⟨Z3037,Z6905,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z577 16),Z4386,Z7674,(R u16 Z577 16)⟩,⟨(R u60 Z1429 60),(R (R Z5351 u20 20) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6402,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3298,(R Z7067 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R Z7266 u104 104),(R u1 Z90 1)⟩,⟨Z1042,(R Z4906 u78 78),Z7821,Z1042⟩,⟨(R Z1658 u80 80),Z5646,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3821,Z7393,(R Z295 u78 78)⟩,⟨Z1193,Z5028,Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),Z6016,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2864 u64 64),Z6762,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z472,Z4108,Z7552,Z472⟩,⟨Z1347,(R Z5143 u78 78),Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6196 u98 98),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3062 60),Z6952,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z606,Z4714,Z7702,Z606⟩,⟨(R u93 Z1484 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R Z7117 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7290,(R u65 Z128 65)⟩,⟨Z1119,(R (R Z4941 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5739,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2764,(R Z6622 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z347 u79 79),Z3866,(R Z7502 u98 98),(R Z347 u79 79)⟩,⟨Z1221,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1221,Z1221⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,Z6823,Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z4172 u78 78),(R Z7608 u104 104),Z512⟩,⟨Z1370,(R Z5179 u78 78),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6246,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6986,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z741 15),(R Z4756 u78 78),(R Z7726 u64 64),(R u15 Z741 15)⟩,⟨Z1500,(R (R Z5413 u20 20) u84 84),Z1500,Z1500⟩,⟨Z2522,Z6472,Z2522,Z2522⟩,⟨Z3376,Z7164,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,(R Z7178 u98 98),(R u1 Z8 1)⟩,⟨(R u16 (R u15 Z781 15) 16),(R Z4766 u78 78),(R (R Z7733 u98 98) u104 104),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1505 29),Z5425,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z6482,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3642,(R Z7310 u98 98),(R Z162 u20 20)⟩,⟨Z1128,(R (R Z4948 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u100 Z1852 100),(R Z5800 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2775,Z6631,Z2775,Z2775⟩⟩,⟨⟨Z357,Z3876,Z7507,Z357⟩,⟨Z1229,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1229,Z1229⟩,⟨Z2151,(R Z6070 u104 104),Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z6829 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4254 u20 20) u84 84),Z7636,(R u15 Z530 15)⟩,⟨Z1383,(R Z5186 u78 78),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R Z6264 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z6992 u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z7209,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4808,(R Z7772 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5489 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z6524,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3715,Z7336,(R u1 Z201 1)⟩,⟨Z1146,(R Z4972 u106 106),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5879,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z6668,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z3986 u20 20) u84 84),(R Z7525 u98 98),(R u16 Z373 16)⟩,⟨(R u29 Z1255 29),(R Z5102 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨(R (R Z2998 u106 106) u124 124),Z6869,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z565,(R (R Z4300 u20 20) u84 84),(R Z7661 u104 104),Z565⟩,⟨Z1408,(R (R Z5335 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R Z6371 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,Z7024,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,Z7241,(R u1 Z44 1)⟩,⟨(R Z957 u20 20),Z4871,(R Z7806 u104 104),(R Z957 u20 20)⟩,⟨Z1637,Z5593,Z1637,Z1637⟩,⟨(R u113 Z2617 113),(R Z6562 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z269,Z3765,(R Z7373 u104 104),Z269⟩,⟨Z1178,Z5001,Z1178,Z1178⟩,⟨(R (R Z1972 u98 98) u104 104),Z5994,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2841,(R Z6723 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u78 78),(R Z7541 u104 104),(R u65 Z434 65)⟩,⟨Z1327,(R Z5126 u78 78),Z1327,Z1327⟩,⟨Z2249,Z6154,Z2249,Z2249⟩,⟨(R Z3046 u124 124),(R Z6916 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4494,Z7679,(R u16 Z583 16)⟩,⟨Z1445,(R (R Z5358 u20 20) u84 84),Z1445,Z1445⟩,⟨Z2467,Z6414,Z2467,Z2467⟩,⟨Z3306,Z7086,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R Z7271 u64 64) u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R Z4912 u78 78),Z7833,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5675,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2736,(R Z6600 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z300,Z3827,(R Z7491 u98 98),Z300⟩,⟨Z1199,(R Z5041 u106 106),Z1199,Z1199⟩,⟨Z2044,(R Z6026 u64 64),Z2044,Z2044⟩,⟨Z2873,Z6772,Z2873,Z2873⟩⟩,⟨⟨Z481,(R Z4132 u78 78),Z7558,Z481⟩,⟨Z1353,(R Z5159 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2307 45),Z6208,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6958 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4739,(R Z7710 u104 104),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5397 u20 20) u84 84) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R Z6448 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z7126,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3433,Z7182,(R u1 Z14 1)⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R Z4786 u20 20) u84 84),(R (R Z7745 u98 98) u104 104),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z6490 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3649,Z7314,(R (R Z166 u20 20) u36 36)⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u104 104),Z5810,(R (R u100 (R Z1865 u98 98) 100) u104 104),(R (R u100 (R Z1865 u98 98) 100) u104 104)⟩,⟨Z2780,Z6638,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z361 16),Z3880,(R Z7511 u64 64),(R u16 Z361 16)⟩,⟨Z1237,(R (R (R Z5087 u20 20) u78 78) u84 84),Z1237,Z1237⟩,⟨Z2158,Z6080,Z2158,Z2158⟩,⟨Z2946,Z6836,Z2946,Z2946⟩⟩,⟨⟨Z542,(R (R Z4266 u20 20) u84 84),Z7640,Z542⟩,⟨Z1391,(R (R Z5313 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u45 Z2332 45),Z6286,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z7001 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7224,(R u65 Z31 65)⟩,⟨(R Z904 u20 20),Z4817,Z7779,(R Z904 u20 20)⟩,⟨(R u29 Z1568 29),Z5502,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R (R Z6538 u98 98) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,Z7341,(R u65 Z226 65)⟩,⟨Z1154,Z4978,Z1154,Z1154⟩,⟨Z1928,Z5956,Z1928,Z1928⟩,⟨Z2817,Z6680,Z2817,Z2817⟩⟩,⟨⟨Z391,Z4000,(R Z7529 u98 98),Z391⟩,⟨(R u93 Z1292 93),(R Z5109 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R Z6130 u98 98),Z2235,Z2235⟩,⟨(R u60 Z3005 60),(R Z6877 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4314,(R Z7665 u104 104),(R u16 Z570 16)⟩,⟨Z1412,(R (R Z5340 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6380,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3259,Z7029,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R Z7250 u98 98),(R u65 Z64 65)⟩,⟨Z962,(R Z4885 u106 106),(R Z7810 u104 104),Z962⟩,⟨Z1647,(R Z5618 u106 106),Z1647,Z1647⟩,⟨(R u100 Z2666 100),(R Z6570 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z277,Z3795,Z7381,Z277⟩,⟨Z1182,Z5008,Z1182,Z1182⟩,⟨(R (R Z1976 u98 98) u104 104),Z6002,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2847,Z6750,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R (R Z7545 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1335,(R Z5132 u78 78),Z1335,Z1335⟩,⟨(R u60 Z2258 60),Z6170,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3050 u124 124),(R Z6931 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z593,Z4536,Z7683,Z593⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5364 u20 20) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2484 u80 80),Z6422,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3313 u124 124),Z7090,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7278,(R u65 Z115 65)⟩,⟨Z1095,(R Z4917 u78 78),Z7840,Z1095⟩,⟨(R Z1735 u36 36),Z5701,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2748,(R Z6608 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z329,Z3854,Z7495,Z329⟩,⟨Z1205,Z5046,Z1205,Z1205⟩,⟨(R (R Z2051 u36 36) u39 39),Z6038,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2881,(R Z6778 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z499,(R Z4144 u78 78),(R Z7566 u64 64),Z499⟩,⟨Z1357,(R Z5164 u78 78),Z1357,Z1357⟩,⟨(R u109 Z2315 109),Z6216,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6972 u98 98),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4746,Z7715,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R (R Z5402 u20 20) u84 84) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z6458,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R Z7148 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7187 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z789 16),(R (R (R Z4792 u20 20) u84 84) u106 106),(R (R Z7758 u64 64) u98 98),(R u16 Z789 16)⟩,⟨(R u93 Z1530 93),Z5449,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z6504 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3689,Z7318,(R u100 Z176 100)⟩,⟨Z1138,Z4960,Z1138,Z1138⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5846 u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2784,Z6648,Z2784,Z2784⟩⟩,⟨⟨Z365,Z3884,Z7515,Z365⟩,⟨Z1247,(R Z5091 u78 78),Z1247,Z1247⟩,⟨Z2197,Z6088,Z2197,Z2197⟩,⟨(R u60 Z2962 60),(R Z6848 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z554,(R (R Z4278 u20 20) u84 84),(R Z7646 u98 98),Z554⟩,⟨Z1395,(R (R Z5322 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z7010 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7232,(R u1 Z36 1)⟩,⟨Z908,Z4844,(R Z7796 u64 64),Z908⟩,⟨(R u93 Z1583 93),Z5527,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),(R Z6546 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3735,Z7346,Z244⟩,⟨Z1160,Z4986,Z1160,Z1160⟩,⟨Z1936,Z5966,Z1936,Z1936⟩,⟨Z2822,Z6690,Z2822,Z2822⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4024 u106 106),Z7533,(R (R Z403 u80 80) u104 104)⟩,⟨Z1309,(R Z5115 u78 78),Z1309,Z1309⟩,⟨Z2239,(R Z6138 u104 104),Z2239,Z2239⟩,⟨Z3012,(R Z6893 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z574,Z4356,Z7670,Z574⟩,⟨(R u60 Z1420 60),(R (R Z5347 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2411 109),Z6392,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3292,Z7039,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3566,Z7262,(R Z87 u98 98)⟩,⟨(R Z985 u84 84),Z4894,(R (R Z7816 u64 64) u104 104),(R Z985 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5637 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2705,Z6582,Z2705,Z2705⟩⟩,⟨⟨Z289,Z3813,Z7389,Z289⟩,⟨Z1187,Z5023,Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z6010,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2856,Z6757,Z2856,Z2856⟩⟩,⟨⟨Z463,(R Z4096 u106 106),Z7549,Z463⟩,⟨Z1344,(R Z5139 u78 78),Z1344,Z1344⟩,⟨Z2275,Z6190,Z2275,Z2275⟩,⟨(R u60 Z3056 60),(R Z6949 u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z600,(R Z4654 u106 106),(R Z7694 u98 98),Z600⟩,⟨(R u29 Z1473 29),(R (R Z5369 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z7094 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z7285,(R u65 Z125 65)⟩,⟨Z1111,(R (R Z4938 u20 20) u84 84),(R Z7847 u64 64),Z1111⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5734 u106 106),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2757,(R Z6616 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z336 103),Z3861,Z7499,(R u103 Z336 103)⟩,⟨Z1215,Z5056,Z1215,Z1215⟩,⟨(R Z2056 u36 36),Z6054,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2890 u104 104),(R Z6810 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4164 u78 78) u106 106),(R (R Z7596 u64 64) u98 98),(R Z509 u106 106)⟩,⟨Z1362,(R (R Z5176 u78 78) u106 106),Z1362,Z1362⟩,⟨(R u109 Z2319 109),(R Z6230 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6981 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4753 u78 78),(R Z7722 u64 64),(R Z696 u13 13)⟩,⟨(R u93 Z1497 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z6466,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z7156,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7205 u98 98),(R u65 Z23 65)⟩,⟨(R u16 Z803 16),(R (R Z4797 u20 20) u84 84),(R (R Z7767 u64 64) u98 98),(R u16 Z803 16)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2575,Z6512,Z2575,Z2575⟩⟩,⟨⟨(R u100 Z185 100),Z3696,Z7330,(R u100 Z185 100)⟩,⟨Z1142,Z4965,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5859,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2791,Z6658,Z2791,Z2791⟩⟩,⟨⟨Z369,Z3974,Z7520,Z369⟩,⟨Z1251,(R Z5097 u78 78),Z1251,Z1251⟩,⟨Z2210,Z6096,Z2210,Z2210⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6860 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4290 u20 20) u84 84),Z7653,(R Z561 u79 79)⟩,⟨Z1403,(R (R Z5329 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u109 Z2357 109),(R Z6362 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z7016,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7236,(R u1 Z40 1)⟩,⟨(R Z931 u84 84),(R Z4852 u106 106),(R Z7801 u104 104),(R Z931 u84 84)⟩,⟨(R Z1604 u79 79),Z5554,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2613 113),(R Z6554 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3758,(R Z7362 u104 104),Z262⟩,⟨Z1170,Z4996,Z1170,Z1170⟩,⟨Z1949,Z5984,Z1949,Z1949⟩,⟨(R u103 Z2832 103),(R Z6698 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4036,Z7537,(R u1 Z408 1)⟩,⟨Z1318,(R Z5121 u78 78),Z1318,Z1318⟩,⟨Z2243,Z6146,Z2243,Z2243⟩,⟨Z3038,(R Z6907 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z578 16),Z4422,Z7675,(R u16 Z578 16)⟩,⟨(R u60 Z1432 60),(R (R Z5352 u20 20) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2435,Z6404,Z2435,Z2435⟩,⟨Z3299,Z7082,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R Z7267 u104 104),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R Z4907 u78 78),Z7824,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,Z3823,(R Z7394 u64 64),Z296⟩,⟨Z1195,(R Z5036 u106 106),Z1195,Z1195⟩,⟨(R (R u103 Z2026 103) u104 104),Z6018,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2867,(R Z6763 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z475,Z4116,Z7553,Z475⟩,⟨Z1348,(R Z5144 u78 78),Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z6198,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3066 60),Z6953,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z607,(R Z4733 u78 78),(R Z7704 u64 64),Z607⟩,⟨(R u93 Z1485 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7120 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R Z7291 u64 64),(R u65 Z129 65)⟩,⟨Z1120,(R (R Z4943 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5742,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2768,(R Z6624 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3868,Z7503,Z353⟩,⟨(R Z1222 u20 20),(R (R (R Z5076 u20 20) u78 78) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2133 u106 106),(R Z6062 u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2895 49),Z6824,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4174 u78 78),(R (R Z7611 u64 64) u104 104),(R u15 Z518 15)⟩,⟨Z1374,(R Z5181 u78 78),Z1374,Z1374⟩,⟨(R u109 Z2323 109),Z6250,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),Z6987,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4757 u78 78),Z7727,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1501 29),(R (R Z5414 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3380,Z7165,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37631 ok37631)
