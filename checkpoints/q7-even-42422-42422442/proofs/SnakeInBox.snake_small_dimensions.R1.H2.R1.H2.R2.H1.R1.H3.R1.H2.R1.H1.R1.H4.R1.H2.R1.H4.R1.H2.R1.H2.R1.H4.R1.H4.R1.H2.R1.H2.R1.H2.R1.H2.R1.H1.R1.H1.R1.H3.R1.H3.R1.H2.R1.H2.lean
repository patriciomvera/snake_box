import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 140753999085678) (lf 57349)) (node (lf 221203) (lf 1080987068958376032) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 8264952087519248678956) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283))) (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 8265042144118633463824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512007) (lf 1080981565829988436) (lf 13490512007) (lf 13490512007)) (node (lf 130857723322538) (lf 17181081620) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 25840603766799) (lf 1080953530968047640) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 1080947480969510936) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078722576) (lf 10403102742) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1108019665060905138) (lf 134153572876356) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626131) (lf 1008900880973791267) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 1071957876786708536) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 972868784883105830) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 6641530507245635469328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 810743596075876398) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 16509927436) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 702640711203520528) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 8855139800492854706200) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 1071941932593037320) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 1107975678353244182) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671480967) (lf 963877533110681628) (lf 10671480967) (lf 10671480967)) (node (lf 11142328842871013457958) (lf 7895963154052764991516) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762974726248130400518164) (lf 12349300792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852597337) (lf 130856380121176) (lf 7852597337) (lf 7852597337))) (node (node (lf 5838675991) (lf 864790088797028387) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 135253219041350) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 107757508788272) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 6420223621556246741008) (lf 1400995) (lf 1400995)) (node (lf 175926223011896) (lf 8855401021365870575662) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257863) (lf 130851414065166) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 6420241640352802766872) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 1044920335097200652) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 17181212708) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090457605750796) (lf 86867056287774) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62125695688749) (lf 8264925057125391384604) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164807) (lf 972867689868099620) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636487262) (lf 7969741127546529169444) (lf 25636487262) (lf 25636487262))) (node (node (lf 963857191810515078) (lf 105558753960000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 6641602578033813061672) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 1107962483273990152) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 140753461166128) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 7379481334988652527632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 7896107289032050409536) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 82473304375316) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049483) (lf 878296495538143256) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772016811) (lf 7379508360984463310872) (lf 15772016811) (lf 15772016811)) (node (lf 15839297676) (lf 1098963530759962638) (lf 15839297676) (lf 15839297676)) (node (lf 13577312605488242360368) (lf 16375513136) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 963877533915988008) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 8855337961075482624028) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603545) (lf 101165472088112) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 7969876235535350530084) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 1080973874818842696) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 8855337967672552390696) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 1044942872669454404) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 6346364587667236257808) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 972852292208951304) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1080943082922999824) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 698136016694919176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 972858889278717972) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9961448974183116652550) (lf 711654507528044572) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 6346391615862070296604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 882790749182656534) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 118760544075846) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626117) (lf 1080958476085649452) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 6641611579735509680158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622395033) (lf 107762542051396) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522833) (lf 8560118003799113007142) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 105014031999119) (lf 8264843985735028801552) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 7379562416274619760686) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 972854491231944716) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 774708755769425936) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 7084261376612771282968) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166948361) (lf 698136016963354636) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1108004265655992342) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1080949679992627228) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 6641602571436743295004) (lf 105015105872015) (lf 105015105872015)) (node (lf 12617996333166656897094) (lf 14496784472) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 206715971502168) (lf 130857453863016) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 87421443301523) (lf 98961684193332) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 8855301933377975222302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 130852286480464) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 1044943972181000240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 7895963147455695224848) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197728441) (lf 8265006135112823734324) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 7231862345302922264590) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 774702704428941336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 140747891376140) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 118758396592166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 1008893184392585246) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737416622097) (lf 810733700471226396) (lf 35737416622097) (lf 35737416622097)) (node (lf 122609976533143) (lf 135250937339940) (lf 122609976533143) (lf 122609976533143)) (node (lf 25636487262) (lf 891802890870849572) (lf 25636487262) (lf 25636487262))) (node (node (lf 48929945346069) (lf 1008911880586788928) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543145) (lf 783718699776720936) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 666607514862911496) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7969876246530466807864) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 8855220860888101011472) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1008911876090396736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474212521) (lf 8559964871516177481748) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743109) (lf 864780748853870616) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 8855247886883911794712) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845455) (lf 10403086356) (lf 16040845455) (lf 16040845455)) (node (lf 141303419363561) (lf 108863999754296) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004465171) (lf 1080956280485314600) (lf 29139004465171) (lf 29139004465171)) (node (lf 434227) (lf 8265105201110486532124) (lf 434227) (lf 434227)) (node (lf 5973401673) (lf 118757658394672) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 1153029267752779812) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 117660831105108) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 8265105207707556298792) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 1107976776925364232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522869) (lf 8781623064364780814404) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 10478164998020038606868) (lf 7379382255796850196496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1153040260990173192) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869320014209028) (lf 3408255) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 6346382606463792283672) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 747682759421771784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177963) (lf 101165136543766) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 9731956871) (lf 9731956871)) (node (lf 26941189349415) (lf 7379409283991684235292) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610181) (lf 1044920335768289302) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 17181491270) (lf 16443662517) (lf 16443662517))) (node (node (lf 810731505810817156) (lf 900815593925050414) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 1098986071620747332) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408153) (lf 8781623047872106397734) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459918) (lf 6420178585559972954128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548445) (lf 8855301942174068244526) (lf 1548445) (lf 1548445)) (node (lf 7449944167) (lf 6051207674188580175886) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 878297594512916496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 8264852997332330070040) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 738675560435449868) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 101166076067876) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175854089) (lf 783715955963707422) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664260774) (lf 7895981168451274506268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 2015259) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693417238545760312) (lf 16510713964) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825623063) (lf 8855337962174994251806) (lf 3825623063) (lf 3825623063)) (node (lf 6510338135) (lf 1044953871208480856) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 1044953867785797680) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 6641602564839673528336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 8855337974269622157364) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 9002749776382260445198) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 6641611576436974796824) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 747682759824424974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856716849) (lf 17181229094) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731948680) (lf 774711505823563816) (lf 9731948680) (lf 9731948680)) (node (lf 26941055115281) (lf 7379562406379015110684) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002144061571222) (lf 891803996086911014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303352131776) (lf 1098968476816900132) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 466985) (lf 8264952085320225423400) (lf 466985) (lf 466985)) (node (lf 1585320401457348696) (lf 91268592222216) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 1044936275599687736) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 8264952072126085890064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907571875973) (lf 8855446067257749012544) (lf 125907571875973) (lf 125907571875973)) (node (lf 8855486620552901755048) (lf 101165002326036) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11611021453) (lf 900827138058944536) (lf 11611021453) (lf 11611021453)) (node (lf 90671650296583557193433100) (lf 8265006119719660945432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15973728398) (lf 828743699054944276) (lf 15973728398) (lf 15973728398)) (node (lf 140753663541484) (lf 130854232637496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190542357) (lf 864785697394393132) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 7084306415907579953182) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 16510050352) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 9002902910864219226148) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 131948912214083) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532782744) (lf 7379481350381815316524) (lf 105565532782744) (lf 105565532782744)) (node (lf 1876163) (lf 7231952413996934955016) (lf 1876163) (lf 1876163)) (node (lf 3473719) (lf 135253218426950) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 103364630364308) (lf 8855121781696298680336) (lf 103364630364308) (lf 103364630364308)) (node (lf 4094074925) (lf 1080958476085788716) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 7379400274593406222360) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 738672805482364950) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938911371) (lf 900805692213452828) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 8855148809891132719132) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 11007123492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577872102) (lf 15972810832) (lf 16577872102) (lf 16577872102))) (node (node (lf 17044108140563) (lf 1008901984982138926) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447589) (lf 810734799982854174) (lf 103916265447589) (lf 103916265447589)) (node (lf 761883) (lf 972886381565771846) (lf 761883) (lf 761883)) (node (lf 3391773) (lf 1044936275599491120) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 711647911599128592) (lf 352291) (lf 352291)) (node (lf 105565935485086) (lf 963865983540953134) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449927719) (lf 101164599672846) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 900827137522073616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 756688305919426584) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 882790748511567884) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 118758262374436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361882121) (lf 900809546275553310) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 7084333436405832597532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 90170355744804) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753864851644) (lf 2097398) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 7895918115861830975622) (lf 900825483422752832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 170428060811302) (lf 8265105202209998159902) (lf 170428060811302) (lf 170428060811302)) (node (lf 6376054815) (lf 135255903395950) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 1071984262045827120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 99517145063557) (lf 8264916043329066860560) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 7584161865) (lf 1044913185855242254) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887652990688889487364) (lf 734173610880778264) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 7895990173451506008088) (lf 11745468587) (lf 11745468587)) (node (lf 1933508) (lf 85221681266702) (lf 1933508) (lf 1933508)) (node (lf 62129454063665) (lf 14496235568) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82814444134824463330082835) (lf 864783498371137576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695672337) (lf 8855301932278463594524) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1071947981182058534) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 7969822192339821985828) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988180) (lf 963880277192015939) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543157) (lf 8265006128515753967656) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490649) (lf 108860778528776) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506479) (lf 7969885260326791331908) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3195253) (lf 13355901063) (lf 13355901063)) (node (lf 783718705347707014) (lf 8265006115321614434320) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12027736542807803314182) (lf 8265105225299742343240) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 127553281785876) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 963877532842246168) (lf 11611119757) (lf 11611119757)) (node (lf 90673421238059478307602444) (lf 8265042148516679974936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843385361) (lf 85222083919892) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 94563637493795) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579237) (lf 8855193846986918133790) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 891813891691561016) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 1108004266595516452) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850651272) (lf 1080981565829988419) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1414163271698956314) (lf 7084360466799689891884) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 1071975465952673872) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 1286299) (lf 5756068777307456864272) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 891787498379329544) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 8855337954478412857360) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 1080987063388209236) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 828743699055116308) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 1080947480969371672) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884109) (lf 8265105198911463276568) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 738675561106538518) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 16510386244) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 1008900880973979692) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 774706002963824670) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509769) (lf 135252278706203) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375377) (lf 1044926379994775590) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 1288081172555055126) (lf 7084252365015470014480) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12953559197) (lf 7896017207143898185774) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 17181016076) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 734173610343907344) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 1098963530357309448) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 1107976777864888342) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 1008892084880957468) (lf 11745222791) (lf 11745222791)) (node (lf 11142328842871013457934) (lf 8264898035527627112476) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761367) (lf 13154607172) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 134154915053656) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080563219) (lf 864790095440904244) (lf 2080563219) (lf 2080563219)) (node (lf 6936804533563976614036) (lf 864777995511398430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 140750777180230) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 972885277557686320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 175926223011888) (lf 8855446057362144362542) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257831) (lf 16509943822) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 1008885487810928656) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160329) (lf 6641602569237720039448) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 1071941932861472780) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 11140464678) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750792) (lf 107212987596830) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416622121) (lf 8855220867485170778140) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 3129454) (lf 8560036937906308562980) (lf 3129454) (lf 3129454))) (node (node (lf 1253401) (lf 107215269298240) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 774711500521963560) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 78074452492296) (lf 1827031) (lf 1827031)) (node (lf 3375401) (lf 135256305729584) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 783705505637187600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 6124994653782087483412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537246859) (lf 783715955561054232) (lf 10537246859) (lf 10537246859)) (node (lf 8633859947400709554314) (lf 810731501447970840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845511) (lf 135250333253646) (lf 16040845511) (lf 16040845511)) (node (lf 13577312604388730732592) (lf 2015280) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 1008898686447255592) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 963856087936303132) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348809) (lf 107762541953072) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 8560172045895129923620) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507029) (lf 117653516222499) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703145) (lf 963862685006069800) (lf 106115288703145) (lf 106115288703145)) (node (lf 876645) (lf 16509894664) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 140750642348100) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 1286173) (lf 6420151563962208682000) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 8855301941074556616748) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 1044909887320621064) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 8265105194513416765456) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 698139315229851656) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144620) (lf 90170020102166) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879765196806) (lf 878288799225069596) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1062952877763674252) (lf 6420178592157042720796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 891797948437413910) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 127556637229126) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 1080971124496269356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866687688) (lf 972885282054144068) (lf 123159866687688) (lf 123159866687688)) (node (lf 3490067) (lf 1107986674543427622) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (node (lf 855771350710796430) (lf 8855139796094808195088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548469) (lf 864786791604420654) (lf 1548469) (lf 1548469)) (node (lf 16443547813) (lf 1153040261258608652) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 774698305241579536) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 7379409281792660979736) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 698139315498287116) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 1153040261929697302) (lf 1941677) (lf 1941677))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 103366625961301253300994070) (lf 15570526312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 206715971502136) (lf 134155988795496) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118207768879251) (lf 963869282075574307) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 900806792530427934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321693) (lf 134150821412944) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 118753162035248) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 8264898028930557345808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 8855301945472603127860) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 7305649321597894688782) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 1080943082922598416) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560118005452542083208) (lf 7895981166252251250712) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 698140415144149006) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856946225) (lf 127554489745446) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724123619464) (lf 1008913529518686238) (lf 79724123619464) (lf 79724123619464)) (node (lf 62126769446959) (lf 7896017197248293535772) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116066455) (lf 140748495478820) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248952545) (lf 972867685371478052) (lf 17248952545) (lf 17248952545))) (node (node (lf 31337759301641) (lf 1008911876090257472) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 7895990182247599030312) (lf 4362543129) (lf 4362543129)) (node (lf 53332555800657) (lf 82472499068936) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440941) (lf 8560172056890246201400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 7084360451406527102992) (lf 3154452519) (lf 3154452519)) (node (lf 97926681115941660810297348) (lf 1080969471202066496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789159081) (lf 90169885884436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731940485) (lf 864774695835664408) (lf 9731940485) (lf 9731940485)) (node (lf 26941055082509) (lf 7379562404179991855128) (lf 26941055082509) (lf 26941055082509)) (node (lf 15973728454) (lf 738675560972320788) (lf 15973728454) (lf 15973728454)) (node (lf 141303419347177) (lf 12348686392) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190509587) (lf 783720904101576748) (lf 46731190509587) (lf 46731190509587)) (node (lf 417811) (lf 8855401011470265925660) (lf 417811) (lf 417811)) (node (lf 48934106505241) (lf 127553751547952) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 7969885242734605287460) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 123151745450051) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532881064) (lf 8855446054063609479208) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892581) (lf 972852292208689160) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 1153040265016705092) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606860) (lf 684626313834856464) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 8855337969871575646252) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 1108013060809621512) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174537) (lf 6420169582758764707864) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 85221278351368) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 118757322850326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 711654508668895260) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 1071941933532561430) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 14496235600) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733704834072708) (lf 900827139535339566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025331) (lf 8855220868584682405918) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866572952) (lf 135253084823620) (lf 123159866572952) (lf 123159866572952)) (node (lf 3424537) (lf 1108013062822887462) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 6641539514444890226704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 900815588623450158) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 90169483231246) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379382255801213173892) (lf 810737552788455440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 8855148807692109463576) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927727) (lf 107763145932836) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071952929991475342) (lf 8264916049926136627228) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415315) (lf 2015387) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248985325) (lf 16510730350) (lf 17248985325) (lf 17248985325))) (node (node (lf 118208171532435) (lf 1008913530995081268) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825524759) (lf 963857187447930910) (lf 3825524759) (lf 3825524759)) (node (lf 794719) (lf 1071975468972752984) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 1071975465952673840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 7084324422609508073488) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 963869282075836468) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584161895) (lf 7969741115451901263886) (lf 7584161895) (lf 7584161895))) (node (node (lf 24740957888517) (lf 734172511369134104) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485291) (lf 7084333434206809341976) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 85221681004558) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722695761) (lf 12348489776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731932296) (lf 878296496611885096) (lf 9731932296) (lf 9731932296)) (node (lf 62125695672361) (lf 864776895999770652) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 91269867634726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 135250936463396) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 1080969471201927232) (lf 48929945329673) (lf 48929945329673)) (node (lf 466969) (lf 8855247895680004816936) (lf 466969) (lf 466969)) (node (lf 1585320401457348688) (lf 9127198728) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 140749837041720) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 8855247882485865283600) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026930679425286276) (lf 963880277192114248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 107762072190996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049477) (lf 89620398899224) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 8855301930079440338968) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130856783495310) (lf 828747553519894548) (lf 130856783495310) (lf 130856783495310)) (node (lf 140753663541480) (lf 134152767569976) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801155093) (lf 900814494413422636) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 7379454321087469649950) (lf 16308920467) (lf 16308920467)) (node (lf 53332287332377) (lf 17180262427) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 1107994370990719012) (lf 3326217) (lf 3326217))) (node (node (lf 972861642219094152) (lf 131954482479188) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 783720898799976492) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 7305739390291907379208) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 140750776565830) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 103364630364300) (lf 5829873768000938803216) (lf 103364630364300) (lf 103364630364300)) (node (lf 4094074909) (lf 8265105209906579554348) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 9395634188) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 734170311808974864) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 702645110390882328) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745223) (lf 85221278613512) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177957) (lf 6789140491931134230550) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671480971) (lf 900827138327379996) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810471) (lf 6641584557038233780252) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 11141341222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577872086) (lf 2015312) (lf 16577872086) (lf 16577872086))) (node (node (lf 1677910035) (lf 1008901980485607470) (lf 1677910035) (lf 1677910035)) (node (lf 101716973625493) (lf 7896017198347805163550) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 1044943975603830854) (lf 778323) (lf 778323)) (node (lf 3440925) (lf 1071957873766367280) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1008901980485746734) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 9530114062) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399556) (lf 89619862028304) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 7895963151853741735960) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 891797947766325260) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194343) (lf 127554355527716) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398541) (lf 900806791725080606) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189365801) (lf 7379481341585722294300) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415303) (lf 828752501791981604) (lf 135804250415303) (lf 135804250415303)) (node (lf 17181868220) (lf 747687701318516772) (lf 17181868220) (lf 17181868220))) (node (node (lf 963857191877664914) (lf 900827140743299136) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 170428060811286) (lf 8855401012569777553438) (lf 170428060811286) (lf 170428060811286)) (node (lf 778271) (lf 140753461534830) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 135255500324912) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 8855211853688846254096) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 8855401024664405458996) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 135249460068366) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321394720907) (lf 711652308504789016) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 8264925054926368129048) (lf 11611234443) (lf 11611234443)) (node (lf 1605772) (lf 972862741193359374) (lf 1605772) (lf 1605772)) (node (lf 13577312605488510992464) (lf 15570108464) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 900812295390167080) (lf 10134659219) (lf 10134659219)) (node (lf 35737416572945) (lf 900805693018800156) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287348821) (lf 1098969578946330662) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 8560118002699601379364) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252196339615170568) (lf 963880284506996808) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 900812290088566824) (lf 3825639465) (lf 3825639465)) (node (lf 15101313240) (lf 9127460872) (lf 15101313240) (lf 15101313240)) (node (lf 3178801) (lf 8560181070686570725444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583082487970) (lf 8855301925681393827856) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 98531217821732469624815622) (lf 8855401035659521736776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 6346382602072256233604) (lf 1008889885857439768) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 8855337958876459368472) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 972862741596012564) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 13153992772) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 94568939421740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 6420241643651337650206) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 101165472284728) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 1153040262869221412) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1080981571400237142) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 135254426452048) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 1302683) (lf 5829855753602429288464) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 864785692092792876) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 7969885227341442498568) (lf 1990819) (lf 1990819))) (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 963849490866536464) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503909063) (lf 8855446079352376918102) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712109) (lf 972858889278455828) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 25840603750407) (lf 1080971123154092056) (lf 25840603750407) (lf 25840603750407)) (node (lf 846771849111306380) (lf 8855401009271242670104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 747682760361295894) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 17181474884) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339658901) (lf 1008913530458210348) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 140749837656120) (lf 123709622509721) (lf 123709622509721)) (node (lf 3408145) (lf 135251070681126) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1288081172555055118) (lf 7379400270195359711248) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1581245) (lf 8264952088618760306734) (lf 1581245) (lf 1581245)) (node (lf 15906676933) (lf 738667307924226060) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 878288798419763216) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061833) (lf 6420178589958019465240) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 135250333204488) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 972859988790083606) (lf 1941733) (lf 1941733))) (node (node (lf 11745353871) (lf 1008913529384468508) (lf 11745353871) (lf 11745353871)) (node (lf 11142328842871013425166) (lf 8855193845887406506012) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 48934106587207) (lf 13288824902) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852466233) (lf 16510550104) (lf 7852466233) (lf 7852466233))) (node (node (lf 2080563207) (lf 900818886352863267) (lf 2080563207) (lf 2080563207)) (node (lf 9002857885867424759972) (lf 7896071241543333707806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 118757658394704) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 1044942872669356080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 864790090139303988) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577847527) (lf 6125057700878335901710) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 7084324427007554584600) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 1098963530625744908) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080995317913796782) (lf 101166210285606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10035389090457605734408) (lf 963877533244899358) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189333009) (lf 7084360458003596869660) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116164759) (lf 1071946881670430756) (lf 135804116164759) (lf 135804116164759)) (node (lf 3129438) (lf 1107976778804412452) (lf 3129438) (lf 3129438))) (node (node (lf 13745439023113) (lf 963875884313002048) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 8264916056523206393896) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 639585917098639368) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 17181884464) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 7895990169053459496976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 8855337980866691924032) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 675621311187435540) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988683) (lf 878297595049787416) (lf 11610988683) (lf 11610988683)) (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 140747891392526) (lf 14966907023) (lf 14966907023)) (node (lf 132507192107241) (lf 2097200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 1008898681950724136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491159056) (lf 1008892084881096732) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6510288983) (lf 108862053597232) (lf 6510288983) (lf 6510288983)) (node (lf 3482023) (lf 8707745998485074772004) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462601) (lf 117658683621460) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 1008898681950863400) (lf 106115288703129) (lf 106115288703129)) (node (lf 876647) (lf 17180983304) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 8560262135479863541828) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 10478020865789331144716) (lf 6641512492847125954576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 900814489111822380) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 140746615816200) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 8855446040869469945872) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453701) (lf 10402988040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639371844329750572) (lf 91269531746326) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 9731956875) (lf 756694358065217564) (lf 9731956875) (lf 9731956875)) (node (lf 1062952877763625100) (lf 6641539521041959993372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 85222218137622) (lf 16309182611) (lf 16309182611)) (node (lf 64328208916533) (lf 134153707094086) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 702645114753925252) (lf 810743601377476654) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593222676) (lf 7379481342685233922078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687640) (lf 1044942876092203076) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178773) (lf 7969876236634862157862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 999886538786652302) (lf 6198817656675055681552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 6051198666989325418510) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 878296495001272336) (lf 110512261177481) (lf 110512261177481)) (node (lf 89464347826477860678582308) (lf 711652309645639704) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333810761) (lf 698140415009931276) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 774708756708950046) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458745999) (lf 7379472334386467536924) (lf 131404458745999) (lf 131404458745999)) (node (lf 12617996333166656897046) (lf 15838961772) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 206715971371064) (lf 16510681192) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 87421443301511) (lf 1008905279020367907) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 7896107270340352737310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820701) (lf 16510050384) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 127550328799280) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 8855193839290336739344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 900818887158333492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 7969732108252646506510) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 1080953530431176720) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 8264916047727113371672) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874296258756) (lf 10403037198) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856913489) (lf 130853024677926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724123619464) (lf 1080953531370700830) (lf 79724123619464) (lf 79724123619464)) (node (lf 62125695688721) (lf 8264952078723155656732) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571270) (lf 91269867372582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952513) (lf 1044925280483147812) (lf 17248952513) (lf 17248952513))) (node (node (lf 48929945346057) (lf 1008913531800387648) (lf 48929945346057) (lf 48929945346057)) (node (lf 532537) (lf 8264925063722461151272) (lf 532537) (lf 532537)) (node (lf 12986944728738600517712) (lf 675614714117668872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 891813886658396216) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 3154436103) (lf 7379508356586416799760) (lf 3154436103) (lf 3154436103)) (node (lf 15369576645) (lf 8265105220901695832128) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 91269397528596) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293082253) (lf 900809545872900120) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 864774696976515096) (lf 59926672416805) (lf 59926672416805)) (node (lf 14899789966) (lf 747682760227078164) (lf 14899789966) (lf 14899789966)) (node (lf 1153054011731837160) (lf 118759604551736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496389) (lf 878297596391964716) (lf 15944596496389) (lf 15944596496389)) (node (lf 942131) (lf 8855446047466539712540) (lf 942131) (lf 942131)) (node (lf 5973401625) (lf 130852286480432) (lf 5973401625) (lf 5973401625)) (node (lf 3211529) (lf 8560181053094384680996) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 123158389325908) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 6641611587432091074604) (lf 105565532881048) (lf 105565532881048)) (node (lf 1925349) (lf 1044909887320358920) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 1108013064836153412) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 7895891089861657165840) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 963864884029325356) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 140753998249992) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999399) (lf 6641530511643681980440) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852103) (lf 828747552714588168) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941739) (lf 16510009366) (lf 1941739) (lf 1941739))) (node (node (lf 10671497359) (lf 864780749122306076) (lf 10671497359) (lf 10671497359)) (node (lf 61026184060967) (lf 7895918118056491204636) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 1098963531296833558) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615604) (lf 15570108496) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733705035423876) (lf 963865988708352046) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 140750642962500) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 1108019659892752422) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 7896107279136445759534) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 91268994875406) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 864780748316999696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 85221546786828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503521126143666995246) (lf 108862657576996) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44533509398543) (lf 864780749256523806) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176664260750) (lf 8855211860285916020764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 2097307) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248919741) (lf 17181818990) (lf 17248919741) (lf 17248919741))) (node (node (lf 118208171532423) (lf 1080962877555081268) (lf 118208171532423) (lf 118208171532423)) (node (lf 3422871575) (lf 1008893184392724510) (lf 3422871575) (lf 3422871575)) (node (lf 6510338079) (lf 1071984265065775208) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 135254426452016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 95119098552453) (lf 7379472327789397770256) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 1008905279020630068) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274537) (lf 828740400520232974) (lf 7047274537) (lf 7047274537))) (node (node (lf 80999653353768227677749252) (lf 702645109250031640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468875) (lf 7379481339386699038744) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296242312) (lf 882790748645785614) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722695729) (lf 13153894448) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 783718705078321192) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 7896071240443822080028) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798002144061472918) (lf 972868789379727398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 140748494602276) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 109956800512067) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 864783493069537320) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457315920) (lf 101164197019656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408175) (lf 8560262128882793775160) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 7379562399781945344016) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1008916274136907848) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 9932767252) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10537246853) (lf 83568521404440) (lf 10537246853) (lf 10537246853)) (node (lf 90673421184014633310388236) (lf 900803493995544600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192777) (lf 882790749048438804) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 16510287928) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 900814488306475052) (lf 29139004465157) (lf 29139004465157)) (node (lf 1089970077883973778) (lf 756691604454309918) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 17181138992) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 8560262117887677497380) (lf 3178765) (lf 3178765))) (node (node (lf 7969822186296669536392) (lf 1008923970718318659) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 828737103596027912) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 1153040265150922822) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 846763051944411276) (lf 6346382602065745772560) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 8855446056262632734764) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 101164465455116) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 878285499884830736) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128485) (lf 7895909108658213191704) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964745) (lf 972862740790706184) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 7305649325995941199894) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 85767544659996) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 7379454319987958022172) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 393243) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 2097232) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 2080579607) (lf 1008913530592428078) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 8264952079822667284510) (lf 134702591025317) (lf 134702591025317)) (node (lf 778267) (lf 1071965573368102982) (lf 778267) (lf 778267)) (node (lf 3473693) (lf 135252278706224) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 8855148803294062952464) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452080) (lf 1080959575597416494) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040927463) (lf 118756785979406) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 79170474893328) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 8264898033328603856920) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 85221547048972) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 134151425392676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44533509398537) (lf 900827138461597726) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622125) (lf 783712102706954268) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 882795697320525860) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181802684) (lf 6789149506826970382372) (lf 17181802684) (lf 17181802684))) (node (node (lf 963853893275631750) (lf 105558753935395) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 170428060712982) (lf 8855446048566051340318) (lf 170428060712982) (lf 170428060712982)) (node (lf 15101321431) (lf 17181884571) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 140753058463792) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3211625) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 6641611572038928285712) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 1153040261392826382) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 756694357796782104) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 8855220865286147522584) (lf 15772000427) (lf 15772000427)) (node (lf 15839297676) (lf 1044920335231418382) (lf 15839297676) (lf 15839297676)) (node (lf 13577312605488510992432) (lf 15838576688) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 92369916166184) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446953) (lf 7896107269240841109532) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106603593) (lf 135251071557670) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 1107986674409209892) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560971784) (lf 1008916274136809539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825639449) (lf 7896107275837910876200) (lf 3825639449) (lf 3825639449)) (node (lf 140752589668568) (lf 118756383326216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211569) (lf 1153030369411907652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 900799095949033488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 8855446071655795523656) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 1008889885857701912) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 963853888913047576) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271053890756680) (lf 1044920335634071572) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577880243) (lf 118760409858116) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 94563637682220) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 6641602572536254922782) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287234073) (lf 972878684984377400) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 1108013062688669732) (lf 3211535) (lf 3211535))) (node (node (lf 237595) (lf 1080987066810892384) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 810742496564248620) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 882780299124572168) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 140751984590928) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 6198790635077291409424) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 7896071249239915102252) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1153030365385375752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 1008885487811330064) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 698134917183275016) (lf 14430036103) (lf 14430036103)) (node (lf 62129722662957) (lf 1071938082557001748) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81604190059559036492267526) (lf 734173611149213724) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062952877763674276) (lf 8855446045267516456984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7718232147) (lf 85222217875478) (lf 7718232147) (lf 7718232147)) (node (lf 64329148440629) (lf 13288210502) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516071190661) (lf 1080958479508570156) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 8855211861385427648542) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441666201) (lf 891820488761327684) (lf 119311441666201) (lf 119311441666201)) (node (lf 3457297) (lf 140748628820006) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 1288081172555022350) (lf 702640712344371216) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12685058221) (lf 8855247898978539700270) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 738667310071709708) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 878294295977984016) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728186064937) (lf 6641539518842936737816) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333745221) (lf 140747891343368) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 135249996939286) (lf 15906676909) (lf 15906676909))) (node (node (lf 6420178585566483398790) (lf 1080953531236483100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 6420241642551826022428) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 1269840) (lf 48934106488855) (lf 48934106488855)) (node (lf 7047159865) (lf 17181638744) (lf 7047159865) (lf 7047159865))) (node (node (lf 5838725143) (lf 900818886352986164) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 8265006123018195828766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14899888282) (lf 127553751547984) (lf 14899888282) (lf 14899888282)) (node (lf 3440927) (lf 108857020432432) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 756683907872915472) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744825) (lf 7896071253637961613364) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 6789140487533087719438) (lf 16040911047) (lf 16040911047))) (node (node (lf 765696608578928779) (lf 1008885487811190800) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1044936279962468516) (lf 7379472332187444281368) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 135250333237260) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 11140726822) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 1008895937332641822) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695688745) (lf 7379508363183486566428) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068487) (lf 1098968479434702884) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636487262) (lf 828752495148138532) (lf 25636487262) (lf 25636487262))) (node (node (lf 31337759301653) (lf 963875879145463872) (lf 31337759301653) (lf 31337759301653)) (node (lf 466997) (lf 7379481348182792060968) (lf 466997) (lf 466997)) (node (lf 1826975) (lf 5534689829625983565832) (lf 1826975) (lf 1826975)) (node (lf 3375405) (lf 7305793459875714990136) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 8264925050528321617936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868501719538221060) (lf 963875879145603136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789388457) (lf 7969669061156398088212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720901) (lf 810737553325326360) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 8264952076524132401176) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040648847) (lf 698140415546802196) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363565) (lf 107764488110136) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 1008913530189774888) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1080949679992766492) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 10402529328) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 9002893903664964468772) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507017) (lf 117653516222531) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 1080956277062533160) (lf 101716973658265) (lf 101716973658265)) (node (lf 843843) (lf 7969741112153366380552) (lf 843843) (lf 843843)) (node (lf 3506485) (lf 8707836088069808390212) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 7084234350616960499728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855787295240175770) (lf 7896107278036934131756) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047258149) (lf 8560262102494514708488) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 5829873772398985314328) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964805) (lf 738675560167014408) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639371844329701420) (lf 10066722838) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 7084261378811794538524) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 972862741730230294) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724904574675183108148) (lf 16510402630) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 810733705035423890) (lf 864786796906020910) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740197) (lf 783713202218582046) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 1071964473856475204) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277077) (lf 8560262118987189125158) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 999903581552459926) (lf 6346391609265000529936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548461) (lf 8265006131814288850990) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 82472901722126) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 783715955024183312) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 7895918115857467949080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933703852041) (lf 10403020812) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 11006246948) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361898509) (lf 878296495940796446) (lf 44531361898509) (lf 44531361898509)) (node (lf 855780147877691534) (lf 774704903452196892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996333166656798742) (lf 15973179502) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 206715166064696) (lf 17181769832) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 118208171548823) (lf 1008905283517022260) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825623079) (lf 8265042151815214858270) (lf 3825623079) (lf 3825623079)) (node (lf 1826911) (lf 17181139024) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 17180524592) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 6420241635954756255760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8265042163909842763828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 8560027918612425900046) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 1080943082922860560) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044936279962452104) (lf 8855211858086892765208) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 972888033719779464) (lf 738675560569667598) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856913457) (lf 16510140454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731948684) (lf 1080971123556745246) (lf 9731948684) (lf 9731948684)) (node (lf 35737416605737) (lf 8855247889082935050268) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191327264458147414166) (lf 882796796832153638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248821441) (lf 1071946878650023972) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846103) (lf 1080969471201902627) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825541145) (lf 7379508369780556333096) (lf 3825541145) (lf 3825541145)) (node (lf 12986944728738600517712) (lf 90169080578056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506477) (lf 8560181064089500958776) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 6912598055) (lf 810727103401459728) (lf 6912598055) (lf 6912598055)) (node (lf 13490495621) (lf 8855401031261475225664) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461608) (lf 9932505108) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537279629) (lf 900803493190197272) (lf 10537279629) (lf 10537279629)) (node (lf 59926672416781) (lf 7896071238244798824472) (lf 59926672416781) (lf 59926672416781)) (node (lf 15973531790) (lf 85222083657748) (lf 15973531790) (lf 15973531790)) (node (lf 132507124990184) (lf 127555697705016) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 6346436652957855711262) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 134150821412912) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 8707755005684329529380) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007049) (lf 131952334995540) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716906541208) (lf 7084333445201925619756) (lf 101716906541208) (lf 101716906541208)) (node (lf 1990885) (lf 1071931485487235080) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 972886377069412422) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 86321998758028) (lf 8264825971336519286800) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575901) (lf 1008900880974118956) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 78074720927756) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 7084252369413516525592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 882790748243132424) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 6125057705276382412822) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745239183) (lf 864776894858919964) (lf 11745239183) (lf 11745239183)) (node (lf 61026184060943) (lf 8264852999531353325596) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 140747891458070) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 15838576720) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 7379508364282998194206) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 108862053679174) (lf 761939) (lf 761939)) (node (lf 3375389) (lf 972878680487821360) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 7379409277394614468624) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 8855337970971087274030) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 9529851918) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 864770297789153296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 7379454317788934766616) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 828747552983023628) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175194347) (lf 11006509092) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175837705) (lf 864777994370547742) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122610110881991) (lf 747687708499165220) (lf 122610110881991) (lf 122610110881991)) (node (lf 17181868268) (lf 16510779508) (lf 17181868268) (lf 17181868268))) (node (node (lf 711652314142883974) (lf 1080962874132160564) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1396146674166186006) (lf 1080950779504394270) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 778327) (lf 1099009161364930670) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 140751984590896) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 125905692598437) (lf 774698306382430224) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 1080962874132299828) (lf 565315) (lf 565315)) (node (lf 7047258153) (lf 972855590743572494) (lf 7047258153) (lf 7047258153))) (node (node (lf 9887580933094851559428) (lf 878287699444989976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7181033515) (lf 783709903683698712) (lf 7181033515) (lf 7181033515)) (node (lf 15906414733) (lf 891797947900542990) (lf 15906414733) (lf 15906414733)) (node (lf 62129722499121) (lf 655408) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1543675923) (lf 810740302842593320) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 8265006121918684200988) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 1044926383417786406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 7305739405685070168100) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846089) (lf 109964249694280) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 7896071247040891846696) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401323098192) (lf 107761266884616) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457327) (lf 891820483728162884) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 864770298930003984) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027664485213765386246) (lf 1080973869248577608) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992018976014504) (lf 118757188632596) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11610988677) (lf 107212584943640) (lf 11610988677) (lf 11610988677)) (node (lf 90673421238059478307651596) (lf 7896107267041817853976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750363153) (lf 891797948303196180) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 17181376568) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509573) (lf 900827139401121836) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 8264898036627138740254) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 882806692436803640) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 8707836070477622345764) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850667656) (lf 1008923977362178134) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 8855220876281263800364) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 7969822176946659196936) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1044953867785797712) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 6420169578360718196752) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 7084360467899201519662) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 9395896332) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 734172510832263184) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 8264843990133075312664) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974509) (lf 8560027923010472411158) (lf 1974509) (lf 1974509))) (node (node (lf 96217938911367) (lf 107212853379100) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142049619144025096206) (lf 756690504942682140) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 102762974708232082422267924) (lf 1269808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577773782) (lf 127557845188696) (lf 16577773782) (lf 16577773782))) (node (node (lf 47830836387863) (lf 1080959579020197934) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 8855247890182446678046) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765570287955020955674) (lf 1098987171132375110) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490077) (lf 891820483057057840) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 6346436645261274316816) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 8265105211006091182126) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 127552879132686) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 107212048072720) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 8855193843688383250456) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 972862741059141644) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194287) (lf 16510124068) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035244958226898321416) (lf 89620801552414) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 7895990175650529263644) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415255) (lf 891802896575283236) (lf 135804250415255) (lf 135804250415255)) (node (lf 16376496316) (lf 7305658340891777351716) (lf 16376496316) (lf 16376496316))) (node (node (lf 963857191877664902) (lf 105564055699520) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515577) (lf 6420241649148895789096) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 135255903027248) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 7084333429808762830864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 900825484228100160) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 140753998299150) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940491) (lf 774708756306296856) (lf 9731940491) (lf 9731940491)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 1933452) (lf 1071941932995690510) (lf 1933452) (lf 1933452)) (node (lf 13577312605488510795824) (lf 15972810800) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 963862690173468712) (lf 14161191059) (lf 14161191059)) (node (lf 62125695639569) (lf 8265042150715703230492) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973401685) (lf 140748629696550) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 8265042157312772997160) (lf 4362543145) (lf 4362543145)) (node (lf 17181712606) (lf 127552476479496) (lf 17181712606) (lf 17181712606)) (node (lf 3244337) (lf 972885277557784644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271621) (lf 3408249) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035920284480454790) (lf 7896107262643771342864) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503794375) (lf 1008923970718318676) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 16509992980) (lf 16040943787) (lf 16040943787))) (node (node (lf 25839664226315) (lf 1008913529116033048) (lf 25839664226315) (lf 25839664226315)) (node (lf 130303739125901) (lf 1008889885857841176) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271052884049936) (lf 1071941933398343700) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 963877534184423468) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 1044936279022436408) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 828753594659766310) (lf 3244303) (lf 3244303))) (node (node (lf 253979) (lf 1080987063388209219) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7896017206044386557996) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 1108019664724590702) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20568788814a2cb00bc8a95163809a458a855c6432155458e2628472a2c30c4c138515f8ee6200c4129106a2bb420c40f50e1a1c21f028adc39f0321456632288730a7317f436245358a7214d42d35157a1aa216a8aac31504e1454e22b86150a2211aa870c803104a11e22aac461097a43822a9c5530b4215528a8c6f50c52181a8a7c51308d545362c9847d0b19452e31490e2a06f117c81b4e27805a00a4713510f808a006c061910f081d45260468771908e1dc28a3c1e700d602da8a2c64b00de12228a1c61d0ce5430611a90c0a2831ef43bfc87b0efd44fe29e8488a27b003400481b6a27708dc149827121fe02321d6c2c3099602e21d4c3ad07fa0ea289cc5c308fa1532840c07b210106fe2df85de837706fc00a81baa26f44dc89c8ebb053e3bba89cc2a305563ac289bcddf1baa0a846e75135847a011c12f4e938b6a42d2730ce611cee3bb40e38e929cc344d473881cf1cc144d60ea81c91d2140ee00d80e320751f3643a87cc8fa320443e8513385a60c8a898c62d04cd44be33d86c4a25b030407d423188020fec2e08230a257046c012512987560fb2893c6ad09d50a0621b8280a24b1814012512382b606e2890c5eb223f17b43625029a0520c8a430c80310c144760ad8190a2370304093471f8b86169a38dc71b0bee1c7a827c205209e169a88cc23f0c9a0a02847c433211d200644c83f91022200288bc3bb222b224c3f7c8830fdd422e21b908a8437080c10d511388661b12888c5c10bb521e640f888910f1443e1c8818aa15b42b47dd42db84820b6c01250e780b6439a886d01907d2062a885c4330895442600b8606a20f18ec23cc45908f14416200840d0609440e026818ca20308fc3248606a1ff40cc3b550fd82c614d428750fb899219b287cc5bf09d943de15b864900da09f287ac069217d370609d813d1b8143ce04587b18f6243c6444876c8fbf21ec3ef50ef8cbe09c4876d03310b543ae44387daa1d3435441450e788b211e4045881d903a221c3b550e585b20cba419c8831065438e22f84c721c3010c23950df8c0e1bec2d350dd898a19b286dc63d0cdd436642585d0a1af105c22048818e5a1d8e3b1888088d3115c23450d5910e2072869d0d321aa3b2c1428ebaa1ab0a741488eaca1a73abc76d828b1d85001600280d8849f08d412750d180d602ca867c06900de13b2866c4fb0db5432e31e866ca19308fc3248607003209fa863c4570c1a128c23450c58ef21eca861c5bf0bb51bde37b85a6a1830dfc307803704a142fe16c80c5024d42f685e813b025a38ea85ece17026a387a85dc15b031942d685a85d0a17307fc0ce8222a16f174c85ac4430eb32144429880c845f081411744558a5a41f43d341958e761cf437a86230c0d063e0c7800d0329114e11e80410c560e7415e8264817711541fd8452817302ec00480b88eaf1db400387590ead42ce2e990b18e8e42be80d88488f27220c3c950ad9f6a1c9c7ce50ab847e0ae413f50a98c1e093a853c13702723b5a852c53b0911428e3259090a14301340c8509f88be08f4027802490cf221c433509d8a86169a66fccdf0b4d20664238818a13722243d850918dea1c723dbc37707d91d863b087b6818f082406347ad84aa00923b4c7ad0ba61da442a47a3a1221e8a84cc64d04fd425e11f8280a12b05840db509382b606da848c88f1091423e16c8334a11b139c783508b8b8e08140928230a11308fc3278280a10f108c228477990f61de283dc42508a121ae101907a8f1f21ac3c7486590f62192842c69f0d5630723f4c7690fd1420e4448814a103193c13f4839911e20e283fc79910951f2644587c8907b214c41e507d8ec620ea3f9c83d10a61fca836c20320d941ee211821aa0f3206442387b4a0ef108482e50758fca220c3cd5073902a222442e50718cb63ee2837c36106962982836c431043541ae32d82471e9937b632d80811bd941a643886de911b223444787e0a0cf0b641984f2b8c7e19b2354c2d90d52095c1834f238bd61c6233bc6770e421c8c77646779dde1c9478f46758cea17ac33b4ef39de63c8c3938f2a90e7191438c4871911a223c43847658eca21ca832c4210895418e1f4844aa02f0f9480b506181ea086a82fc2410486103a82ec2d9061541068208a8306aa304a82dc42f0d561cfa82cc65b0dc1415e3b2878702814156403879991161e62829c3ed1da5414612984270609413e0b1822ea09b201c3f1c88b0fc5412e23185a6a093157c282851ca08f14142965045871e410e16c8427081d41061ab836114a940fe28185a6a07b10a40c28218a077086c10b8429032140e61b483baa06f18a423950358f5e40ce44387b8a0634044222502f8692110a816c1011c6d215e44c843f101f1da440747558eaa215c2f45029a0521d1a815c323205322543ebc8750fad1f4e44787d2a04f056c0125025840a08c2811c1ff06c2110c1129021900a407e44787a2a03b225c3d5c8530f55406e447888ca0330f8c80bc41f089540562138306a027110c808c88d111e2012807c20301f24036216821aa017105c0fe833d0886034440682130ecf1d9c3cf478583fa034410981410f32222c3c250098bfa17b421882190e7e061438a421984060862803c1fd0b56105c108500583fe16d411145d7815e07e22eac5d70b2a1752801c3cb0889) (ReplayFast.packedGroup 6 0x10c03791609ef301bc4474f6f80863d8630f91849e9334fc2d34f3f8b8e08b270cd19108d10e0e1c18f3e8ce301ac0de43838ce20e0c01e8e191d6d19c60358671111e0e0c021800d1d6e3d840f381bc8ce319c479fc06b070600340de4e479eda3cfc1488f488ce33adc1c1800d008600f43388e1983ce027c7238e33025e3862723ca7f21862a0453e855b1d7119c60358e470ce2152c0de81e71ef13d8e83991ae9ebf43b48d746718ce23db42518f5e9c8f12b42508f628b233db47258f3f1e9243bc31a91d12066216c32f91af0c123d7c26b8f6e87070e0c035910f00d6450444783831d6e0a0c15d82c31e7a391c7a38f5700be454424a8f5903ce13b42df8590a3a3017c189863504e146be306865ea337191c2445141a35e45028b0c4890bd646128a0c38300d6474c8a0910ea1d318cc36c847921d214028a0ceb721520a0c75882b723ad443e05b81e51d61042e1389141021519c624b848d1ec50e0e0358eb7221e02dc8a381df23a2223c277919b0c7a0e0c33886e91d810e0e7358eb9077e187c30e8eb307523af428983831899443e035828322c2443c15d888f23ad473e8e78e4d1e9645447a051d79c663ad47568eaf23ab01848a847c18f82441a887d16100d63adc8e881e7016604a48e98e331d763ad475780610c661b6488751d38a963afa8e8ceb90e4e3aea8b0d161235f079c2c751a58b4213b28b0c3bf00d63adc8b0888f23373ae424a8eb4a2c30b1c77990a8a2b7036c0125151a20e18ec18987c0a29f17048124e51a30a18a472850a9a1523dac24b8f749e9b441c31d8313051a1f0641287c104e13d0e8a78f4d051a3d0a8a7c295054e3cea89dc64904f93d8689d8f6b091a3d8289dc4a1092a3d7a887c47910421ffc28085c90b2143be7a486d91ed943762e39024a15312b424a8f6c9de7193c244488f8c821222445c209221d22263268718910f016489d4785883a1e12441c63521dd21ee304919a90eb19148d746778cee3bca42cc1ed22b5214e02a91a490a301648b0484788be4542422c235215121062db8740907f187c86e421183fa0842112c1ff0449093611a824c849708d41254251846a0942109c1fd042508560fe8214841b07f4106420f83fa083a233c45708cd20d61e09038844707fc111422183fe088223dc45908f509c611b82709023129c8a747f590221fd23d0c8110f411e2640887888ffb214c3fe415990a60562416c85310a1200e42988348f2b214c3ca477390061dca3afc8470ebd208e42388228f03211c3c0482790ea209a3e2c8750f891e1e43a87868fcb220c3f247fb91161fea3aec88b0eb9167e447859e8fd7223c3f547ff90f620b23bbc8890eed1d4e44387528bd321642f4459f907e167a3fec8450b3d1fee420859e87f31ffc1fc47f98ff60fe23c5c7fd07f11d763fc83f882b31e2c0ac40078eba001a3adc75b000d1d4e3a980068ebf1d7c003517780c245da1d6c1ef075945162309144850308fc1405131847a44c287bc23f21ed43f623190fca20f019c88350c185424302832c43320c94036101900c82cb081c0b242e384820b8a13ec23f04f909ee11f827a842f080c10b421d84060872133c23d04cd099611e826484c308f41304263847a098a13cc23f04f11226230848886eb090c1ba450f88c6143a12fc23d04bd08b6102822c84670814119422b840a08aa2a5c64b0a9542ae03b90aaa11301ec84451cf80c2019c72251cd83520092186c5e30d690c2618483ff0619472e3148554a3931afc377514f8072453a877c29121dd44a620183fb22511e7e3cf83f910a61ffa8e3c2b7238b01b413fc23f0c9209fa8e1c3770321470603682b721311f0640187c0a3370a9c8cd51bf8b8613b28dec6450e2d43be11b83150d9e43ba8ddd0ed0cbd42ce2d990b2a373455c32f51b78b8615428dac23f0c9a09ea8d9c5c709d5426611f9098a363212c418c88b1061453e22b860d229d455622c9154a123193484851af8a721c5a235c45708d546b6215840ea35704ac04551a98c6611e28d3c02b03a6023208ec11d00494556293847a908708dc8aa483b8a52167c41d88831085469631a9160a347183431886cf0cbd468609b808aa33f1bd4048c629012121863b988610cbd46764308772a3371b5432f519783d2465a2a3d0ff010d15062a38540a27f01e489f44e589ca169a2a5c46100f2152c24448639112218a3bdc8870ef521a643d886890df18ec0338237062a21ba3dcc2370f7146660f59197807e02da437c67904e21ad43e0880310dd458e30f916288e7117c0248472a32b02f408447f7911e1fdc1fc516d8c8245b28b0c237051e45828c9c0f9031946462f08478a31f1dcc401882508ef116423b518d83d600fc0595081847e42028c5c1df016d462630e86e921b5461e31f9090a30b117c239518388f24606084877f104143ae31f866e8f7309c41b290eb0f71438631d806721c145be32182bb099245ba8afd15f011945fe33c868aa2fb0e7c0c7517b8dfa1c6289fc64108c212fc89f51798bf217ec012516d8c3e45b22a0c5410b4d4296230863f097e42928bbc63708f145d62f090e6a2e708fc13f51718c8212ec8b7c61f0ce502461cf8714811f023c0008090a2db12ec336516388be458a8b5c63b21cd15262a485a6a2d3045c0a851678f321e92878c4e702a1)) (q (ReplayFast.packedGroup 6 0x99c07c818ea49301cc75e5247805a04dc879922aa14f429c047524580b23d6c1b4924386461f5c3c552418c6a183c36c865e9c93145c7244ebb80e63aea91fc60f005a01543b6876b213640cc422825110a63d6c1b48419063248f63fb87c705ed460601584a9230148ee0238262a4730dfc12552378536185c1c280870f620942907c04b241d3d7e30c8f5ea46b171481252338df20dd2918c07722e548be025862b07420992916c4b9230948ae30791eca45318cc24f802d244f183c430467f8cfe0b8a912c5fd0bda1c52911c60f0c621b3c8dc91eca35700a402a91aaa4430ac4840521f8a7a12e4779486190c2022a90ec62d009e461229bc5370a62169a727c6311c9d486e30c9180a433013481b5217805e439a90ac61723d9484e25d91849d670ad475948438c72210a908c2eb01b1483e15f8621241b0e6c132520987024822905c61d0cd9482630b8250a40f186423452058c6e00a409c90e6a407056c117520180923d828ffc61f23fb131433951fb8c720164099831d23f3022c87f8270a3ef190425f8672a3eb190c33951f380ee3aca8f8c64f04f947be36c84970cbd079e0f390d0a2bb11e48ae8468a3db00cc175824ea3d700e48f4c37f04a1451e26580410582451a8f3c62b04c94796213905ca3c7188426191e18c8219ca8eec0f109b9475e0d58164a3a701ac0f280b6a39f01b475951c38c42098a8e0c433203146e684d885d0cbd464630f8554a30f00ec30c918106fe206c3b08250a303144c23551619c961eba8a8c29d094e45422a4c5430a914556363866ca15318f485451518c32093c83c846a833306643a9514594fe28440cf8a36a2870cf450451418842112c202830aa27718b413150ef80d6079405850a38082097a7bac5c309e13dce84d83c704a13dc603784c301693db62e3822e9ed7010c26480b49ed310a410c4f678076183c7b2c65f10ba3d8e84184689ebf00ec8e182509d2f18d474b4e999d3242227adc635052e09c27acc7ed07753d5e2e487509e8718ec03383150f81119e01c84669e831a8c3774ebd8656192484b4ebb865644ea74cc125037538ce7b18af680cb01948aa427f84fe38ca33ec40f05fe19f47a04e518f9a1e2a70cc5d10ff6212a415c4ff105620a484190d51c3139160309177062e46021c1c5a109e109fe728806d04fe3adc74c8383056e3914759c64322e53916030848b1d763acc75c81ef1c8a3abc7a190e887073a6423a8e5104fe3ac475e84cb1d721c941c14ebd9d623aec3918ebf21223af27a7c5a309d93d368ae91769d6b11d42774e999ca209fc75a8f4f1d323d348e384ee9e9b3d5c3918f7321223dc27a0c0c305c53ad67a08f4d1d693d3e7a78f6d09963daa7a7c4c109863dd274cce9904fd3d3613f84c31d753d0672886511d6743bc8e08ebe9d5b10d42284e519c663ab475b8e451ca209fc2458f41099613247578eb31d720184883831310421dfc0848003103e420c8a98f4e9e8309fc2458e511d5e47541488eba9ca33ab413f8f4d04fe39447a04e9989823ae2728ceb704fe122c2ac8e99099a434c75d86351ca13d4e21a90dc9ea318f430d86e50cdd2a162b2857115093d3e75f91871d793d362618eb49e8717242c64f419d72130475a4383870613ba74cc27f097a3db43908e991ee5119e28984669d3f1e6480343839d7e0e0c75e4e9d8866113a74dc6fb23793a667b8838309dd39463908e511d324744819885b235e197c7b38f690c121ccc7b24e999ea6428c7a84a158afe159450a4e97a3a21b647af4e518d9a1b647a78f5307063d42727c4790d9a46e2726c85b1c9743548834af7806a431a1c1c6f5237909fe13f83831e863a2c57b8f3f1c95392630a846a95ef2bdc0d38e489c9706840ce8bac9c933cfc5554b73956e2f740cf8b728eb71d6c0844e45826a3aba716c61f21c5164631f867284ff38cc13f81ef228a3d0c8a0803d070639242c880a9012639147588ead1c5a475a2c8c1ef1eb6164475883b31d5916460f785911d69392675a80611d6e3aec7578633026a1b6423c88211c8f1ffc27f4e318846086261ac435045509fe719827f228a3d0c1c18c350152024c7188e458c8609f48ee84ee9c630e0c7a19145186a02a413f8e3103d23ad47458eb90a4e13bc31e8c73228639ac28a8ebc9c633ad47188f591e823d2c14691ce9c633ad42c8852717ba3ab47588e2d851a3aba2c8c0611d363a5c7a68e9884ff38cc2c883831e8645140368c35015209fc2774591a28a3d0c8a0803d070645840f485911c6238b47278e451c9a392c31a80670a4e11ec40f9083102239447244591a28a3d0c8a083831d6e30d405485911d5a3a747238f751e960a448e74e478a4e434c5ee45919c8e164274ec05f1d3a3a7c74c829122a130d675b84ef21863cfc8e991e10202464461a8c790d7e13ec63d5161870645828f0d1911759477e1b78164a28b451475f51dd8d7e19d27a1ceb71e864772854c6e90cd93d6e15d806d01693d0e7a190ed09da16fc2c54f43a1da450401e8eb71ec242a279ecf431eb63cf41488f46a283450426d51dda3ba3ad42468eb2a3bb01bc4478eb309463aea3adc77f0eb5476e3ff88169ca31c8472851d98b8208b28e9ca7f23233ad475c85271d1545867568eb107663a2a8a0c043230a443e31284dea1df3aec3938eb0a1db) (q (ReplayFast.packedGroup 6 0x157c8a986330c6a4f342308dab27a62bdc66251538ee2217c8d1917d0ed643548d7847b0d8e1b648a993cca2fb36ec3998db6a2a7191c33d84610ee2217c8d1876b20661db48418dab00b209c418786c488f7016c23d4d17997a36a48d584e719b1345668b93c719910146154802f08ca20448a98d2127b204dc853808b0386014402c82031ab645f46764051a7b204dc045805b214e07340e18207041208fc9eb82b11a2a33dc02893d49a2b080c1028d14a7b3080c6558cc5073e063c0e181e1011a015c65653d78406081409b90a70116070c0e6805b27ae345697a818f073e34529ebd08119ed4f562308024a2cb023c853813d197936ae8b28dab27a74f443998dbca7a3188c37a87331b76357c9e7c67b22014f366d187331b3d4f2e1458d3891e7081c1048d63279233bc28981c911ee23cc01253c9840e080c0c653c7839a429a0dcc207040a14f40dc53c58c1a183c6b1804f1a714f0e12d8304a783016c02c8d65210235329dfc28305560a8c6b0920d1a71449610382090c0644929dec48b23094ee602d829f27714eee14993b983ae02328bcc207041245e26bacd750cdd4ede2d193b58c7a190427553b38c364ec6372866c9aeb1bac6ba53af8c3e13148fa53ad85524df29d5c057038a021a9d4c0bf025a03629d3c4b109ce366a9d2c469102a022a9d1d09b0fb94e869d0804f0086323a9d0cc97008234f29cfc13d026e32f29ced13d1a1100160028086a737081c10281c3038a340e0db8d02a733467404547a38b6a1e8a9cbc317025a0d8a9cac64304f94e4e2588d8899bf337c18b83131ab1337e2d185a519a20c5466f53919a9e0c4c66a538f88c213b29c5c20704124e2a9c6d0ff01154e2e131823d0be200929c4d38509924e1e9c38285053632429c3cd37051e323a9c2d385053a0a4469b53859a860a146ab5383897a12ec164538188ca13829bfd0831c914df631990e6a6f70a748dc884492db081c104896d12d600929bcc2d305ee1f1c80d874884c30e7413053778ae22a229bac7ef10114dce120823f065d4dc62d59278a6df41b40229320a6db06cc0da8024a6d716cc0fe85ab0ff54da62c98552a6cf0e84997536585be0cd29b1c45f09b11a6634c86910c0d4d8638887130c0d4d7e2d9928b215e17429aec5f70bd61c529adc2050b8e048482580250dee17cc38a53598b8a06bc11653578b8a06bc11753558b564d029a9d34909b14d462d59341269f41fc2e8534d8b564d0483f85d28f1317540a0878910a94d2e1a88085810a05129a4c629243246149a3c0f504391e8e11282f98f46174217ac2f907ea0bd29a2d01b203e4c1411286ad01fa13ca9a1c5c309e54d0620e80d104254cfe21a8750a67b044419b533b812a054299cc53709d94cde218873aa66b14142b0851ca667201c21f53318152054a997c62b04cd4cb6381851c866f170c24384f286670cdc2028332a65703240a553298d3e1362993c6f70a1d4c960d881f6a5371d1493a83d925354c8e077906ca64310c410c531f887e4c768088744a63703bc10b53198d5a09a42198330a62f0cec3e553158a160592986c2d302021abc986438d8e160e32989c43320c54c4624384eca61f109439e530d86461f5c44a9304889f107c1f2844ea61701cc13c5309a10213ba983c6af260b16ec3a353038cb60d4c7de438d8832091c1ed838ca60310cc80b52ff8e9e1cf229cc5f70a7141ae1a9906aa5fb0da44008744a5f709cc1f752f98ae22bd297bc2e7070d4bd603b9092a5e71d3c0df52f18e5a49d43a252ef8e92407411052ed8fee1f1c17947cb88320da41e18247070e1f2c17c52eb8c4e0982974c7ef0ff11f663d587d8a5cf0fdc1c452e58d5e1d0a971c6ad022e0cd2970c74d01754b7e2d485710b994b7613092db8c56189c39f52d981de21aa96bc5710a394b56169834105ed4b4e218873c8f971f943e552d187ee0b9c1c452cf8b7a177a966c74b037d1d7e3af85e88d271a743498606a59716dc3a252c9907a14b2963d01b251716cc3a240e9885e4a2a06ec0e901b94b16357874681bb037401252c3821a031a960c625230920de3f48836a57f16ec3a252bd81e2054a95dc65b0e5d4ae613483b8a56f0eec95ac7ef0f4d4ace324827aa5631d1493a872aa55f1afc19847a18f4220da956c80f11094a2e3a5928aa55715c45ad52a98c4e0992371c65b06be1b8a953c3e9013207da951c25325464a963998306a547094c1d252a1884249ba94fd11507714a76076906ca5371c2c396529984d60ee294bc36904d60ee43f788930e894a562de85850bb94a4e2c290c2a52301cc012528f8d5e41a2946c099059d1fc63eb87f0a5171a8439e52898d464a1e078830aa0d341a43a3528586d209ac3c592838fae0c82938c36924e14a06212926ea4d710dc935527f8aca175293ec745203a089293dc6f70e2949e60b78210a4ef1cb493ac763112549ce3fe8896a4e320043a4526f88661142936c179042949ae089914ea4d30fa405d526782260cd241ec83d112d499631582608f231e643c8425f8096097a931c62104c149863c387a8a4bf016424e863b011a207423d525d8c3247b292dc04104c53de62618f78a4b301540988086a4af07448f587b1011d409e0389026a4ab04f404752538c7609c2928d1ed026e43ca927c5e104e149363b8808ea497) (ReplayFast.packedGroup 6 0x1f6c9cf87dd10ce296c9b383a3044e152c0fa82e917f60bac75b8d411a0635143b786d11c8d089e200840b07463bcc2d185a50aa2065c113908897f7080c5968bfb158e05bc67d81d719e50ba6200840b074632c46558cb703a20dfc5704227840a03f40fd8203022e28dc5128a5514da106c1b485bb05d2089a52dc2b9210116462c8855090cf08241038461047e009402684bb213e193c43382b923f9219e10280fd0c9e07ec200820308160e8c84b8117146e289452a8a6d08360da42dd822505d31e943ae82e705d232c23eecd1f09be0c34200840d0412081c84f83050fb64e7c3ee8cbd095e32fc8528cc68fbb168c2788209040e118411f8025009a427c013840108161f7475b8cf905d6219c85583a31af60dfc52881172111219e14d8d0d27561db484d923922e20ae46bd47dd895e422425d8209040e118411f8025009a427c30d864f022e219c6a282eb22aa1f72433c4bb0412081c230823f004a013484f861b0c9e1b443ee82eb1a961bac33647dd8c36296c37587dd147e0a6c8fe8d408fbb1004203840b05720e8c2268a5114a60f046c247db8412081c230823f004a013484f8465190e326c65093a10da20bac8b88c8b0802102c15c8c9507460dfc60186eb194d0c3668f8207041232246438c9b192204ec6d993dd19420c5431c86d109b6427c647803305d60d8c3ee87db2136219c186824ea7bb4f7426d53d99b2a136a6d9cd1f040e08246d94c899a3e081c1048c891b674f449c34c8989b632246d98cb300b2347c9cf82070412427c9ee91651986460e04590ff108532266d98cb3197a347c9cf8c89040e082425284af197232fc84f93dd22c644fc8b28cc3195632b40e285469b674f6464484db27ba460c6d484af1b6642946dc53dd9912365426f5183881a08242d18407040a1ab4198918309e1151e02c854710854f669ec84daa7b741e490353d99a3e4e7c644864109be103410384010412427c25d83051b2a4f6402c93daa7b30824103909f0c364f649edcd531ab234dc36882eb18261bac6af53d98052022c3b787ff0ed640cc421866d0d8e13fc6d44d958dca45b2644c0511a3e103410384010412330464f8da71aae04dc14793d91b6a32246c6909f060a350c16482eb1b2a28fa644d3d91b6a0164147813700521294045876d0ed6420c81984690bc2214464453d980b20a3c09b8029040e0824368831510861ef43df87df0ee20d8c04582eb094a350c84f8d8ca7af052452053d5840e080c025839b03da062a6bfc2a51afd4f366598d591aa236ac6685399805200bc65c522b8c8648aa534ca69272e294c1a08a7aa72f0cf41a58a5a94d3293c534835714bd4e4e31b90e6a6cf0a6c1528d3aa4570ae433750c5a18a036281ad0351085459601680291961389e14d925c9913139c66e48ab80964d9a0ccc8c10ab622fa028d16500a2347c10382092452427c0cc8c87191e326c1758033053a48ac24b87b319321de427393a919110666200840d0412081c0289229213e0c148b2848b1a3e081425982a90962127c9cf8da5197a389c75b8d97046a0bac91584e723361ebc3da814d19b214f43b888ab145e02fc02a8d0d033249628b2c051040e08248b2909f245348a42559392a453326c2518c96a2cb014468f8209040a45946438ca1191e326c36782eb053a48ac09d87b30fbe4e5c1b18c89061e460e0a98126a2cb081c10484b3055212ac258849f273e36246d28cbd1c4e36a475b8d9708be1b3c175922b0f661ed43ef877106c60c546a9823f243e0094686804d275633e2689cdb32346362a028cd1f191a0aa402884df273e344c65f8cbd0db2460c9cc8cb1005a4594723876e9a27082410393d11a253af60dc8d089a27347c646939f00a248a475e8d191a264f32911c32b1a6d3af615485a30b4a3d24923922300b201546ce8d511d7a335a9e9c20704124f4684f84daa79b0aa4923922300aa36cc2738cdaa78f03343a953ad8e66137a689c2a92456491c91187b500aa015c3b890a7038606e468984e7199545968b2808b0386015c9d653998552460c2308207041208f4313909f004a32e4013804b19564e648b293ab03864eb60dc8caca7331db43b8908310be39248d191af198a330c31a867b198e32cc37a9100a307081c1048cbb230618cc02d909f197200bc9bbd399235d48a601493aca30732c465d917d80b648a28a9c08b00b63492848c5a309d5391603388829b5702fc0968e449b2b139c0a64d1780c2460a68ac29d2455332629d909080a3137c0288cc90e4211ea681c207040a429c0e181cd1a05332668f82a909be081c10487210ca6427c68a8cc9198a351c923922300b201546db8d5b1d7a338268ac2a9198e3524923922300b601546dc8da109ce338a664c209040e427c22f82a90e6633246a59247244601649e846539b221ccc6ca40519a3e137c390847b0552014223dcca30e66329a028c4df1a3e1c84393802f1b56014440990832066435442e91a30ca646bc36c8d151a2e454c02d847b0ada02328a9d1531b3d345602c8271069a022a329cd1f09be1c9c6d58051210621748d188170ffe1c8423286510c66194c68a51539b42354437a88889a2b347c26f917d279a345468b84e7027a05349bb85009a2b156437384d51b7a152c68a4dab805e1c84306876d0ee2420c42f846b2346)))) (q (q (ReplayFast.packedGroup 6 0x35329c5c2830b46189c1318301219e01429bbc5a50b46065c2a78d551aa2353c67685270a26072457e5367a27a43ba93ec815234d497601491ab017e489e083876aa3fb0afc8fb51f1808a03ea8dcc207041208fc03d8024a1e743cc12751758406082407d916b809213628aac02f190d44be15581cb011d1f76144808a8bcf081c10487dc820f08dc3bd903304e2041c2f381a30ea5449e14484b10c6a489a87dc5bb044943a624c93a6a19748a49bb8d889c4f04e46574db39ace36a44218d529b0b40842204d799ad6127c6b24d0f80f647c22b5c56b033e343a6a4c49721d134fe68f8d2b0522346a69acd351a9a0aa46ab4d35851e0a5c6b54d0b8dce34d2681c5a309e133ee1898a4099e716ec95f901d2171339668a8cb9a7460d8a43dd19d10f532c624c9204994b0734293925e9947014468f8caf025a04dc66680691919327e01d86191922497264bcc9f192e12442538d98993f361c6c6849b1b15325e64b8d9a993b17c42f98024992f123c6d84c91a0f211a2645cd150c1e46e25dfc4970946361a050d38f0049014602880a1047e2efa5fdc46109d525b6020938a8f031bac337447b9a320a6469040a180a2347c26f840d0802101c104820527a60c143c08c9708f60cc4848812701420a0c9c2861b276e130c33940a1825202846488cae814302844b6447b8f02137c68f80511a4e4f4c200840d060a11ec6458bfa992f1e0423d8401081a4f4c1828d2700a2347c26f8c9d1916325c68f4c9d97f6325e68d83151a5d2fee2d185a509ce32ec7a48d9b05d6345436c87b510322bdc6c38da3192a1b9c4c34781881a4f4c69380511a3e137c203832f17f61e0466f8c97193200cc1758c9b1a2a1ecc3da87791032327457b9390993b4ea40219179225e1b9c6724c9b99ba0c4c6ab4c999a6e0c4c6674c978b461b9426d916d09d91e066938d1f17f604ec203840d065e11ec20093d3060a137c10185a3192e25ac48982eb019a34fc69b8ccf00be136c27881090f021efc6ca8d37270a47446a14c9780a22efe64a84da8143293c0508bbe992b081c104845f008600925fdc47b00a2081c1048cbb08c22fec0128c8f8086136a5fdcd27080e10341978d1f196632a409a8313029e22ba23dc86708ea100420693d3060a349c0288d1f09be2fec8488c8b08f6136a4b9c48d1b1911ee9c2813b040e08240218025191e25cc68c82eb08f602b4454497392e632461758d18991f122c9604c8b89be014430d93b70dca43ec26d4bfb88ea168c6598cb109b62fec66084c9105613aa5fdc285092e254e726924090cf117c26d47dd847a0104012454b881a101c1048205024e139c198447b840e08244a889530049089e23a909080a311ec64d82271b2e016c2a58d1f273e32f402888670b4613ac2768c8b190e354c75d8bfb05061f7475b4c8b844e347c028886709be122c4154c87851e45aa2a5c2070412459484f939888f7137c68f8051044e219c10385a30412152c6438c9908f6323c84f8c97006a123484884ed194e1ccc651861508d2204c86a910719222fee15a8eba88f7347c2a5824508f60a0c9c39099194911ee200840d048a0c142a58c871a3e0bac26f8051044e219c30d82070406082423d8c8b21221b9426d8bfb08be01340128951031a064c1f382c488f7089c2d184eb080210341228305190e347c17584df00a2089c433861b040e0824372863d09b6117c33684c508de3274012897b0a2a11ea415c61b1929152e26f8d1f00a2089c433861b0a96122c24c882b1b3a325637290ca9057168c893454b9a3e4e7c26f8051044e219c30d82070412152c65d805b192a0a0c147829b196632c484f8829273232e4363882a992b016c1038209192a32c484f93991972022c3b6908322ea11a264ac05b09be186c68f802d01161db43b5876f210643543ff92071972328466186e517f6441c659454b89b6152c64a845f0802103412283051a3e4e7c1038209193e00940a988a8993f10042068245060a347c14d8029273e089c101804d08de2cb46068c9f19ee05c40bc808f0f62092a64fc29b0052016c3ee4c959a3e0144113886709be168c2d293d31e9232541418c9f270d325602d8029273e186c902808b1a8a1dac37290d51929322614185a31ea213aa414c6430cdd152e68f8051044e219c175854b0ed6435441493d31911328636884fe9913168c2d28f491a76322415c8c9fa1323522414c54b0ed6435468f82eb09be014411388670c360a94414920527a635143728c9589b62fec644d1071a6d2fee22f863d040e082411f802508de19b2414c2eb040e08249e88d3e8a97347c17582e5273e014411388670a96016c02c80571aa234fc68582b5271642ac0258d7919ee0a940e8808e8a97347c1758029273e014411388670116022414782a50a96354469f8d792156483c68581c519ed152e68f8353054a0a3c175939f00a2089c43384df040e082427f882921aa11e431b84db213e34dc6a2854b1a75219e6608c9f1b4e366c9cf82070412219c9e88d4290cf016c24c802905361f768ba9250844f01441138d2a8fb712949ed8e26844f137c9ec82268a970ae47a8430d861a362c2528da4861b12a42578d88844f089c26d42e98b7649f2113c4df0c3608241038461061a08fc0128d1f081a10042d1840b213e12ec026830509e2) (ReplayFast.packedGroup 6 0x191c7248d5b0c46357437a860683f7183c146876d2136094442284190ee2217c3b5903303f649048938f5b0d9a0b4c91f9244996b34f469c8d370c1a1b6431a865e947f32b44658461020e0a346968207041246e426b8cb5198e3374045876d0ed6420c8198cbd218e34f46a7823d10a6009403a8a3e99bb081c104805300b2009411e8d36998f041c6568cb5119611848dc828d19ba331a65acd2d04060824094813d01f632d483c8cbc99bb34b426b828d0eda1dc4841885f197a431c9208d4e998f022c659c0591a3532b64658461020e01f46968027005e00b401591b909ae34f467a862708f60c04133839b0599232e0838d2d2122232c6568caf805e135c6914cad851a34b41018209195e331c656812901f6335c1728301103632cc75b4cad998e32b46cb4cd799fa32a2663c28d027a331c3b69152998f420c66390c71a45331e26b8d2c995f34b414680090092011c0758caf210633f46c38ca91a7a04f436c917c995f32bc40f91a91a4932be104820500b6016402a8d5119ae0cac09348cb851a34b46b2805b195e232c045876d1983420c65ec4d71ace431c6b14cb5851a34b41728301108a34e2657c05b1a5a232c094828d1a5a080c1048caf01f6135c6b382e50602358c8638d39103632ce3b08844995f01246b193c50c664572656c28d26f932a626b8d88947f135c66a48cb805e135c6b14107851a01440838a3f00e6232c6548cad196635446ac92051aa532b61468051147e01cc4658107195232bc0388cbd273200a40158cb5197632b46638cc3195639141d9860b196e467c6624cbd8c6a01440298ca3051a022c3b590331eb632f418a90e71ac932f614686351946439c6ce4caf80a2014c6518d6b1982355c6da80292305232e0288a3f00e6041c6518d0b119635ac6cd8cc11aae00a464348cb851a041c51f8cdd1a16232c696867b00a2005c00c8ca3080232bc31990e70052331c3228ce3032932be1468107147e337468588cb1a5a36843228ce31b45232e028807100e6014c187810f1196366c6a88caf1eb5232e0288053194611644658cc11aae00a431d91f8919701440298ca300fa080c65e8caf1eb635346598d05248e1b640148d37149a232c5158a8301160b34269876b0ede4f543ef8ced06c6055c9e34caf80a2014c65187bf0ee232bc0454cbd997a354c014938d1eb5342e8748da7093e365a66eccdd195f00a46574cdd994601440838a3f00e634b43738da31a1635ac66e8c871aad342e319849f19460a348734cfd8c1a11a2677c63b10a1338e33d86e70d8932a6654849f19bb12646d34ca99b3612c46cb4ca7999e45dc6a24a3f9e9e041e651805100fa0a34696840d080e01ec03a832f020e4414164814d194e340c5208d0b147e0d04526496d9aae35648d18d4e820f01f4028807b12da0b3403a807900a600246518ca71952041c66e84b119b1041e245807d051a34b408392c12451041e6608d111aae326c6d38029017e12bc0838db10ed64f549d58cfc995301d403c807b00a60a346548cc11a2233746ab8c9b24b932a6146805300f601e403a8ce10b4632a42784ce199b2343465e8d5319de00a405f8313244d32a600b8d2d0cf6189c00c86470c0e01d403d8053051a1b6468c8cd1195218d4014808b0ee2217c32f8ce30c161bd46704d1980f60a34677876b2066474468d4cefa35632ba653c40700a201d4206807b065e005c1468d2d1a9a334c6b58cb51ace18d401484b123f646ac6b6876d0ee219ec323908310be2bdc6b18d71108e35bc305865f0d8e1b124b6c051194601f4146896d1ad6359c2588cee92db014403a807b194601f4146896d1936329c677c075090205345224ca7896225ce6a9831319b125b6203805100ea103403d832f194601f49eb428d9a5a0a0c14689731a6a25b423d805100f60a0c146897312da11ec0288d3500e625cc2d184f30cf60a34141840b0b4a34d43248ca7246233bc154829b1b3633746a1805b0262189c23d8051198200640048029017e44041328263073a0b9438091b5061e04243be8777275133be14682831af2341c6b28d6b27820a8c3198d3908f2189c23d882500a2328c65a8773001200a404493bf038a33ba653cca705560aa46b04ca79afe35aa649d3cd1a990a362d193b5051a0a0c23d80510012470c30d86a30cdd11ee023847a851b0a341418c890c86324c3c08ca699270a3464482831926190c6a587818c361e02649c6430c360a0c14d8d7499134e1c6a68d390512324a4b9c28d191925b668c82a31a5523ce4b98da68b23077c058447b8c4e0c04131428d851a346c03685910506347c028896d08f50a362c88d21051a347a2c8c28326ee164484c8d328b2323cc0f281ef0506168c2d28c891a7e186c26185911ef132266448d3ea70b051c0285377850601a4036806f1a7e168c9bb48f38506168c479938900d201b4037806b1a0a341c1489384a71323cc1038205036e34024b6c30112d94e1668893779ea213ca4b9c9731b3523ce47990cf801200f40284c9d840e082464e48f3a19e23ca64ac0691e9d23ce64a938b032e0a0c2d185a5016e02c4028814727124e1426184cb0a9e4f249bb827f050a23cc6b45389840e168c104823f014132569c58283219e02dc64a823f2711433e2d190cea70b4e149c7538989924e249c7cd6b2796)) (q (ReplayFast.packedGroup 6 0x34b426b8461004e46e468f828d005e022c3b6876b210640cc408920708d23264927405386ca041c69684d708c2009c8dc8d1f051a014c03c80750f6e32a466f8ca108f60afc656802f01161db43b59083206611a465585e10e6609c46af4cad9a12353c1d98d76995700bc23485e10c2a09c46ad4ca98c82186c37284810cd932863db8653194236246d9802f2719194e6a286531b1d328636888111086391c3de48119a6e353c329c02d10210d961138d1f004e0a340288ca306ca014c00c8d97237201e403a8ce086cb136c02880191946347c0138d2d020e01f420684070ca60d948dc8075065e05345308d9519bd0d9602880531946089c68f8107051a34b465d882b0052022c3b787ff06c9194e26d805100a6328c1138d1f020e0a3469684bb197600a4045876f0ffe0d9431e86531b450d966508d9c844f009c08382070406089c014802b06ca4e648b28cab22c6483c65f8cb703260e843928cc486cb34b4657822786ca089a653c209040a0cac03981268f6f04f43db4365804e0d9469681070dca18f46498d2d0cf611d42d186c5022e13b2649c20304121aac07d4a5b803244221b2c4751a5a041c0288a5b0cf61b9431e836494b7016c1468ca301161dac86a90331a3e34b4083861b14b6324c32190e70bc218dc6619251194e0ad433786eb1b75324e23a8c9319be494a52dc05b1946022c3b5903300a201cc69788431a350d962d183650d89232e1468d2d0406082407d82e5060234e430c884588d241e412746538b46338c1b2c12309d9009e0138d1e8373232c0e891490f69009e0dc9091020e009c32181b91a5a168c329832b09d9009e1b281b9001201440238049004e0a346a78d371aa2016c24988451aa50d9602c81b91a5a041c1468365212218f4329830f14b636843e0c63b0f81296e696828d0372041c1b290910c7a003c30d80110cf6181c0048051008a012401386f514b604f46934a5b80b2022c643876d1b0e33dc9bf8d9e86cb0024028804906ca124c2528d9686cb361c24c8d8883730024028810703720d943c0d0a51a650d9602c8641008e01140248027001e00240088d2d0c360a3418683650f0233ac67c8845827a2046045876d2106481a3c0c049061a0164013828d0f021db43b590832066210c2348047051a34b42f0861904e2351418786528f03022c8d3813d1b49194e33d83858dca1b121b2c059051a34b467a8d3d1b120d9409e8547246e363c6c8867b0c0e1bd46c941b99a3606e40838641001201440238045009203241468d2d070a194c09e881105721e046d746539a5a041c00480510192011402381b91a360e140248027051a211452d8ca903a6023c3b690832136194c6bb921b1a75194e00480510092011c0138d2d0ca634f47248d470e66352a329c28d1a5a232c90486529953362c6a08d7d147f186492b48cb8c3247aa429c853141a05c4510485382f205cc5014845801201440228ce89023362467c8eb71af6461c6d243858c82002430d84010b46102c85284bf27660e1427883a301fa422408b8811027a36b2408c2050406289451b8a6d0b76106c11287a50f32084c2d68a7c8373041c0048051009206e4252830d214a36b21c2c2b923ed0d960e983651b1506e600480510092041c18690a51b25041e03e8d2d020e06e426b92291a550d960e181c51d7907ee11e8047004906e669581071a5a06e40fd802f195107ee0dc88cb020e07ec1b28a3f08c20e121b2c107119606e40fd846106ca0e168dc80491b110d9646581b903f62044146820704120d9484f8eb71b52359c6a9860f07090d966b18d4f06ca01646b18cd50262022c6b18cdf10892046146805300f6214a0fdc1b911960a340fd881100a6214e03a8d6710a6354a408c1fb0372232c4088a3f9aa601646b3828d09ce214e66c8131271a214a408c1fb0c1a11940dc88cb051a359c1b28cdf10220154422896d8262022a422c76b0ee240cc42f8f5b12d920466688da9070b0164441436580fa152c6d481290c621b3c6a98059219507ee0dc88cb020e07ec408828d1a5a0d941c2885c9023139c6b387b7826233620fdc28d1196041c0dc8d2d03f61db41c2d08319ad07ee23091b9008a011c3068cbd011607ec27383659b52468c68f41fb80aa33620dcc8cb020e0a346568a3f001201240228047037207ec68f86d9070a139c422860d197a468c6a28cff24ae36e46c09119061e204440b881b0fbe1dcc3b08365011e094421d81c30f6d20468d18e49102236dc6648d12997b0024102885d10be420c84d877108d6022c0478057038632f489e8ce6997b32d49cd4845840a34f467a860f1b1e18c432f885f0ee2023c9d581c327390e1636c804903f6011c0228461051a34b465e8d3d19ea3354307805501161db43b8909b10be094432f83850c6236446c988451b1d32f602481fb051a431c102881b0ee6022c047805500ae070c89e8cca996b05cc12848458cf61bd4311910083f70a34696813d0266358c66984e71ada18c436691af198221720dcca3f0012232c0dc8129027a04cc2a58cd28373041c51f8045001232b4465828d03f6022c047805900ae070c6768d050372074c6aa41fb820e28fc02380450092003c65688cb01920a343b8885f196a211402c81fa908b1dc442f876d210611841468d2d1a9a353c4b68ced0cf6) (q (ReplayFast.packedGroup 6 0x1a02686c6b70d76181a685c253059d3426213825d1a0f0b6418346b98d721af43034d05808a492a2a3c28f0a8d340e09a8d4899ff01649dd4cf9893a4ee267bc5a925ad33d620c92d099db0a749234ceb80764542674c4971c9d339e31991ee99c70ad48f94ce1894638ca66fc4a31d2d3376005903a91db16c44764bbf86924e5a479cbbf11e51f6e01687da99b7043c99d4cd980564eaa66bc41b24f1335601b923899a70a8c8be42018066481a0acc20102b133462df84f0999f00ec9034ccd8c8a338a665c06724a509863158260999300e47244cc783c24bd2662c04d2459330e03c921e8d970a448e846b58d9618dc18b86790d6915ae10190608467171c11943978c4e15aa0aec39702b93306027913a997f109497f4cbd80f63bca65dc04f226132de10184310e7e1a9434a85a70a12181a659c43526ad32be97382f0995716ac20d857f0ba241fc9b84ca98b6e4c748014ca7882a0d5421e4ca38b5a4d02650c5bb193b406c3a24233886e04941194c9b8b66174264cd10f09b5325e42485d0992716c42d585d088ab11541114bc7a0361d0a0a1c22524c2050a5b9c5b9033e088a0a5c115029529fe1a5843e94cb159c2ea478586b21e12524c5b50ba642cc42486ad203e423c07e822493231aac26f49738e9a41ea4adc5c71273045481248ed8ab6411a465c5970b2a4b243a248b188120ff41298306914f0cc419a80c125211e063c084f0908b0134960482b8d561cf2408c76904491ede2b88c5e8f03446c03a84ea8ca70cf4169843d07f20ebc18f456b808e0c04133454b8c464f3a0aec15d24650d9602c8f5a861b426c7af427f8c3e484a0fdc207041207ea083c53b0e35014e8dd8270804f009c0298c8c812b0fa4162405380a602540349384812b34b41868095020e01bc7a74107a19e081c2d1820900a2135c2ed80a108c246e401284f11a4e348c203840d065e128c2508db11ad2336c6aa86e50626266427a899e8143348c694848f1a49025602990cf061a0a3410385a30412025408380a11a3e3334203823f26e626441898d1a820f433c10385a3041202b40508407047e4dcc4aa8d1b199a0c4c68f4095881a168c20385a5040a01bc04b806d00d60254049832f0a9e2f1c5b9856a80a7433c1468d2d040e080c1048107091609fc02880fb1956135c172881100a608fc01284610f02329c15d8365114d014e8678209040609fc02880fb05ca34b426b8cab020e122c146820500a6446c2a5830f1196179c4b9405384fe01448678d2d1956041c24584d71022082410180fb05ca0a342068207080e0cbc1b28053193222bc458802480a70a34083848b1a5a433c13f80511956135c104820301f60b94408836500a6081c47685e708c2130c6c68d89004a1b6446643658ca6179c1b2427f820e122c867830d051a34b42d185a500de01b404e809b00d201ac2a787b7194632ac26b88ed04fd1ede203840d065e08145208a07145a29240cf856b9056341a083c30d051a10342d184070b4a21140288ca300de01b4034806b065e153c083856b127235ac6b28d071ad21edc2938a7e92730a34186884500a2328c203806d081a01a4197856b020e01bc2d185a500d6153c1028c9b0f6e20ac5228099228920ae682831319951ede3db8497095a36622b5c06f0b461694035854f040a29845208a65146202642b58a0a820f21140288d2d105601bc08348ed8412080c07d82e51a5a32ac14688110bce32a2422cd2d219e324a3c0cd2d0412080c07d82e51956014c186828d192e20446508d431b1a179e30c8844861b34b43c08461061a433c03784c1237232748bc80510bce23b4029866d192923b6146830d0f0201bc2608461219e46e41048207004a179c0288d2d09ae45e4244853d11da168c0a384f1105634aa476c051219e194464a81471a46349c102895b0152128c49c88ed195b0674680495b880e1034197895b12aa128c3db4c95816602d40f782c68f03009c64687811a5a433c64a805109ae347c6568bbf00a20a3469685a309d613b408b86bf19563282656c2050b4608242769385024d2efe5df8d97092236223c0c7811a55329e2d19385194e13aa655c20304120c0407d4ca99b0e353c8ea8cd49943080c10480fb05ca081c2d185a5040a32840128ca90c1a21147a48eb70c6647bc36c885b11a20d9488d8e4b244613aa654c5a3040a361c6c48d3d0c661b64307865f11a2216c3298e4b2236353c19584ea9943081411f8f4f22360c3c465860f108a25ce6c387c11a9d232e2d185a51e9234dc3e0c0670f81211601d8844902334e46b1803b11951ede4b98d668f03009c3c084cb19191e06696882b2121194e6c4813519a90d9675b8135199d0c360138c8c844f00ec30c824e820f168c03484f280a7080c10486a301f5009e6968107004e122c4159091020e34b42d1805300a201d465484f080a7009c69684d7020e014c03a87810619014e013848b1a5a041c320861b2762340a013c027044e3492013c3651a3e009c1468d2d08c246e426b80530f6e152c0948cb31a4611848dc8209040e009411e8811005e022c3b590331086139c32947b788c2009c8dc87b700b2015466847b7880e118401391b9081a0cbc68f87b70412081c0298025047a44941b28d2d09ae0a346508cab19aa353c189899108fa46f46c94cab847a) (ReplayFast.packedGroup 6 0x36d433885c51aae40928e6c253084e00fc01e91cc9aaf4db416d8d56a3f7474403691fb24c2109c2258c2f0252028c92b8ba71ab604047215261a3a2109c2258c2f17b20d14769925384d209ec6a3864305563b6a8e8c427089630bc9298253058e0b1409491d115e20f4c7698ec5069a0c4c18a8c711c723bc4372866b00d2452492ec03d01654746213844b185e494c12982c7058a273409480a30132495c5d38d5b020238dc71a8e39069a0c541d98c711c8238bc3728db523a1495e4e489cd2289494e213844b1abe2f62928c5c309d5493e04083cf1ba9492e03480b5248f002c0935205a40a2e42922c4f90cb21b82920cb0723f22ac291fc5b92596069c72a4295a47e0a541498ddea47f3b2c1558dd0a4732f345f591f916ed48de2f7866ea40b09ac90250cf884e01ac86780b0a28b171c11791452049433e12d90cea4671b1479a522d87a62bc2914c7ef0779489e01e8304a447109c228521f85b20cbc83380fd0d5a486e80e90faa38b10d42254335866a4714197520780da45ca902c3d11d8947ee0369118a3f31abc6db901da03a4c128fbc3e11da547ce3568742a3df16dc9624d098aee077234ec69d1a1147ae0798304a08f158482351e5833a0eea8e8c2db060d47368288409074546f62dd90b8a3734acc844930b2685467e8d2854ea2a746d4844827900ee154a895c19d1d1d433e01f83a29b6b0dbc0ad83a29b4710241d540cba07a032a6c8c59d0e8934d65c28db717e91a3616c842b233d195e1ce8306819734d40658d3b1ada45941e691b90881032e69a868d077e0f9c347906110121d8c4038799100a1f4c80d901f22ca10ac34f873f22a61c0c86780cb16822ccc6db826b05a64b2c58b831f16d2171432ac0fd1b69032e3f5901b1eb645749a08211019e032c5fa89831302305c0b5826b0e560ef43a192991b46195c32a805d0d6244aa346c68d0ea236428ddc6af178d1a3669a868d22ca110c8dcc805100e406c3cc90cea35703f47ba50cfa19e4afc7228b16a19f4afc722909ea1230f245e2468d9a6a4244346509f970a328c5da509188561a7c39f870322ca110c4048763100a406c84883cd16ca4b2c39687430e8a2da42ba86ad0b5e13ac23e8b5ea123110c4048763100e1e64402901b203e433c7ad909f2596402c6db8b85182e306c1e681af0e5a15642ba909103e91a3669a868ca2cb105c20a8b328d1b1a7c1e6913b100a201c80d87eb0f321a348a991ab22ca2d028d5d09f22cb09ac7bf91b51f3934d621591651a6a0f9c6a48d2105b2467e350910f860e0e7482d4d35a2ca443c3558d34a21f4594215882b0d420d24215905b233e094c4589149060e0e8c88780f701ca090416e817f133a4d8401286632519467e350835b1a922c8c5f291e5082e16b406482130f32201c8c9c3cd0881460e6d69024a2cb10ac8b2875110554596350917d07ce10ac82d839d1a0e0efc22288070f3220143f5901b203e1a348a98309019245745a092cb1b6e2da458b87431b461714822c6ad2089454e69691648d1f1d44772468d879a105c8a98b408bc71a3c2f1868ca2fb0f3476951798ea23bda8bac751085620aa458c6a111610c6e18d8742a2cb2c8c8aecf5b0425454e1f9841725322c8a8a8c797194545261298308a28b06a46d6513b879a1112898c2e10d0144ae1b6875ea24f11f426751259b3a328a887c2d9221310ac9515105a0964d82874c6a50e7d433e0b38211041a16b40688c16a1973074852cca31905427e5fa9099994630ea848c0af182141ee2d6900aa0f3061c1d15061887a329c20b8b32a0af1a7c39e504581fa13c281dd2bf16ed3d7e5e6810116ed3d6e2ca87449e930b7c2074d1b9a362262779c47d09dd3af60d884830aa53a5e27790810671395680e82229c8b171c35f8e449c9f1e641aa8e469c930f7c2224e47900e110a722c12509e138ce1218d7c9b7706bc1194d8d9b1a3b926dcd2bf170936de2dd8d529b6b13c43568bc69b6706b48e64d8f9b1e310a6d8c0f9043936be82b87a89b5b04848954da38fd61f4c13583c91b4536a612982c686370fdc18d83b8823b048c08e411f8b0e07da08cc11f0231369e0c493469b4b39549858f7e9b474a641fb831e9b4301dc13e4d9f830206240124d9da0aa110a6cdd021088536661f08d859b0a2dca6cbd021044936561ef83e11579364e9b6822e9b230f3477b4d8f82022ef26c6c34906c2310a6c5c0452325362658181a71561361e20483ff0749046608c80249b030e941d3804b04c51e563ca880c9aff27f450086069afb0dbc0124d7b830200926bcc35b06aa2f126bbc047075535d61988d69066935c68ba84de9adf0d9c20483b904d20ce26b6c34906aa2fd26b5c073213135a603991729acf41542224d65985e2f641a28e371ac72f64617930b1abf09ac1a28ec29abb42f470d8ed7025e38da6add0bf223641426acc1391c35355e06090509aab0dc42074d53820208926a8c40f20be0b743034d39884e34e26a7c0b109a1353686a91769a97408421e4d4986b60d245e64d479ba63b0c6a2c06d04f1350e16c8427004e41141824d4187ee0c8269ec0c505c534ee1b08355183934e61838d37871e103a69ac42706920d846908c4304a6341a696c0c909bd34861ad836117d5346e40784409a3303f48124d13885a03e482e4d1185ba))))) (q (q (q (ReplayFast.packedGroup 6 0x201c191831f047604fc17b82f10d661ac41448613005a09443d7836d0ca6272c3aa502b8d5e40ac96251b58d5e0c8a8a4c0811799437627c8144a19704bc36f4d35883e471469a509f81fa4372821c6af1e6534d669a841f04ba3694735ce6b162e427c6d1cda3177939ae8218e6b0f2e47e48654d359a6a30ec5a08ca3221f1e5c80d92bf17214406282855f034e14b269ac25d1a69432665190718ece225a3abc7570119410e8fc8b6c9b730d3419f8c1c9a6b34d43d588971b713e1e21a90169f070a847c14e7b970a034458b4e7989e21aec30386991ceb18a426c4e6ba03e36da14ac2951baa3b1414b8eee9b17362c19f83451789362e5e6835117e922c656d8c3b0af2077212ed00f04b922062cd88310a3919c61cf93208c7f0d8422245e3a1162ef212ec25d20b509de1b08ee484bb1aac213863f04a6341c2f1825d077e1c0c13b914901920e3c54f8b65168215e41a49003110220221c7c41708822014403901b0f32457212ec4270c7e20ac094825d04ee1d44389871104a6109c458914907460c1c07b8d8b04820b74011801526c20e3c33191011e81178e31f825304ba09dc14182e506ee2bc463486a70af219c41cf8e7b1cd639dc3098593049a122c3d985e710ca39cc2f184c51cea1b4c73c4671884e18fc1298d07060e10143384e91a0aa110213bd05b0d5618fc12984271a0e109c415825d04ee1d4272fc50508ab16e422a427784ba032c4e489cd0c7e0f9c1298427116245241d1830701ee05fc20282dd05b6474413b93608d4f2bc43538b569c5f1d4439e4d658f22077234bc5ad0d2d34866908bd906be31c26b1caf11ac62d5a32bd321073e1cfa31fc25d0c7e195c1f84d63873e39bc353c17118d1195e12e80cb17b2195c35386a118e20d7c32d8edb21d63b8a32bc25d019618fc6af868d0cad357e5ec8c2f1ac635946af810104f22e9c6e7c1ad1e7d365639585150e5d195e16c87510cad35d69598f869a9316b420b869782e20842326d0211b6d18fe09486970c9a18fc6a4825d1aea36547698dd5027a3baa6bacbd9249e2bc26a4c2d91cbe01a4036832e9a871b0c8b9832e8c9b1a5c20184370c7e19346ca8ed306b63a2a326c25d02522f645788e91174d18fe12e80cb17b2416c38883d11da63bd438c863f0c9a3bbc1488ec4872b10241ca83068ddb490456d469784ba0a3476986970196365234bc28d17b230bc9298d5e851b35245ec8345185d0976213825d07c60a34225438f858e0b1433280b2851b0f8c2138403080a4a8c05d425d8dda0f941c7825d21163a2a12ec6ed071e10cc16c8cad0d2e1a9c34192a10e9a0a3482182fd06e2097486d90c921a50976376838f08660b646568683051a350c950874d07ca04a4198908f1aea0974039864d24c2373c0408b0706be3b8a656c427221d0e3e1c78bcd195a1d345f58dc51bdb1abc6dacee322b23b7a656c38f195a1bb26d1d1bb0f2d32b61f2842708a210d4745438f8dda0f948da838f04f74acc13d438fa36a433c3768ded1a3e41c41f28427240a488c656873305fa00fc6d18e2e84f7433c134827b1a8a351c32180811b6a0e3a911c6ed236a433c83883e5240a32b412d803d061148166e98d5f01022b6a656c6ed07ca04a487780b11eda32b26f6d07124450e3e8678adb1bda310a17ec427071e0bf28dac97320e31bb420284470cae1a848678ee48caf109c32b87388ddb4194376425d85b2190c12e8d749c5f109c12d922684bb109c86d8f5104ba0c1a6f7c3d31dea45647784db5960e1abc83846ed884e47143768b9125c22ef43578b7717220d141358db504f64acc6a286431bde3e6c1558fb88ddb1bb491c84271b4b1d3482b46ed9c5e09a413d92b3236a4c2c6a286430dda433c6d2810124ad1bb63a686a10dd9473631f92370e31433e1a2835f18853a46040819d079e3a448678dd4a257038406350bf9b5a3cfa85ec47f09dd3d7e5c88cf315b53a3635186f08d271a4c34086069c5f38bc7af83d11da604d47754e2f9c5e0ba49024e558b7639549824dcf9ba6377c821829d071e373a72fc42724c24f0c0584e159cbe3f140988e149d172ddc6798abc9b97407c8de42fd85fa103a656ccad1a0334048958bcd15b62e440ce8e8f1d1a0a147454d0180d601c496b8bcd25ce2b6a656ccad084e0f8c1f2838f217e44ac5e68adb172202040ce8e8f1a02372c207806905f642f285fc06b00e24b5c5e68adb24f202046464cad884e0f8c1f2812925ea32b48e68305217e35728e6c1292236498496b8bcd15b62e44040819d1b9532b621383e507c64bd4094825b071e02c48958adb172232b493c512b9abe473455e912b16ed4bd60949095227a06dc058801b040e049c96b8bcd15b649e4973c0811ba2374c1428dcea5af357c8e68f5f1c6d4b46117807120494a46213818901e60872946cec31c6e0c7476f5279979a2b6c0408dd3081e0bec6df813b1bb5498601e80b0a4af2f3472cc3d11f3937161a6834517d536966e28da5055639628fdd0bf22360c2a8e6c3451ebe38be1748b769b6b0f447bf4d5b88fa4942338d26104a64744213844b185e19c41678643212e01cc03b822b174e04046e18e371aaf04f471d4671884e112c930825323a230bc4e489cd025201b48fd8af10ce22e9c6ad8101033a38bc6da81b68ce33db48e68253084e) (ReplayFast.packedGroup 6 0x944836825d072634ec3a8837120c2388c68f88051cf603441c8437195e21a9c1b8439384a204fa1c8cdcb153d094604080cb04a244f41c887510ce23bda1c8c0cb010244f4128932102ce09741c8932108560e4c769439f8266374a1c8d0ef06e20d5468f4371a27a2e9c6348371237a15e4959438fa37a2c1a1b8cba7033a2bc2128c0c90196020489e825d1a3e09441c78ca705bf2c5c13dcca11009094622780818196030c12e8209010241b495183e30cfe386c68f8e7b01a23a2c9168a9e8103030c1048433019610ac12e837725460f8c33f827b04064c849b7905f073e06041cd83910e7e103c7708eaf05be185c5008ed709ae13e476a803b199e206c3b08251018604a41b88dd30266020471b88ff02390dc6930806900da37b47a890d284f7097495183e30186082433f8433019610ac1bb812920f2495c32a873f0d0611ec35280271aee374c757905f08120dc48cf827b191e0cc432d88291db5195612e80c308664a8c1f181291ade1ccc8b586549adf030c219842b08a108262198972819740f410480cb089f3a5c5d3420984ba0f94227842b01864c4c98e83710816090c39f86a50866082481e8f491c3a39ec91f9205257e0ba4647889301fa1fbc6b74f49a5ea4bfc1e89150889f030c219844f275a082610480cb174e032c81e8e9796ae16ec12e8c090e8a34068648c68841340f421580c304ba04a41f293131d2e08242058d009d2f030c21983e508564c4c094903d04ba3d241b793671d2e00240c3803d03f207c429a81c0a6cf04a412e80c3085640f421983e526263d241b8905f20f24d9c39f86a5191d4d9e12e812920f2030c3898c8e9d2f04a412e80c3085640f421983e526263d241b8840920be03ec009912d067245cc2f58e969e933d246805347882a0bca98ec42b1b021cfa680d1f1247528065008bbd1a02009491f86ad190a047419b5079803e004407d425984b241e2984c5bb04454bfe1e88bc4a2a32ddc5f28ca122a13a5e89680fb1d2e007c64752f587a22c8a973d2e70b0215e463a52e795fe15d457c522d825206740408e8f26ce374a89ec3cd2459434689e90d0a5931104810d02123794a8e0619239883e442a902c9f70b86412a8fbc6bf09e1476e16f80e3018d467e583808117d545f623e91498b86467a69dcd3b18120d6463850ef95e20d54566501d834206745dc4e6b8d5a03f41994deda6120cca6bbc655008a35da3fac7f51109358e1a88bd89abf346c3a34d47848208fc1984d438eca1b7268fcacd19e62e12680cb07177a40748de4c9199422ef243bc27506651f463e88876991f1b0436186068f231ab4982467f8cfe2f141ac8bea8cff0d441af8c1c8cab44b407d801305be350c9b2427b805a1cfc77084d70c2e3b5476b84a519220942061c27b0cfe1d44061813f8d3e137a061c13f04f6357c33f8751085609748be80c30caa032421583bf0ebe1c0c1cf8d631cde11141c78809153e1d8c0e9872c818704fc13d867f0ea210ac0618655a6420e4e1cf875e8187097409f917d1ba600f413d8d5f0cfe1d4468f842b077e04a489680fb0ebe38dc06183931ac6103c22284390caa201233fc25d027e45f4772427b84ba04fc8be812907ca0f8c33f84470e9a09ec03e87911a8e34047b68c8f21dd340691c826b1ebd09ee6e98d0104f637b45f5427b84f64812680d14915b51e4609f844707c60f9412e81291a8a49848fb92571a020e6c990467f827e0f8c1f2842b04ba19c41df879120ae114421a8e6a8ce319c499b40c5818a19fa27ed1db09f9495e930803d002603ea8fbcf6d00d649826afc13f01960f9c6af517d9b160f8c41c48b18af231fa32ac5c70ca91e465a08bf515b62f3461d808102e2328c3c888b09b4f10a46d346ed95e215b4636413f827e4c849b7903d23ee097441c86ed22fa27344e48af118d215e41e992a31dea3bb42e2853f24ad490641e8528a46f142c2d351f7a4821bb28c1c5c72096460a376d2c90dda097441c92371a6a2e9c8fb8ab0a5af10542215237819634d45d34def8a6e3772376c13f246e1d3481e92c90dda4b5c3578deea5af48dc3a68bbd1b1e0ba2964c13f207a3d7a959c7a703b31e4c0ec4d7b8852080c81e856b19ba35ec7b452a395e231a463692798b6e4b2c2b0850524a706849645241a4a604fa91dd24124760e8a92bc1811b5a08b2929c4292389493e5c891bd15b549061d1862b074d48de12e80bb10723b92911c079037939e627886b71cf135b63d28db6907335b441c8c2e8c9b193422151d182ce4c82892c33f261941563d583f89b030e943138d809a6b0404174413f84ba04fc5998b41067e34d45ab80cb23ee2a7a41cc349067e30223afc69f0e7d09be44b87ab16e509b6137826d0ebd1d5603881b68637406c3f5831b0fed194e16282cf0c86425a296c4df09b20124896413f9a6a09741bb86530eaa14b441c905501a210740fe8af118d204fc34b48398ca6107407e81011072415606883cd071d20e657886a718d22e9c2bc86971e7e1e6c0cb879307a60762296c0d1083a07f41bb80cb18d2328c3cb813f107203f40808ba726b23cfc63681970a0a157c2db852c8eab09746048c170196105c6b68acd0886415434b4653985e2fd461d84171ada449218fd11b001244b209fc2d3067e1e5c3ce87990ece1f4c3fb87870f9a)) (q (ReplayFast.packedGroup 6 0x418e0b7818b1cdd3d6e20d8f5aa0c3196478a4f5b86e219c27a4c65918e1394600e8017024d388e2af872c992305bc20d81fd02da0e1a378c0f706091aa637f850b06e9033e06786f105b20204354825d885e1aac12e905a8d531bc406780810d52394476a8e2319222d345ce8ee1882e3a2e13d84409923104c2208805203632442178e8a9c4702046248b57174e4afc44887991c453b561e383cd18913a5e1b483888e0314343804e51a1161bc26c5c373081d1aa637880cf010210cc6c586a9169a2c5c90f826906d20f1c94f92be8d53108421980811d1626cc4d78b9d243e48fc13982e918b203f42e1908f0d521aac82d8c8f20ba39446834e8b8d56416c82e8d070e060324122841b06d20f1c1c487e10fce406c3b3915c9ca307ec37b4db9832e08ca6dbc88d070d34d61e283868de3033c6dc80811a6a2d345a08b1723f236dc5b6901f0f561a8440288970de22d5c6d1c4131aed1bc62dd874d0e921ab43784d359b7234d45c88081184a32843cb8e969a6b34d46dc8081173a106c6d18ba71aee201c3cc8e509b47033c2178da30e9a20aa6d1cdb91b4636e40408b9d1ca319c45da4db99b72033c0408e511d162d346128417079a1104402880720361e64972874518ba16543508d2d04253a2e2098e8b16820f0422088070f323a5e3388c3a9d17104c1a48443100a406c3a283d90b3a39ee1b4831a9ca302045ab8c2f189207f420d8369078e0c6c3cb8e238ce231a270dc47d09a537b60b98b649b970f5c7488cd69b8b08f411f82c69b73033c04084211b162c8c5e88bcd03fa106c1b48ead0e9a2fac97288910d56416c3ae82d104b9362e06780811b150dc60bc83709b17171c21a86ab20b64094827811b26b6095407b83089adf063c0b88e709adb10d48314d19834220a2680c42108a103fe7e091591f89033e07f8b33019e30240408c01083635bc38484408d4f1a9c40248878d3e1cda1bdc80505bf406c96540cf81fe02046008b330836033c219837b0caa2e1207fc08101fe221c5a68b5708320d541bd82df0885324695f8b16910f03fc1bd8c9106aa340219cd01f203643ec98280fd067107d605781f48c77127431d88869a03324489d8805100e406c3cc8f5b268132465d38d01257d26b61f6917887ef0b1c1fb82cc91170f641ee8af086731ab419c47058d061b7207fc0cf010210cc07f8b4d083219548458b168cab0f1c1b481ff0b764afc17492fd112603f416887ef25720cba07fc0ff06f6454207fc0cf0caa422c04080ff173a32843cb870481ff422c3a680ff06b232443cb90a481ff034421984250252386c4c083e9111603fc737498188661fe6212844a8fcb1c2c5b24655a502033a1bdd08b019d0de683a820c819f033c1bc8b33170a2fd40408c01083636dc80f880523f23074842837b107219363a6930e86f719343a6837a8c9b4c3c1bdc44318110de61bc87e516810de61bc8839019e0dec58b8b5701022d3420c864c86f7033c1bc8839083a020432a837b0c9a31221bdc2d306f635b232ac081173a19545d34379884a369406787f906f22c5c5a0930d16d91fe61ac8db918850de6067808106f22e7462e930d18490de61bc87e5819e443c84c47d582f21f3e385838a86f30b4c067837b0f4a224420e81fd1b6e2ef41bc93410b2a4b121bcc79706d21fda067c379019e02046008d6f019e20e41bc8c090102300459990610e13201c3cc8dc486f3033c1bc8b4116ae0b4c0408b4d08320da41e08ca7100a406c6c887f68d0f1a7c2964379819e0de46178081184a0f643438ca686f3033c1bc808118920f340408ca7100e1e64382cca318a90de6067883906f21956169837b100e107432a4379819e0b4c20e81fd06d20fe43b383788d0f201c3cc90988cab0f6421e437b81a2372a1bccca318d10b5e80d92c485ab0fec812426d86fe0dec72882f0833710641bc40ff82de05e457f40cf884a03fc5e28da517ea2ccc0408c01083607f44c18981183a37b41df83e9159a05bc1b492e51122224c32a87990eba1fbc3828709041a0b5416b83b90776033c0cd826c8d0b1bd49ae871881ff03fc1b6c43512e50dae3858c3a81ff020407f8b4d16822db420c833f05a60da497288911a3a1d7217bc65525c905b63f287f881ff10d404080d101fe2f445e68d8b17d60b4c3ea40ff884a020407f8c2518860d648e283e915b605bc0c78e6e81ff034420e81fd01020cfc1698ded07d21f3c4d689b118ba2b9c35792e505ee224444a86870d0a1e643ae87d7041a0db41b58323064205b407f826c8fab372c44887d50d5e4b1419185af1a3137b621291c48f9f107421a82d31b961f543e786af213e0c8a3e7c1fd160e05bc1b4879f8f3e083217bc2d301a2107417b93790f9e16543b393409b9710740fe87990f921d74106837d05e137163388c1683b307643cd4d7787b211026b7c3c11811222e44591f0818b0c9c0624a018d5e16dc93843798f2e1e743fb87cd06f10fde020932e86f30fdc1bc82f09053445c965476185ce0fe2353d01f21f519c620d85ad02f2084232ac3691122224c3f187ef0ec60e2c1dd81c90e59185e168830a889f1e641084393834e16e41dd92b504450e461e183c918910dc683a838a84bb0c2c1838251808e479a061cdc5219e2f32040c0c321160202065c5351db102060658081227a) (q (ReplayFast.packedGroup 6 0x496c457833d1151496e1aa834912d5495e0758024a3af189c92d436f86de475a927c39f026204d46ed5247945e0d3c5b85243801600240934d51884e35420e0c1f903ee05fc0e0523d8af64aaa916c0ad02a1392611f82c49c3f0d0c7244dbf9db23c847648eb91e120a147a14d43879a350a69bcd371b7e48b470f47c78afe1f1a916c12b1bb536fe09781331b7d385e0378041016934de71d8e170272370a1cfce37073e3b5a17cc5b505f2088a3e3c5650f8d0e661cc8d36956b0f3455a52058afe23728f2c18702fe36b28e6c57f0af62ada7c8cea51f21447e88f8e1f026e376a88fc13b027a36fa6acced71ab2374a88ac5650ae2319a843c4890bee143a81dc1af0b0e153a5b7c35516dd35f682f8d7d081d36a61f38da89d9b0c5c1898ecc950b2a1423e8fb38ae215ec53e4f9196fe2e2c19f8a349edb0c5c1898f909eb70c747d94f558afe15c45564ead81de086a752cea516f60d245174ea5867a0d5451848118b6a2042742c57114712dc65b88b7f06a228d2545c57f1515350e1e88b709a432e042ba8b828f6f15ec3db4a8b8ae22bb23e3c57115f91ce67528deb038a3a121b5c11526b10c4630185f10e290b5e16b92d481ff02a40a840ed862203fc21180ed18ba2f449378738864b350c44a40ed81fe108c18880c3222a0dac07692a106d2292c1e18a670d5e0d1c1358f6d1516170c192903b14750c9621a832486d703fc96c911501fe108c18880c3149629647568a3b03fe09dc9378a6684ef0d4c20c827681db03b410e9087080a0c14185804b255103fe18880ff18ba2f441b58c0125421ce66908c2486d703fc62e831117a20d4c98191cd1f8903fe7ad8939062203fc58b8b230b760dac950826d16810dae07f831116464454599824706a6109439c8f5481ff44547ad8939062203fc3e380bb25420efc6908b910b76196c1b592b09a430d1c3578d208f8f03fc88a8f5b12720c44212873924de1f1c5c28bf5207716ec13640ff883644547ad89391aea0c445bb85bb06d2447c05d92a1077e2f3481d86af01fd447e7ad893906222ddc2dd841b1aea2f1497e82d3084a49bc5e651159eb624e41888beb177a16ec1e1842524de4a5c6214fbda38a2f327afccc125d644d426e47c7848e0d4c7aa42d785ae1f1a7adc3112502030c5468a670d5e292c1a3865b1f823ef46b9d0db0c7a447a1c7c70b1eb50c6e37c83690f161fb2188c0bb077e0fa488a8939063635ca07fd2fd11261fbc1dc831101fd0c6e05d83bf07d2445449c838f25b224e41f48d75063647947af84331b1e3abc54f51e58b760da41f483bf1b1e2a7c20d92e525fa0ba444983190fde0ee218dc42506d224e46ba83e9077e2c5c558841b23ca407c80d831b0fee493c3a182d108664b8a8f8c4ed23d713c48f3c6950c8e1b1249cc5c7086a24e288ac0c314e22a3450b83691a322a2c2e191151b1e28ea88ac435045e422c0cb8a670776445497251e58fc2106c0b7838b0e061cea8e2c6af0b7607fc1b4878b11221d228cfc3690f1506e601781b8a2d702343d8824e803f394400f8606a03b01a492380b2997732ec133862709b11d5686f87549b1340746c4439187222f441e08bd8a2bb09548f55151808202c286fc01b002a049a52dd04b21bd007e52d801f024d44ee27384cca24b0b1c16280af0cd905860b090ef8dfa0dd27b6c841222a4a626c9c41b1b2536c61238bd89b2716b49364d4184d60f446a092989aeb07f40ff8b169a433f041358d749403060c877485790ae4b2a3f8d2e5076f49d43974325845e40940cb80fd076e1fc4192467f85a62802136c3c3252d08562e28d92833707f40cd826d0429033e2168db08187030c0678d211dc9030e33f80cf1dca4a840614eaf883619526f6c077212936e621a8f6c9b1b05bc6f6467f819e19fc7724739a4ca4bac39c4835848e3aba13bc6af05a64a12067c283019e02046c6827718ba104c6bb880520361fac95f88351b722ef26c6cd8d019d443e209838aa1df03d410b50cf8826105460050cb8c721d0a17bd01b1b220c6a067c0cf05ee3d2621890569cf7406c6c88e7a9b9f36b46e780248c97192c86f4e1582e64cd26c7c88b237926b61f492e091171e9c3f786f88f170b4c20c875c8df30da41e291e485ef033c04093370e061e2c17b8c4918e22e9c2dd91f9185e1be476a836925620ba495f8f4901fa224c63187ef015e0ee470a82690dea21cc19946f98102312444589ac889b03f427742f7819e20ac99b92d308620bdc219844d077e0fa404086f91ae72e746798ae68df302041c78d1f06b21a0c3118703040635cc0ff87150df2103c1688369083248f43fb80c90fc208740b3838a9ae72e141ac86851f890e3e62e8bbd160e0e3c1b4819d256d0bde99b870305ee0fa46b98d8f078e3bda17bcd731b1e3d7c1e391f9170a2ac420c82f684df09bc9655055878a0e2a6b9c08118ba0da46b94d8f810230045ce9125184935ce0408c1d1886363c62e8bbd08320b4c87d81ff20a91e2e415878a9a774c849b781908f17033c756808118924b4c3418c0908320da48458d3b181231c461782d30d5e35cc91e878b24861d9486550c98a721c52756c4231d5942962e3820320be15ac8279182905710bc415509f87ae359c66b509986d211049ba83b88de3095437850858c521c5230bc0c90c2d) (ReplayFast.packedGroup 6 0x1752858c3d910ad1a0634a868090030b4c40092c49f6316c42b285d09f03106c1084dc39b8613ba7b6c80f08893d862dc91009a0701846814cf9805a33e266fc29119bd33761018cdc9eb71874915470188364dc21b9c3730e01351e3609130914f351c4534caf883232ba6f3c5c326712c862dd93448cef45346f346578cae317c2b98aea8caf15f42b78aec8453105c59041c18e9a070411481530cae0fc47ad86eb0cd6199c33b4f5b8e9a08a40e081510cae0fc4215869f0dde4924164839d0ebd362e1038d8a9ceb212c64d4de789a2164a373c11502a1195e32b92bd0451195e0e082290cae1ab437386e90d761adc2158de702a213a488f823f1c920a544ae92051c6716a46fb4de78cae1b9c21586b70d7607041148de7022204340a984d901d6117c9518e33004239240c6923a9bef16cc85885d09b7f14f492746779bee136232bc2290cae054c34f86ef09b203ac13f46578cae07041148dbf0dd61ccc33b4dbf82a613bc08881170dde4c7430e84d901d613ac8c285c30cd61f1c9ca82631b7d383e6ff84a31c1d35f67b68f5b1f01006e00d818c9a7f06dc9b4495f883a084a0e0c1c10dd2257c6f384e71f6132b6838900692bf070435b86bb0dd21b9c4af83e724da38f24afc1c11bce13a4114810d0222045435b86bb0dce3d841f281ed02a610ac4af8b6f195a102420682fb220a0eaa4afc6e708561afc21c8ebb0d6e1aec37480c5255613643af8e7508be161c9b08d7d1a7e257a7cbc0f113213d860e08de71d761ba414a8229022a1adc35d86e7085613643af8e7508be161c4af93609c7b136422f92a29bef03ac8c24de782a208a2349c69313b6156c4eb4d1193b648fc49e46938ac615bc4f441c1845205440888117022a03f43a6903d02a6195c34f84d901e203ac377861f230a19ac25d8d5b261633040e083bf0d2636fa590ce9104251a4e88a85a321f6407c3d58805112e110422284170d260d0c5904693a22a1a4c1a7857117e50dbe0bf836e97974b1c42446578d3e136426f86ef24021bbc26284d88b1712e42c542298cae08a42e48bcb229a46fc2c64bcba07a37dc3738bca99f716d42e8884920364c125e5c6b70d7610ac26c8e7508be11bc26f92a3003a2dbc07d4a8582021e8a50ad14d09dd1a4e91f8bca8caf1d3432b8f610452344437486bf0d76342c34981f7073e28547d98a8509a528569188cfa8d27195c7b08d110dd2342c114839f142a0e7c7768693148534467b082291e82109c3758d112605195e1148de70cae4cbc7cb4de7845213bc32bd35b1f2e4d6c7b086e70d6e1aec99a865709a933ee71e8ed91d92379c67d439985f60e629add3351e823d8299acf61084e1bac688cb6f0dd2190437584611a224a8a997c4d326071ba427752b58b86153a927c0790911004e009800901f53f2e2da87970f32407c4258225026a174a6e1cf750911290e52183e1140d355e5238573140d0e7e1cf924f1aae370a7b0cdf70dd23d847d8c4d31f2f1b9c73a4f619bee138c35b86bb0dce39d4215847d1ae21d7c2d392b50e224c0a6fbc22909de1a7c6fb86ef09b2137c0248f609bef1bbc25d84d89be337c42488df29bd73f2c2498fce8d2737dc7d88deb05563e5a16ec60705ba1a4a729c3151ca53e3e20b90b69bcf3e3c70782911bcd4c9e20e8210a63b10ac39f530d8b66105485b52b588564ad273ac42b0d6e1aec3af84d91cea4aac8c253038042143a95ad1050e7d4a5e2d990b6a50b17543ac8444872b057c0c64229872a08a4373842716de13a435b86bb0d7e4a143898711220a081400f5285884e1d7a5b7c23d16dd195e213845f0ebe0e745b793608453195c1ca84e90d6e1aec27386bf0dd21b9c11490df1ca214b42159285252e4ad4284930c845313a42739249059a0a542968121023610ac942930326424dbc852846302be134c11490bf0ab2470c4ae530d89a2117c2368606a23f4a14231911ea60710a46d384d926c646142f98d9e8caf0e54373842b0cae1a1a50aca151c3615ec2bf8a10a5ff374c76d82971d85491e2558fde9b3f367c10c47b9862a1ee21cad2ff084e0e54350875f09b2137c389847296e3105c1094b6f84820c1a516cb71145a0d6c9234a2d96de28b297fc395256946be3418026a0e746bc8398cfc86df142c1b752f5882a0cf422152eba5d62cac1a48b26a5d70d5419f8b389bef37dc15282a71c1d37de6fb82a91fa94ad621586870ebe1a7c9a9529f8b66174a8e1c5a926bd3e3e14782a91f1d1ee631c87b89ec31bac7b084d89b7f3c4c6ee8f09093236fa8b8d17115da159c63351718ae6156c5774d51900620321cac3950cd64a7a2d1c5650ae22eca1cad1c322e21a8437784270d421cfc38887130cc20e5426c842708be13ac2d18d51080a0c1c11e8692872b109c1ca51c3a56a470c896813ea38745c42e491c309a640f4971cd5b0b19470e95a91710916172433091c3207a356c2c687c71ad236fa4f2c5650ae2279295cc95106aa256295ad171256a4ade23784d0a56b45c43758661256a44c495552b5a366490a955c00f00224a8e215911fa6c21cfa590d2cb1641257e4af923f1255356688f8d58a2e345c494f52a18b5616a451351718dd645c426c529f8d3e1bba94bc203250a4c9c39f52858406169a938c19705f149b611e823f0595392611e8e48a4cb)))) (q (q (ReplayFast.packedGroup 6 0x443473f41bd883e06f44b383e3221606f44b38de9037a259c20f83e308961014201899d0bfe17e42f8860325c244246bf86c50e32261435783411f7d06f6141820b004600446bb827d031a06f44ce826b0bf200648b9871d1cd906f601180190866371c089822b0a4e06f26e3c5f9050600648b989ed11fe15e438e8023129606dc0ce8e631cca399c148828f0b2639a42658dc684fb0a0c00c85f9260209f44ce83e50c0609ac38c83d11f1535de1bb938a8e3b1c746bb8de09bd30f8c05d4d7782ce1c7447f89ed02e635da10ec0ef0439378670289249aef3da44d949df9be2127c2558fc68e3b37a44e683cd1bd227347d1871d13be35dc09481c308c2117c7738ee91baa00e402d80890ede1ffc77585010d8e45e26bbc9df08c2117c1e68d7693bf17e42f880ab0152277c4b386730cba0f7c777471d9fb207bc2fc85f108c2117c6f089b307ce259c38e8f0d13bd1c762fc8de113660f9c00c917312ce3f640f786030b0e1c747678de31fdf0a3c7714de19fb23fbc0f78de113bd3c36339865d1dfe3c2c780c4931bbd37861bb85f10c0627b438a870b08c2117c6f08f011e193fbe1bb85f90be2180c2c3871d13da1c547f4c70b1e6d3c062498f009aef375477384931dd10dee209837b1aed3f9e3a880c29f1b0da41e383929e8b0f441358f8a9bd33e347ec85f90be2006400886030e9a08244ce909724d23f6c05d896704ca1c640f7826b1f0a3d1414d8de89f1b3e347d1d1d11f453e368e8892503fa059c7ef8985083a3e347ef8985084a180c2f885f90bfe35fc1f293011fb626741a082d326c61a0c39983a9074e09141b392ec9fbf117c35591dc9fb70f9405d4fd982ce27b47ec89b302f24c844924fd980ce277c81e8dfb1f453f5e2e2903a9f473e8c4924f8d9f1a26ca7d1d38b1f1b05e44f64f17815607e2782c20320953bf683f85d49c0b27b40b888fe8b9b42bc2e64dfb88c2117c9cc486f88be4ca2293c4352469125621990e480cf21bc70284950a4e019c6fd4e0588be149c2308ef89bff184c95e4dfb88c2117c6fd8fdb095a3f5a6fdc49b092a3f82437cdfb08c2117c78282831f46381415d8f171fb23e3477e8fdd0d8e381437486eb1bfe21bc7f34fd99f4612342fc86030e323fea77ecefd232e3c7a7d5c9fb11820d644bf4efd9f46124422f8efc9f4711847844f0588c23c147844f179f5612347d14f05891617e42f8867308be38167028fdf09223fda702c497091a3f926ffcff9091a3fa26fdcdfb08c2117c7828dff1c0a12347044f0588c2117c7828499094a3f62782c46108be3f7c2498fee9a4b0ecc77a4d23886e40925fdc5bf17f5123e2df85a68143118422f8d23091e0284692848d2735123e2478d2308c6149c2ec85a68a4f11849d180670a4d123e69184611e224e7c247939b1e4d348e9ca846108be3c1477c8d23092a4e3c77e406788c23c1c78e93950926122c2fc85f10ce619b485482830dd63c646ed8ed71e2e0b0c16082bb0c223bac75b8ec70076019c81a937ca74712842468f08a743118422f93a11df2125c77f53a1891a128c785539f88c2117c782848d1e214e760b88e76a32f122c701c5f90be219b26fdd19708c2117c7018dfb092a37f2701c4a1091e380a8cbc4a9232d4e6e693938f1e394e6605584cea72f15fc482539588be3bea9c8c5f90c061c5a9c7c5d920954e363cd88330a354e2e4648081136527a6056866e83334e2c4f489fb0ae613ec0cc88f8a717156c2b389f311ee13ec0ccc0ab0331465e230845f095e12747eb401fa366007a708c6131c2111a6258860d005e11a440a938a825701b48cb40878256021a9c5c055026612c4045538580ae4e12879c05b005a43ca9c4c60f0cbd4e1601681cb053e02329b9c059234220547394e7d9d723b6414d8ddc9ce718449b94527a70a3c7c78984971e11145678785271d29144628a8e730a2239f228ac5150a263c029c3c61326f933060788cc0a70b4e1478a849b1e0d4e1625684951e154dfe307829d19cd11ae01d846aa6fb0bb414c824ea6f3131490e519d852e18d409e86d923394dde0f780b68b2301ac2c84365862a0d929bac06123514dce01a8468a6e3016c01581d101194836025920ca6d304f427f536790c61a228c7d18f01194d6e41191a8a33b197c8ce92a28c97118432546c98d923cc29a2c4b924394ce6014813901154cd6245921ca65f18b42aa44fd89fa333a902c42524094c0e03682b701694af6176824e80a7017c148831300a5462e0368041056602d28b5c63d0c920b227fec48d0c2211e4000846880a718d402941d982e2076434b4ff58ae216a464d4ff38d5e42ca7f5c5b5216d3f8e0ce90b9078a4aca708c2ed053645aa128c39d04a13836035803f2315381e7038e0d1fea12647fe4e0d893a12bc7f94e079c22383424a8e069fbb3f8c7f98fdd09423fd27f1cfe31fd612347fe4fe388ea12547f144dd81de1372955c06901654686014828f23411f7601687dca5470164147808a9fc73f8c2478ff29b3b3674803526d8b6a174c91dd0af257d48c65808b070ade2bea5f0cbe1157e020c526522b8afe175210ac435042948163a7873aa403459c1114d1986d23462228c4250e9e1142353c6a7088944c61ab92d68dbf1b7c3b2884ea23f0d5c21f4da5884a3692882c5d50eb235da880d305215e) (ReplayFast.packedGroup 6 0x4b8c79348ad8d9e3b920dcc29f0371117e0cc8d5b08be1184267819917f616322e6c0fd0b9900464798010914b21242ea489d869a4a3a433c19908c246ca40dc5b325891f3627d8ff28f1310cc83346938c06396a31bcfff1f2a0c547e146039f0a0c747df45ff8ae24d7a2e6cecd2519118e2bf935e850f1734945401f883a1a5a00ccf3d00320a6414e82851f11006669182871f0500466d286930022007c055845f08c2133c2fc85f109a219bc2c3812909160064301842526261c5c84b846108be378c7878ee31e064554767401f80221a4c0cc85ff0bf217c4230860308be36946bb842304321d040f584d10cde4c4c00f402388c2117c33580af09a1004626680ed0022238401188ad1b4a262c27d922b1092406c0c9c4cd251603b2011c4cd01da004496c89110b562384349819908c2356c8d984ef12fe24bc07e85670f4500460088da5033211848d986931ab62412008c4cd01da0664230845f10ce032400880231aee235c2d5841d12be1e7426c87cd0d064b54472811709dd008e008886701921a4c26680ed0326227427d8359033211846ad84ef11f203f43c440118d261334076819908c2004427d80230326356c8d988c104de2292011c8670d2635dc064819908c2117c0118de1099d008e26680ed033211842ac8d5b236613bc07e80230b562484137890a8047008c4af87a31215008e3cc8e7480231b1c34981990bfe17e42f884610c0600446bb84630046007e00f84ee8047008c21990191a75004609488670d26122c0cc85f108c2004422f8efb1e0e3c6431b881b1d6e098c14180ad242e376a40dc129199e00ec409881b21aa1dcc8bb8e3b028e376c76b805b06a6022a349cda510ce27b44bb88b9127a35dc78284cd01da234478985c30d2524f64f080c9099a03b422f92d9123616ac20e82130f2e1e7421284d90f9a37ac34192d51326009c82589db194224f24edc4cd01da044c2e2910b02a230d40f289da917336944f689e112ee219c06484cd01da15642128e031bd635dc45c88d11a960d6426680ed0332118422f8ddb1df63c1c78c8f15005e33f44098d4d0f1137ae06484cd01da4b6448d85ab083a084c3cc884b099a326c07649ed9b4a380c4f64de1828e13ba6a5c0191a95353e2d993509a97463410c4d239efe0a2c7cc4d118ab237ec47c49fb9a962dca4f4c351048e38922f3c2ed0bcd06664378198929f044c691491f8192053a274c34720b1118e2fc85f108c20064008845f13d1066623088f309d213b42df80ed08c606642ac86ad1bd637da274c5f90bfe1b1427481171e0a35da479c45f1b8d118e23184cd8b7e4d8c34180272095118e47985f90bfe1b1423181990ab21ab426680ec8dbf1b7c2ea44cd89f604a42d98de12202117c26c8683099a24bc1ac906891e717e42ff86c503321ab423185590bf217c4230845f129e247c45293050b76225c41689fb01da16fc2c4866d117223cc82549fb8ba222fe2d488be923f118422f811709da136c2df80ef01da156448f8df6929f118c2ac846108be253c08b84ed09b6170c2df80ef01da34444fd8df70b56235a688c90b128a21048578c9293f709bc6fb85ab1241253e22f88a5113a13643558d771e0a170c13788c0920b253c482826f13f527de0b380c9041d27a63378d4e85df107417782128e83118422f89f6899b117c07c84da88c711842e3812509d9066635685ff0bf21b144f484632116430c076846108be403c26784cd09b2136c328868301de3c142d785c30e8222543b28199129e433445241999a2206646f5c5a913e5344644a87650dba48fc7d54463a116430c076806708c2118c49e85b3260a225c3d58223032e4ad468849e98bfe17e4362908b218603b403386ad08be27a449e891b260a16ac859889111a21e6426d8fdf0192257c4bb49e98bf217c4230845f099e13344f48de188be35dc6e3c6ab09b135de22f907909b5066685981991bed3596211844a93ef133c2fc85f108c2117c26680af0cdd276e4ed88f093db4e84230845f1df63c1c2488f1493b7159c4ed49cd8b56105c7f5491f8b5616a448f48d1939a234427b89e0939b13ec27a88b893671a5c0b88d6484fb122c13e499d8eb211024c2c58d1e4d259e3cc869691ef15fc2b888f6929705cc7f148f98afe159447c4925858219ca47fc5ad0e164122464ce9104211c76123834f1e8d0c4633887a10a3909f62c98066837b277c6f58df88327117c07784da81db03b44928193272206f481e89ed13660c447f441bd81da249478285c711fe064c4fb826f1295064e07689250b863c120b6c6af1dbd03b607689cd082e464c07689cd082e1c744038799042216b44f640ed8c0617c42fc85ff02da35fc0c983bf01da26740de89b308361c7413e8369071646ec3f0464d8e9a1a84987416d8c9a1a840c983bf01da26740de89b3083607f438e898505a60da413e816d071509f638589ec83274b8430185f10bf217fc6bf819301da26740de86c504fa0d347ef88c884fb1abc4d983c71f35064e076899d037a082c38e85ff0bf217c401180110c0626149708d7f06821b1435781931d0d03b613e8433037a25cc07647f98d42341a13ec5f1002206f413e826512ce17fc2fc80190c0645cc38c874d1afe19bc32d8f931efa0a147dd427d8866082c38e85f90046004430187190ff2)) (q (ReplayFast.packedGroup 6 0x10cc1e2836908321f8c1c5816702de4c844894603921a25ec3018021002e10d40db86050bf61c646c188e7033a3a526c1c1ff06d21e2c4d7cd8f11bd180e04a860312f5025605480948c0718142fd87190c0625bc4ab833b1dc5180e2dd81ff0c0525ee11f85bb11221e9411287470d5a1732301c3690f1609b44a842e785ce25bc385897a85cf181448685fb0e321c0c1fd873b086a10cc3819205135e18042fd874d088e444c2d9823d251622543eb8603078e360c1734603847e26344da82d30682180c8da42e788320f1c97e8f9d05ce3d724d7c947133226bc20c81ff1e9f16ec644c2d325f9258e1f18dc4921b003c1208017048610947cd840f004e409c3418cbf0e7e369481c903b121a112c4b183e307ca02da4b1c01700a2051c013868309b212f47a7490d802e01440648205047e08f464482c9121a24ac4ae896312a216d42b885ad0ba241fc4af503b8bf617cc337920b07c602b472450398482090c212840f004e1a0c39f90358be6181438a4f83847e08f47c1502d8bf617cc337432f82260cba04ac23f047a0252813c00f002e007410180fb00a13ffe120824308422dbc8d7840e9ff71aac7fcc42f16dd3f8e21a8fe29fd315cc9ce4fe3884a417a7efc4211fb31a8c5b74fcb832e20a27e3c35506c2261a7e1c5b9033e088a684c0831a113eee3ae93329b97106c6e54ef18d5e3bc27d5cfab078a0f044744fab91ce0f2c4d14fa3862a1d2221ec41507c210f27cdc2030482090c218840e8eb31d642224f9992de237c0b7890e9f2b0cfc8164f9381022a027c4c08114953e0e163801912a1114621a84509cbf069c1e390389b37157c72f46818692366c6a942e185c21a027bfc31726093df60cf856705f13dce08a8f3e9e8f10dc089822a9e7b13dc9154f35a29213bc0cb86ad1ca93cbe20990b09e1b0cf421f4f058ae23442766c0fd02a13b2e2c98f269d3f170c23e84ec9d0f159c2e84e798b62344273ac70b0a3939b628581b30aa139a62b38c928eb31d642e84e6787c24b2c731d01121ad393e2da8d529c4b105c0688e4f12bd344e3558d129c0b10d48524e0388fa4ad26fdc55b0a0a173c8d8851c9193105c464479583ba1e542204df188761a3a6f5d01f2009088e95982229bc3105c1f08dd19d221a5a188c5ad02f20c426e7c4a5102936ce1d98f849b5b029404d80249b3f0a3c4214d85805e129402c93a49af7030402280109aef40941fd821a9a9b01a40a3918c9a970d546b39340996b1704218821904364dbc8a7822f01820042322c6450e7a19ec0ca446b806e420c84d8cb508d525b602a896c9a471b2c87f92588c8f19ec3238606810f015401480869a2f3c6c72181331bc534462d485d0996f16ec65b4d0d88de339607a84da996f407c80d90fb0e8e03f43568cd09937126492a40118022409a10ac0110429323e0088d9e85bb004416e4bfb802247925f4c0111b9d2f960088db2957b004485f49f38022323a4f6c0111cf127860088d7a93b7004468649d78022451208ec0110239270e0088dac8233004408c48a78022229a4ddc011279d152e008854a932f004465b46b980221ae24cac01126d91a660088698932700449b040dd8022037216dc01105b5065600881948c0f00443034025802200924c5c4a5199d25fe02c829f005a25fc1e9808c92ff183c7b9876c92ef04cc8734961a4fa46024a2c99f11c6263c4ca83611951250e09a81088c77075c31d493d87964b22497c02103212056100881526711f7602c87dc924324ac498833b1259246e24c90f2922304f4669490b8daa184401d82ed26f52416096856091f300fc03581df016523de0af904f07f60862479c0ef0f5a4c6a460c4170b56084c3cc8fcb1c8d219e1eb8d84908b05c410747ad89be211426d474186c213ec85b430b80220c2c18380c10f591bb6242934287ff10241ff83a28ac30a741758ce485eb091c17a40df8022037c92b40e78022039c8ad44cd89ae421439f427d84fa13345f2856717c513362b9856117d109f655c8abd0ab62aea0fdd1710dd9064e00881fb00a1000e68b800321cd03b697f80ed1bbe0a3c76540ed85520a446e8406787e61102008c4cd01da00440c9855900ce15c44eb4193832609f2230cb21109109f626680ed10ce470c4a14199882644120c9c8f305d100460cc846109de03f41748011099a03b447b80238aca4d7a008c4610332064c27780fd1ab609f4011801110ce25144b083df0d4e0d6c1a188c1022e265a226c3df06b611120c9c44d0f56225c0c9444d8e8223dc0cc8461089a43ea47bc4cd01da16a443389428e831334076827d0e8215649af48f38332118422648f186aa4b5a050c4172325004600889c3014203b445fc5a90bfd117e2d4855b19360b7e16f8848814309f400890c30b1202844dd427d88be23dc13e486f89f60d84942427d84fa2f2c7fa85d509f621bc4f9427d84fa22fc9af48e587c223862d58c9b0eb2435a46bc5ab26bd234627d85d491733a7c42548ad88260f5c22046f3886e499a2fcc7a31d260c5c6fb45f18b8a253a13ec27d08bf1334076427d8b9209f4008845f137616cc478857f2646246c2d584170ba2212c3cc869713ad117e266801108be21bc3a8445f81da17c422f81991ab6344437984cb1e4d17c6076845f015a06642fc85f10cde3cd479788ad272e) (q (ReplayFast.packedGroup 6 0x27f2048c01d01221fe48078fc68ff30d5400e84311f3617cc3028fd924b61d7c21b88d311bd024600e8f9b0122087c3fc93210862049c34f875f08721afc8e484d922c6486476c8d5b13c902463fc801d0862244c82b869f0ebe403c99086050b6624bc35686e90e8e136444c8091101e4b5c7c1492f803a3e6c09384390d3e080c2f9800f004218142e384d92366169c8c2847d0a1d244e3fc801d1f3608f418d8437125a4b5c46cd2c710091fe6772812703161d42097c4170b6a2734221812f1b2d1da62da8e4f09f61da200ec129024e00740c68ee50316049c00e8750863710bc3fc401d8252003c00e8ea1027d049e0938fdf0129049e79d81271f3610cc4898931133e0d141af8955063633cc46c49139e76049c7cd81290866394430085fb0d8a08fc49786010bf610cc362894d0d5e39aa093c127012a10cc7ff41279e76062c30085fb0be618140938999128e47e46bf41279e76062c09486010bf61b140938f3b122618042fd86c50252394411f892f820238d472083151c6d244e4988913133e16ac493c4fb24d9241e4c789d1113b16cc44e4901882e3672471c4130e8121664c7893513a20d3472c4761882a1a02364c935247e3dd44e24637a5720d6c1a889708317062c2188e5b124e062c7cd86370d9210dc3b0890119e625323b0c36106891b26493876111c60f34483892706c218140c585fb0e3217043818859088a1ccc402880920361d8c3a186c90e55241e0c58e3b133d238e493843b031610e47cd48d99202238c8fc88d88ec3062c21889270c6e10ec0948243047a4c8448383a507e21d8449789338b06430a497c637124e10ec0c58e3b1289241e007892e8c6f062c7cd86010bf617cc11f8605047a40f44839321126610dc38c86c5127e4494337801912ae25744aa870b0c6d24fe0f691109267249c0c5903d079a24cc20989bf13de24fc1b085bb263d24ce4da893306c216ec8188744937f062c483870b0c0a17ec70e4927831617ec30281bf0e9e249c81e8907134626fc3858e1d8e323cda493c1bf0e9e1d2c4e8818b1f3618042fd8605124e10dc38c898f0d8a3e141a68fbe924f23a46798934920f17cc30288d3a07a1c521e1c129078506367fd833a831704a475192cd1e8a06fc3a78f5d11a63d740df874f1d46090411e818d1eb20084007818b07da3eac70e8e7101a23e620c6c42b001e0084121823d09be1ccc0c683aa91a7245449388d32006201480d890725ca422c4894f5d9d464b347ae90c29f0b2744357898e9ebb04a42fd85f3047e003c00b823d0b1219b464a8d589e8b090411e8f4506763d6621783049e8b090411e8425060a025279dc2051fc53a8e094800f003a3a867fd80fa9c770c3c30085fb0c0a10c438c8e5b0d8a38ec7994e6b869a3b7a72dc74b20ad2166990800f00424cdc77b88590bb938ee30285fb0e3208fc76783151dc5049e00b801d024e08fc498894d1146251c27d8e3b1d8e0c7478c4e599c9e04046d74dd18d5e3952192c325260936ce2d688c89a5f09041218d2f081d366e282831087870f0c9324d83900a33ae80f901b121926be1758cea931b16d485c49878ada1cb24b1c1a71b35248620b8dd0921b43ec735930491bf237c679892c920f234c679890683b315e40ec432f847e090421b832e91cf104c20a896e91bb16cc3a347b98b2a32723b3c5731a211d862fd85f3047e003c00b823d01661a4e33682c88c071d9c3b0459da38626fa1e1c23f04824aba1c4c441255a1cba19dc33b1f8e22a41ab88cc867722d44e8835912e10b9e0d2896b131e0d5c4cf41a5834a25c41a58986834b0cf41a089d0812b181448685fb0e3202542198435047e005c01081a507c60f940db82e7124216ec19d895511ba06747518313062a4bba19dc23f047a0cec471819d1d420a14751433b847e0cec13588df033a3a8a173c2e7047e3e14753826b1262067447142e7925623740ce8ea6834b181448685fb0e32025421a83fb047e090c11e83a3034a39641738e4907123e746d98ea68713005c01081df036d0b9e2fd85f3047e3e746d983d31d4e23740f190ad01761d3433741a5921a18142fd8719086608fc0d2838905ce3d144a84389847e08f44aa83d11f160a147ae42e786820cec9708968834b392404a8963121a0fec121823d074a10cc21a86010bf617cc00b801d25c21b14336903b0986049c277409585ce24342198435012a24b4499893105a60da420c81a512560c6c46c83c5068a0e243f0838b02ce05bc99089068713406c3f587f7077216747d143458bf6181438c8ee286370fa42fd85f3047e08f41c441a5847e08f419d826b048e3cea04ac2e7121a10cc0d2809511ce25aa04ac1a5012a243400b84350866007409385fb0c0a1c6418d81011cb60cfc4d7896e863707fc45988a90636226a0d2c605121a17ec38c81ff0b7602541e18433002e007421a8127087608fc1a288b311520f1c1b4878b11221fb4972874907764a641dc86ad034a1ee434943458c0a24342fd8719012a0f0c2198017003a10d409381011cb60d3419f8345130e26b44a843c3921a10cc4b5898d086617ec2f9823f0c0a08f438c8ebf048e25541f48389a5c2449204ac5bb05ce2434219860312d6263420c836911ce02544aa824707860e244bdcc9d0fc1239e219898d06d2238c0ce83c51eb2) (ReplayFast.packedGroup 6 0x3ccc64f8f0309924584019863d1bfe48547988f370dca482a0f3c6d90b9907961428783075a01ac0f380b501663c9416181df03ca3bd21d6c2850fba0b0c1d68f25102b154c28a8bdc8fbb349474a4783850a01bc7b880b305863bd43c1878b87663a523c1d13f03be3c940f2d1871cfd018e037824504d2464425e8f2d016a02cc3078883058e07940318e948d9304f43ee90ff05cd1a9e3678631047e04f4258939310c2197c787805710be3a543b88d7b011e39fc0e181d31d3214f479246898e463bd233cc6790d9a18c430686891ffa4d9c40f46898cf2205c43286888d271c9c792467f8e4e3bd20dcc815037238846bd8e7e8c6f13142658f031bc61844017805b027a4e92300c5ad02f214722f9c4310e7d173614e8c8a8b3b1c0483f8e688b23105c85a452f87b2024226ec417100a201c80f8799200a072410844078d5a3dd21e1c69f09b90d162db852e8487104c121433b8826219a19cc5ad10890cc60bc88fe865f01648d04303878a3462173c0591b3d0b7e01f859085bb1714736429f9f3632d2095c2b7025509f624b9374844316ec110419b883a066a12cc2052305090e1e090988483106433f41a58852323a0c5c9db05b9050e14f8a3e81f30f9c12c401d803a062c0e185c90b522f8c13e819f1195007600e85a901f22f5200ec1a51b4a16a45f384fb0b562c7c101818b003a165480785c31786169c1ac850b23f22f2412080fd023a050c0418d0d17b509062d481a50b8636945f385ab163e13ec101818b038604a474f91cd17b602e42ea8083109237bc59041a59b4a16a45f384fb0316070c2e48be304fa067c2ea8849203e4c220c5c18b003a16ac2d4859515722c7c5f181a517ce13ec07c8bd5201e38c44358a01178605f406480e3004a02545e485c3090e047427640f98b5216542d58b1f034a2f9c27d836101f22f0c96b8415101a408c41680fd0baa15ec74f8bda81f3416c35580f9019e48bc18441a59b4a2f540d2900f178506961aa92d7082a2014340901f179243ec07e818d8b8647da0c5c5a90b562c7c965812705d2226427d8135101e2f9c8078da517864b5c5ea412785be49fa04ac33f1cb102464ce85d0802f10bc3559286801f005c7fc801701220c0c34180270482090c350800e8123005c120823d060a10bc00b400f801e103a00bc09512e202444a88637068622a44b5809512e2254419788df002e24b411f83df0217360c2204017802e40f447340918122049c085416d9efe43ea093c127012a0fb40b6809512e249944b585fb047e181446f87191d9e0c4c08a8e4282db090412188df040a10dc8d64127812a25c41f388e712de464c402901b024e02544b89193100a406c80f8369012205b417b896a82db08fc1978330824f02544b888a924ca0cec1e18437257e24b2085c5fb0c0a1c6477a4091812a0f344b84021806643141274017882a105c487400f831a05b404886010bf6003c19786c5022a33443a8400f831a062c0b680910042005c085893512b2049c3a890c3034a0b9c69d800e85cf17ec2f9823f047a02a42c48692801f24544d1800f0042418c47441a587ce33cc474412782da25640938090821708fc00b8ec3031602440d2810b077e0b9c19c812712a90ce611f811706661ab41d98e5485cf0efc093892a8217005c0d2823f1d86062c048801d088a201480d82e71262045c8658e3700be042a173c017088a201480d901f1da606940c5809105ce3b5c4cf895521f64c1407e86cd02a20b0c76d42e7847e24320d2c30f002e062c04886010bf608fc36285cd1dbe1abc4a689690d4e0efc093401782da005c7fd81a4802f062c0b68091047e005c49a898f12b2045c19986ad1caa067407f88e8802f06340c5840702da024411f80171ff60b9c19c8117066605443a880ad218616fc6f3919b09d90ce64b4835712a10cc6486892c831b17ec30287191e71062e11e823f050640b4869416d884a02543558b6e824f17ec2f98dc51c9202b43364091803a024444f8127116a105c0c688cd02da110c402901b03164afc451418b803a10dc97288ae82db00744668127116a024444f8417031a110c402901b0662062c0b688ae831708fc120833903150cc630085fb0d5a1b14982818ba116228a093c01d0122233409388c52542062c19886ad1bee15c445d4331884a007411f82411a5e1abc19888ae8317233430085fb0c0a10cc88988af0e32410a093c74f003a10942fd82410c0a090c38c8dbd081e10cc457830f119a18042fd86af2465024600e88cd0c0217ec3028f9b024e10cc45786c50d5e0244462874f0e324002048c01d1e76228c7cd85bb086622bc40d88970f56024485c889a812300747cd8433115e206c4488f3b114607fc81e88b306d21e2c0484127803a22d409388a32642059c2dd8cf3113640f445988bb0e1625ec3fc4127803a22d47cd88cd0c0217ec3028437115e1b141a586af0e323efa048d00f115100761a29035024e02440c589c9003a40f4545859c868b0074218875f003a049c0948345201e0cea1a2c091024e00747cd818b139210c439f8683068a274427d906d019224d42da90690d5a21643c1814101fa1b2242cc091024e00740c589c913a213ec83680c910b224d411f8cea868b274427d8437120d024604883448ff30f041b4910e812302440c583610ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cca031c4b11e350086796860f00421ecc84d886510ba018c79886d505da09e413fcf0f26fe3c6a13ccf3109ce45fc7994063853a183c3128f1b19ce15547874021853a1b22001c0051e5a000c75f860f053a00840318de3097a3c3c78d827d22ae339a031c0210916000c75f80051e5a01540988ced04f2151a030cf330c621b3c9c4402180063afc0078ecf000a3cb414e8e7f006e018418783171e66008479886d51bfe426c42e80631bc604c413c4063800a3cb487b8ef500c63c3c8e5803280c718cc9c4849b00c509e60028f2d00063afc14e8e7f006e37fc3da87710daa003c767896d19b2334c2598e951e1e330c792402180063afc0028f2d053a183c26b80211c4101860308de3026204d479884d71c422414138c6d91e3504d614e86d51bfe0bb465c4061801e3b3c14e8043026a388426b80611e623c3c36a8dff05da1ecc8e587df1e6e0d8c09493030d1104d614e860f0041018614e84d71e6237fc3d790d50269000e0028f2d1cfe000c0008031005638846f1827101fa0acc036908108f645cc7878f310c923ccc35a827f10da122c9ad400381fa001479680031bc609e4159806d210245cc787864900c23ccc13f848b235236ac4108e2110d211ec35a8f3084ff0acc8c58cc1029d09e60018de3000a3cb4138cecf0d961efc411932f1e1e04d613e8f1a800718b402780051e5a39fc09882a9010e07440e28ef51d2a000c76786cb0f7e1dc49de92a280070ac4910807704f245cc787830f0c5e127c00140878552348c767921d010e3c3c84084b90562035633f8f24810f487424582a924b21dac86a80552351001673f80051c863b8c09a8f0f010e3b3c007837f1d7d021e8c88de3026200ac02a827f06fe012475f8e2105360bac05f808702120c3c68782b91dea09c466a87b124b1021e05f802b0efa1dfc3bb909b0ede0354125816f010d04d678d80051c860184771861f1cfe04d42eb863d08f214c42b08ecf001e249475f45618c3e1582298ce7f1dc600147218061026a11e42eb863d1bc605440158499190e3b3c29886391dea0a941389371062a28443b685e103e2426c3094639857247fa298c00502a2378c7718e43026a39fc79281d30a62284475f8ce303e511e623a848b099213146f18f250056321c0e98ecf01121db43b5909b21aa11e423b85e10a2a184e03b90ab1d663bd475f829923d1175e0028eb48ac30aec8fa4315893225da002ce7f000a01c4034807500e63a546f18f0f1d9e079475f8ee300560a3c6528560800b001475f83150ac34de479244c3a6ee3bd218ac0051d7e0dfc78783151dc50dfe25d921c862b001475f83151bc63acc767828f1cfe074c0158059093a457a18ac4c92439001678d8e7f03ca3b3c77180370c3e0c5479284c522de378c14d813d275e0ae477a827106fe46140248e2105d6092c3d987b50ef21dc400243159cfe079476783151dc6130c2988de30576010c05a45318ab201f414d813d095e074c5228a11057207e2261c5591cfe0c5477180370916132425d8de31e1e0a6c09e81d300b6326c9c98e110eda3ccc798909b1d760cac37282b90bae3bd45058a190682335218ac1291dc645bc6f181530536012426b827f1e623c3c30982ed123509c60eb81d11e4a458c73f41e5801e3b8a031cf25229600ce3918f36801f00cc78782711bc6003c78191911e5a3c6c36c81e51c86139c799831500c604a40a385611c41018e0078f0304e2378c0198f0f03ca390c2738f331e3646447968043097a01bc1228269192a018c2568f2483cb09c46f180331e1e003c78191911e5a3c6c36c828506261b2c48281350f7a38843ef84d706c60bb4798400f9e36003c72180331e1e017c0078e4304e2378c0198f0f050a18e43688531193e388401e81471ece3cb426181e48a63003c72180331e1e09c46f18d33094612847968f251ef214c4272422789ce3c3a02fc4e71e65003e00781351e35003e1388de30f76388401e805f062600cc787806f050a3c6c66f8f2d0c82130c40b8843044e1ebc3d9877b0fbe250c1b180bd0d8e1b5c798800f0c36482c32383730049210e0198f0f04e2378c261864105da4ecc798481780663c3c1388de3098601bc32080fd1b851eee30c828500430bac09680bf004109c61388f030c320a1478d813d1b0909c602c80331e1e0a141388f2d0f76210c3658f331027139c72147bb805a1eec84d86c99a2a37fc2a3ce2109ae3cc2138c02d00b20a142a386c91c860c4c4b6876d0ed6426c8198dff04e23cc42f084d723da3882364c0331e1e139c78d86c91e65151e0198f0f0976187c3208059050a151c72184e71e363ccc09e84af10863c943df8cc51b7e1dc473f8cd91d29151e2a38f25095e3c6a2a3c13100663c3c25d861f0c8200b41428cc51b7e39fc74a8cd9038a1db42a3909b1e6645b46ff86e51e610eb62528f1a806700cc1d68de309323c6a1d6c033075a1f76781848d1e350eb6019848b1ede0eb2019c7dd0066378a3eecf1b005a173609e8c86875b3cb430783ad0b9a378c0168783a33a3c6a2e6c3ad006700cc78d43ad9e5a125c78d42c38e663cda019c2850066254c796424d9c9a339a019c28523aa390c03480331c42392c0a387af1026333c78184c909ae3dac79882c30c2637fc1768ef5006e093473f838124323cda019c2851e86) (ReplayFast.packedGroup 6 0xcc0158ef51bc63b8c15280111cfe000c78184a502863afc0108151140e338c0f840339e36378c09e8ee28057473c6f190ab1d2a015c0018f03094a00840088e7f007202243b6908319923cdc7ad802b1c4209444c58ebe8057000c78182011ce63afc79886a104c100868e78de3002239fc0e881c51dea42ac74a40118c8600449038de280233c6c0018f0300fa00bc25280111d2a015c0108ebf241e3acc9178ef500e63cdc0e58d170c2a02247b1876c804300cc78d80111d2a015c321802100063c0c252802f0266022c3b690831315004678d8643047e000c781815b215601dc6d08ef51d660c3c0478ebf00223c3c89f8f2503ae00ac7218d7b1dc61f6c710402b80063c0c252802f00aa04cc6e7808d1c421dac022877b232a0092008c0771d663afc8558ef5011e056c0018f031e361294017807d047e11d402d8dcf037238847218d17008a004404584cf0eda078c18640219ad2390a008cf1b026603f40018f03094a01f40a88a44800700446f180211e5a000c8b78ece80073b8c00180211e5a00446f184c90056383474a800f1d7e00b69078d248057008479680111bc600a61608062804300ac75f80111bc6008478d84c71e4a122c0148f0f0c66000c016885b21aa019413e8e951c860794767823f1af63b8c0f38e20805b00ac75f8f1b00523c3c9bf8ee2805700840088de3000600ac79b88ab074248bc80780af031d00ae01080111bc6131c15040298022378c8c884bd00423cb2008c02b1e5a00b475f801106fe3c3a008c00300563cb40168ebf241e3bd402680871d2a338c767829300b208dc8b18f2503ae08f40b38d3108b2127409a8e431af6004471080bd0052429c3ab863b24be1db42928777075e056478d813901ae036420e82d307f104d60168ebf00563cb400180871d2a338c76791631e4a12749078ef50526075c7718cef026249343df4087800600ac79691631e4a00b475f920f1dea075c03e819703ee021c2a9851507663b3c15a8abb011f0a947714087800600ac7969163005a3afc9078f251dea12ec90c807b8e4a3cda016c00300563cb430f804d005a484c787402d8066000c0158f2d22c63c9424e805b08ea00b403d8e950a2a07348c7407b83ca3b3c11f800300563cb48b18f25093a016c016807d009a056c85580771dea009467c80bd0eda1dac3b7877721361dec3ff8f1b00f6390c68b8315021213fc2f08ee30682093a03dc23f1af63b8c7108dc1242100ce14d8ee2805700cc767802b1e1e0084245807d000611b478d807b1d7e04d4047807300ee3bd47218d171d2a09f440e912e80f700cc767802b1e1e3b8c36c891080670084019876f0ffe122c78d8ee30db24da2019c03300c7079475f403380660a5c010848b000618b41cd8ee3065e38846828f1b03864952019cee30042122c77a865100fa000c0318e21006600a4010848b00563c3c02d8ced1d7e04d403980771c863a540e5808680c700842458003026e018c015c07b005504de328807d1dea00ce76782cd12fe3afc917803280c73c3c77a8063026a01dc14040639e1e3bd40318f330c660aac328807d1d7e0b3c0168ebb1c860c5478d41359dc60aa40158f0f0c6608fc010848b000618b40478ef5026a3884014813721cd04d6787813505033a540e582a90c66008424584d71e363cc443d8c9a826b000c026815b004a04d479281e3054504d603e80210ca2156426940638552018a047c2b12419018e02d8f1b19d232c4304854680573b8c0108f1b00563ccc366863109723c94327848b055204f4031808f0e421dc479b8f3910be197c39986091e61018e11f8003009a075c0e68ef51d2a056c66380250502425c08c9364805700ac01bc2a91dc500ae01084b91e4a00ac0318ef51dc6008478d848b000634cc3148135006e3cc209ac13d0c121b4c09a82b11d7e00b417682eb1bfd04d69178d0f1d7e0c3c016813480c7008425c8692806f26ec27186f68043000c90c8f370e46008477a80370006486479b860b009a0a2c03181e51d9e0adc7718de3005a4b047988dff0daa0bb4175c7b32136219442e868b0bca197a151ccdd2175018e1458227056e018c6f1428b8516378c03181e51d9e08fc01b800324323cdc026918525822f6c2f585ed0e1638f45e742a18e423c92145c0030256089e0f28ece806f000c14180371dea089c75f82a30516378c0958ece844f18b490640378542008690e8ebe8007000c771400585060a9c261400380423afc316800321c6001479680031e4a008475f803708a600aa06ad1071d9d00de06a8f2c80571c8479b400380423afc0018e43000a39fc6f1802b006e089c78793351bc63b3c02c8f2d05523c6c09e808b0ed640cc1b2805e844f378c01b8ecf000a3cb473f802b093e173478d40618e4209e201bc0051e5a018401b8f3280c3018479880051e5a008475f80031c8639fc75d82b11dea089c154849f0c6621ec9b8406180423afc0018e43000a3cb40308f331d760ac4161cef504ff1c8c13cc2c31e7101860028f2d006f0aa473f802b00423afc78d84b1027a4e4c787908105623bd439393451e4900860018e43000a3cb473f8037004209e4798806110ba426c68a84d71c410186796827f1bc63cb414e806309ce018213ccde3001e3b3c796829d006e1b546ff909b10ba018c9c486312492)) (q (ReplayFast.packedGroup 6 0xbe16991b4805b03bc2e381151aed00ae2b887a280531c6400040218b12430a008c2571a0d003e965856d076d00160ab805d0ea5000e02e80bf0eb500060088f2d00063c0c00084a31e350006771802b0002378c0018f03005e008442f877112da390c42e9083001e3b3c00280111e5a183478d84d115ee139c71086a71e6500860088f2d04e200a479880211e4a003c767802b00223cb40018f0323463ccc0008de3005e1834699865f0c663c3c78d813d005a022c3b6876f21061ffc27185010b9219dc13f8ef503da39fc6648f370dee152a016c055102500a601580111e5a000c78191a31e6600046f1860d0daa197c3198f0f1e3611a440940218022000c00080050ab21352007c0031e0600046f1802f00223cb4306878280033c6c0008f311dc60084767800f1d7e010411e80111e5a18d401580031e061b64670802919be38847878e43028e03041cb830100de0694896400180223cb40108ecf0c6a3b8c01580031e06183436a865f00a6217442d8e432106392c7878f1b218e0004441805e80433b8c01580031e0601b4010862f005a3cc42f38ebf056645ca016c0111e5a001401086331e1e1304792801100c23cb2010cee300223cb413880210056000c781801120e63cb2010c0111e5a000c7818035007200ec7108e7f1d7e0acc917847b1e6e3cc40108688805700b40158de2805b004401b8f2c805700447968057005a3cc40158ecf00da00cc799828300223cb4699847b0c4e01048eb8ee31c4209948b982a70c9e3bd478782fd1b5635141948e42805700440158f2c80673b8c0088f2d05520a441538de31d9e471c77a402d80223cb477182a905220a741538de31d9e3afc77a802188a63cdc00280111e5a471c79980211e1e130415040219e36004479680030cf23c0a002c0051bc6000c78180111e5a00bc010908319f90086771885d0eda000c78180051bc600bc0088f2d0c1a0aa48d1896d1e66390c273802d1e1d00160018f0300223cb430680331e1e0014771802110ba00b66738f1a8043000c781802d00423b3c0368059233239fc771800500223cb430688632106426c6648f3700c63bd40f78453156e11ac75f406380da000c78180111e5a18348608ebf1e720104315826322e60b943248f330e661b3c8bf8f3080b3008476780331e1e3b8c0088f2d0c66000c78182b31d7e242c79882b7058500b60088f2d00423b3c792802d056e19fa016cee31e4a00b400280111e5a00cc40a91d30cfd00160088f2d000a015e75f829d1dc50016141803300423b3c03680111e5a000c0208ee3054e001477a8f2508a6474c09585150a22154c6394033806600847678cbd1a6614da019cf250066008476782b71dea00443938f2c806700848408ece805b004479680031e0600f401f80411c4239fc75f8513135d00860088f2d004200ae1488ee280433b8c0108f0f1e3600a60088f2d00063c0c306824c80433b8c01480211c8500a60018f0300223cb466f8f1a80433b8c0088f2d0c6a000c781860d09ce3ccc44186cf00023d92008c0111d9e018c01580290042378c0018f030c4201048f18f0f00663c94265802d1cfe015c0f78453016e19cc79b80690c7a33247218f4d1e65015e0108de300663c948a38e9500223494767402d8042378c0198f25228e3a54008802d1d9d00ce02b8e7f241e00ca02bc0211bc600a48f18f0f0056004476780031e06441c40f908308cd00ce77a8029245e01ea015c02b005300846f1801100523b3a015c48b00563afc310803323c23c3a019c0030fb900860088ecf00063c0c0108ef50066124c2548f0f1e4a3b8c0078ebf0c4247f2019c0111d9e3fbc0108ef500063c0c0088ecf006601dc73f80791d7e0afc02b805912c21844032407980b21864144896080ef008477a80111d9e483c03140659ea23cc202bc0111d9e3fbc799803300423bd40088ecf00b200ac75f920f1cfe469c3b5903300ad00ce0088ecf00c600cc74a80211dea0044767805900063c0c017920f057e39fc0e28ee3051e02343b6876b210640cc66482e71e6e3ccc1288f511c424dcc798403380423bd479280111d9e44fc787803300563afc31082bf1dc60a3c1738f330c7a3d443398f310c6e3c6a019cf25227e3c3c00890e11d9d00860088ecf00b2000c781802f0526019401087bf0ee2208c67f808d1e4a072c74a913f0065019600183ad1e0500860088ecf0f16004476780590526000c781802f00ca01f40108f0f1a2e022c3b5877b1e36390c0158ebf227e01e479280771cfe25842f088511dc501de11e80111d9e012c0ad8025017a3b8c189894280cb008478780111d9e139c799805785ce3b8a010c02b1d7e08f40088ecf052601640018f03005e0ecc6658e95061e015c4128773004202340458e7f038604a4025815b00ca270c3aa40659c8604c4771405780220352019d1071e1d00ae113801180063c0c00882bb1bc60eb40018f0300220aec6f1802f05723bd477182b51d7e0a0c015876d21364e1c90482791e6100ae0158e7f00063c0c00882bb1bc600bc15c8ef51dc60ad475f8283047e25b49c28e431d2a35ec64f8e208057000c78180110576378c15c8ef5056a3afc78d8033094a050a010c49326e100468e78de300063c0c0088e7f1e361294019802b1dea050c75f802100e63aca010cf1b239e) (q (ReplayFast.packedGroup 6 0x16a415c429d81ba16cc1948431072e059c1d6829d1d5a22f48078364875f013490c92c10be50eb61cb816701ba16cc14e89c0872f4c8419442bb865203742d982bb23a20a7215dc329052e03741cb85b306022704990906d26de0aec1bf894085770ca40be80dd1b4a038c4f880250576170c27d848708c217521b2c97d082a0d921cbc0dd0b660ca414b8301264216cc0b38185053a26a4209900f12fa0e5c1b2c5b306aa110c402880d203620b43a385d50d5a13dc6ad89d4853b115c22e829c8603115c22e932102ce0a744f340dd86520a5c06e425f8b8a0d92128c7ef0601037612b89f504be03741e988fc81bb095c99188c7010227ac22b932120da4dbc0b3817d01c600941d68251105e170c06e8487164225221d6c25713621c2c4f5425f8862086c12b825f139627ac07788c701024c844d88167075d097e12b8203075a23f4990903d07663bb41f481e9201e259412f8e7c876711640f685371dd10eb612b83ad129227ac12b845707664b644638081052626c21d9c5bb105e407c85c43ad875a41b21d7c45706190eb62e28459075a3c24101854100010eb61018257075a135c99185a70be6231c284862901021c521d6c45708b23be429d80008737135c2f9430d88261c2c1868440872f4c8c45e437f8b8a149c21a906d264200a6014822e86cb04541168d7726de036c032432f88ba116c0ff85b51c31060628581b30302477a194c25712460ca419743638d5a045c7ba432f84ae4d7c49143298b522472045c43501150c5e21b807904550a762d4829d0a350c56990906d26de038c15842ed80de466a175c26b07790a7641890d8852705cc17542659062094212bc1bf0e9e0bb41328257053a117422c89b9138e1574149431188ba116c2db859e8603224c95f42ed84ae4bcc4e042e78cb21ca2161c45d08b2116c2db883a857f117422d82e684cb4bcc13242bba5b222f215bc74f0bbd09962de85df05760adc2c2825711d6270414e89b90ab2115c22e845b0e96274c27c88b704ca07f42d681710a3620bc2cf85bb126e045418042bb856e116400081071e0d0ade2de85da855316f43a785dc84af0aa415b825705da4b344fc42b785520afc14e90c30ab2161418582ba85530aa4861829d0b1e0b0c86142a984ae196415f82a92186156448e82b7082e0f841c442a984ae15d42de829d0d8e0afc22c90c305520a8c6798909040a0c042d38537022a14cc45084f91fe10aa6861858504ae15d415f845d08b623540fe84170b5a0c4415485bb0ffa20348c94311a18616f410285a70a66000215fc29d057e095c32c86c70406115c80785bf2186169c991906d26424dbc0af80e3004a0c4428785ef0bee1bec8c2866d1fd90c46363843b1bce14dc091831106c229a2188c45708b23ea48b18f9e861b354412842bf85660c3415f89f0861b0f841ec8903207a26da15fc2570aea403c15989892646233c1aa932102ce105422b82bf087e240c403903d106226dc175c70b04a10ace3a58f4884af0a74159891904ae176c2ac900f12ea1054101845708b20a5c4ec858511de27541f0906d264211040b388071062094438185f309ae14dc77c4257853a17042de893b13b2095c1bd82ea85670a748618559056623bc2c2829713b10c2e34f874b027e136439b8049206d0c062df82fd19a213b424286c50bda19ec26f847309b10bf610285bf0466049466884ed0d86427492742ed8ad20a5a175c8ef207a269a154c9090552236a15dc2bb12510b9e2dd859e8587161414d42bf81061e5215dc903054627c215cccf311e90ade47a85590b0a0a5c4f342b5808601bc05942b38ab20a7415189d4856305f406e42ab8cb212d2154c2a312810a7614e90c2854f1c2c18842a388ae1174150c5ad02e24e346a4429d8b060a6e38d8000852f117422c8293a59616dc920428b88fa4ad492891490a12142c374913b011a11c403d42898b82177a140c3e121ad09fe138827d81fa08943d588970f22356a12bc5b916e615b43d3907d04ad09e63d588970e8909c623e8f3484c7098c2944265916e4c8c48b4263a0fa224c9654261a262096665b880484af117422c819f0a55094628f85970a41093e3818730849b0d74222423f85a610547dd416da03e406c0b6423d88b611743fd4237882605bc748820c844f1a5402a42158dc221c49824201879a0f4c1e38ade83cf3b9c77784911dd1079603a888e83c705f407341d7882a447a0e9c0ef027d07462e3807b0397080c47b85a68393108c70241b99f26313a0d2c5bf09d5065627d934c8317062c0ca8a9902f22bd20cac16f02e62d6a0c5cb4715c205c4626415b828e4982014c0291af505660148dac828700a4322413d80520c2a073c02901cd037e01480de827300a410a41378052069209ac029031504ae0148e3c823b00a452d411980522fea085c0290c9503760148be881af00a45f240d580522af205ec02913e502de01489ec811f00a44f0408d8052276a045c02913ad02260148258810f00a408e407b8052270a03cc029023101de014899680db00a435c406580522652031c0290d310186014899280bf00a406e40598052211a02bc029032901560148606804b00a40124053848e32ba020c1c903a6373201dc413252d00e62dd92f0805317ec3028028806f0f34085403584f6110a019c4291d59) (ReplayFast.packedGroup 6 0x16ac391c8070f320b0c5b8472186c24a5a372c6410aa519ce27d889c85831b9402c85c30cf21a8c39082d90d7e1a746ad84eb1e823a3480a84850ce60b040e04721a0b604fc38987110dd302343c046e5857e1724807908b0d1e0d841a48b428daf15c4048412d8b5604b2365c5ab0b522d4a362c179119118c6310866c899b381c0218fdc80b319e42e186a30d8a1b2c23e8d5b1d3e1afc35b86bb085e04fc82d84d92236133402c80710c611b2e33c86a30d9314ac82d903709b11b1615f86788d733bf4338464f8b92193a35ac3ed04023bda353c18f0c963a0234cd01f20361a4e87d904526091a2e5d585731555062e0c78e771e2613dc0c54689944619c4535467f8cfe1a242488f008d133c2c2558dd88cff3be477f849f1bad19e67ab882a8cef081c91b404d808601340f9466f8a1211f42a9887324a119ae7ab8f1c8cbf2acc2b98bb68c9f164c0c78fb30c9639da063c0c701ca0092325c853144e284c0b78a6e8c8f0f34507464587da080477644539062114a31dc34906c22b7231cc571185518de2c3866b015e386a31acf270c6715c42bf8a12818f031c01246318a12155a079c5711879038607080f2818f0b6c06340f381e60192216c42d22b918362849138836306c4306462f8d424172316c42d0a16403410c80f3032118ae1eb85730121189e20292d105b501e62e28437204a08bc0d980788c33035420193148c2b15c45d146138b0e3af2308c571144d183e24385528c1b06ac01246098e164a2c1e392768c0b161c302460785b6103a302c02502b24c92300c1812522035403d81b500ca0b6c89545fba22e4a2a1ffc81b09f642bc91543a987fe4a941d445f784a6414418487331b0d17a6043839e802b005400481908bcf18f419945e58f8e22c458140898b8e480c04445e187c2359c6a445dd8e161fe2047c5bf062a4444990936f0396023c0c845d7886e0a7a2e6c0150911172e4038da28b7309ec6d1459f9cf620122b0c6f7016d15763e3898488e71a7c2f98f490862080c26f85c709b21bdc314808d099a11cc8d942b18afe23920c1d32103060ac4836454b8ae230522a3c82d1e09114e2bc84528a8316ac712416382c6488a29dc70b02e633da299c92118fd14c63e3858d1f6d14ae07b89908a531c2c0b9910e8a4b09ec050438f86d20f1c1c7452182fa086228fd2291125085632c82148a33106c10945158b12176a289c5a70dfe143a288c6590d5e0852280c3d9088913fe1bf886a89c70fa416544d58ae23202261cd5322ce4d5225dc46d09b103762ca8428800b0374002400381ba000a003c0dd000d12d606e85e8893b03f40cb91d8893715e4300448382de05c462944818106437223dcdaf21f511e62328518811f17046d3808f0b1e074424084ec88e715540e0447180f2476a235c6ad1abd11a61aa930c827716cc233412f87c6342a096c8c1025e04b409d881086a30d4441a445d8f8e1172233c57f26a111762c68ed888b71d9c6404459911a4afa158c0e10561115e44590b8847b10ac34187330479114e0b98e7488530d2c80992c487f30f8404842bf8d42171c102905b027e136437b862901ee023409a918508fe46ca151c6710f32212c782423d875609149a3414d8152053206ec23d01ba117422d936b11224a2a12bc39d202908f606e8257047a272c15f88fd13d615e415143b781921a0c26f43b38b8e045427842bf84ae08f44e580dd057e16542dd85b7129227d41b588c71fce02044d8832f87b20c4611482c3819204fa15fc257047a272c06e83cd1cc61d1211ec25713d6095c06e845708ba16b411e88fd02e20afc4638081136219c43cd883305850afe06e8257047a23f40b885ad08ae117415f882f058715e428d42bf84ae0afc49c8948847b03742d6825703fa08f44a48cb313ea157c161423d84ae03742d6823d0f2e19c44d883e52602266c0fe845d08b616ec3fe889701764c1c3a689fe847b095c06e81fd057e25241888cb313e9037612b823d124603744f585790abe23f44fa9321065e05f41cb432f847a095c06e89eb0aea27742bc88fd065e25242dd89230ab24c8481e816702fa26c4385900f0136260c0fb8419077e1d1444887e306d20e2a197c23d04ae248c06e89eb0af2157c47e89f5264206bc0c1817d01a90ca610185c31d3e34342d3810d0222142c01242bf83fe0afa14ec5c504063a7c2d38d0d0a1601ea014c4350b8a00a4293423d847a03742b8891c847b037411e829c8603050c2a9423d81ba0c0406e823d0b960ca422c932120da05f41bf84831e0d0ca622b845907364c848368ef902fa121c1bf423d81ba0ca41cd845708b24c84836936f02fa08f49ac80c1004a01d477c423d8b660cbc0ff823d075f22443d29305052e43ea194c0dd0862115c22c906d207a11f4194832f1fae14242668ef8865316cc19443ad86ca19ba1cdc431075e4d241cd8216872f06c41cb409b81360e5e1bf906c830b080c2d3850b0a1210c423e8485090e01dc9a4837f042e13840c286230e290dfe07180f50049039e073906c86cb187430d85f2853b15fc14e432f8ae22502180c56506010ca622e845b03fe49cc95f43018ae2279a15dc7470d5a356a15cc2d320510a762b888f4852f1ab48d540dd852e0a7406e83290b660c0214ec2bb01ba0ca414e837f0572470c4a042b9865e)))) (q (q (ReplayFast.packedGroup 6 0x1cea0f7c1570005001e3c78006827b0cf45674137879a4a2c80880c681db019411740c7882a3c3202fc05f029d02ce99e8136816316cc143409d80e230c41ac8bee80e30d3419f8c0a80970d845df835517ed011e133804b008e085a02dc5c324f5016602c805b018e016c02c85c900e202c48324071a116016e02d864d00b101ae03880ec80b720ac2e1806b0166016c23e85870d56416c6ad91890cee137c39484d280b702cc02d8fb32372016c80792a1016604f433a85c300b201ac0f782950032027470b84f30d5a37da09ec285027907be14881ef01d901ae05991b900d50a1680792a080d702cc02d85c90c660b6c1428593051e132c035428f80b602cc16d85c90c660a142c980ed1ae6356a142cec91db20a4414782850cea377475c847d22a201a48df42db948e16a417f406ba1a64544034806b05b50bfe5268a411aae0af63578df683171abc67d413d948a293452084f51fe504e6877860681670164059926900b202cc02d8de90d4e04e423e85c3027a10142168059016637a4316933726421a1488e8556827b02cc6808058827302cc02c805b017649a417f40b3816604e46ad40b381660164210818b00d20c1422584350279062e0598305057902ce74f80b3211246fa059c30500b210842e1844b080a1bc40c583a90a4e02ca0c5c3050b860b240c584f2860b016402d83e905ff0f8c807864e85cb0d9433640b3a1a202ca16fcd5507dd016e02d882a814f029c95b425d85fe154a0d8c1b10581058633d863d0709016e02c805b02c2031e063930105b2108412e86f10497170c3ab40c7892a4c0416c85c30a56097433b8273018d058602c805b0b92419484580b188661aac16c824b1a72108420780b1096611f40b0424b8d5641dc07b842105b20c1c6a38433040e064c45380870d86125409592fa8163103c69c80b082c3170c1258123212a155c37e887302c21e22058c5930161092e2e1908f092a1b0c6f6917b0aad058684a88890aad02c62e184a709661bf40b08719090a153a038d15121a5016e02c874d00e21b2431a805900b602c4034847d0b86108465980a50b0e43d488d91fb09d60c149548ccd07ca405c2a9840305be1ccc1d340b18d92016c034807100b210840ad80b122a2490c01f8309060a18c42048733075504e68ac800080b701c4364930b00b218d4245847d01fa3564060807f00b603b409c84c51b8d04e66ac91270cde153430f90ea80ff11f42c384d30d52449a02dcd590a46016c27d8abf201e03dc2bf8b25027216ac3d18b7880b735641728d271e0e376c76b8ec700b611dc3e0881f069a426c55f83d300fe3bac22383ef07320ddc1258eb68d933a7c31a42db88fa0b6a354c61f21b6356a31ac6ab0d9118c621a8cb307de112a313c5ef1e4518863678f18813b492c65980b880e3027403892e100b101c60388059084202742258435080a100c88486210c4e1aac8a04627a2361aa43348d5b2192416a310ce9f00e1169688e932080e3016404e807125c20164210844b086a0af4034813d8d5647ea038c059013a4b8403885c300b2108404e844b080a0e7c09e80b30753026433b80c6816702cc03782da827b0954913407180b2108404e844b086a0ea492190df00e21aac09e43a980b20274210844b086a0e7c03590d1014606ac06342ff8a121c6215ec5c305920af4039818b09d50af616482bd09d619240c542fba57e2a92129c25307510b2684482c885b7170c27791a522b2155a15ed09705790b2615e864105990af616686310589062e16682c50c4242a209ec2db0279027602c874d0c6a01641f485c90316164c22384210592027405382bd0c4e446c87a8304859301641f485c90316164c23e85c30c6a111c1f184211ab21d4c3aa911b1ab601cc8ac85570b4a12cc17f82fb09b245ac41f82c88ea7356422380f70c4d18d602c83e90b92062c74f8592831701643a6818a8c4f170c11781b300f5062e8078059088e0f8c1f4818b0c4e18d402c83e907c6403c74f818a8c4f10842e28527045e06cc313866f8a4e356406081390092449a31ac7550cde1d4a313c0a7057a189c03280c10609062e2e4818b0afe18d491884fb1dad1d4e3aa8e028c6b15fc31a4725954215cc5b342919e3e3b241488ed88d5301cc03482cc8d3b1694259468d8ae631da31ac5c90aa20d34918462fa11244642a9455195ae15bc56a454da23601c430744a78b86129c20744b38d52103a253c6a90a9a154424390948583161c701425b86d205bc82a41358966129c6fe405980b220aa06ac57118d5016606a80591eae1a7482d87110269035602c8f57038203541b786a1027e416c26c80f701ca056481b40d59eae035402c8a8b0c6a1d4a06ac82b01aa0b0402c8427201e3d5c18d862f04b60394346875b0c661c947d9475ba5424d7a3abc677010d1cde034915081ab19e406a8059105618d635181c120b6452c26c40d581aa016482d87110e2604d62e181350c23023424284ea81ab18d42e4900f058201643a88f270c224d640d7836f01aa04647d980a503e518467938fb30c223a1474f85b501fa089480f8805014118d616080590c6a1cdc31987539a52416c38987110b860afc0e0808d0ac2356c80e4737858218cc7ab8f268e5303940ac472586de1812160c2c1082e1c948c947278b363c12392c6790582) (ReplayFast.packedGroup 6 0x179a156c0eb0856068c15683e507b60a6c1b7844b0176100c3df87ff102a137a1edc1a301d60ed605483b505350e9621583a5059e0b1438987110c86222484b86130cd90ed61b781530f16037a156c2ff185e0d042f187510d5e3f0443a8fc481d7068c17f80eb174e2e7421282ad17224c4c1da8b76855b2e741a0865316ee196c12383db04d60ab48dd87c28ca70fa41e38ed281d7068c0758753084a10cc8859313077e194c5e885bb06a6196c00092b11db61c0c87490ea8ca7106432a43b586a6196c39492631db503ae3a9842501d64b6496e8653184a0ed45a646538e523ef2075c1a30ea60fa4054878b02a603ac65d86528f1f02a4023932120da0b140f1807302a11d4e17f8c4926461e3c5ab41a39a3e1d4c0d187bb25b22c5c55883d3022e2ed420e801f03b21e5c6c4901b23e63dd23e7cedf22b23e723a9c1a317221abc1a08db483471eec3e792d919e62a7c95f82e91942225c3cb87ab2612068c3a947a787a21e9a3a9c8fb061e04a457f85ad0ea51f3e3dd8cf315b64b6454f83b5883a1abc16983410b7607fc9728e55100222541da92828f770bfc578877199e62e9a2f1cc2f0b8619dc3ff80fd21f61f6401743638652087217fc2ff06c6178c1e682ff183a1054745436385fe10ec1b18bbd26462db40fe88210f750d8e17f8c1d188609ec97a435d8b8619da17fd32322ca205c599877105fe0d7456683cb0fe50d7621b811326ae3d1c60d81ad0352037c1ae814d2122215a17fc8170ee24c8c8b28b850b7648fc60d836305fd1dc640b93231666459421d8bf50fca1dc43e7882118011f3e5fa83c1087e215c402901b258a16543e7909f15991dc68b28771170920967ba88238b4e142405e48218f02207e08a881d8b8e47c240bc3571be1205608880de8f0310ac71743b7a68e0edc1784569840a04542e3836b1ee613c42d381a90ad10cc619888370f65150e2d3854309d9058e2e38162845746ec3c04163840a045411585a702c64692409c0fd1023170c33b87ff8b863dd427691e7090e1eb606f84de865303bc19487ac8ffb1a9409547fb8be22d021c9cd9907e60e4a3f9c921182d011e21892db008d1f961a5833d1839047e055811e8fbf422c5ce47db8fb60da43ee8b171b763d1c7e58b688fbb104c0ff85bb257e4bf444888990fc6203c21f87e519e91f6e218821920da336c0f147d590ae2e741b58c588fa30cf420a83cd10ae031c5b4880520364afc1b58b168f2310c410c816707820da420982f70fc21e423e7c36b18351e263c492e48f7f1ccc6c047bd962e36ec14d47bb9886307411f8c5c86330c641dc47b587a2069c7b087f305d51ece20d87d486e3106c6c9870b06e11e866c987a106611ec61e08e968f5f177483a8d928bbb05e42ee47a78cb636521aec35d029202a45e2417f82fe061c01247918bba305a3c7c38f18d108ee282855f054d001e003817a847308e411d87f6893b1abc3c443df869e0f7c21f43f5879a4b9444c880f112a1f5c44987ef14fe0fd41f991b5093a0eea2b4c5390a1d0b9e965856911261d8c173413d8f1e04f4579478f86960d0456240ed8b8a03b23c5c11126751e2644a87d711261fbc6a04783900a075a0f2c1e509e1019e2dd83cd05d21d1407e889311320ccc3f7880f04d2019c1dc416d8f2e1e640b68e468f03201497a423f867a0f041b4823e8eff2bc42dc8ab08dc7346c3a242f586b21b8c3e882f48efb106c97e42538bee27dc12947798e9e4a023bbc35706c22822368c6d11e511dce07e82e889533f847fb84a91c151dc62dd84288c771dc4569863b14151dc61a5834d141d07be98481ef21f51d662bf83e10eb11dbe0dd8e60849f1944375824e8edb494c965476b900a1f4c89941a18342411a3adc5b11d0d1d5e0258a688eab2e4c1ab8b7a8abb17242ae448389062d2c0b98b6281134dbc04493208b4b4dbc2d240978222025a17cc4f50ba9073e46c9192838f105c2d585b5039e174404881c705f11d4e4af80d300051ca61a988348e3310542098a508dfb0f4c20c836902e61f3a378c5b30521025e04b81508d9319dc69d46bd87c63a72354c6bd10ed1a9e8a684bc849f093c2f9468d9092102680d93050d5a407c8d590fa839f105c346840908821e5c0e78dea8d1b401c20b840903aa1102345c3f11a863bda337c4151611193e96f8a9a89d7170c23e84eb1de519361e882ea844706741e982228c6315cc4a544eb818a13aa316d07f003d181e18287968aaf15fc2b88ac88aa70aec25944a78afe129a2a8c47d097915362bd868a8a57172476545298b9248c42be868c8a4f15fc2a844dd9afa394c72b44bd8b862c82259c57f0af64be2253c57115ad071e0e388b889370f8429444958e16126a11bc3d7046d10262d584dc813b16c4204404b80960272038c34900e1012e094804a84b7106c12d402f868200ba1cbc55b1cf10a4e2bc8292835706ac1cb424d87be093223bc523053510b602c829a884312f487642b5897a0ad20adc06902b510262d48dfa87f30f4c4c343ef8d5e15cc71943ab882e10a21d4c0fd20510e9e21786a10e7d0a1635782848733406c40d43859bc231da182d01b05750bfe1e68d5e85b7212442a816d1ed90a5683f8766852315fc1fc428f8b56105c0484287a03e406c11280fd1de61ab43a442858afe37da133c42b00c2)) (q (ReplayFast.packedGroup 6 0x11e216bc3490b660b5c3ac8417082a2a4216bc5b3069240bc85a8805060a12ca13dc5c900f63a7c2c984b31f6d093e965883d11d9078e1a183c910ad07362d58417201640bc3918c0282db16ac20b874082cb1b1c2e486730d061e02067c167019d05762d58590826b0d248a141139cbe1fd471140c781d6031a07cc3fd02c903ae0758135095103ae25084ad095e3802063ce0f1c1100de7cb8036817705b441e884080831ce40208e65039a3722033d2e5068e127201bc0eb1b4a019c01b8c09182e0f844909323166500de03381c301d602ec215875f0e061a7c6d2913d006e31a42bc872d10fa21fc80d88310e8a16542cd81e2806f02ec0758da500ce070c89e842b0ebe1c0c20a80372646031c2208805101209ec80d87630e861cb43568d5b25cd031e16b8b650af21cb4442880f018e1fea01bc41501d6369403381c3227a11044038799006e352449e8bb4806f105407580bb0856415c34f8da500ce070c89e844110121d8c3af87110e2603e4089806d006e1bbc5da8b170af2093a07cc41501d6369403381c3227a1104402815d01f2102458b42d796d215b496583e124ed09ee1f08e670a65019e03380eb017610ac3af87130e221a7c3818acd207a2ccc60b85ad044209ec60d4251813e035a033c0eb1b4a019c128814915e10946033932304a205240758da515fe16b489e831084a3087c54f87bd0fa22d02033c0bb01d610ac3af87110e261c0c34f8da500ce09446348af10b5a0884636827b86de04fc046933d01bd094603380eb0a4a2ed42d683cd062100de05d80eb08561d7c38887130d3e01b417086ef0256190c01b423d901e464a110c55f0a0a4b2c448883103c711e426c406781d63694033932316ad019e05d80eb08561d7c3888713082a078c81e87d1162e2d04036806683c72ac413d919283431d347ed416d8b6e06820aec1bb1b12163438d8ea90ada08820a4c36b0535044e6798b9081f3080c89e80bb08560c3c21c80f9266e4b4c990906d02ba19f207cc0eb01f220243b188070f92201480d833d05a60c3c1018415017610ac965893d176a2ee45e382f70af21ab41b3824f267a103c37784eb0d2208f42c98d3d212618bc26e40f9867a10f205dc0f9022630040a48c1701d61d34212926f17ea0db45c285bb01760efc9348bc504d60da41dc87ef11261d2435687ed0fc61ed43d98c1b16664cf471881e320d9052608993231666300460487091b45044e0758da526463b540898c49169a31540a48c251dc21f7a0a4c5ad1892105476a80f901d60cf40b687d482273b54991841905ae044c6348b570e1605e40fe836907160cc43f08c6d0be230bc16987f6822703e416b8ed52646094408980eb06d21a7c0a48c3b1b763d1c7e58c7e829334b43d7411381f23b545a087db02260fac59181490e39094676a825085af106476a932305ae31a45d38b570e1605e41b4845907150b5e99180f905ae10642dc8bb50f5e177406487e32662201c1ef8b7685af3b543ee8b1682db10540b682c312bd0b362d686c48593170c149c67701bd08862f2858d1b123aa207cc0eb1b4a03e41108c09159a2ccc6008da3100a1ee46e5422181f208846248ae7169a378462a422184422bc407c8b5706d20f140758c690dfa0dc43f380c910060a4c34f938084a310642cf80c6844303e41f6825107ae063c6c68cf106d23a0c11085ca84a32a7c1c78afe844310643f192f70eb903e607c8acd1802094411085f10606306a128c0f9180230243c88bf48443300460485b9170903e601680f918922b9c5ce8415127903e689e802d0efe1dc420c8441100e1f8c6c786fd176903ae07582ff18e20b5c12880f926020f945f583d1188609ac14d91b91d8903e60758c1d05ae094481e8b6d083a07f417f8c712602310c16983e5084a02a480c8d6d08062ef407c92bf1906224444988970eba41f43b187ab1ec232141d282cd05920ec47668220859b0dbc16642c9990631f4164921d13be15d4397425181d60bfc6388b0705ce09446218cf3177a253c2f885af190a15b43b68505190509461928beb160e0f3c0ce825105d50b9e16b80eb05fe31c41f19019238210d462183d3177a4afc0ce8893112e1fbc3d583bd04420c7418987ce85af03ac62e82e717d60bfc63882d7183a106414d8cb3177a16ec1368c43076b10cc32a42e785fe03ac63882d7183a317420c842507d24c4c6b6878f18862ef46ba8f4e85af03ac62e8b07183a106417f8c7105ce310c16982d7064b24e45de42e7860632142f88d8f17790b5e1b481ff25d21be20a4d13521460522166d22d021a1812156c1170b86209213ac1ff0b764bf20d1c2d3068240a407e932b05ad03ae0d1893901d5068e075908b01d6208407581a3211615a407541a381d624e40d14163886e044c10285c70466150c0b141a387da0bfc5788c4907ba45e2075c0eb05fe30240d182ad26022fd41f28b850b764c1c44b87ab044a03f407f8bc507a209d2156c0eb18020bfc60492d916660e3c60b4275978a196c5fa8eef1ae63bc2075c27501d6068c17f8ba726022e443578341076a1e245bb427581d6068c17f82ad260209d45ec835326020bfc13a8bd90cb610ac3a887810e761a0c34a8703064a099c35681171eea42f463682e718c509d61f380a926021d443c0869504ce09d417482cd01fa) (q (ReplayFast.packedGroup 6 0x4de25380e70b6a04dc3b385d514c6050e27d8c3c826f039c424901f1319039e5c785a908c62a9202fc00b00be050c073842b1f2e129c09b8aa515ae16d42d4814b1a221a3456c413783a608840e38b27167a105409b4221971e378458540e782862b4c2bf8b8b0b6a10ac7cb875f0e0630ac0738d11043a0f0c425816708ca09920a1c42b0b921d443c0873b0d2a01842ae848524a2050c000421b882a0d5c2d48e92835b0d5c56040e797162b4c61580e70b6a0a52073cad317de30ac00f8b3880bf002c02f8028811310ac82b405f853610ac3af87130e2204fc2e186e8805310b42e487570d1d002e005805f005202240738c1e81133e1c04440cb8b522cf2044d03d167216ac2ff8c2a8053017c00580890052032c49c8c1e819724e4569857f00662ce42d585c922ea16cc5f78c2b0c5a1742014c00b00522b4452e857f0b66032c59b935105ad032e0e481ac805306b4044800b0052282c56e85b309f60724549934d085a2b02014c29b0196107c0148b3d0b52118a0d6c0890016017c52f8c3109f62b4c5e5922a8113022449c80890016017c60f8ad300662ce4065c5ab08c502266d2800b00be172452f8c1f15a602241828bee811315fc2d9935108e62ce2005c00b0292002c49c800b0112017c56f80cb188e4b2c44b882d1cd24c8c5a240cb863a002e21680890016032c02f80e714d5022e2d581ac8017032c10d8425196610d404482050116171c005800d0b4e088420782e30bfa143a110c6ff06e9086e065808900be16cc18a821b0ae2311210dcbf926a22d12065c42d019504ee0b68b448197022409d80cb04362834950828514e5086e2d9821b15d22b0c0ca8a94843716cc1ff8c0308ce2d3a065c08900be032c0e48a6a81970724044813b00be17246258751019504ee044805f08e6086c09d8da514d5086e6d28ade827736945fc813b168906b627d878481ff0f4495d40cb89f60d347d7408980be032c0448939022a0dac7b980ff032e16cc3a288930fde41f40d688ed0c9a2f520d6c64d17ad052e34f875f0e060882044c0cb00be0224073ccb3053502262e4808901ce0c142e4814b0f01039e04480e7085a06b2044c08901cd06b62d985ab0f9a302c9aa934d0f2e13dc80d8c6505760a6a073cf8701cd05962b88b5281cf40f40b240cb81ce032c02f821b035a072450185b31b4a2a8440d84fb112e20b432742518b5202c210dc1ad1b4a10d410d8251145615fc40d8895112e1f5c41685d509ea28942e39025209e03f403d802f08de371c50e42519b4a15fc9af85a907fe2d9a10dc1c9035b06b40b2ca2302ca0c4c5ac41ad8b922a2c0d6858d0b9211cc80787510eae3eda0f1c3d30e5906b602c847304f5052e3ab85b314f6294c35782d3205203f440e40299c6200a410d40cb8196039e2e489390856081408a85c705d62082065c089019616ac3e3935e819701642d580cb0aae4d7a065c5b30b5610740658df726a21744357884b1512259c50c40cb8c6616cc2d587cd26aa181c294408984160c4a02fc0890292017c17b8089019600b459b405f8112052402f82f70112032c21d85c90ea24c8c4158a95169e2ca41f085b30d5e10546af405f85ee0224073805f0b56052a073c2f70112032c1029323152a0f842d981150b8e13c417586ad0822357a02fc11506d63dcc0d481ad01fe039c02f8b1b16962ca420a81e28297105c08a8f7301fe06a40d6805f029603245b88799100e110c97a83431781052e4ad84051ee6052c961825081970c9417b8089022a171c27886ad082e16ac0658df706632b8c2ad8ae4864b022418ec5c5022a13b433b84870ffe037c09f42f785ee022217fc5650ae22d8a17bc2ff08560bda188c56f05f10c062be82f885ff10ec2e4882085ef1d7c10281150b8e1582175c5610ebd0a46356902883ab156c6fb40cb8b5616cc6fb8d5f11ba075465640898112032c52e829111e20b5e2168bec85230224065880d105a3fd461040cb8112032c16b8a0b05220ac420a8a1f201e293a16bd03d254217fc53142918b66282c14881cd8b52298a065c089019505b62b28bcb1925032e18880ca826f16a437840cb8876032c09b84730ead04de065903d05d5032e21d80cb164e4bac20a8443101a20b47fa8b3c8197171c10285410b6605b417b8bf68113032c04481cd05ae060c09b8a5085af288416b842d14a10b5e2d9833d02ba15c453741cd8196022421d8a0d05ae11cc807875703990b5e5108de114dd032e04480cb062a022421d83490196073614d85c9053a11cc25985930ea23eda065c42d039a2ca497a80cb101907362d5841720160734817880d105a23442b88bfc819720b47fa8b4881130b5c044842d0876032c3ab82fe819740f495080cb26bd0a2e950815d216a105450e40cb8536156421581af1f6611f46ad828b06010226065900f08e610ec2e4875704f6022499f853084f71d5c13d40cb85ae10ec2e48313060a10ec2e485c7040a1d5c772933f045e117431980ca8627171c102842d05ed0b5e16b83118b920afc21d9174860b1aac15f878085af0b5c102903d0b8e0bdc1a482ff8876172434742f78856415c09f875f0382158401e912c85af0b5c1a482eb8876172423982eb0ea214c2175c47304f7369c2e481810ea209ea16bc5c90692117416b85ab0b5204dc59742e78e06) (ReplayFast.packedGroup 6 0xa6607e80608173021c24285c3017a13ca035c06b096602e4295806b817201ac1bb81a102561572107c5ab269e083a05cc29b0b9201ac1bb81a10ea210cc8e080b9055a045c2068283866a0542095c1171d3d048e06a935e817317ac2f687fc80e7092c74f406b8b9201ac3a88ee500e618cc54583550aad01ce2e4806b0ea20ddc0d0830f1e4e164c24580b9050601cc09581231da104ae2e4806b0ea215741bb81a10656356a091d14d0f823c42039c5c900e6164a05cc5c900d61d4414b8f270b263b9434583f11dee02e407e8123054a0a646f287371d81048e521801d0f4502e62e4807380d61d4474f855c80d70a6c2e4832506ee068414b91c100d60cac6b5908100e6170c6ad86771a7d01ae1bb81a123820c94095806b1ab612ca035c5c91ab6048c2c980b90cea01ac76c8f1f1e4237743678be082570ddc0d08327238248e4219841f0d861b0409586830d4a009c16f80bc864b0ddc0d091c1064a0ccc8409342864b0ddc0d0841f064a1cfc34186a5004e170c411432586ee0684389871101790b86227884a80db10ac34f875f0e261c4403682e10dde198c095431d883a16ac10843138cca19a402a425d84ba153a182c41f0d790186215869f0ebe1c4c388806d05c20ccc377864300c10a5e1bb908b034311dc003417fa3de31aa003c0070535013e96f8bb709d22dd200fc5ff165d001e003817f0342001c0bf804f003d099e2bd8c76813f15ec606401f803e05fc02f903d013e16ac2d492a123f22d9a04fc0590b6a17fc04f82971512099c5b3429780b216d43b48a571f661abc169834107523a7a133c4c3183105fe00f817f000e369402f82970b6a099c2594297a5b2204c148c5b5044a1e8c3d585ab0b52225c9838b6682ff001c02f8da502fd085619f913282ff05fc8e1809f80b2027a0e0c2671f6505fe02c85b50c6612cc2ab81011ab60b4c19f8290813f027c0bf8a8914ae29f41a086af09ea08520bfc5b51aa6407c42485d509ee13ec63b409f8b6a099a00fc00700be002c00f829707ca0dbc20f804f1fb6112c20281c1013e024c01280df2585013e1f2841f06de2044088810d01be00940bf84db013e013c0f881f90746102c29a42979b4a016481e80d503163a143e6827d8ae22eda0c5c5b3057a28f45c393511631007e003805f0016369413e801f03163e5c5c3418b803e4b642e188110cee044406f84df0d563d540c58b08803f4b6414b8ab3163215fc2d985ab0ba2212c3cc801f176d0a5e1698341102203f42d9902a84fb0a5c2d4827c852f2edc51c83ff155909f67aa935e800f0a6c05b800684cf09f474f40b78b8610ac044869f027e13643af81c10cee012438880b700d20306060802482bb2e0c2b78b8081e7161c07941058ae22e0a081d0b502ba19ba06ac5ab0b522c4a014cd491435001e014805f00660a5c06a8267000e2dac26a84170b5617e2003c05f005200cc14b80d504ce0d2c2da830505fe16ac0e384171202110c4028807203e1e64112900516e2040c0828157006215c44f18006860b099c1a585b502ba2d8c17dc5a90579099e5aa91150b560af463740f388fa02ac74f84cf02220434079418b8b560af206ac2970b6a017c01480330b9203540c582fb0ab2170c408917501fa044408687510f0219dc11280df004a1a5480f84db04ce2014237848525ea133460942fb902203f43d182d78b5616a45b3418b80be16d440880fd044a1eac44b881a81ab0a5c014803303162d6406a82d68317017c14b8029006617240c582d70ab21e0454587b71ab611f4055816109a50b5e2d588130f45062e0b286cb03150a5e005805f005200cc14b8b1517760bec5d2407f815601fa14bc00b00be00a4019829705ad0bee2d983aa852f3e5c1718297176e2c642b882fa852f0b8c14b836f0b921d443c087ff0d061a5407e8111021a099c06f8025090a136c928846f0d5a0c14690876b25e90c1636f84f516220bee2d9815c85af002c02f802900662ea4365861505790a5e2e4917505c60bec16b88052036206c5598297176d0bee5548b7f161e107417d869717450bee5d483990f2d0bde2e1931085c70b8c1a5833d170d0b8e5d4834116fd0b5e96b844507c22a8a14bc5e11631017e02f88bf1841061e2b784f70b9d03ce237802480bf017c00582e3052e0b5c0d085650ae230e42da903d01e615c42bd855907ca0dbc6198f17030e11f4302810d1e6903ce0798571085a2cf4531819517e50a5e17b829685c7017c00582e305ee18e42b8903d0a4a2cf217bc571171d0b8e02f82d7a07a4d7c065c5ab01950a5e8e18b8e84f7069c22a413789f6049a02fc05f026e308c02f8ad1001609bc5c4413780be2b442bf813700162e2413d92d9166e0a562d5822084f7017c568800b171215fc2da805914ba2fb49a88b3704cb170c364414b88620d8a09bc05f15a2002c5c48c1f038e2cdc1f08431026e1a7c3af826f1846074c02f8ad100162e240e38b370b6a016452e8bed194e20141439352826f017c568800b1712307c0e38b37086215fc1f08c2710de297410e81671f860ca4611405f8016017c0a58aa5026e4b6454985ab00462b64253822199f60a5c3d1414b826e33cc96c8b0b0b5615fc2d985d110961e645c792d916160ce400f80c913222dea09bcda501ce16d4253813715ae3444424901b05f5))))) (q (q (q (ReplayFast.packedGroup 6 0x55c80f81ff029b08e4195413b843604ec0a6856518ce05ac74f8c5e82d7122c3db414d8ae204ee10d816b02ee16d4365813b003e17444258799049e31145a98c050a3203240a68bd51ebe091c13c82ef1e9509e634f8f76849f086c0bb85b50d9617444258799049e19c410d81770b6a1b2c2e8884902ca0a62127c5b50d961744424901b260a1ab4143417782ca007c13c416b82d6086c0b28177102244520bbc6cb003e09e40bb8c6b057a30aa0bbc5b50ba2212c3cc801f02ee19c462582bd00bd05de13d8b5882d7086c365816b02ee31ac1278c5f1d3e4452127c56309ea319c20390b282ef15c40b5c30f04361b2c0948165003e093c13c85b50ba22124425901f0f3205ac62289bd180a14647c080d302d20caa0b5c21b0d96007c0b282790b6a174442587991092407c127830f025219c45fc89a1063a257c0b581770655093e10d86cb02ca0a2c587421b849e086a153c671054b32843cb428f87aa1c72127c525049e0a942da8c9c849f16d400f8b49051e407c80d824f0ab61a4c2e18b4a851f2124782423d882e16ac2da913106ae20144038901203e1e640b58177200a08941098003134a3a7c4d5421b82ca007c10d8123054e07f420b828f034e2e0c11e8b8f25ea0cf41698805100e24043fb87c906fa0eda11ed1f70b86168a091c1650245086e10d816505ce104c06a82a7034e2e0c11e8bab1d3e168a153cb130ab615bc15342e7803e0a3e5cc855b0ade2e6c74f8b968437059410d828e85bf0b8c3aa42a796223a7c58a428f81aa0a3a13dc2bd167109e65878b95034e2e8a09dc55902ca04ec13d86cb0b661744424884b20361e6414c8279260a1ab414382c30a310a1e3658f75050d0a6600f8ca1172909ee2ac813b04f609f42e48299054b20146d142998d3e406c98286ad1eea13bc2c584d884fb059406a84130b6614ba13dc55902ca048c2da824f0b5609f2127c5b5003e2d2491d8d10827709ec2ac812902ca04ec12786cb0b661744424884b203e1e6413c81ff0532106c3388f810a3208e4635803102d20a8e15e832a85331b2c2ac828b84420a1e0118b54849f156414c85b5049e16ac2e8884b0f320a2a127c5b50ab2093c2d482d7165e13d48988b5b100a0a1c1bd8b62849f16d412742998ab2086e0b280d504360f04470421b96120cd458c413b803e156410d86cb1bee1ab47ba813b188d086e2ac8165043616ac14785b504fb1744425879904f90a3e00f8b9f066a2df210dc01f169e2d24594821b16190a2e48f851884f7156413d427d923e2dc213dcbcb0ba909e65878671174506a627d85ab082e1c8207cc3c706d217ea06bca0101f206a423880d681f310dc18b822f02fa14842d080f882cb0c540b241a78ce21e6442585710e4e0a9a0b2c165034e0a6c659908b0016106c13c85b304f630149aa934d0f2e13dc80d82bb18bd09ee2d985ab0a822fcc8178349100a3e3c80d84f70576303213cd08b053632cc0b2814914c6295c53b92f5067a16cc402828b20360aec7d941a782ca052400f8b49165e289c20c85b3034e17146598b5306aa23c4402880b20361e1c46e86ad21162cf42148b6709e2356c07e8b5b09ee0b0c0a041a782ca05245138b2f003e2d245b1908b167a0cfc96588911a3a467a0b2c1650b660a8c0d3416584f20a6c6598165238509e62d9908b0016104c21d814904f24bac2218547101909e614d85a90b66368c12788050ade406c15d8a24849f104c29741f98ea21cec39e81f18c46016a0f7c51f2595069e845800a82f71cfc17384d8821f069c12741058b86208c19b40cd821e2cba00fc377003e001c0058105019a01ac81e845f1625043e2d486cb0ec2289a082c377003e0334003806b207a148c17f80230b2e09ea066c5ab06ee007c011800680c307e40f8855924e1007e035903d2116018400f80d5020a4d7a00fc061003e033419441098aca152a066c52500c2007c0359301052d01b60118c06803f235c0308b2f0b52007a030c0cd02120184845806b02f607bc58740618212422c06680d504f201b4845827900d6168c1b78e251d0a1a7c030810f0f5901b684585b300d605ec147806d1a8509e6035817b0c2a4d7a11ec56f176e16cc1ab84f5216d042684580cd04f208f4084827c84f3422c066806b064a08f6066908b024507be20a81ce819b03342da8279053243ea0bdc42b07ca0a92066c1ef019a08f45b3810991b244c2066c52503dd017609685ab0b6a0d5c8988901100a201c80f8799200a08944af805d02ae034c066817b02121dec3c641ef83de0ccc16f8b52866716a40f7806b260205949af41ef868e01ac0f783330b6a01ac0ca836d26021edc095911486db3ecc1b3c29b06c71dcc74f41ef8b5616d4187806b26a21744424884b203e1e644af932701a64c044de81ee868f15c446b41f58b0e07d211ec5a90ae210542da85d1047a215219ac3570b66040a199d30118d50cae984800321f50ca62b88b2e864f17542e884fb05ad027e2b8809e814b02940438e9e864b4c0430a42dfa60201aa156c57116e90a963a68e9c852f15c4602406b80d60ddc0d08257002f0b6400b4257885a01aa05bc06b084e0ddc0d082d9052e172405b928900b20b643519015084e1d7c1ce83a10b1a1dba05bc06b06ee06842e482d922ea416c3558257247101ae14d80b700d5) (ReplayFast.packedGroup 6 0x108c14d8729148e0fa498980f914c629f41a08510823f0eb483540a5805636940b2802b003222fc08f8123025a16ac16b84fb23f2049c59e8b630b8619dc09d85871d3e0294043846f224d04ee2da923d17960c9a096c92716ce0a949aa412382ca00ac00c88bf023e289c0918da51511048e2da816b03820a6a08fca3901aa2c4c9aa87991096047c6d28bb6823f13ec94f40f9940221ac071860481e713dc9a5842300be4c4c33a906117a502c62d48179021d01fe5868d4f146500660158da500564b6400c40618af6313200cc123025a0a6c07980b1005603e400c83e900fe0182054c4331d5d01861338425003e4b74030857b238a30ca030c5ab0b6a04a418780d30e52174c27a8bda803303e409680b10ab200640558060803300ac212910b025a03e4091829b0162156400f806101520062030c5ab0b6a01840fb8167032e480418e40198ab2454c33a92dd003215ec5ed40f98056048c096829b01e602c491e8b6701f20efc1f48b1f06d248f40ff85590bf609dc0cb8b3d022e45f207cc0f9023d04b614d80f3016200ac0b281230af62eac05584190ab203e408f81f3077e0fa40b382ad06d24a2c1238db681f3065c07c41238ae202c2079c0b1003e15942b8857b18a603cc626410f8b6a0b842e840b18056369401592d9025a048c058802b084a1824094816b083216d40ff83c706d24a2c4008893167a1d8c989872f0cb62c7a058c123021e007c058812d85ae4d7a058c129016205ac5a440b1825216a40b580b109ea03cc5a3412380564b6409140f38b8603ca089cb8f26262dd2087c02b25b200ac6d28129021e044c2da812d0b5617440d3884920364b2c0b58c80825b044c08786091f1a2d8a089c10f02ca044c015842502ca18245db8bb30b6207f43be824105a22e3c2199313022e0a0a089c6091625043e0158165003e044c0878129003e16ac2da85d11092406c965816b18b5044e06a8b9f17322e6c28285b1161a1074212928b0162224427a883102f62e5c34180ab022645a402f41138d5e068a087cb49021e2d2a048c70b078e044a045c5a90b6a086a015c02b003e10c410185c901161a7c3af84d90c52016c14d408b83f20a6a036c5b3012101762d48468805700ac096806d00ba04ec07e808a827701b40bb408b8d3e16ac87d87a30f4a0a5c3cc8d2d12bd00ae096806d003e00ac62581a718d500ae096806d003e00ac5fc81a7180900ae09685ab00da017407e8165003e022c015827902ca0174036812d01fa045c2d9813b044a1e943d487990fae00bc11c413b97161abc09d402b81fa2e540158c448473017c3388c2a82770b8c15c412d82ca01b458785b500ba03f4112901f10923c145a940f38cee03ca036c23d027608e42da805d01fa089480f8805025a01b400f8da314a108f611c806d027616ac2da805d01fa089480f88050f4a1e645b880c9025a44c409f801f14e619c454442398276059400f823916fa08f411c8165003e368c5be423d900e1e643388b82847301b409d85ab02ca007c712823880db017403685b501fa089480f8805022e093c6d1901f109216d400f8f0517f901b611e813b0b56059400f806d065e2df2036c287047a04ec02e828b0222059413e85a30b8601b2145c5ab00be1c8c97a423d827601740b2801f022e0b7c11e81170b5603f40b2828b0a022014403880b101a1f4c3cc8827105a2dc433880c9176e16ac07e84db08ca2e3c7d882d306462ecc3568d5b24a22eac23a84f50af60aaa145c5ab02ca007c5cf805f05a64bd4402880d0fa620b47d8832317361ab46ad8b9906222e5a143c11700b904ee02e80fd003e04ec14585b5044a407c4028287082a23c422083d914410a2e0b28b090276286c478880d105a3fd4589413b80ba04ec2da80fd044a407c402801f022e093c143cda31651093e97a8da300bd04ee02e85b302ca007c5868b0901fa045c585833d05a62c4c13e90290ab615bc3568b151ab62c42036c293027d0176127805d02ca007c09d8b7f17f201b414583ae80db16ac036413b82ca017412785ab02760a1c14c82a526810a660b2813b00ba093c143801f05360ebc53b87990d110a1e2d98a35269a13dc1438ba085171e643388c04850f3a7c14d4279834e29da127c16500ba2c3c595813b1446093c1738f951671093e0b2805d161e04ec5ac86cb124e288a0aecbcb0ba5017613c805d025a059409d815d0a82093c7528a2d1aba0e7c35f86a9002602bc6e1424f825a007c11ecb7d120205e45c1415d825a059400f8541170e2df427d829b1d3e2e0c0ae86b880bb093c13c813b003e017411e8a51054e295a11ec4170b7208f419e82ee847b2364221405d849e09e409d801f00ba16e4528405d8386007c2dc85b5082e29cc214816b00ba156c2b7823c849f09e409d824e84f30a2c2da8279003e0a641438b2908261a041738b2685ff170c14d42ef80be0b9e0c6829a85330a2c13c801f05322cd4594836109f6104c7f585a9165d0a6614585b504f223c4406882d05363a7c91e832685170594584828784f216cc478880520361d1c356827b9eea0a6a13cc1650276286c2da801f0e32288414d83d908d63dd2127c165003e08e651981a71471086e1ec86d682d716d42d585d1057a034a0abc38323ce4692069c849203e4c2442587990b56107418e895f01a6)) (q (ReplayFast.packedGroup 6 0x8c003801d026e05dc0bf85c30136204433b80fd021a037c148802509b615cc2be846f16b505fe5b583ef16c505de00e8aa1153a206c7cb8811112a2a4407e87d7005d04de09b8f7d033e374416b413795422a6c35785a903a904b6209862a8047008c003408b83a6001a011c1d325b20214011808b025a052c09b8c5307de316a09bc5b508260f5c21482db08b504b62da801d02962c140918ae481174b64011801d0296022a081c5730579022e2e48c6f18ce07ec17d4023803a008c0458f7d0676067c2d48e550d5e315a045c01d0116104c20a8f971585022e2da8429160216a42ad85f88047148c2e481fb00463df45b985a90f56225c0bf402395e60bec576401f8826022a003c0071b4a001c00f802303f2021409685b3085a3e4414d81371eaa16ac9a8810316fd04de5878a8f161a2c24067841507ae11aa096d2a1143628145198da51b9628d2067c6871ee903366ad8af4813b154c14d401f800e008c00f842d003236942da809d01961a1c14d85c31d3e1a642938c96813b00642da8e4f203e1eac14d8849112e154c5428d110b56033200fc5c900464a84216801f0032192c0c786330f4637dc73b80fd0d5a2852011c0070d3e080c12b85f3201e006469d90df0536170c2b04007800e02745db85a91726008c21680190cbe062a011c007013a2edc2d485b30406403c00f8019173e2acc3b3884b1062008c5dd85c304cd027609b8007013a10b400c85b3019e017c5c78b7b154a1d9c42587e30df9033e00c84fb0f9a206c35785a9112a225c5d98b830fae20b410a85d501fa3a7c2a6409d800e04dc04e8019019e017c552812d171d033e27d87cd103616a444b8aad105a299204ec4fb20b61c0c112805f171e05dc04e80cf161508963e6900f01a90736209902e826f16cc0038a3d14624b1444b882d085a006450287671471001e09b923f000d04de1128137039a10b400c8add1882017c61e8573009e09945a141cd88be30f209bc137085a00640e6822504ee16a40658265187109de216801909f6017c2da85d32166212c356879904ee063c13c8701032a2b0213cc05f0b922cfc59e8a931ab615cc0b985931ced09de216801904ca0a6a03bc2030b86356c37683370cee0e6c03b837f03e2138209bc137039908960e691f9044a16a472787ab112e4c14356901f10920b5c807801916023cf463b82719ab60a6a112c1cd150a393c3d5889723f2407c42485b503f214a411282710ece0aec640427185762c12112c3970ace2c020e6c225039a10b400c8a0b0536298c2e1805f0b6a15cc0b98767009e37dc3d1884b143e1ab407e883104061bb42d380770a064cb2112c5b504e229cc96288970f5620b411280fd053610b474f801914da0c045064271885a00641388a190b6a18c454442718b6a4b1444b87ab105a089407e82710b520a6c74f8fb305f229f2138c5b5258a225c3d58225057a156407e829b04e23eca133c5a70a0614ea12bd00f003d093e2ad804e8307060c00c424184822a241aa8c1884830d841ab8a56847b1ddc50c8355159d08e62d48a9a8437403c00c41f9885a00620e0c257141906c606889e88357171c0d1c6870ac10686009925c830f1e6428c41858aa21e5a0bdc13f01360b220bcc117031905de2ad8d9a82c708e459c415d90aa203c456413b954210a4549412d8b621d9c2d4870b2362385208fc11f1589049e55081a71601048e2098428823f0dec56541138dee0dca084c50b036103e60a4816281e716a40c340eb8b6e1db205bc6c70c7502c620987b0814b1564075409f89664b9a04dc11105ed026602f8c24812b070c05b408586ee0682003c377000d01861ec830c80571724298401d9f2e006600e8019117e01840b28b8314ae306404a802b20da0324990817d26de109427d91f917e60a6c043931317860d7c04285d51d3e027a042c849109e15443c380851819025645f801900c2295c27d8165170616d459785ab02b9018600c8165117e2e0c2da801f17fa00ac030874d041249a45f9826d1785018600c88bf183200ac03092d9165d018600c8165117e2e0c0308559013e04242da827e80c300640b288bf1706007c5fe841b0b5604a42da8979021e17440b4817510961e6410985b50b561744424901f0545013e20d80b08033006400ecda50055006603084190032013c2da81ff014a4c840be88bf003a13dc27d8c77013602546448c3c812b4c840be936f0bd100760308019009e0294015906d0192007c0238423117e025400e8c3d26260d445f3401d80560294027829b003a170c990817d20da0dfc0d58185254e12f42ac88a4803b029400c801f008e4c840be804f00c20a6c836837f0e52007494f85c3090e1182030c019009e00ac05288bf003e315c1ac84fb20da032423d80fd053602642ea8e9f00c1026662b84fb053641b406480951092213c2a8878701e63132027c0a500564c840be906d003e011c00c88bf02ca2edc27d80f9171e0b4c5db835909f616cc96286af112a225c3eb8765105a0dfc19086e1009e0264134865109c503e65db8b9920da0324211830f2626044c17a86830be64d7408f40198056029445f8019003e29bc07c932120da1d344d6820902ce03249698a4714c61a0c98b40f9803e029402388bf00322a245378165147200ac07c84f506ce29f207cd32102fa) (q (ReplayFast.packedGroup 6 0x2014406901b105a02742ea400ba5ae002c2214023804611cc14d821b0046369455493210b6601ac101800715da34ec782815f1092063427284bc8047008c10d85b32516225c4168f051601008e011800309f6086c03581c90b921d4410083ed1fa5008e00184fb043601ac0118aa724da16a45714023800613ec335821b00462ab47aa86088047086c00380031a2613ec0118419076a001a011c55704a22b2200cd08b154d005684580068017104c5614003a646000c10d81c08007000c0e9800a80070ddc2188007061e1724005801d21164b64077821d022e3e5c0a5875109b6005408f80470f8e16347bd90a1224638ac72e8235049205540018eaa80170ddc003908b00c20a6c5098633140a16a467d87a30d5a03f403b4007800e3694011400788ee00ec01580230032001c005804f00bf05ec045403b804611dc6d2802b0032001c0388129085a03ca015c00708e6008e00385c70b6600ec011805f0032001c00582050196021442587990e0240fc015408580321d9c0a185d280570064065800700162cf42b981730ece00ac425405f800e021449c8023007616cc00c800b143e1c043cc884b00bd013e616804f167d0216011803b0b660064003800b0196021405b8c3d025a30c2042c0230032032c01d80070b8e002c102808501ce045440f85a70a06007c26c8c39185a2cfc23285730541039e52f8dcb143d021600c80cb000e002c2ce875b02ba2ce2011c007040a002c1bb803b03920214807804b00450216003803b039200b42d980190016297c456880d105a017e3b38a62807716cc00380190076021449c805f085a05945608add032a2a4a02fc0071272017a042c03b01ce0212079c16515822a4c2a08ad281cf04a400c80b703f22b7205bc019019616cc003800b09f6174c425879902c616cc471408588ee01c600c800700be007408a801f15b1017e00c81f9141500ee00c800703062b740e48019000e060c0168a0b09f6002c56980b7007616a456b401980be3694003801900be072404285b300e215fc1934071800e006402f81c90b8e070c00582051092212c80d87991062206c380872505ae2d9c0b985a70a0639d202fc085025201c4003808b00bd01c600384730032070c003800b00e20a6c14e85b30cae048c2944071803216cc0388767010a001c0058377040a175427d8c6b0692008a038c00708e616cc424901b0e8e1ac435980070016006442a880f115a206c4268793109620c43e485c7010a08144e78c6b0b5215cc0b9900f0b4e01c4605850305a6106428e851b0e061c1c38685f3096a1a0c40c82f3070234246674085810a369400c85b3000e002c07380f307661ab446e8891112e22643cc882d101e1c043b388ad16a503ce07380850116001a073c08508e6001a042c0190b66001c0058cab0032001c02f81c912724a841428a2a80bf17243a880190386001c00583770d69006600c8da5010a039c02f80070016049c3e685ab0471039e00c805f000e002c49c80851406106c95083770c9608443cb901b1036369450c40858032001c49c81f88033021400c80e7000e002c0e688070f3216cc20984290252017c081867101e5040e045813a81e7022c58040e780be02140948019000e2a5c2d587cd15e6022e2e38205057e1a1c16a82ea8033006400382bf0cf20062042c0610b66001c00580850826022c1d986ad07b2357a045c5b3000e002c209842900be280c9508a19057e04fc504813501920b4c0cd8228810b283c23b8115003e2bba030c01d03f1017e00381c9000e060c02f85b300160a6c0308413085240bc402880d203620b43a386ad1ab611cc58080f315f501860c18aed08e616a43e68af280bf001c0e48007005a11cc2d980070016086c50781231431013e2d58dca805720c473a4023838617243a8933725a607c4015401f82f62042003c007003a007c07380230b66007c042804f01aa017c0308b990ae605c415e820f05862e7a030c5b30e02372c3cb87992036212c40d8767176e36945d1405f81aa16cc5868b130ae604b415e8b0f1b4a2c62027c023003e001c042804f173216a42b982bd01162e7a027c0ef25b2017c0a5804e80bf16cc2d48ba3027e104c2148bb6809f16cc23b8bb3025a2e92011c01f000e021400e8aad154e008c54786710f2e1e6480d884b10360e5c559817b155d008e00e8aa70b664b6455484130852074c559401f8046017c2da801f1956001c011801f009e01842d480cb029630e2030c04f0b6a018459e8b3f0ae60882030d2d90296017c61c812d1859013e02f8f7d067616a406592d91855007e0118007003a007c549805f003a2b5c127804f0ce22b640c28526803f007456b805f003a4b6400f8ad28047001c01180610206021408681c7003a063c23b801d0b9236940bd8c670b1a3fa2086c477003a05ec57e81a715c9040e0b685ab010a04dc08183af0136170c40887990cee03f40868cd701be009414884db0ae615f42378c4c820716ac241817718a6040c62d41778b56106c380810f0f2e15cc80d9307190104de00e80850b9204dc04d85c3102219dc07e810d01be009414890fb09b61eac2378897260e48c209bcb0515fa2b9440d90710ce101860118007010a04dc00e847702ee1a7c6d2847702f613642418b6316962d542bf846500c105de0bd8a9c826f) (ReplayFast.packedGroup 6 0x69e0018a78833f000c63a419980062ed20cac00315fd06360018c3a8317000c60d4187800631e20c2c0031909060e0018bae82ff000c58b417b80062e720bcc003174d05de0018bbc82eb000c51d417380062bc20b6c00318c505ae0018c7082d3000c6004165800629c20b1c00315cd05760018c4882ab000c62e414f80062c0a0a6c003160d052e0018a9e828b000c57c41438006296209dc003170904de0018c08826b000c60e412d8006305a095c00317a1049e0018bcc8247000c5bb411f80062cca087c00316ad04360018b5e8207000c5a640f980062d92079c003145103be0018b2281cf000c5f540d78006292a06ac003142d034e0018b40819f000c61f40cd8006310a065c003185d031e0018b6c815f000c64140a580062a0204fc0031821027600190c318b9022e0458cf315d1022e23b8c5b00064a4c62e40818c4e3caa03fd03d002901c632c87f080af15e411140558396379c1fd856b00f500de001803680a7000c62c923f173900e600190c3006d005614d92930017002c00a8039266e4d747a482e48073002c01c85f30dd61d4201cc00b002a0d94399936f230a136200ac00b06ca10c414d8587002a4cdc9ae922500ad005614d858700160d943a886eb0cc240242f980550a121bd489c400b8536080c005932100a607a40f081ed002a0e6c836817d08620a6c3a8875f06fe4d7401c85c526b201d412e4039807202940634039877e027c01c4053a6420a6c029933725a6188c03f81eb03be0272029c003201e10c402980d700da1d4476a875f0d0a3e72029c015073641b4064936f201e011c218807f00fa1d44363807100e602d4045806f0ebe079c0294071812a403c00a804700e23b4a03fc003002a0e6c807804700fe3b541678081015d01fe14d900f002a0e6c023820300fe01cc0578537037902be001913717bd01fe02382ce80af015c3068714802b0a6c2c393210196403c023829b019a02bc03980150115014e0398703000601fc7588ee70882201c40580530f0e02dc27e81448117022c75840cd8b0e080c0fb854909a5032e0f48e1a802b005405b8ed2802b000c538801514b1031e0018c4f0b722eba01cc00318d22e9c01c8c62816f000c6bc405380062964029834f1495029606380a5016e12a42528fe4816f12c4923409f800631243858c68813b1c5428486f5236d02560018ed48117000c6048db1189101c600182c704d201c40458c4918d22e9c631870b007315d401c408b80060d541218c0080e3000c038406d80da0216001883880a7000c3f187c914e229640298a4a8103031c0528fd509563f2203fc003219d01de0018c091ac629e2039c003072101c6538824314f101b60018a7914b20cf4533406b8b0a0aa2030c34b07e9017619e885680b3000c040404f80062a1a01dc00318d100ae0018c5480470d54797401d878e39ea00cc0031fcd00561478a4a800f045c2e1809b0526053a001c00300c201aa001c0031b4a00540038019009e00ac00e85f108ee0ac4623401d80560054027801d15be105c0e74019800e000c00a802b003a013c23b817917362b940e38c468007000c00a80f9000d000e0158023173e006401d804f002a00740158003000e172408b812b0b862e640c78b970a9a13b40b884f5229a3a2201dc04f0056001c00a801716fa10745cd8e6910961e6434b8b98804700ec00c80150056001c02c85730afa008a02cc03b052a013a01dc04f0b5600647be8015025200ac0038c5b002e2ffc2bf816a8033005400e802b15d22a9c00a801d0056013c2d585b30252001c18780171586034c0b585d309ea2b840958330802b0054216829b000600ec00340158b6600ac0278015003229bc62b8195085a2ff200cc02b0ae601842168ae9038206545614015809e00ac00180610032017400a818f0b9201fc5cc8b7d1fd201642c6405d8032000c030818f009e16ac2d985d1109200ac7be842d00ba4d445fe8bff1fd21724353405d8056001c18780d314a10066030804f0b5616cc015800715d2070427d819503522b0c56f8a490031013e01580031692013c2b980611529013e015800323862d22015c06100560a6c2ac80070b92027c2e1847d00e6356c74f867700121b0c09281b704b900ae02785ab0b66174442587990ce21c04424841b03fa0174015800706d237dc3fb86ad05a21bcc036404f805601740018007009e118c14d85f101a90176015812900e216d40ff8007061e16ac20d810f0ba205d40b48849109601740c34071805601c42da845680e3007400185b52476344454d406d803a2ab202ed01f0299013e00e8003000e2a3c23b85f1153900ee35f80ce8057000c2d9842d0056104c14d83c1088201b46af880d25421ab441680cf064d00ae2d98477005610b40308003000e4d7c2cc85a90d964a8454d8b63165e10cc6d2842506d210641938849203e1fdc8de82d101aa1a74102871e805710b403080030b56174442587990e023e04338864b26a22b22011c12b1899000e001829b012a070c132400ba66e07c496940038006086c0358023000e344c015800b09ee2034416880520360a6c2d987470d5a154c68880cc805723c46d18ac28017001c0018d130046086c035800b15860174571400b800e000c68980230436002c1aa85570331002e10d806b000e344c01185b30016)))) (q (q (ReplayFast.packedGroup 6 0x59c0bd87f9209a22b205bc0c702f501de05b8076819b05ec0e48102815f369403dc07b029a02bc6798176815f02bc03d814d060601340c240c7809a0a6a057c0e5011501ee01b802d00f60164045407b806e00b400c807b030a0da407683bf07d2039c2db882901f209b40cb8c35024a033203dc07b196605dc07683e901ce0f940458037005a030c22385bb257e09b444880cd0fc6046c07683e901ce0f940459321201e02bc0b3838d026901ee01b802d01da0efc0b5805901160054209844100f6031a076c0ed08ee061207cd23f02ed03b601b802d01f20334026817700b2022c07684331aca046e75780c681f303e401b802d0202002c0bb40f9809a0ba40bb40e580b20392076c0190059039601b802c80f7201c3cc8671015d01c60f88603041901b63bc803680c70694026c04d053a01340e4806d00321a7c1cd84d880bf1a6c3088062809b017c102871f0a06002c0a5804d020603e42bc870b07ba078c978887f0b2a114a032c0990692057202fc05f009a01c400580f701ca03b4032818f0c3101c64c8805f80da0134005820500be03440b481cd0e3e04b428180710ce1017e026800b040a017c0b481cd083605bc38f820d00f604b202fc05f0236081438f850300da0d64094804d02b200ac65187970f3a1f4c3c3848100063a7c07e8125005e02620acc06d06b210740b7820d0f2e1e743cd87d30f0e20cc2408495033e3a7c07e8125005e063208dc04d0016058c1c7819480bf002c08d805f0299046e20e804d040a017c045816f0e3e02bc106807b8a0601c63cd8833092901b6026800b006e059406a806d01e6013c2bc870b00e222140f140718fd2096a036c0370392069c00580d5009a05941eb806d032e0da41dd87ed0fc6126c027406d806e07240d3804d02ca104c00580d50466071c00e88051159013601b8059009a10d484581c7203225cc06b80670059013684581eb009a059c02c81a70236002c0f5804d00b203540b38181031201ec0278601034e15e40368143088a1054402880707121b8c3ca8bc7106216542cd86ad0a363bcc25580a4809b016402781a7001603540f58921264203ca005ccb31b760dac02685850b0e4d5c1fd855900e2002c3af4071812a00640e380a500e200b2005c04d0b0a0dac6598159207a002a0acc36b040a06aa08ccb3b00c22d82026c04d0b8a176a026ccb306d60464005803b009a32cc1b58119001602546dd810301a6104c220801d100905561c7818c809b105c08c8cb306d602540268441100e1e640aa81650ce2013a0aad3290031046e0798db3009d046608d81af26b204640f9411ba6b201f41b7836b1b76046c03d8159014632cc0da8377012a016400181e9034e071c70f865d10161f1413582ae821303cc0b2838f009d01360d7804d021100ee0ae810f071e00ea084d359023601ec084815505b906d60ea81a7038e0d0c06b41ab857e06aa0d9c6a5044d06a60ab84d8832324cc8c2418b8a6e421a075c47718f5038696090370e7d01ae2af850504c5017602e806b0ada08245db406b87960e4a02ec06b24f22d9c1e5802d24d64a7461e8c19082a0172035d279015d00b60d4802d147a01ac2288a7a80d700b451e829b03522a242e08205087601ac50c857901d628ac2eb906d031603843ab85350b4e15147da418b83520a6c0168a3d00d628640758a2b26de17040e8822c80d74a4c0d4402d99e628640d4802d00d60a6a016c02d14f6062c51583d9059a2a220c5ccf3143200b41bb80148293142c0c840eb9bc22a2205dc5790b764a6a02bc5bd056d00b60d485bb017629ec0168a8914560a6c0358a1902e2015a05dc02d0a4a28aa016c08b207a33cc50c401f82d20734181818a801f00dc0078061003d003e01b893902922bac00f86af1ee6065c93586c7001e06cc0da881f0f59003e63090c3017621042ac889320fa1d8c18180eb068a141c1e983f9001e07bc305910710f21c3a00fc939029249ac016801f15ae30ac61c83cb25962264407828103ae2cf494e8bf2805b083c23b802d003f0454935801e805b49ac10a802d167d085693581491bc22b62107cf7324d6052456982050af2082461685352185082628280ea823f0854584908b164e083c1048b2b023e0854584874b00c22cd2104c21504122c2210acb2f042a047c6799293152108564b18b30841f06fc08f420988a2047a100d08b027507c60b7837903e107fe2df91eb21f107ee0c9840d0802009c34183071ae107e60b281c902ea108c990906d02ce03240fd81c7041206a40fc80d703fe403c0a141f9a62607e20ffc419078e0da41a9865b048e1f2c1c386830fc617cc43f87030e5507ee0b2900f02860b4c20c81c904ea05d20fccd8f01a907de1a6833f026907c61b4816f1a6907ae01b8095879a025402c81a68373025422041558c4e4612045c15501162e7c04e8451189502760aa81b915d211dc04e41b9837211dc62d41b987c2315c2bc843b0386022c5cf83ed18ae0554322858318a206e45a785a5264241b48ec8d4d1baa020c9918a728373070c1058d6e813b316c2c2809c8007000c0dc41e980063e220f3c0031b11030e00180c283bf000c6ba41d580060a320e9c0031a05073e0018ab0839b000c56641cb8006230a0e3c00314cd07060018bf4837b000c5c841b780062b6a0d4c0031519) (q (ReplayFast.packedGroup 6 0xfcc0f180ff0e5e076c38180d70ca201f498e91c1025e1a0c0e392d50285004e01881a702ca001400a80d5018e05d405d804e800f3b5c3668ede80070a6c003800302da00ac5d085c100261d2c0128001020e14fc117843722b2018a015c003000e48fc630821f02da00ec2c28025800e000c861816c8027001c00192cf02d9000e9798002801f1b1c00940038056003c979800f0392060c0018cf30289000e0078e3102fa280443580e3004a059c96c81c90006067c385900f013e106423b818703060f1c1b4838b090e12f43f0400f91e6001c0268c6502da080c2478055174216fc53a807f15d647e41378c2918c20e6c33b800e809b001c159816c805f1d2c967400f89b2136c28486a501ea02e40d94007805e0134003805d00a6003c074869f1ae21d2c44385bf0345003e0078525176101760078007009a10ec159900f20822ec403f807115f500be026805500a60134007800705fa18d41858a83186e304c83d8c76802f2f1c402400f800e003c0298017005e201c3cc805d013a28dc5c08ca3175502760268417000e0bf414d800b013a16b434b8b71158e0344508409d882e001c53e8c0d186603749a0405d8d560a6c02e80f709bd017602686ab20b613643148190805f005c20b8007009a110c1b0906f05fa28da00bc04d04b20282007c6c7000e10ec807904100fe003c00b8071158d003e017900f001e2e02017c0550099003e00788f1100a1f4c363804d040616fc247805d171a00bc07e839b03510176101839b09b2136c35280f50536092c33b810506fd003e8078007001e295451b801784c20132007c007009a175c8078a6104562952003c0a500ba003c0038f971701001e052809d082e01742dd84290152001c00b40a99f2e2fc200bc017247e303a052c04d00ba44c4402901b259602740078cb7175a4a4c5558de117550276991805280bb0174966804c80bb04a40528afb07c2017463d80a900a64a748368c1301b6105463b8441100a406c12f8bb101764c1404e86ad016502a6052838515f50176733805c814b013494980ea809b00dc00180a506f60132052c037000610ec0528059015200540a288ad100a407c8de81828153014c01b80031b46201c3cc8671033d01360268186811f0f4c0f192f110fe16544404077a5e600da039c25911e1015688885bf04060a7c02a808e80e30f84810844480a70434039874f16a201dc0388b4706f62d742c2805280e301dc0388b11021a01cc2dd874b16c21d3c5a883cd00021d143718081112622641f984150fde203c1dc8b2d049a09a46d48b1c80ef01c45888cf3153101ce0df810c80e304342288b5100e21d2c845811880e30a240864053a186043201dcaeb19e62e82018c1f9000900ae01b8010803b01640024011818e001402c801102fe040c2dc8369078e4afc174810f112604043f780d3077210cc32a82690832487c08f4019878e0da480d87eb003a1fdc3a183b9037a0b4498c4011800a004402c817b071e0662008c2e9000a0164080803b000a004c3638019084a01640188cf302c616ec02987451122225444b87990eca1eac9848197002205a4651802a802310cc36380fd00b20b6490f908f0d3a192435682c1000613e4922865902620d7c36d812b0d0600441398307017a19b40c9918b04aa362c09c8e128063001436380a900310016084829b00e201cc06380f3009e004c0ba85bb19e61d1417488911126225c3cc87630f564c24002841d1056050a002c19701aa0f942d681fd0396084c1088031017e059c3d3800501ae1dd418281f5038e029432c8d9501b20ec4400407380e2031c0ba80f300e6004c2128cf30b76019c96286af05d2035414d80d71122224c72a83e90f321fbc0578165009e16b403b841d04a6050a03bc5ad032e4b14449876311221e6403380d707d207f4108821302ce03240fa8077014a050c32c880107623652057c41b06d20f1c18c827480ef0f8c2fb407381e6031c0ba81c7086633cc75780d52602059200fc217043249740348230802701ec00f8079002601646d2817302c601cc1aa8349039a06dc82d831b0e06091405840739b4a05cc0b183c120a500ee0aa8098802701e402c801320b61a14000401380f601e400981291b4a016403983eb00ee3b4a009c07900f600ec72280af040a1a7c09482bf0b8e002c09f84d903561a1c27684f10026012498e919b211232ec9c1403b80f601e409f869f09b201240948da500b200540ef829b0b8600ec31b9037230a03841d38667082247240dc80b70d322012058c0b1209a368a05bc13b02f205ec11f81bc815f04a44d6807e810b0f1c04c407980f6369401b801f01aa00dc03f803700e303cc0d3852500c9007e6798037003e01960638174803f02bc679801f01da070c02c806507ae414a032c059016d007e0578cf300f6007c03880e506b60d24042805902f60194095807906350216350842f01ce0914042817f01de034c03cc25500f20a6a073c6a106360c2406980c9046d0396350842f00b2043c0ae81fd083605bc1b48085048a0c1c18482d101921e7a042c369078a106c648861703e101c602c808501ce0da40728137021e10640fe80d102de01c2072c3550401007e07281c300b2007c1aa80ed818e05e200fc13b009a007a073c15d06aa05a2072c3a70e06031c0bc932100b2) (ReplayFast.packedGroup 6 0x3a03cc5d9001d01762c2800e80af160c007403b8b12003a00cc5df001d004e2ed800e800f015401d8007001e16fc03c84d909be004c0a385db00ae43e426382ec802701e401d805d00f2137c0a881170026006202ecedd00ba3b6a03cc0791932136c0a9800f0b7e010c2aa90f90222176c0c884c700c101e600784d700f20254036806f00ae018204ac03b09ae025203cc03b09ae013c03c8095a1e20092009c0130017003c02b800a80c3003c861806109b601b40a3919b19a1002e007893309b6137c00592c080f7131c03cc4c100db003c26d814721f10186007842121f2051c03b403b8076013c0a98e2d09b600ee00790c30076054408b800f00ae163c26284bf09b205840d2404fa186003a01dc00f007616fc2ed85df0996023a01dc00f028e334200cc6c701e201e200ac6a509750046036866c801f003c01d400b8086002a007c00f025202743a8801100c24dbc00a824b053500563a7804f201e1d3403d812903920254399801900290256211873f039204a4030906d2236135c03a8069004a0584038d25105350186094874f0e9a0724030801500f60c3c2f986af069a3b7c02791212191006610591f900320332030c74d04060a6c352871f0a1201c202bc5bf01360a4a005c04902a5001614d805714a60014504807f023e002c2928a2e800b00146798a2e800b015c52983e1012a00143a5802d14ae248408f85d700c2293a04ac29b259e001202bc29b00ae0012048c74f00fd000e28b8002811f01b485440899df6376c05d8f06810b375c0638ef880db186c30f84d8808f011c0368dd701aa377a036c0b31dfe035c0364073879a4c7a033c0d31bb5016e20b8415023d011e0368dda803b00740238eff016e3c2a023c0d5017e3be200ac015201e17cc023804f0be61a1403d8703040600149908d3b0b4a059c0af805b06b21c7c0f38ea680b704b401b81cc808f10cc027829b1aca4c8434281ed03c205f430784fe802b013c807804725a617cc00280990382016c03d8067002a1ca4093807307d21a140428f9c80e706f467981b6802b001480792d300b6019c0278099038210641018015019606dc1eb936f2642033c2e181490b4d016e0278099038210640de874d012a3a2c065401986ee04ec36380c300b61124047906d003205fc96e81b10245016e26f84250e7e04ec20c837706b203240398089061e0b4c357805b258a224444a87c90fae1d941788321048a09a41fb82c50ca21b8406c84c909b1016e1bb85950536024402d82031ac2066c0bf40918d8e448430e8d5b01623ee2047c073027600661f48019039d02264c081bc80e704ec1bb8123226a1ca201bc579011d006620c80190fc21bf4011401d9e0e3bec05c8f1480274bcc01b92f3003a053c0098163032a08ec807814a803b4bcc01b92f3029e073400e81c9039e0654027809102c500769798195000a053c0a580d10f4200740b14055815e2bcc02a8aa100e62b3c35584df01922c042d683cd045101ce02a8aa100f602bc5798073005a02242928ab2811316fc102908b022a022479f407380aa2a840578af31c4a16b4580405580f602bc5799323201e01540168acf00e62aca057c0af0e9e01ea057c1bf00f501e609e807915a50226278848f218614e487e407789b63264871815280cb019411e8a0f06b22b12036cf1501ba3bea033c07b03ee0d640e040338a5a136425c90f8805f4a5414d402380462e8c97981988047066401180e1162600bc556803314722edc1b08ca917660f84222880520364b943a18b8f0d5a33446ad824b07363392017c023087600cc0338a38804706640748b830e9600cc51c8089005e2e640118bb280cf02bc0364033806601dc5d1403380662e641ec8f97170603945db835700662e6420c843f100a202c80d876501c500ce033819901ce00cc5d140e78e9e37a2036c0e11625019e5ba80e5176e00cc5d1806d00ce2e3a019c0e700662c4a073c0e101cb4b340cc40e181c22e0c5db835722622014405901b0eca039451c80e3833216fc5db92cb1766026c33b80df09be1a0c49980b10dba038c3578b8e81cb2edc0708b832262202c3c38805203606641ab8e2501a216543a386ad19a203f40a080d905764b2c5d940e1882e06640748f97085e2edc51c836108861aac402880709be136480d8799019203dc07092cb16e22ecc2ca82ba81c7045c66884df0d5a1c12067c1bd13f6033a001c4b700050376255800281b7160400140d989f2000a06bc4a500050356251800281a7127c00140c78932000a05fc497000502ee24980028173124400140b7891a000a059c4b1000502c632c800280bf170c02f40af825201fa00ac129002902a617182df171502962bb8002813f377c78a81331c7d027606180048033406c6c880188107020c0014079827a06b2032c23d15e5014e29b8488800f014c032800680e3055c05e838280cb1b64310405d8da61b5476b40599dde3ba471c8eeb03a63b4a029cedb0da23c52027c0370025013631290e2807700dc002403187a20f4c55a402b87a6191a012c4d10cfe000a009c059000b004c0028079004a40f436380d5034e0f2c01580050ea24cdc02787030af24bc2015c5bb00c9009603c80050026072481e817501aa06741e992bf1122224c7b4886b0f921e4c3f78763009e059c06483bb0af2))) (q (ReplayFast.packedGroup 6 0x1c02a800f0142004a003c3cd011500160278003007a002400c805480070374002800b001a001c5878023002600440248002800b01240e18005053601e406d82051bba014c012400d801a0a6a003c29b015e007c003801d00b205c482d8703006d00760038de11cce00d40578634800f001c20b83e11bc200fc03a806b0b2a01ca003c00b041600b402c808d005215e40b88339083a1e6c3c983d31366076400e807d032e0a6c02b82330386012c02080071c51007606d801c8017002c14d8363003f00f400c400b801633cc02a829b001e037400f8009079a16ec2dc83630e8a1b8c015889311320fcc02d87ef101e0eec1dc806f032e09a401780811b51007603c81dc803302c403f8f148017010c1058019008a013c1ae8009004200e403380c7090e14dc00e8c8d1a4e002c02f40218106137c02684da8033010c1058019009e008426384cb0982136c05d8051014e017200cc033043e082c00c807700c601a200cc09b00661cd4341801500c2013c02b84bf017601c4062832d017a009c00c8047081d0186019801504e202f400c806109a2139c032406188de135c04380608067082c019804e803b02ec027803900c201ec26b80b1003a039a021c3670c690076646807900a9001600e806d0009007605d812100860212002c01d09b5000e001800480370bfc0444007800e006a046c09d01220012040c09d0101022e31f800480ab027402a4033800e00ca042c0072555020e00381a080ff0364002407b813e001203cc083000901de04e80cc80eb0274003824080970274025800480df1134002406d800e0ad2035cd4b000901a66ac800480cb0e7c0024063800e0c7a030cd370009017e713800480bb001c8964059813a31aa01fc09d183100d604e8c80805b02745d4402b813a022a014c09d1815007e04e8b588027027458c401186c20012006c0af040600440274005809e016404e8007005600340028009005a284c011863507c232843c18a56801b016402e809d0186081429b807101c244840064005800e0bfc04e8009005610ec02c805d000a081400f80c30e3e14d429b8de7007e01c4070809b0c6a49243ab852d00da48740268012800b016402e80050406004638f85371bce1424003805d00120e6c9b792ab0021001604e80070056016431a8005006a00b48988805100e32843cc8028806b001c02c8009140a18d404e8007001200ac21d800500ca105401a405980ae0a6a015c03b000e0374507802b19e628d2015c09d000e0374507804914ee029401680c314be00ac93a92e480570274003802b00590126057829a805700ac058872e808f0bfc2894039813a0212018c5b700d500be04e8b248033081c00c400f800e003c017401d800e01bc92e400d801a438c00e4025809e015c033401180ae01c4012863d0021004e6dc805700121ccc05c82cb00f1004626c802500be0042005c0490181000e1f084451016202441387930ec615e404180d9016207740018730800f002c17f8097008e004c03b80df000e12e423f84d90366006628680ce800f0bfc005801300b2054408b809700ee037c00c804700e2018423680070d761adc046811d0225001e17f800b002601dc00c80f1012e037c02c8151022e01c403084d7000e00c403186ad01fa4c8c02380390132033c01f8069243602a2030c4d909a21ccc666867b1ea20dcc189405980f6002a018c00b0072025405786e71ee604544ad80ad0982132c030805900623d4c0dd40638016015c05f4007800e002e02780390015011602e804e8037011400d80fa803f032410180530012007c1cd8025011e018a029c53d00a501b606880d500e9010e021806c80f300c41f880b680d303a46e9406181a60fc202ec0090b1d014605d84db02b60092023c20700a2037c0fd403b8012013a01cc039001300ec004803d813a038407180708013018401d803d00ba003402382ff0012349c0598c8c80c300ec01e805d1a5600340728046807b018404d803b00ba01e401e80430842487405d807100d2492464a40798076017404780d6807b00ec00e803b00ba018404d806f233600f405180dd00fe01e413d84db019644b201ec06f0076018405a803d09b5018602780ab0126017403040cb819618d2042c08501c6011a072c2ff0011031e320809d002100fe0af83952206011426d401f803e00fc47c92ab1e7d02fe0e181ba8113042c0384067817e003605d8071001a3c54033908c810b021404440bf8136023c038400d817e031c0598f0a801303942d392c1001a00240c540d785fe0794038406d80da497426d40d3886a06ea05bc0b701a63f340598fce81a7034c0638fd0817f377c05f8dd8816f37d46f980bf1bf1021604280b701ad035605b80d51f51035e06b8dd88017002c2c740e99d1e071473740078076027400340e789b214dc072c4df019e01248c285ef0bd61734287407580ea3eb2071c6410021038631e801081a33e847d280bf1f3d014e79f848500a502e6894822e80eb3e9c05c8fa080a701d40294091981603445ac408180220204372400f8122003a017c02f001d00ce019800e81bb4bcc00740cf891e003a00fc01f001d03360ff800e8043008400740cb8a2a003a064c289001d030e17e800e817743e400740af9266003a04ed2cd001d026e0df800e813332fc0074095a222) (q (ReplayFast.packedGroup 1 0x33c05786fb1d361c5c2fa801a80070814001800b01ba001c01d8aa8800f002c00180070d5a00ec038800508ea356c55780310045001e001800b002e) (ReplayFast.packedGroup 0 0x40018005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35603 : (runProg 6 (evenMask 217) (s35603,get4 s35603 0) p35603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s35603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z7851 u59 59) u64 64),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4696,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),Z5438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R Z988 u91 91),Z4863,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z1798 103),(R Z5839 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z308,Z4106,Z308,Z308⟩,⟨Z1140,(R Z5038 u106 106),Z1140,Z1140⟩,⟨(R Z2055 u39 39),(R (R Z6234 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2942 u125 125),(R (R Z7450 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z491,Z4349,Z491,Z491⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨(R u60 Z2262 60),Z6518,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3388,(R Z7571 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z4755,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5514 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,Z3979,Z179,Z179⟩,⟨Z1004,Z4917,Z1004,Z1004⟩,⟨Z1829,Z6014,Z1829,Z1829⟩,⟨(R u126 Z2775 126),(R Z7318 u59 59),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u103 Z344 103),Z4168,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1170 u31 31),Z5082,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2162,(R (R Z6306 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u60 Z3066 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u27 Z522 27),Z4425,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6594 u59 59),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R (R Z7644 u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4785,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5573,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,Z4952,Z1031,Z1031⟩,⟨Z1853,Z6078,Z1853,Z1853⟩,⟨(R u103 Z2829 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4227 u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1205,Z5110,Z1205,Z1205⟩,⟨Z2229,Z6374,Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7494,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4527 u106 106),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u27 Z1414 27),Z5314,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2412 109),(R Z6729 u59 59),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,(R (R Z7684 u64 64) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z931,Z4816,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,(R (R Z7173 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z281,Z4064,Z281,Z281⟩,⟨(R u93 Z1083 93),Z4981,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6158,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R Z2865 u64 64),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4292,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1221,Z5153,Z1221,Z1221⟩,⟨Z2246,(R Z6450 u88 88),Z2246,Z2246⟩,⟨Z3328,Z7524,Z3328,Z3328⟩⟩,⟨⟨Z594,Z4576,Z594,Z594⟩,⟨(R u60 Z1432 60),Z5378,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2490 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,(R Z7742 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4736,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z6856 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z163,Z3868,Z163,Z163⟩,⟨Z992,(R Z4885 u106 106),Z992,Z992⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z7265 u104 104),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R Z323 u39 39),Z4123,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1144 u88 88),Z5058,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),Z6254,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2961 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z502,Z4355,Z502,Z502⟩,⟨Z1329,Z5222,Z1329,Z1329⟩,⟨Z2286,(R Z6538 u104 104),Z2286,Z2286⟩,⟨Z3399,Z7582,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z767,Z4763,Z767,Z767⟩,⟨(R u93 Z1532 93),Z5532,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),(R Z6975 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3990,Z184,Z184⟩,⟨Z1008,Z4926,Z1008,Z1008⟩,⟨Z1833,Z6030,Z1833,Z1833⟩,⟨(R u102 Z2779 102),(R Z7381 u59 59),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z353,Z4175,Z353,Z353⟩,⟨Z1191,Z5089,Z1191,Z1191⟩,⟨(R Z2210 u59 59),(R (R Z6322 u16 16) u80 80),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z539,(R Z4443 u106 106),Z539,Z539⟩,⟨Z1357,Z5264,Z1357,Z1357⟩,⟨(R u45 Z2330 45),(R Z6614 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R Z7654 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z900,Z4793,Z900,Z900⟩,⟨Z1645,Z5603,Z1645,Z1645⟩,⟨(R u113 Z2614 113),Z7085,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨(R Z1038 u88 88),(R Z4959 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1860,(R Z6098 u64 64),Z1860,Z1860⟩,⟨Z2841,(R (R Z7416 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4235,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1209,(R Z5120 u106 106),Z1209,Z1209⟩,⟨Z2233,(R Z6394 u59 59),Z2233,Z2233⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R Z7503 u88 88),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z569,Z4534,Z569,Z569⟩,⟨(R u27 Z1418 27),(R Z5333 u106 106),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2435,(R Z6752 u88 88),Z2435,Z2435⟩,⟨Z3528,Z7690,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,Z4822,Z936,Z936⟩,⟨(R Z1735 u38 38),(R Z5733 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2670,Z7182,Z2670,Z2670⟩⟩,⟨⟨Z285,Z4078,Z285,Z285⟩,⟨Z1098,Z4987,Z1098,Z1098⟩,⟨(R u103 Z2023 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2871,(R (R Z7435 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z465,Z4298,Z465,Z465⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5178,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u60 Z2250 60),(R Z6466 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3339,(R Z7530 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z605,(R Z4652 u106 106),Z605,Z605⟩,⟨Z1456,Z5403,Z1456,Z1456⟩,⟨(R u49 Z2505 49),(R Z6816 u59 59),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3570,Z7750,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4741,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨(R u49 Z2528 49),(R Z6868 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z167,Z3882,Z167,Z167⟩,⟨Z996,Z4906,Z996,Z996⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u126 Z2762 126),(R (R Z7296 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4132,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1149,Z5063,Z1149,Z1149⟩,⟨Z2150,Z6270,Z2150,Z2150⟩,⟨(R u126 Z2979 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4382,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨(R Z2293 u124 124),Z6558,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3433,Z7614,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4770,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5538,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2576 49),Z7054,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z3996,Z188,Z188⟩,⟨Z1017,Z4932,Z1017,Z1017⟩,⟨Z1837,Z6046,Z1837,Z1837⟩,⟨(R u63 Z2802 63),(R (R Z7400 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z359,Z4198,Z359,Z359⟩,⟨(R Z1196 u88 88),Z5096,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2217,(R (R (R Z6341 u16 16) u59 59) u80 80),Z2217,Z2217⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨(R u27 Z1363 27),Z5273,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2383 45),Z6630,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R Z7667 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z907,Z4800,Z907,Z907⟩,⟨(R (R Z1656 u80 80) u88 88),Z5613,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2628,Z7092,Z2628,Z2628⟩⟩,⟨⟨Z261,Z4036,Z261,Z261⟩,⟨Z1042,Z4966,Z1042,Z1042⟩,⟨(R Z1867 u104 104),Z6118,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2850,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4254,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1213,Z5138,Z1213,Z1213⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7509 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4538,Z579,Z579⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5347,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3534,(R Z7706 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,Z4833,Z959,Z959⟩,⟨Z1754,Z5743,Z1754,Z1754⟩,⟨Z2677,(R (R Z7191 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u102 Z289 102),Z4084,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1116,Z5007,Z1116,Z1116⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6189,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7440 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z472,Z4326,Z472,Z472⟩,⟨(R u93 Z1287 93),Z5197,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2254 60),(R (R Z6486 u59 59) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨(R Z612 u80 80),(R Z4659 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5421,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2509 113),Z6829,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3577,(R (R Z7774 u59 59) u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4747,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1505 29),(R Z5490 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z175,Z3886,Z175,Z175⟩,⟨Z1000,Z4911,Z1000,Z1000⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u126 Z2771 126),(R Z7308 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z340,Z4151,Z340,Z340⟩,⟨Z1160,Z5069,Z1160,Z1160⟩,⟨Z2157,(R (R Z6294 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z513,Z4402,Z513,Z513⟩,⟨Z1344,(R Z5240 u106 106),Z1344,Z1344⟩,⟨(R u45 Z2301 45),Z6574,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3452,(R Z7637 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4777 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5566 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2588 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,Z4012,Z192,Z192⟩,⟨Z1024,(R Z4945 u106 106),Z1024,Z1024⟩,⟨Z1846,Z6062,Z1846,Z1846⟩,⟨Z2817,(R (R Z7404 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z366,Z4214,Z366,Z366⟩,⟨Z1200,Z5104,Z1200,Z1200⟩,⟨Z2222,(R Z6354 u88 88),Z2222,Z2222⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z560,Z4515,Z560,Z560⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z5298,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u45 Z2395 45),(R Z6694 u59 59),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R Z7674 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z923,Z4808,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5638,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2645 60),(R Z7112 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4054,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1070 93),Z4973,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R Z6138 u104 104),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨Z2859,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z429,Z4270,Z429,Z429⟩,⟨Z1217,Z5144,Z1217,Z1217⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3320,Z7515,Z3320,Z3320⟩⟩,⟨⟨(R Z588 u16 16),Z4567,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1426 60),Z5368,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2467,(R (R Z6784 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3542,Z7734,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z983 u91 91),Z4854,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1788 u39 39),Z5774,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4100,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1121,Z5016,Z1121,Z1121⟩,⟨Z2049,(R Z6202 u104 104),Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,(R Z4341 u106 106),Z478,Z478⟩,⟨Z1309,Z5204,Z1309,Z1309⟩,⟨(R u60 Z2258 60),Z6498,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3375,(R Z7550 u59 59),Z3375,Z3375⟩⟩,⟨⟨(R Z617 u80 80),Z4679,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5432,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2513 113),Z6833,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R Z7799 u104 104),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4733,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R Z6848 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z989,Z4864,Z989,Z989⟩,⟨Z1800,(R Z5843 u106 106),Z1800,Z1800⟩,⟨Z2734,(R Z7227 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z314,Z4107,Z314,Z314⟩,⟨Z1141,Z5042,Z1141,Z1141⟩,⟨Z2083,Z6238,Z2083,Z2083⟩,⟨Z2946,(R (R (R Z7451 u16 16) u59 59) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z496,Z4351,Z496,Z496⟩,⟨Z1323,(R Z5215 u106 106),Z1323,Z1323⟩,⟨Z2273,(R Z6525 u59 59),Z2273,Z2273⟩,⟨Z3392,(R Z7572 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z4757,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u93 Z1529 93),Z5515,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,Z3982,Z181,Z181⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨Z1830,Z6018,Z1830,Z1830⟩,⟨(R u102 Z2776 102),(R Z7330 u59 59),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z345 103),Z4171,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1172 u31 31),Z5083,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2189,(R (R Z6310 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u27 Z524 27),Z4426,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1354,(R Z5261 u106 106),Z1354,Z1354⟩,⟨(R u109 Z2321 109),(R Z6598 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7645 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4788,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5577,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2605 113),(R (R (R Z7080 u16 16) u59 59) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4029,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1035,Z4953,Z1035,Z1035⟩,⟨Z1854,Z6086,Z1854,Z1854⟩,⟨(R u103 Z2832 103),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4228 u106 106),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1206,Z5111,Z1206,Z1206⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z7495,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,(R Z4528 u106 106),Z565,Z565⟩,⟨(R u27 Z1415 27),(R Z5320 u106 106),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3508,(R (R Z7685 u59 59) u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,(R Z4819 u106 106),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2661,Z7175,Z2661,Z2661⟩⟩,⟨⟨(R u102 Z282 102),Z4066,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1091,(R Z4984 u106 106),Z1091,Z1091⟩,⟨(R u103 Z2020 103),(R Z6162 u59 59),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2866 u64 64),(R (R (R (R Z7432 u16 16) u59 59) u80 80) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4294,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1224,(R Z5172 u106 106),Z1224,Z1224⟩,⟨Z2247,(R Z6454 u88 88),Z2247,Z2247⟩,⟨Z3333,Z7525,Z3333,Z3333⟩⟩,⟨⟨Z595,(R Z4649 u106 106),Z595,Z595⟩,⟨Z1450,(R Z5397 u106 106),Z1450,Z1450⟩,⟨(R u49 Z2491 49),(R (R (R Z6791 u16 16) u59 59) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,(R (R Z7747 u64 64) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z671,Z4737,Z671,Z671⟩,⟨(R u93 Z1494 93),Z5460,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),(R Z6857 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,Z3875,Z164,Z164⟩,⟨Z993,Z4889,Z993,Z993⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨(R Z2757 u38 38),(R (R Z7293 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z325 u39 39),Z4124,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1145 u88 88),Z5059,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),Z6258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z506,Z4356,Z506,Z506⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R (R Z2289 u106 106) u124 124),Z6542,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3408,(R Z7586 u59 59),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4764,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5535 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2557 113),(R Z7021 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3991,Z185,Z185⟩,⟨Z1009,Z4927,Z1009,Z1009⟩,⟨Z1834,Z6034,Z1834,Z1834⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z7382 u64 64),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z354,Z4190,Z354,Z354⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨Z2211,(R (R Z6326 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z542,Z4445,Z542,Z542⟩,⟨Z1358,(R Z5270 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2333 45),(R Z6618 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,(R (R Z7660 u88 88) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,Z4794,Z904,Z904⟩,⟨(R (R Z1653 u80 80) u88 88),Z5604,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z7086,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z249,Z4033,Z249,Z249⟩,⟨Z1039,Z4960,Z1039,Z1039⟩,⟨Z1864,Z6106,Z1864,Z1864⟩,⟨Z2844,(R (R Z7417 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4236,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1210,Z5121,Z1210,Z1210⟩,⟨Z2235,(R Z6398 u64 64),Z2235,Z2235⟩,⟨(R u126 Z3304 126),(R Z7505 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z573,Z4535,Z573,Z573⟩,⟨(R u27 Z1419 27),Z5334,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2446,(R (R Z6764 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3530,Z7691,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),Z4827,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1736,(R Z5734 u106 106),Z1736,Z1736⟩,⟨Z2673,(R (R Z7188 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u102 Z286 102),Z4079,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1107,Z5002,Z1107,Z1107⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6178,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2877,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z466,Z4314,Z466,Z466⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5179,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2251,(R Z6470 u88 88),Z2251,Z2251⟩,⟨Z3351,Z7532,Z3351,Z3351⟩⟩,⟨⟨Z606,(R Z4655 u106 106),Z606,Z606⟩,⟨(R (R Z1461 u91 91) u124 124),Z5408,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2506 113),(R Z6822 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,(R Z7753 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),(R Z4744 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5469,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R Z6872 u59 59),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z997,Z4907,Z997,Z997⟩,⟨Z1822,(R Z5982 u88 88),Z1822,Z1822⟩,⟨Z2764,(R (R Z7300 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨Z1154,(R Z5066 u106 106),Z1154,Z1154⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨(R u126 Z2990 126),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4384,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1337,Z5231,Z1337,Z1337⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6562 u59 59),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3434,(R Z7621 u59 59),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z776,Z4771,Z776,Z776⟩,⟨(R u93 Z1581 93),(R Z5544 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z189,Z3998,Z189,Z189⟩,⟨Z1018,Z4933,Z1018,Z1018⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨(R u63 Z2805 63),(R (R Z7401 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨(R Z1197 u88 88),Z5097,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2218,(R (R (R Z6342 u16 16) u59 59) u80 80),Z2218,Z2218⟩,⟨(R u126 Z3195 126),(R (R (R Z7484 u16 16) u59 59) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z551,Z4452,Z551,Z551⟩,⟨(R u27 Z1368 27),(R Z5292 u106 106),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6638,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3491,(R Z7669 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z920,Z4802,Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5632 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2633 60),Z7100,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z264,Z4050,Z264,Z264⟩,⟨(R u29 Z1044 29),Z4968,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u104 104),(R Z6122 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2852,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4256,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1214,(R Z5141 u106 106),Z1214,Z1214⟩,⟨Z2239,(R Z6418 u104 104),Z2239,Z2239⟩,⟨Z3317,(R (R Z7510 u59 59) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z580,Z4539,Z580,Z580⟩,⟨(R u60 (R u27 Z1423 27) 60),Z5348,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3536,(R (R Z7711 u64 64) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4834,Z968,Z968⟩,⟨(R Z1762 u106 106),(R Z5768 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2678 u124 124),(R (R Z7192 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z290,(R Z4094 u106 106),Z290,Z290⟩,⟨Z1117,Z5008,Z1117,Z1117⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6190,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7441 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z475,Z4330,Z475,Z475⟩,⟨(R u93 Z1299 93),Z5198,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2255,(R (R Z6489 u64 64) u88 88),Z2255,Z2255⟩,⟨Z3359,(R Z7537 u59 59),Z3359,Z3359⟩⟩,⟨⟨(R Z613 u80 80),(R Z4660 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5424 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),Z6830,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,(R (R Z7775 u64 64) u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4751,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1506 29),Z5494,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3974,Z176,Z176⟩,⟨Z1001,(R Z4914 u106 106),Z1001,Z1001⟩,⟨Z1826,(R Z5998 u104 104),Z1826,Z1826⟩,⟨(R u102 Z2772 102),Z7309,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z341 103),Z4152,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1161,Z5075,Z1161,Z1161⟩,⟨Z2158,(R (R Z6298 u16 16) u80 80),Z2158,Z2158⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z515 27),Z4403,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1347,Z5241,Z1347,Z1347⟩,⟨(R u45 Z2302 45),Z6578,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3454,(R Z7639 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z5567 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z193,(R Z4022 u106 106),Z193,Z193⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨Z1847,Z6066,Z1847,Z1847⟩,⟨(R u103 Z2819 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z369,Z4215,Z369,Z369⟩,⟨Z1202,Z5105,Z1202,Z1202⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R Z7489 u88 88),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z561 u91 91),Z4516,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),Z5299,(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6698 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3500,(R (R Z7676 u59 59) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z4809,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2646 60),(R (R Z7116 u59 59) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z275,Z4055,Z275,Z275⟩,⟨(R u93 Z1076 93),Z4974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z6142,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R Z2861 u64 64),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4274,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1218,(R Z5150 u106 106),Z1218,Z1218⟩,⟨Z2243,Z6438,Z2243,Z2243⟩,⟨Z3321,Z7516,Z3321,Z3321⟩⟩,⟨⟨Z589,Z4568,Z589,Z589⟩,⟨(R u60 Z1428 60),(R Z5375 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3545,Z7735,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u91 91),Z4855,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1789,Z5775,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z294,Z4101,Z294,Z294⟩,⟨Z1127,Z5017,Z1127,Z1127⟩,⟨Z2050,Z6206,Z2050,Z2050⟩,⟨(R u113 Z2933 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z483,(R Z4342 u106 106),Z483,Z483⟩,⟨Z1310,Z5208,Z1310,Z1310⟩,⟨(R u60 Z2259 60),(R Z6502 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3382,(R Z7551 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3593,(R (R Z7801 u59 59) u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4734,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5457 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z6849,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z160,Z3864,Z160,Z160⟩,⟨Z990,(R Z4883 u106 106),Z990,Z990⟩,⟨(R u103 Z1808 103),Z5853,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2738,(R Z7231 u88 88),Z2738,Z2738⟩⟩,⟨⟨Z317,Z4108,Z317,Z317⟩,⟨(R Z1142 u88 88),Z5043,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),Z6242,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2950 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z497,Z4352,Z497,Z497⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨Z2275,(R Z6530 u64 64),Z2275,Z2275⟩,⟨Z3393,(R (R Z7576 u59 59) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4758,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5516,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2554 113),(R Z6947 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3984,Z182,Z182⟩,⟨Z1006,Z4923,Z1006,Z1006⟩,⟨Z1831,(R Z6022 u59 59),Z1831,Z1831⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z7336 u88 88),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4172,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1173 u31 31),Z5084,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2191,(R (R Z6314 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u60 Z3068 60),(R (R (R Z7472 u16 16) u59 59) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u27 Z529 27),Z4429,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1355,Z5262,Z1355,Z1355⟩,⟨(R u109 Z2324 109),(R Z6602 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R Z7646 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4789,Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z5601 u106 106),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2612 113),Z7082,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),Z4955,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1858,Z6090,Z1858,Z1858⟩,⟨(R Z2835 u127 127),(R (R Z7412 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z379 u16 16),Z4232,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1207,Z5116,Z1207,Z1207⟩,⟨Z2231,Z6386,Z2231,Z2231⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R Z7499 u59 59),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4530,Z567,Z567⟩,⟨(R u27 Z1416 27),Z5322,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2421 109),(R Z6736 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3512,(R (R (R Z7687 u59 59) u64 64) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,Z4820,Z933,Z933⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,⟨Z2664,(R Z7176 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u102 Z283 102),Z4068,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨(R u103 Z2021 103),(R Z6166 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2867,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z455,Z4295,Z455,Z455⟩,⟨Z1226,(R Z5173 u106 106),Z1226,Z1226⟩,⟨(R u60 Z2248 60),(R Z6458 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3335,Z7526,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4650 u106 106),Z599,Z599⟩,⟨Z1451,(R Z5398 u106 106),Z1451,Z1451⟩,⟨(R u49 Z2495 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,Z7748,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4738,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5466 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z165,Z3880,Z165,Z165⟩,⟨Z994,Z4894,Z994,Z994⟩,⟨Z1819,(R (R Z5970 u16 16) u80 80),Z1819,Z1819⟩,⟨(R (R Z2758 u38 38) u62 62),(R (R Z7294 u16 16) u80 80),(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4126,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1147 u88 88),Z5060,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6262 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2966,(R (R Z7458 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R Z507 u106 106),Z4370,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1333,Z5225,Z1333,Z1333⟩,⟨(R (R Z2291 u106 106) u124 124),Z6546,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3412,Z7590,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4768,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),Z7039,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3992,Z186,Z186⟩,⟨Z1011,(R Z4930 u106 106),Z1011,Z1011⟩,⟨Z1835,Z6038,Z1835,Z1835⟩,⟨Z2787,(R (R Z7398 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4194,Z356,Z356⟩,⟨Z1194,Z5092,Z1194,Z1194⟩,⟨(R Z2212 u59 59),(R (R Z6330 u16 16) u80 80),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R (R Z7477 u16 16) u59 59) u80 80),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z543,Z4449,Z543,Z543⟩,⟨Z1359,Z5271,Z1359,Z1359⟩,⟨(R u45 Z2336 45),(R (R Z6622 u59 59) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R (R Z7661 u88 88) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,Z4795,Z905,Z905⟩,⟨(R Z1654 u88 88),(R Z5610 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2616 113),Z7088,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z4034,Z255,Z255⟩,⟨(R Z1040 u88 88),Z4961,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z6110 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2846,(R (R Z7419 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4238,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1211,Z5122,Z1211,Z1211⟩,⟨Z2236,(R Z6402 u88 88),Z2236,Z2236⟩,⟨(R u126 Z3305 126),(R Z7506 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z574,Z4536,Z574,Z574⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5335,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R Z2456 u64 64),(R Z6767 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3531,(R Z7697 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z953 27),Z4828,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u102 Z1750 102),Z5738,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2675 u124 124),(R (R Z7189 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,⟨Z1108,(R Z5005 u106 106),Z1108,Z1108⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6182,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R Z2888 u88 88),(R (R Z7437 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z470,Z4316,Z470,Z470⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5183,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u60 Z2252 60),(R Z6478 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩,⟨⟨Z607,(R Z4656 u106 106),Z607,Z607⟩,⟨(R (R Z1462 u91 91) u124 124),Z5418,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u113 Z2507 113),(R Z6823 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,(R Z7757 u59 59),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z696,Z4745,Z696,Z696⟩,⟨(R u29 Z1502 29),(R Z5488 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),(R (R Z6883 u59 59) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z173,Z3884,Z173,Z173⟩,⟨Z998,Z4908,Z998,Z998⟩,⟨Z1823,Z5986,Z1823,Z1823⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4146,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1155,Z5067,Z1155,Z1155⟩,⟨Z2152,Z6282,Z2152,Z2152⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z511 u106 106),Z4398,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨(R u45 Z2297 45),(R Z6566 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3437,(R Z7630 u59 59),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5545,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z4006,Z190,Z190⟩,⟨Z1019,Z4941,Z1019,Z1019⟩,⟨Z1839,(R Z6054 u88 88),Z1839,Z1839⟩,⟨(R Z2810 u39 39),(R (R Z7402 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z363,Z4210,Z363,Z363⟩,⟨(R Z1198 u88 88),Z5098,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2219,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2219,Z2219⟩,⟨(R u126 Z3199 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z556,Z4454,Z556,Z556⟩,⟨(R u27 Z1374 27),(R Z5293 u106 106),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2386 45),Z6658,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R (R Z7671 u59 59) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z921,Z4803,Z921,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5633 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2637 60),(R Z7107 u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z268,Z4051,Z268,Z268⟩,⟨(R u29 Z1056 29),Z4969,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1870 u104 104),Z6130,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2853,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z406,Z4258,Z406,Z406⟩,⟨Z1215,Z5142,Z1215,Z1215⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,⟨Z3318,(R (R Z7511 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z581,(R Z4563 u106 106),Z581,Z581⟩,⟨Z1424,(R Z5366 u106 106),Z1424,Z1424⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3538,Z7712,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z4849,Z969,Z969⟩,⟨Z1765,(R Z5769 u106 106),Z1765,Z1765⟩,⟨(R Z2679 u124 124),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4095 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1118,(R Z5014 u106 106),Z1118,Z1118⟩,⟨Z2047,Z6194,Z2047,Z2047⟩,⟨(R u113 Z2921 113),(R (R (R Z7442 u16 16) u59 59) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z476,Z4331,Z476,Z476⟩,⟨(R Z1304 u91 91),(R Z5201 u106 106),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u60 Z2256 60),(R (R Z6490 u64 64) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3372,Z7546,Z3372,Z3372⟩⟩,⟨⟨Z615,Z4675,Z615,Z615⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R Z6831 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3579,(R Z7781 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z722 u110 110),Z4753,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1508 29),Z5499,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,Z3976,Z177,Z177⟩,⟨Z1002,Z4915,Z1002,Z1002⟩,⟨Z1827,Z6002,Z1827,Z1827⟩,⟨Z2773,Z7311,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z342 103),(R Z4163 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1167,Z5078,Z1167,Z1167⟩,⟨Z2159,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2159,Z2159⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u27 Z518 27),Z4404,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨(R u45 Z2305 45),Z6586,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3455,(R (R Z7641 u59 59) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z5568 u106 106),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2602 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,(R Z4023 u106 106),Z194,Z194⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨Z1848,(R Z6070 u104 104),Z1848,Z1848⟩,⟨Z2820,(R (R Z7408 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z372,Z4216,Z372,Z372⟩,⟨Z1203,(R Z5108 u106 106),Z1203,Z1203⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7490,(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4525 u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),Z5303,(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u109 Z2409 109),(R (R Z6710 u59 59) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,(R (R Z7677 u64 64) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,Z4813,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2648 60),(R Z7157 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z276,Z4058,Z276,Z276⟩,⟨(R u93 Z1077 93),Z4975,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6146,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z2862 u64 64),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4286 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1219,Z5151,Z1219,Z1219⟩,⟨Z2244,(R Z6442 u59 59),Z2244,Z2244⟩,⟨Z3323,(R Z7520 u59 59),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u16 16),Z4571,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1429 60),Z5376,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6786 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3546,(R Z7740 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z985,(R Z4861 u106 106),Z985,Z985⟩,⟨(R u103 Z1796 103),Z5779,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2714 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4103,Z300,Z300⟩,⟨Z1128,(R Z5036 u106 106),Z1128,Z1128⟩,⟨(R (R Z2051 u38 38) u39 39),Z6210,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u113 Z2934 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,(R Z4343 u106 106),Z486,Z486⟩,⟨Z1315,Z5209,Z1315,Z1315⟩,⟨Z2260,Z6506,Z2260,Z2260⟩,⟨Z3384,(R Z7555 u59 59),Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4694,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5436 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),(R Z6840 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3594,(R (R Z7802 u64 64) u104 104),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4735,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5458,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),(R Z6855 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z162,Z3866,Z162,Z162⟩,⟨Z991,(R Z4884 u106 106),Z991,Z991⟩,⟨(R u103 Z1809 103),Z5954,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2747,(R Z7234 u88 88),Z2747,Z2747⟩⟩,⟨⟨Z321,Z4122,Z321,Z321⟩,⟨(R Z1143 u88 88),Z5047,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2095 45),(R Z6246 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2956,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2956,Z2956⟩⟩,⟨⟨Z499,Z4354,Z499,Z499⟩,⟨Z1328,Z5218,Z1328,Z1328⟩,⟨Z2277,Z6534,Z2277,Z2277⟩,⟨Z3395,(R (R Z7577 u64 64) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4761 u106 106),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u93 Z1531 93),Z5517,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R Z6951 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z3988,Z183,Z183⟩,⟨Z1007,Z4924,Z1007,Z1007⟩,⟨Z1832,(R Z6026 u64 64),Z1832,Z1832⟩,⟨(R u126 Z2778 126),(R (R Z7341 u59 59) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z347,Z4174,Z347,Z347⟩,⟨Z1190,Z5088,Z1190,Z1190⟩,⟨Z2198,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2198,Z2198⟩,⟨(R u60 Z3072 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u27 Z531 27),Z4431,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,Z5263,Z1356,Z1356⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R Z6606 u104 104),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3463,(R (R Z7652 u88 88) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R Z4792 u106 106),Z894,Z894⟩,⟨Z1639,Z5602,Z1639,Z1639⟩,⟨(R u113 Z2613 113),Z7084,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4031,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1037 u88 88),Z4956,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1859,(R Z6094 u59 59),Z1859,Z1859⟩,⟨Z2840,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z380,Z4234,Z380,Z380⟩,⟨Z1208,Z5117,Z1208,Z1208⟩,⟨Z2232,Z6390,Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7501 u88 88),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4531,Z568,Z568⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5330,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6748,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3527,Z7688,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z4821,Z934,Z934⟩,⟨(R Z1734 u38 38),(R Z5732 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2667,Z7181,Z2667,Z2667⟩⟩,⟨⟨Z284,Z4070,Z284,Z284⟩,⟨Z1096,Z4986,Z1096,Z1096⟩,⟨(R u103 Z2022 103),Z6170,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2868,(R (R Z7434 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨Z1254,(R Z5174 u106 106),Z1254,Z1254⟩,⟨Z2249,(R (R Z6462 u88 88) u104 104),Z2249,Z2249⟩,⟨Z3337,Z7528,Z3337,Z3337⟩⟩,⟨⟨Z600,(R Z4651 u106 106),Z600,Z600⟩,⟨Z1453,(R Z5399 u106 106),Z1453,Z1453⟩,⟨(R u49 Z2497 49),Z6811,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3569,Z7749,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4740,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5467,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2526 49),Z6863,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z166,Z3881,Z166,Z166⟩,⟨Z995,Z4904,Z995,Z995⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,⟨(R (R Z2760 u38 38) u62 62),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨(R Z2133 u106 106),Z6266,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2971 u62 62),(R (R (R Z7459 u16 16) u59 59) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4378,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1335,(R Z5228 u106 106),Z1335,Z1335⟩,⟨(R (R Z2292 u106 106) u124 124),Z6554,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3417,Z7612,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4769,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5537,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2575,(R (R Z7053 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z187,Z3994,Z187,Z187⟩,⟨Z1014,Z4931,Z1014,Z1014⟩,⟨Z1836,(R (R Z6042 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u63 Z2796 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z357,Z4196,Z357,Z357⟩,⟨(R Z1195 u88 88),(R Z5095 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2214 u59 59),(R (R Z6334 u16 16) u80 80),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨(R u27 Z1362 27),Z5272,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2382,(R (R Z6626 u64 64) u104 104),Z2382,Z2382⟩,⟨Z3488,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,Z4799,Z906,Z906⟩,⟨(R Z1655 u80 80),Z5612,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2617 113),Z7089,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z4035,Z258,Z258⟩,⟨(R Z1041 u88 88),Z4962,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1866 u104 104),Z6114,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2847,(R (R (R Z7421 u16 16) u59 59) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4240,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1212,Z5123,Z1212,Z1212⟩,⟨Z2237,Z6410,Z2237,Z2237⟩,⟨(R u126 Z3306 126),(R Z7508 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z575,Z4537,Z575,Z575⟩,⟨(R u27 Z1421 27),Z5342,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R Z2457 u16 16),(R (R Z6779 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3533,Z7699,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z954 27),(R Z4831 u106 106),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u102 Z1751 102),Z5739,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2676 u124 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4083,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1111,Z5006,Z1111,Z1111⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z6186 u88 88),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7438 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨(R u93 Z1286 93),Z5193,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,(R Z6482 u88 88),Z2253,Z2253⟩,⟨Z3353,Z7534,Z3353,Z3353⟩⟩,⟨⟨Z611,(R Z4658 u106 106),Z611,Z611⟩,⟨(R (R Z1463 u91 91) u124 124),Z5420,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u113 Z2508 113),(R Z6825 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R Z7769 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4746,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1503 29),(R Z5489 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2531 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,Z3885,Z174,Z174⟩,⟨Z999,Z4910,Z999,Z999⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨(R u126 Z2769 126),Z7307,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4147,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1158,Z5068,Z1158,Z1158⟩,⟨Z2156,(R Z6290 u64 64),Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4400,Z512,Z512⟩,⟨Z1343,Z5237,Z1343,Z1343⟩,⟨(R u45 Z2298 45),(R Z6570 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3451,(R Z7636 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5547,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,Z4007,Z191,Z191⟩,⟨Z1023,Z4942,Z1023,Z1023⟩,⟨Z1844,Z6058,Z1844,Z1844⟩,⟨(R u103 Z2816 103),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z365,Z4211,Z365,Z365⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7486 u16 16) u59 59) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z559 u91 91),Z4455,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R u27 Z1381 27) u31 31),(R Z5294 u106 106),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6690,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,(R (R Z7672 u64 64) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z922,(R Z4806 u106 106),Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2643 60),(R Z7111 u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z269 u38 38),Z4052,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u29 Z1057 29),(R Z4972 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1969 102),Z6134,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2856,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z408 1),Z4262,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1216,Z5143,Z1216,Z1216⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨Z585,(R Z4564 u106 106),Z585,Z585⟩,⟨Z1425,Z5367,Z1425,Z1425⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3540,(R Z7733 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R Z4852 u106 106),Z972,Z972⟩,⟨(R Z1787 u39 39),(R Z5770 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z7195 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4096 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1119,Z5015,Z1119,Z1119⟩,⟨Z2048,Z6198,Z2048,Z2048⟩,⟨(R u113 Z2927 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z477,Z4332,Z477,Z477⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨Z2257,Z6494,Z2257,Z2257⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨(R Z616 u80 80),Z4676,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z5427,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z6832,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7797 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,Z4754,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5510,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,Z3978,Z178,Z178⟩,⟨Z1003,Z4916,Z1003,Z1003⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨(R u126 (R u102 Z2774 102) 126),Z7314,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨Z343,(R Z4164 u106 106),Z343,Z343⟩,⟨(R Z1169 u31 31),(R Z5081 u106 106),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2160,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2160,Z2160⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7468 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4406,Z519,Z519⟩,⟨Z1349,Z5243,Z1349,Z1349⟩,⟨(R (R u45 Z2312 45) u61 61),Z6590,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3456,(R Z7643 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4784,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u31 31) u64 64),Z5572,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4024 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,Z4948,Z1030,Z1030⟩,⟨Z1852,Z6074,Z1852,Z1852⟩,⟨(R u103 Z2823 103),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4226 u106 106),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1204,Z5109,Z1204,Z1204⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7492,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4526 u106 106),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1413,Z5313,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3505,(R (R Z7683 u59 59) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,Z4815,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5710 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,(R (R Z7172 u59 59) u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z277 102),Z4062,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1082 93),Z4980,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z6154,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R Z2864 u64 64),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4290,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1220,Z5152,Z1220,Z1220⟩,⟨(R u60 Z2245 60),(R Z6446 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3325,Z7522,Z3325,Z3325⟩⟩,⟨⟨Z593,Z4572,Z593,Z593⟩,⟨(R u60 Z1431 60),Z5377,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z6787 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3547,(R Z7741 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z152,Z3859,Z152,Z152⟩,⟨(R Z986 u91 91),Z4862,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u103 Z1797 103),(R Z5838 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2720 113),(R (R (R Z7200 u16 16) u59 59) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z303,Z4104,Z303,Z303⟩,⟨Z1131,(R Z5037 u106 106),Z1131,Z1131⟩,⟨(R (R Z2053 u38 38) u39 39),Z6218,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u113 Z2939 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,Z4348,Z488,Z488⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨(R u60 Z2261 60),Z6510,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3385,(R Z7567 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4695,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5437,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),Z6841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R Z7849 u59 59),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35603 ok35603)
