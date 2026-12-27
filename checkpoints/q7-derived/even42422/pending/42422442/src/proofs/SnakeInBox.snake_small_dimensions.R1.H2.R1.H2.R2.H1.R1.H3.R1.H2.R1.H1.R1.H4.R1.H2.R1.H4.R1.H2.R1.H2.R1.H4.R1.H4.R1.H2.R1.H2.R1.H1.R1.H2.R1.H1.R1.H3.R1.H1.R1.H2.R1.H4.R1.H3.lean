import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s22039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951596797976) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 882796796832153638) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 1071986461069115424) (lf 1990867) (lf 1990867)) (lf 1135041812513849524)) (node (node (lf 11476787339) (lf 1966192) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1130538760896692312) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 7969876246530466807864) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 83418980840614172431630340) (lf 8855446057362144362542) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150015983770) (lf 7969822180245194080270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 9076861061328427384936) (lf 15906709733) (lf 15906709733)) (lf 3178857)) (node (node (lf 999903581552459918) (lf 85221681004558) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1468229558448218118) (lf 1153040261929697302) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132507057823917) (lf 7084333429808762830864))) (node (node (node (lf 4630683653) (lf 98967589650476) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 107762541953072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 7969822193439333613606) (lf 134704738771093) (lf 134704738771093)) (lf 7852597305)) (node (node (lf 918813498284261508) (lf 7379517371482252951582) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968320663) (lf 140754334629998) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 9076843020541638803512) (lf 8389402717) (lf 8389402717)) (lf 3326247)) (node (node (lf 10256632912558071889926) (lf 116560447045686) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362592287) (lf 8559964871516177481748) (lf 4362592287) (lf 4362592287)) (lf 7986864231) (lf 3391869)) (node (node (lf 1315079681447600132) (lf 1130531059751780372) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502125765) (lf 882796790993436704) (lf 119310502125765) (lf 119310502125765)) (lf 13503521126143666995246) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688721) (lf 1130522266074546232) (lf 62125695688721) (lf 62125695688721)) (node (lf 14966907031) (lf 1044936275599491120) (lf 14966907031) (lf 14966907031)) (lf 141304224719085)) (node (node (lf 96217938927759) (lf 7379481350381815316524) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543129) (lf 1098955282677235724) (lf 4362543129) (lf 4362543129)) (node (lf 1826975) (lf 8707908145663846449220) (lf 1826975) (lf 1826975)) (lf 3522875)) (node (node (lf 31337759301653) (lf 138552156323916) (lf 31337759301653) (lf 31337759301653)) (node (lf 96716463925156082222497824) (lf 891794094777827348) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1908841) (lf 7084234350616960499728)) (node (node (lf 1324114368627269638) (lf 137999849668640) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 59928551661581) (lf 891813885987192864) (lf 59928551661581) (lf 59928551661581)) (lf 7584194665) (lf 138548666662936))) (node (node (node (lf 1646727) (lf 112163071557696) (lf 1646727) (lf 1646727)) (node (lf 12282388627) (lf 1130537660042870852) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 140750776483888) (lf 15101272277) (lf 15101272277)) (lf 141304157438144)) (node (node (lf 26940249612301) (lf 8855355984270085161004) (lf 26940249612301) (lf 26940249612301)) (node (lf 11584834534455200006170) (lf 8781325797102559870990) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 9003074066341757288518) (lf 1990885) (lf 1990885)) (lf 3342663)) (node (node (lf 14564139161) (lf 1130512367516958732) (lf 14564139161) (lf 14564139161)) (node (lf 46734412128261) (lf 9076861015148939018260) (lf 46734412128261) (lf 46734412128261)) (lf 1941613) (lf 6420178585559972954128)) (node (node (lf 127555698213028) (lf 882795697320525860) (lf 127555698213028) (lf 127555698213028)) (node (lf 5167980561) (lf 1044943972181000224) (lf 5167980561) (lf 5167980561)) (lf 16309182643) (lf 7379508360984463310872)))) (node (node (node (node (lf 1106053) (lf 95668115193886) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 1130522264866586662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1108016358136594464) (lf 48933972254741) (lf 48933972254741)) (lf 974963)) (node (node (lf 42334217707533) (lf 131956428636256) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 1130534363923857512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 1153029269094957112) (lf 1827019) (lf 1827019)) (lf 3211553)) (node (node (lf 117110136316053) (lf 7822284277342989189172) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 1153029266276384782) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 1153055660595642472) (lf 16443613413) (lf 16443613413)) (lf 3195245)) (node (node (lf 53328528793625) (lf 1130512367651176462) (lf 53328528793625) (lf 53328528793625)) (node (lf 126457260597382) (lf 9076861016248450646038) (lf 126457260597382) (lf 126457260597382)) (lf 139104127590573) (lf 7527082309176361648144))) (node (node (node (lf 1351813) (lf 112161729380396) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 138003205521456) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 7969876236634862157862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693418338862694456)) (node (node (lf 918828891648401540) (lf 9297978755151535980574) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076626847213796245654) (lf 639588115048153100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 9076861034940148318264) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 10268893319) (lf 112163071557696) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 972858889278324756) (lf 516151) (lf 516151)) (lf 7986798631) (lf 3506557)) (node (node (lf 10773348927599370608644) (lf 137998776008726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128107668906181) (lf 1107976775717404704) (lf 128107668906181) (lf 128107668906181)) (lf 1080995317913796782) (lf 86871619387416))) (node (node (node (lf 1237127) (lf 116560312827956) (lf 1237127) (lf 1237127)) (node (lf 62126769446929) (lf 1130538758749208632) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568621060246) (lf 1107986671322202160) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 9445872513899808129212)) (node (node (lf 711647915559436422) (lf 7527082324569524437036) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107974297) (lf 7969876222341210996748) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490649) (lf 1153051260133146692) (lf 141302345490649) (lf 141302345490649)) (lf 3473729)) (node (node (lf 48932092846103) (lf 698136016963354636) (lf 48932092846103) (lf 48932092846103)) (node (lf 11806208975238511067168) (lf 7305793440084505690132) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16175145191) (lf 95667175669776)) (node (node (lf 100617059360903) (lf 138001863180320) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 1098979471933243424) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107241) (lf 86871619387416))) (node (node (node (lf 13490135173) (lf 131954281152576) (lf 13490135173) (lf 13490135173)) (node (lf 64325255864357) (lf 1044943975603830854) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272217) (lf 1108004263508508720) (lf 15101272217) (lf 15101272217)) (lf 3293443)) (node (node (lf 9731956877) (lf 7379517380278345973806) (lf 9731956877) (lf 9731956877)) (node (lf 1548443) (lf 882783596853854222) (lf 1548443) (lf 1548443)) (node (lf 133056612319460) (lf 1153052359779008582) (lf 133056612319460) (lf 133056612319460)) (lf 3244369)) (node (node (lf 1302683) (lf 1130531059214909452) (lf 1302683) (lf 1302683)) (node (lf 11953940565911115702276) (lf 8707610882799672016918) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 62129722466349) (lf 86871082516496)) (node (node (lf 11611234443) (lf 1130522264732368932) (lf 11611234443) (lf 11611234443)) (node (lf 7584096329) (lf 140750776483872) (lf 7584096329) (lf 7584096329)) (lf 8389566517) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 109961766567966) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1130533259983028262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974708232082422267924) (lf 9002902910864219226148) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 135805928259766)) (node (node (lf 95117487743115) (lf 7527046288075924013086) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796951) (lf 1071986464089030764) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056403) (lf 8781541992974418231352) (lf 2056403) (lf 2056403)) (lf 3260709)) (node (node (lf 954862087250813074) (lf 131953475846196) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953559213) (lf 8781623034677966864398) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 1153056760375722092) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 35736342700049) (lf 1071941932995690510) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259987013) (lf 882795691481792544) (lf 57729259987013) (lf 57729259987013)) (lf 8855504637150434525356) (lf 7527091316375616405520))) (node (node (node (lf 13221601413) (lf 138550008840236) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 130852286480432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352199) (lf 1153030367398641702) (lf 14564352199) (lf 14564352199)) (lf 2056435)) (node (node (lf 25840603750407) (lf 8855337962174994251806) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737953558581) (lf 1153003977374351372) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353237) (lf 8560181070686570725444) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 12282159251) (lf 131954281152576) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 140747420729364) (lf 12953575607) (lf 12953575607)) (lf 15638257863) (lf 3408255)) (node (node (lf 12148056197) (lf 1130522263792844822) (lf 12148056197) (lf 12148056197)) (node (lf 1044953874296258756) (lf 118753161773088) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 131407344877742) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661712) (lf 1130512371275055172) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777753) (lf 1062957271447273520) (lf 1777753) (lf 1777753)) (lf 210014640521278)) (node (node (lf 783713206178758790) (lf 100067101294636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288703129) (lf 9003074034455920082956) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564942040) (lf 1153056757691367492) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178821)) (node (node (lf 10330573015638421454868) (lf 1130493675819008012) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620231151800) (lf 1153029266679037972) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175145161) (lf 109960827043856)) (node (node (lf 15637733541) (lf 138004279394336) (lf 15637733541) (lf 15637733541)) (node (lf 1062970472097464516) (lf 972885277557686304) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507124990184) (lf 7084324427007554584600))) (node (node (node (lf 1646737) (lf 116561655005256) (lf 1646737) (lf 1646737)) (node (lf 101716973740197) (lf 1071965573368102982) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307448473) (lf 1099005860212703280) (lf 119311307448473) (lf 119311307448473)) (lf 3547567)) (node (node (lf 10134659219) (lf 8855301942174068244526) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 1098956382188863502) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 8781695132953935151192) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 18144022421519) (lf 1130537656284774412) (lf 18144022421519) (lf 18144022421519)) (node (lf 117111747289221) (lf 140747555078166) (lf 117111747289221) (lf 117111747289221)) (lf 110016382146554406048989228) (lf 6641602564839673528336)) (node (node (lf 1053937981860438154) (lf 1130533259848810532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1513271052548505616) (lf 1098997064119549984) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 139104664576181) (lf 7822284261949826400280)))) (node (node (node (node (lf 1409392645) (lf 123155906297886) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 1130538757541249062) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530389) (lf 9003056033251550101540) (lf 119311307530389) (lf 119311307530389)) (lf 7986815065)) (node (node (lf 112709673787525) (lf 7822230222052832739358) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 1108015258624950299) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 9076770962947600744504) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211559)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 675621311187435540) (lf 16980091053) (lf 16980091053)) (lf 7449944167) (lf 3449251)) (node (node (lf 87046201075363972919787536) (lf 85222083657748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286981) (lf 1098968476816801824) (lf 5973286981) (lf 5973286981)) (lf 1957999) (lf 109960827043856))) (node (node (node (lf 1105927) (lf 1425454) (lf 1105927) (lf 1105927)) (node (lf 26941189365777) (lf 17181138992) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577667271) (lf 9076861025044543668262) (lf 16577667271) (lf 16577667271)) (lf 1711436585663037500)) (node (node (lf 87420906365067) (lf 9298113863140357341214) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655833) (lf 882782497342226444) (lf 3825655833) (lf 3825655833)) (node (lf 6510338079) (lf 8560262135479863541828) (lf 6510338079) (lf 6510338079)) (lf 3211577)) (node (node (lf 12282159239) (lf 123158724870216) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 7231871355800711905300) (lf 12819292319) (lf 12819292319)) (lf 16040911015) (lf 3539327)) (node (node (lf 1026919682631049348) (lf 1130534358420930582) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 134148203610144) (lf 1679437) (lf 1679437)) (lf 62129856946225) (lf 1245208))) (node (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (node (lf 11289920813158069854226) (lf 1062957274601717828) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5973385241) (lf 1044943972181000240) (lf 5973385241) (lf 5973385241)) (lf 141304224555201)) (node (node (lf 1140973581) (lf 7527172396562072010796) (lf 1140973581) (lf 1140973581)) (node (lf 516157) (lf 7305577264003856629774) (lf 516157) (lf 516157)) (node (lf 876647) (lf 9002983994349209714758) (lf 876647) (lf 876647)) (lf 3342661)) (node (node (lf 12416393367) (lf 828747552983023628) (lf 12416393367) (lf 12416393367)) (node (lf 140750441906360) (lf 1153030366190682132) (lf 140750441906360) (lf 140750441906360)) (lf 15906726091) (lf 123154966773776)) (node (node (lf 1515685) (lf 17181925408) (lf 1515685) (lf 1515685)) (node (lf 8707854107422429315212) (lf 1098986069003108384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691) (lf 7084333434206809341976))) (node (node (node (lf 1006739467) (lf 131955086458956) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 140754334302278) (lf 103916265447573) (lf 103916265447573)) (node (lf 778267) (lf 1108015258624950320) (lf 778267) (lf 778267)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 1153012773601722382) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 9076861052532334362712) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 738675560569667598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276696404100) (lf 9002893895968383074326) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139104127639757) (lf 7527046280379342618640)) (node (node (lf 26941055082509) (lf 140754334023716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1071984262045827104) (lf 1728595) (lf 1728595)) (lf 139104664330421) (lf 8265042148516679974936))))) (node (node (node (node (node (lf 90119) (lf 138548666662936) (lf 90119) (lf 90119)) (node (lf 90671650296583557193433100) (lf 1130511269750145062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728659) (lf 1099008059235991584) (lf 1728659) (lf 1728659)) (lf 1103514964915290292)) (node (node (lf 13624270987) (lf 2064508) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 140754334449752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 8560172056890246201400) (lf 2056413) (lf 2056413)) (lf 3359007)) (node (node (lf 10182981059645284720644) (lf 9298239972726016966702) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362575925) (lf 8560117990604973473806) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 1153051262549065832) (lf 16443580645) (lf 16443580645)) (lf 3211625)) (node (node (lf 8191210140077751713934) (lf 882790748645785614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 179227241013254) (lf 9003056025554968707094) (lf 179227241013254) (lf 179227241013254)) (lf 139104396091597) (lf 95667175669776))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 138001863180336) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 9002839861568947552294) (lf 134704470204565) (lf 134704470204565)) (lf 7852466233)) (node (node (lf 7527046280383705464964) (lf 100066161770526) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010591510958326464662) (lf 1130538762775740532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1153049060304551992) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 10256632915856673923078) (lf 131953610063926) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 532543) (lf 1153003977911222292) (lf 532543) (lf 532543)) (lf 7449927751) (lf 3416479)) (node (node (lf 1315106070263595045) (lf 1062934734143586324) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 13490512069) (lf 891803990382395424) (lf 13490512069) (lf 13490512069)) (lf 132507192090799) (lf 131951059927056))) (node (node (node (lf 4764917767) (lf 109963242962996) (lf 4764917767) (lf 4764917767)) (node (lf 35737416605713) (lf 1130531062167699512) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577519767) (lf 1062950674377408560) (lf 16577519767) (lf 16577519767)) (lf 141304224653533)) (node (node (lf 96217938911371) (lf 95669054717996) (lf 96217938911371) (lf 96217938911371)) (node (lf 11511056563710617616408) (lf 1107962482066194444) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 9003056050843736145988) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 48929945346069) (lf 131955623329876) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806208975238779568176) (lf 7305739396888977145876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7584161865) (lf 83572547584016)) (node (node (lf 1324114369164140550) (lf 10402267168) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 100344827939107644646129676) (lf 972878680487821344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722695729) (lf 6346391613663047041048))) (node (node (node (lf 1187973) (lf 1572928) (lf 1187973) (lf 1187973)) (node (lf 1089971177462849682) (lf 1130538759554515012) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564368585) (lf 1044953867785797680) (lf 14564368585) (lf 14564368585)) (lf 141303352131776)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 1564861) (lf 1153003977508569102) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 9076861042636729712710) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 972878684850667668) (lf 972862741059141644) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953940565911115726917) (lf 1098960780235374614) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 68726792478765) (lf 6715326490739862650896)) (node (node (lf 1400875) (lf 1130511269615927332) (lf 1400875) (lf 1400875)) (node (lf 7584096333) (lf 1062958370958917664) (lf 7584096333) (lf 7584096333)) (lf 2007157) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 98966650126366) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 1044926383417786406) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 1108019656671526944) (lf 64327135043605) (lf 64327135043605)) (lf 974951)) (node (node (lf 9887652990688889487364) (lf 138553498501216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857884217955877012) (lf 1130537662458789992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 7969885253729721565240) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 117110136283269) (lf 9298023803242437673012) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 7969885230639977381902) (lf 8389107765) (lf 8389107765)) (node (lf 15906676933) (lf 9003083094431732973676) (lf 15906676933) (lf 15906676933)) (lf 3162479)) (node (node (lf 35736342749201) (lf 1044920335231418382) (lf 35736342749201) (lf 35736342749201)) (node (lf 1646665) (lf 1153055655092715542) (lf 1646665) (lf 1646665)) (lf 139104127393965) (lf 98965710602256))) (node (node (node (lf 1613957) (lf 1409068) (lf 1613957) (lf 1613957)) (node (lf 855780147877691534) (lf 127553751547952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 8560172046994641551398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693418338057388088)) (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 639588116121894924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 9003083065844430651448) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 12282175639) (lf 7822338327135587500096) (lf 12282175639) (lf 12282175639)) (node (lf 4228243487) (lf 1044916484389994516) (lf 4228243487) (lf 4228243487)) (lf 6912794663) (lf 3539325)) (node (node (lf 12148121765) (lf 1130504671606538262) (lf 12148121765) (lf 12148121765)) (node (lf 14564270277) (lf 101158828245024) (lf 14564270277) (lf 14564270277)) (lf 1080995317913796782) (lf 94568200896536))) (node (node (node (lf 1368199) (lf 123157382692916) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333678124) (lf 140749837656120) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108004269683425430) (lf 891820483057057840) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 9335178535360133824700)) (node (node (lf 783705509597364358) (lf 8855247897879028072492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953526455) (lf 9002902897670079692812) (lf 12953526455) (lf 12953526455)) (node (lf 141302345474265) (lf 9003083072441500418116) (lf 141302345474265) (lf 141302345474265)) (lf 3506497)) (node (node (lf 31338296188949) (lf 1130484879725854732) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806208974138999439392) (lf 8560172037099036901396) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15638257865) (lf 98965710602256)) (node (node (lf 127005875364007) (lf 108862053597216) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629957) (lf 1107986671322202144) (lf 130306960629957) (lf 130306960629957)) (lf 141303419363565) (lf 7822131139562495524888))) (node (node (node (lf 1646725) (lf 138551351017536) (lf 1646725) (lf 1646725)) (node (lf 64325255864341) (lf 1130531063107223622) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564270233) (lf 140751984590896) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 9731948684) (lf 8264961095818015064110) (lf 9731948684) (lf 9731948684)) (node (lf 2056381) (lf 891790796242812942) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 1153055658313941062) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 1269907) (lf 1062934733606715404) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 8781397859094644441110) (lf 117111747322053) (lf 117111747322053)) (lf 68726792233005) (lf 8855148803294062952464)) (node (node (lf 15772000427) (lf 1044925283906158628) (lf 15772000427) (lf 15772000427)) (node (lf 6510157841) (lf 1044953867785797664) (lf 6510157841) (lf 6510157841)) (lf 7852433461) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204363) (lf 112160789856286) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 1071947981182058534) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400518164) (lf 1153030367264423972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986913385)) (node (node (lf 112709673787531) (lf 7822194193255813709854) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 1130534364192292972) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 1153030368606601272) (lf 1728667) (lf 1728667)) (lf 3309861)) (node (node (lf 7822230218758660702340) (lf 8265096207105371308084) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980123837) (lf 9002983963562884136974) (lf 16980123837) (lf 16980123837)) (lf 15369543845) (lf 3252619)) (node (node (lf 53328528744465) (lf 1130534357884059662) (lf 53328528744465) (lf 53328528744465)) (node (lf 5973286983) (lf 891802890870751264) (lf 5973286983) (lf 5973286983)) (lf 9298240007368015970476) (lf 100065222246416))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 138004682096688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352151) (lf 8560262118987189125158) (lf 14564352151) (lf 14564352151)) (lf 2056427)) (node (node (lf 81604190059559036492267526) (lf 112160789856286) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772813337) (lf 738667307118886924) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 8707755023276515573828) (lf 16980353229) (lf 16980353229)) (lf 3359031)) (node (node (lf 100615985488007) (lf 9298113881832055013440) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 7231862348601457147924) (lf 12953575599) (lf 12953575599)) (lf 15638257831) (lf 3441023)) (node (node (lf 15369412773) (lf 1130531059885998102) (lf 15369412773) (lf 15369412773)) (node (lf 15772262603) (lf 127550328537120) (lf 15772262603) (lf 15772262603)) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 112162400469046) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 1130522266879852612) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 1071964470836232240) (lf 6510288981) (lf 6510288981)) (lf 210014103650366)) (node (node (lf 1187857) (lf 7527136367765052981292) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 9076861010750892507148) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 8560262136579375169606) (lf 140752589668572) (lf 140752589668572)) (lf 3195205)) (node (node (lf 84628054252200188107210772) (lf 747682759690207244) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1153027620231151800) (lf 8560181044298291658772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1080992019110461640) (lf 112159850332176)) (node (node (lf 1515687) (lf 129752774836256) (lf 1515687) (lf 1515687)) (node (lf 990904631520952460) (lf 1044942872669356064) (lf 990904631520952460) (lf 990904631520952460)) (lf 140753663541484) (lf 7379472332187444281368))) (node (node (node (lf 1646745) (lf 138551887888456) (lf 1646745) (lf 1646745)) (node (lf 101716973740181) (lf 1130534361642156102) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627771322520) (lf 1108013059601662000) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3383707)) (node (node (lf 14161191059) (lf 109962840309806) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 1107963581577822222) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 9003056061838852423768) (lf 7047258149) (lf 7047258149)) (lf 3408225)) (node (node (lf 86441664234464075638292494) (lf 1130538755796418572) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1026937276964864197) (lf 1153022669743390742) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139104396091627) (lf 6715389541134645952528)) (node (node (lf 1417261) (lf 1130534359360454692) (lf 1417261) (lf 1417261)) (node (lf 1513271053890715664) (lf 1108004263508508704) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 134706483601589) (lf 9298023787849274884120)))) (node (node (node (node (lf 2483134469) (lf 131951999451166) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 140754334040102) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 9076861023945032040484) (lf 121510599237781) (lf 121510599237781)) (lf 7986815033)) (node (node (lf 112711552868493) (lf 8264952079822667284510) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 140754334613612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1153040264211398712) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 17044108140563) (lf 9298023804341949300790) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564735) (lf 7231799298206673846292) (lf 1564735) (lf 1564735)) (lf 7986815079) (lf 3187075)) (node (node (lf 1351717) (lf 137998641790996) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1107975676205760544) (lf 7047028805) (lf 7047028805)) (lf 7584210991) (lf 8265042144118633463824))) (node (node (node (lf 1543626759) (lf 123156980039726) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 17181925424) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564253847) (lf 882806686598234160) (lf 14564253847) (lf 14564253847)) (lf 1711436585662906428)) (node (node (lf 96216999387275) (lf 8855446048566051340318) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953542169) (lf 891789696731185164) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 8707836088069808390212) (lf 778271) (lf 778271)) (lf 3277113)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226783) (lf 7305658332095684329492) (lf 12819226783) (lf 12819226783)) (lf 16577781959) (lf 83572547584016)) (node (node (lf 1368103) (lf 1130537656955863062) (lf 1368103) (lf 1368103)) (node (lf 7315497029) (lf 135247849455648) (lf 7315497029) (lf 7315497029)) (lf 7584211049) (lf 116558433779736))) (node (node (node (lf 13490069639) (lf 131953610063926) (lf 13490069639) (lf 13490069639)) (node (lf 12282405043) (lf 1130533261996294212) (lf 12282405043) (lf 12282405043)) (node (lf 6510288969) (lf 1062958370958917680) (lf 6510288969) (lf 6510288969)) (lf 141303419248833)) (node (node (lf 26940249612303) (lf 109962706092076) (lf 26940249612303) (lf 26940249612303)) (node (lf 499763) (lf 6124994650483552600078) (lf 499763) (lf 499763)) (node (lf 1594336947366314084) (lf 8707908146763358076998) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162439)) (node (node (lf 14563877015) (lf 882790748511567884) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 8560262109091584475156) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 131951059927056)) (node (node (lf 15637880997) (lf 747687708499165220) (lf 15637880997) (lf 15637880997)) (node (lf 1062970472097415308) (lf 1107993268392067104) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662547) (lf 95667712540696))) (node (node (node (lf 9597722763) (lf 138552156323916) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 1130531064315183192) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 140753326932016) (lf 680011) (lf 680011)) (lf 3277077)) (node (node (lf 1220629) (lf 131953073193006) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 972855590743572494) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 9076897081329353392216) (lf 7852564549) (lf 7852564549)) (lf 3539297)) (node (node (lf 855771350710796430) (lf 1130493675953225742) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964839556) (lf 1153029266813255702) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 139104127639725) (lf 94567664025616)) (node (node (lf 59926672416805) (lf 91269867372582) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 1099005860212703264) (lf 1745107) (lf 1745107)) (lf 134705544077493) (lf 8855337958876459368472))))) (node (node (node (node (node (lf 155659) (lf 9298113859841822457880) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 891803996086911014) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 1108015258624950304) (lf 1744981) (lf 1744981)) (lf 1135041811574325428)) (node (node (lf 7453250302387237781643) (lf 131955623329876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1062977065811017832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 8707746009480191049784) (lf 1810587) (lf 1810587)) (lf 3408159)) (node (node (lf 99516071190675) (lf 7084369478396991160372) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362575917) (lf 9002839848374808018958) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 9076870068527682142312) (lf 15638241477) (lf 15638241477)) (lf 3228009)) (node (node (lf 18144022437905) (lf 1130511268139532302) (lf 18144022437905) (lf 18144022437905)) (node (lf 15503794375) (lf 1153049058022850582) (lf 15503794375) (lf 15503794375)) (lf 139104396091565) (lf 8855220860888101011472))) (node (node (node (lf 1155205) (lf 105564659515436) (lf 1155205) (lf 1155205)) (node (lf 131404458746023) (lf 108862053597232) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406084) (lf 9076626837863919976486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7047159865)) (node (node (lf 918828891648401546) (lf 8264961087021922041886) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 140754334679156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 8781713129760258621496) (lf 8389369941) (lf 8389369941)) (lf 3457327)) (node (node (lf 10268893331) (lf 8855446061760190873654) (lf 10268893331) (lf 10268893331)) (node (lf 4228309039) (lf 81367081943060) (lf 4228309039) (lf 4228309039)) (lf 7449927719) (lf 3441021)) (node (node (lf 1315106069726666756) (lf 140754333892628) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 14564270279) (lf 1071947978161569824) (lf 14564270279) (lf 14564270279)) (lf 132507192058031) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 112162266251316) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 1130534360702631992) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621060294) (lf 1071957873766367280) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 9445872513900345131228)) (node (node (lf 96217938911367) (lf 8855220876281263800364) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719541) (lf 7969732107153134878732) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288929) (lf 1153049061109858372) (lf 6510288929) (lf 6510288929)) (lf 3375425)) (node (node (lf 31338296188951) (lf 9298167936022699835476) (lf 31338296188951) (lf 31338296188951)) (node (lf 11806208975238779568160) (lf 8781478922788425629716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13282160193960349040712) (lf 86871082516496)) (node (node (lf 12282355879) (lf 138001057775648) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 1044936275599491104) (lf 130305886871749) (lf 130305886871749)) (lf 7584194609) (lf 7084261376612771282968))) (node (node (node (lf 13490069637) (lf 116561118134336) (lf 13490069637) (lf 13490069637)) (node (lf 1482805) (lf 140754334285892) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 1062968266563715120) (lf 14564368537) (lf 14564368537)) (lf 1157563658807279808)) (node (node (lf 3288473613) (lf 138550008840236) (lf 3288473613) (lf 3288473613)) (node (lf 1548467) (lf 747675606019473422) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1153051260267364422) (lf 1990887) (lf 1990887)) (lf 3178833)) (node (node (lf 253979) (lf 1130522263121756172) (lf 253979) (lf 253979)) (node (lf 11953940561512800755716) (lf 1107967979624333334) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 68727060930637) (lf 7084261372214724771856)) (node (node (lf 3154485291) (lf 891802896575283236) (lf 3154485291) (lf 3154485291)) (node (lf 6510190609) (lf 1071965570347876384) (lf 6510190609) (lf 6510190609)) (lf 8389566565) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204357) (lf 100066161770526) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1130531060959739942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 140753998102560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974903)) (node (node (lf 81000834017446539126980612) (lf 138554572243056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 1130538761970434152) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 8560181064089500958776) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 810731505810817156) (lf 8855355988668131672116) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107757) (lf 1153030365788028942) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 9076870070726705397868) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 53328528793617) (lf 1130531059349127182) (lf 53328528793617) (lf 53328528793617)) (node (lf 4899528773) (lf 1153056754604359702) (lf 4899528773) (lf 4899528773)) (lf 9298240007368016167116) (lf 7822230214356251344912))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 138004279394352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 1153029267886997542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693417238545760312)) (node (node (lf 25840603766799) (lf 9298023791147809767454) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 5534689831825006821388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9076897063737167347768) (lf 16980386013) (lf 16980386013)) (lf 3277107)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (node (lf 516143) (lf 1098959680723746836) (lf 516143) (lf 516143)) (lf 16040927463) (lf 3359103)) (node (node (lf 11611185285) (lf 1130511268676403222) (lf 11611185285) (lf 11611185285)) (node (lf 15638012101) (lf 107756703318048) (lf 15638012101) (lf 15638012101)) (lf 131957436268718) (lf 95667712540696))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 140754334187576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568620961942) (lf 972885277557686320) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 210014640652382)) (node (node (lf 783713206245908618) (lf 9297969755648862617644) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106115288719513) (lf 8707836057283482812428) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564942040) (lf 1153052359644790852) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522881)) (node (node (lf 48930482233365) (lf 85221546655756) (lf 48930482233365) (lf 48930482233365)) (node (lf 141300197744825) (lf 8707745989688981749780) (lf 141300197744825) (lf 141300197744825)) (lf 16175145189) (lf 100065222246416)) (node (node (lf 1035927981531652230) (lf 138001997414432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 140749836845088) (lf 121509793800333) (lf 121509793800333)) (lf 141303419363561) (lf 8855148807692109463576))) (node (node (node (lf 1253521) (lf 112163608428616) (lf 1253521) (lf 1253521)) (node (lf 64324987297813) (lf 1062958374113345606) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622493385) (lf 1062977062656868400) (lf 123709622493385) (lf 123709622493385)) (lf 3416479)) (node (node (lf 1204243) (lf 7379562416274619760686) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 972855590743441422) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 1153056757825585222) (lf 7315726437) (lf 7315726437)) (lf 3424597)) (node (node (lf 1269899) (lf 1130533258238197772) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 1153012774138593302) (lf 112713432342661) (lf 112713432342661)) (lf 110016824881924623630630988) (lf 9297870661063897497616)) (node (node (lf 11745452171) (lf 1130531060825522212) (lf 11745452171) (lf 11745452171)) (node (lf 7583899665) (lf 1062968266563715104) (lf 7583899665) (lf 7583899665)) (lf 68727329169461) (lf 7379562404179991855128)))) (node (node (node (node (lf 80273610948740) (lf 1294366) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 1130534359494672422) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 8707836070477622345764) (lf 119311307530437) (lf 119311307530437)) (lf 7986913369)) (node (node (lf 112711552835723) (lf 6715425577628246376478) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 1099008061853302892) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 8560262128882793775160) (lf 2056395) (lf 2056395)) (lf 3326245)) (node (node (lf 954862087049461892) (lf 9298167918430513791028) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 9003056021156922195982) (lf 12685058221) (lf 12685058221)) (lf 9003074085041038983332) (lf 3375481)) (node (node (lf 53330676293657) (lf 1130493676355878932) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047028807) (lf 972867685371379744) (lf 7047028807) (lf 7047028807)) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 105564793733166) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 138005084799024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14967054535) (lf 8781623047872106397734) (lf 14967054535) (lf 14967054535)) (lf 2072701)) (node (node (lf 9961448974183116652550) (lf 123155906297886) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825655861) (lf 76969035431948) (lf 3825655861) (lf 3825655861)) (node (lf 1135030266232471756) (lf 9002902928456405270596) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3424567)) (node (node (lf 10671546503) (lf 112163608428616) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 7305649324896429572116) (lf 12953575583) (lf 12953575583)) (lf 16577847527) (lf 3473791)) (node (node (lf 99517413499013) (lf 1062934734277804054) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 129749620228128) (lf 13758980235) (lf 13758980235)) (lf 62129856946281) (lf 109961363914776))) (node (node (node (lf 13355901063) (lf 1490998) (lf 13355901063) (lf 13355901063)) (node (lf 3557187603) (lf 1044942876092203076) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332377) (lf 140750642249776) (lf 53332287332377) (lf 53332287332377)) (lf 141304224686305)) (node (node (lf 18143082831885) (lf 105564659515436) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953526425) (lf 5534689832924518449166) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 8707836089169320017990) (lf 140752589668568) (lf 140752589668568)) (lf 3227973)) (node (node (lf 10330573028833030774804) (lf 1130494775330652172) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 140750441922748) (lf 8707754996888236507156) (lf 140750441922748) (lf 140750441922748)) (lf 7449976939) (lf 1179664)) (node (node (lf 15637880999) (lf 138005219033120) (lf 15637880999) (lf 15637880999)) (node (lf 1062962225558880396) (lf 1062957271447273504) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140753663541480) (lf 7527046284777389129752))) (node (node (node (lf 900803498022584452) (lf 1671244) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 134702591025331) (lf 1130537660177088582) (lf 134702591025331) (lf 134702591025331)) (node (lf 761939) (lf 140753058463792) (lf 761939) (lf 761939)) (lf 3195149)) (node (node (lf 12013723795) (lf 8855337970971087274030) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 140747018076174) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 9076843038133824847960) (lf 7852630117) (lf 7852630117)) (lf 3440993)) (node (node (lf 86441664369572614550798358) (lf 1130485979371716622) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 954875284611965060) (lf 7305793441184017317910) (lf 954875284611965060) (lf 954875284611965060)) (lf 132507057873101) (lf 7084324422609508073488)) (node (node (lf 26941055131661) (lf 1130537657895387172) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271053890682896) (lf 140751984590880) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 139104664461525) (lf 109961363914776)))) (node (node (node (node (lf 4630618117) (lf 138549069316126) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 101165472088112) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 972868784883105830) (lf 134704738771141) (lf 134704738771141)) (lf 7986683961)) (node (node (lf 112711552835717) (lf 9297969747952281223198) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1130537662861443182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 8781695115361749106744) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 30238650343447) (lf 8855337975369133785142) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592311) (lf 7305586274501646270484) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 3219847)) (node (node (lf 29140078338053) (lf 1130511268542185492) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745221) (lf 140748494503968) (lf 57730333745221) (lf 57730333745221)) (lf 7449960495) (lf 112159850332176))) (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 1130511270958104632) (lf 35737416622097) (lf 35737416622097)) (node (lf 16577667223) (lf 891813885987192880) (lf 16577667223) (lf 16577667223)) (lf 1711436585126035516)) (node (node (lf 87420906365063) (lf 9298239963929923944478) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543157) (lf 972854491231813644) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 8781623064364780814404) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 828743699055116308) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 6346364587667236257808)) (node (node (lf 1324087980348203014) (lf 1130538756467507222) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5167947789) (lf 17180262432) (lf 5167947789) (lf 5167947789)) (lf 62129856913457) (lf 123155503644696))) (node (node (node (lf 1253511) (lf 138550679928886) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 1071964473856475204) (lf 12148170899) (lf 12148170899)) (node (lf 6510288921) (lf 1071965570347876400) (lf 6510288921) (lf 6510288921)) (lf 141304157569248)) (node (node (lf 2214731791) (lf 8265042159511796252716) (lf 2214731791) (lf 2214731791)) (node (lf 499755) (lf 675618012652552206) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 9003056051943247773766) (lf 1892581) (lf 1892581)) (lf 3211591)) (node (node (lf 12416393365) (lf 1130511268005314572) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 9003056024455457079316) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 138548129792016)) (node (node (lf 1908901) (lf 1130494776941264932) (lf 1908901) (lf 1908901)) (node (lf 6510190665) (lf 140750642249760) (lf 6510190665) (lf 6510190665)) (lf 16443662515) (lf 6715425574329711493144))) (node (node (node (lf 11476770955) (lf 1736788) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 1062968269717995608) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 140753461166128) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 46732801155093) (lf 138550143057966) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056363) (lf 1098956382188994574) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 8781713156148537688168) (lf 7852564517) (lf 7852564517)) (lf 3260771)) (node (node (lf 999886538786652302) (lf 747682759824424974) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 8560181045397803286550) (lf 1630279) (lf 1630279)) (lf 130307900154029) (lf 8855211853688846254096)) (node (node (lf 33538393350157) (lf 137999849750566) (lf 33538393350157) (lf 33538393350157)) (node (lf 16309199059) (lf 1108013059601661984) (lf 16309199059) (lf 16309199059)) (lf 1135041812513980628) (lf 9298059816646293913624))))) (node (node (node (node (node (lf 1161938600137375748) (lf 94568603549726) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739076749) (lf 1130512369261789222) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 140753326932000) (lf 64327403610181) (lf 64327403610181)) (lf 2023543)) (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1130533264412213352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 8781532985775163473976) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 117110136283283) (lf 8855256909476329340980) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389140541) (lf 7969876223440722624526) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 9076897090125446414440) (lf 15638241445) (lf 15638241445)) (lf 3178861)) (node (node (lf 35736342749209) (lf 891797947900542990) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490512007) (lf 8781713111068560949270) (lf 13490512007) (lf 13490512007)) (lf 132507057627309) (lf 7379508356586416799760))) (node (node (node (lf 1220741) (lf 109962706092076) (lf 1220741) (lf 1220741)) (node (lf 131403384938639) (lf 138001997414448) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 7305793449980110340134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693418338862825560)) (node (node (lf 918828891447050372) (lf 8855256897381701435422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 140754334695542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 9003074058645175894072) (lf 8389369933) (lf 8389369933)) (lf 3178801)) (node (node (lf 10671562903) (lf 109964048269376) (lf 10671562903) (lf 10671562903)) (node (lf 4228309023) (lf 882786895388737556) (lf 4228309023) (lf 4228309023)) (lf 7986798663) (lf 3473789)) (node (node (lf 1315106070263537668) (lf 1130494776001740822) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 15638012103) (lf 1098969576328445984) (lf 15638012103) (lf 15638012103)) (lf 131957436268774) (lf 9298113855443775946768))) (node (node (node (lf 1171591) (lf 1474612) (lf 1171591) (lf 1171591)) (node (lf 62125695672337) (lf 1130537659237564472) (lf 62125695672337) (lf 62125695672337)) (node (lf 999917878626533526) (lf 1098979471933243440) (lf 999917878626533526) (lf 999917878626533526)) (lf 9445872513900345000124)) (node (node (lf 6420178585566483398790) (lf 7084360466799689891884) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 972854491231944716) (lf 12416639157) (lf 12416639157)) (node (lf 12986944728738600517664) (lf 9076861041537218084932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408193)) (node (node (lf 48930482233367) (lf 9298239993616737894484) (lf 48930482233367) (lf 48930482233367)) (node (lf 11806208975238779502624) (lf 1153022669609173012) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 132506789404873) (lf 94567664025616)) (node (node (lf 15503581351) (lf 107762541953056) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 1062950674377408544) (lf 112713566560397) (lf 112713566560397)) (lf 7584161841) (lf 7379409281792660979736))) (node (node (node (lf 1253509) (lf 123158187999296) (lf 1253509) (lf 1253509)) (node (lf 31339638464533) (lf 1130522267014070342) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 1071975465952673840) (lf 15101272265) (lf 15101272265)) (lf 3227907)) (node (node (lf 3288604689) (lf 7084369475098456277038) (lf 3288604689) (lf 3288604689)) (node (lf 1548459) (lf 78068547059726) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 9003083073541012045894) (lf 1990891) (lf 1990891)) (lf 3211601)) (node (node (lf 221203) (lf 1044920335097200652) (lf 221203) (lf 221203)) (node (lf 11953940565910847266820) (lf 747680004737122326) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 68727060930605) (lf 7379409277394614468624)) (node (node (lf 11745468587) (lf 1130512369127571492) (lf 11745468587) (lf 11745468587)) (node (lf 7583932433) (lf 1107994367903711264) (lf 7583932433) (lf 7583932433)) (lf 8389566549) (lf 7379517368183718068248)))) (node (node (node (node (lf 1138823) (lf 105563719991326) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 1062940781927301158) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 972867685371478052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 9887797121270329483268) (lf 6715389548831227346974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499191) (lf 140754334580840) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 8707755016679445807160) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 954846693886673028) (lf 9298077846437966217268) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559221) (lf 8560262105793049591822) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 9076897092324469669996) (lf 16443547845) (lf 16443547845)) (lf 3342703)) (node (node (lf 53330676293663) (lf 1062934733740933134) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166964805) (lf 90163174998048) (lf 48933166964805) (lf 48933166964805)) (lf 9298240007368016167084) (lf 9297969740255699828752))) (node (node (node (lf 11074117765) (lf 131952938975276) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 129752774836272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834291348) (lf 7969885243834116915238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2072827)) (node (node (lf 25840603750411) (lf 109961766567966) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515577) (lf 9002677717688710758412) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 7969885260326791331908) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 10671546515) (lf 123158187999296) (lf 10671546515) (lf 10671546515)) (node (lf 516127) (lf 1107966880112705556) (lf 516127) (lf 516127)) (lf 16577798375) (lf 3383707)) (node (node (lf 15369347237) (lf 1130512368188047382) (lf 15369347237) (lf 15369347237)) (node (lf 15638143177) (lf 108856349163552) (lf 15638143177) (lf 15638143177)) (lf 131957436235950) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 138550545711156) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678096) (lf 891820488761327684) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568218308758) (lf 1044942872669356080) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 210014640652350)) (node (node (lf 783713206245908614) (lf 7527091331768779194412) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12953526453) (lf 9003056020057410568204) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095064) (lf 1153055658179723332) (lf 123709958095064) (lf 123709958095064)) (lf 3547567)) (node (node (lf 48932092911641) (lf 738675560435449868) (lf 48932092911641) (lf 48932092911641)) (node (lf 106115624304824) (lf 9002893894868871446548) (lf 106115624304824) (lf 106115624304824)) (lf 15638241481) (lf 105562780467216)) (node (node (lf 1368229) (lf 127553751547936) (lf 1368229) (lf 1368229)) (node (lf 130305886822541) (lf 891820483057057824) (lf 130305886822541) (lf 130305886822541)) (lf 141303419347177) (lf 9297870665461944008728))) (node (node (node (lf 13490135185) (lf 1638472) (lf 13490135185) (lf 13490135185)) (node (lf 93091568025198314593337364) (lf 1130533262130511942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493337) (lf 1071984262045827120) (lf 123709622493337) (lf 123709622493337)) (lf 3449251)) (node (node (lf 1543675923) (lf 105564793733166) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 1071934784021987342) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 8707908156658962727000) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 1302559) (lf 1130534357749841932) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1071939182068629526) (lf 125908377247941) (lf 125908377247941)) (lf 110016824881924623630630956) (lf 6420241635954756255760)) (node (node (lf 15772016811) (lf 1062939682415673380) (lf 15772016811) (lf 15772016811)) (node (lf 7584096273) (lf 1071975465952673824) (lf 7584096273) (lf 7584096273)) (lf 139104664576213) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 116558836432926) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 1130537658029604902) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771155) (lf 8707908128071660404772) (lf 134704738771155) (lf 134704738771155)) (lf 7986913337)) (node (node (lf 95117487743109) (lf 98966650126366) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508503) (lf 1130537662727225452) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 9002983986652628320312) (lf 1663131) (lf 1663131)) (lf 3162407)) (node (node (lf 954862087250813060) (lf 9298239976024551850036) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091061) (lf 9076861011850404134926) (lf 16980091061) (lf 16980091061)) (lf 1892455) (lf 3424633)) (node (node (lf 53330676293649) (lf 1130494775867523092) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745223) (lf 1062939679260966944) (lf 57730333745223) (lf 57730333745223)) (lf 9298240007367613317292) (lf 8855301925681393827856))) (node (node (node (lf 13221798021) (lf 109962840309806) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 138005219033136) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054487) (lf 9076770953051996094502) (lf 14967054487) (lf 14967054487)) (lf 1711436585663037532)) (node (node (lf 9961448981879765196806) (lf 131951999451166) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362543159) (lf 828739301008474124) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 1153030369411907652) (lf 794719) (lf 794719)) (lf 3178809)) (node (node (lf 12282224791) (lf 8855355999663247949896) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 6789149498030877360148) (lf 12819292335) (lf 12819292335)) (lf 16040911047) (lf 3506559)) (node (node (lf 125906229502117) (lf 1130533258909286422) (lf 125906229502117) (lf 125906229502117)) (node (lf 128656552321162) (lf 130849266073632) (lf 128656552321162) (lf 128656552321162)) (lf 7584211053) (lf 112160387203096))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (node (lf 7717953587) (lf 1130531062973005892) (lf 7717953587) (lf 7717953587)) (node (lf 5973385289) (lf 972886377069330480) (lf 5973385289) (lf 5973385289)) (lf 141304224686273)) (node (node (lf 26939175854093) (lf 8855301941074556616748) (lf 26939175854093) (lf 26939175854093)) (node (lf 864792845495992472) (lf 7231790287708884205582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589652184) (lf 8781623065464292442182) (lf 140752589652184) (lf 140752589652184)) (lf 3293509)) (node (node (lf 10268893333) (lf 85221546786828) (lf 10268893333) (lf 10268893333)) (node (lf 140750441922744) (lf 9002902902068126203924) (lf 140750441922744) (lf 140750441922744)) (lf 16040960235) (lf 116557896908816)) (node (node (lf 1908903) (lf 17181138976) (lf 1908903) (lf 1908903)) (node (lf 1062970472097464460) (lf 1071964470836232224) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140753663525096) (lf 6715398552731947221016))) (node (node (node (lf 1138699) (lf 116561923440716) (lf 1138699) (lf 1138699)) (node (lf 103916265447589) (lf 1130538759688732742) (lf 103916265447589) (lf 103916265447589)) (node (lf 778323) (lf 1071986461069115440) (lf 778323) (lf 778323)) (lf 3244301)) (node (node (lf 14161207443) (lf 116559910174766) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 7969741115451901263886) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 8781713147352444665944) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 86441664369572614550798350) (lf 85221680873486) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026932878649892996) (lf 8560172038198548529174) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 132507057873069) (lf 7379472327789397770256)) (node (node (lf 59926672416811) (lf 1130538757407031332) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716473472743178256) (lf 1062977062656868384) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 139104664461493) (lf 7822320290746845429784)))) (node (node (node (node (lf 2483200005) (lf 95669054717996) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 138001057775664) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 140748628820006) (lf 119311307415701) (lf 119311307415701)) (lf 7852597337)) (node (node (lf 774698310208405636) (lf 7084369466302363254814) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802102669479) (lf 1130538762373087342) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 9003056044246666379320) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 10256524826167014998022) (lf 112162400469046) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362592303) (lf 7969669061156398088212) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 3375485)) (node (node (lf 55528894341157) (lf 1130512368053829652) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 91262686642208) (lf 7047159881) (lf 7047159881)) (lf 7449927727) (lf 116557896908816))) (node (node (node (lf 4764852231) (lf 100067638165556) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446959) (lf 1130512370469748792) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577618071) (lf 972878680487821360) (lf 16577618071) (lf 16577618071)) (lf 14020088509751603462204)) (node (node (lf 96216999387271) (lf 7084333445201925619756) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825639449) (lf 1062926485121400844) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 9002983993249698086980) (lf 15101321375) (lf 15101321375)) (lf 3391803)) (node (node (lf 18143619768341) (lf 131955086458956) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953509409) (lf 882786895388868628) (lf 35737953509409) (lf 35737953509409)) (lf 15503777959) (lf 6715299469142098378768)) (node (node (lf 1324114369164197927) (lf 140754333909014) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7315496973) (lf 882806686598234144) (lf 7315496973) (lf 7315496973)) (lf 7584210993) (lf 131951596797976))) (node (node (node (lf 13490135175) (lf 109964048269376) (lf 13490135175) (lf 13490135175)) (node (lf 16308936883) (lf 1130534361507938372) (lf 16308936883) (lf 16308936883)) (node (lf 5973286937) (lf 1098987168514752560) (lf 5973286937) (lf 5973286937)) (lf 141304157569216)) (node (node (lf 3288473615) (lf 8855337969871575646252) (lf 3288473615) (lf 3288473615)) (node (lf 417835) (lf 8707538820807587446798) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1153049061244076102) (lf 1925349) (lf 1925349)) (lf 3293511)) (node (node (lf 14563877013) (lf 891797947766325260) (lf 14563877013) (lf 14563877013)) (node (lf 55531042086981) (lf 1153049057888632852) (lf 55531042086981) (lf 55531042086981)) (lf 9224444023324234301610) (lf 6346391609265000529936)) (node (node (lf 1908921) (lf 90170355744804) (lf 1908921) (lf 1908921)) (node (lf 7583932489) (lf 972886377069330464) (lf 7583932489) (lf 7583932489)) (lf 16577880275) (lf 7084360455804573614104))) (node (node (node (lf 13624254603) (lf 1835104) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 1130534362850115672) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 7305793459875714990136) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 10182981044251920580612) (lf 8855392014166615818286) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2056347) (lf 140747018207246) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 9003074085033454960744) (lf 6778560549) (lf 6778560549)) (lf 3309923)) (node (node (lf 999903581552459926) (lf 1130494775464869902) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468229558448218118) (lf 1153030366324899862) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132507057823949) (lf 6715398548333900709904)) (node (node (lf 59926672416781) (lf 1130504672680280102) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 140753058463776) (lf 14295916691) (lf 14295916691)) (lf 1135041812513980596) (lf 112160387203096))))))
set_option maxRecDepth 524288 in
private def p22039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc02155c2ab1c12370a70fc2150195382670486de9c3b0f3c1bb4e1b879a0f1c24c4dc38a52370a2d5c5c90a5a16aa70ccdfb0b19385e2ec86410bf9385619f82c29c1f00d47074e138a56070a708c52d0b61383e1d483789c1b085c0e04e0b8dbe0704704c6ef0d3d381e24483d09c0b14d46a984e70b51380e21b84330931380669587009bff08640e04dfd8b1e37ee27385fc9bf313ec2038366889b0e8c6d2444b8896121c2264d7f80ae35fa6fbc46507f611226fac40906cd37b6287841d1b590a6614c8dec8557149c1c042a985520bb41554df3804a03a46ea411f807605c408f4df18bfa097c2cb40b3842e07040598def8d3619e638986789bdb147c02081c29bd703bc0a082930386048434e867d8e1a19f2146c05307110a2614682e5051137a62548de7897a133a6f2c12709821122302c3210972366a300c0f1021911b6254846d099d165e30284e10c01164e2cb84df0b25378e256865509a51a8e38886a2926717a42f589329bc3144c0dc4dcd80f6027a58ac5d90bfd2c4e2ec850f0bfd2c162d885d083030ba417184bf03012c0e03d80a3095637346244b01866e0a8a06ec0dd16262c04581861f16092c4e58a86250c422c4a58acb0f0c462c526efc4530f7537762ec8d529bb703c40894dd980f6032a6ebc07b018d375603d80a29ba718bc3304afd81ce2bf26e8c58b0cb903de0b480f709311b3e29e81cc8d830bbc10544d79b2e374226ac4d708fa135235ac73905c21b3c360429d853a1ccc38c86b49ba31ef40c288189b9f13742d442a18c220a8422346498c92065c0c987b29b9b12fc2674dcb9b9606440c587a89b971ecc0c2880e9b9301ec0504c4980f60322555c0dd01c6039c5554c3f987e31226e3c1e90029371668c82d50219370e14a81c299f70ccc1a74cad8a560dfa64cccad0c42187c64c4cad995a189467d4dc18a6e169a64ac6170c2a32526dfc53909d11e9e10b87828f1f0764104478d8f4e1e3c2f3878c8f4f17a42f587a68d571c4c3554dbd8a8a07046ddc5ad0e0136e638d86a69b6f34ac3724db58022004c0644db3946a184c51b4db183ce08aa6d7c40d0e4a1bb638c86ec9b5b0eac6d2c02b06f1177e27486310bbe126236dc6db0701081628485cb0c82163410283cf1b4a163a6d5c2b917951c866b581a886870c7c1a1466d8e4219b437984c68e2f1c94314866f8cde1c5a695c71b0db5202640481890f59176e242849707a5105e024807484eb14b42a94205840a172c28486410b1e163432f827505e2355c68c85fe84eb19042e5865d0996132432f83110a12105c1e98495019e355c6958d4f03ce09d220bc5090792176c2fe85ff082e12641798d188bb718c42ed42058b961424320858f0b1a197c32e8311095636942678205091612340678d571a56353c13ac5ff04ea0c026d4c4f107360d926d3c6770d1d369632f8311019e355c6958d4f03ce17fc13e82088bb7176c24c4da384ce13cc00f81a68d6f1a5c38d86b69553039406f8aa89b4317e43234d9f81e2043a054c1270982060a052c0a5001602a26cdcd9b098d363e0b28327023a05d22fac31f1b1d17be2fa85ef09d13676186856b0c79366e1a386cb8dee1be4365417f82d205fa6ccc7bf030a206a6cbc193031a1ea2324c7bd0322219a1acc4b30c91045e31786470c92176428484e882230444006811686af0d6417183569b2b00d41ba4c738ca631a639686f08d031c643404c4998c6310430e8c72987f312461f861b18d1312631286191891364e2828372984b13cc0d24c21984218646124c378c4a186c61b4d9184b60a926c7c307068d1aee38686ba9b1b00dc00a4d8b83ce0822385c71b0e1526464c9899109313626289803706ed1b5e37786d68d1b1c7434646958a620e22019c0f100660a04089466b8cd61a52042c16d0109361e04180c89b0b14dc29f822c9af706b400a46839af61a0a6c1c599046136062ab85a69aff14fc1c440f581ea04ea6bec0f1027535ee39786f09af312bc2134d778a7e0732216c3fb085919de38986769aeb0c4c1aa467b8e1a19ea6b9c5d90bf935c625583d29adf18bc32446d38e3a1b4a6b6cd230de535ae36b86ef0d2535a61888d489acf1b4c38e87029acb05a40b680c89ac717a4185863a9ac3155c2c74d5f83ce08b26aec52f0aa5356e26e86109787356c30f86211785356e5e2862317d535665e48bf10c4a2fea6abc4e509ce169a6aac4dd09be169a6a9c5350c21228619788a09aa31cb438f4d4f86220d3a6a6c3111a970b541a74d1785a2345a11ac2ad05ea08d21a4c349068935260f3820e86930d243294d478c2e18545e14d45876a12626a1c62f0632162c3254d418c2a184c5f546738ce61acc14e4d3f9a6a0d1269ec1ab062a082269dc0c5030103de07b817e8d5f1c8c3574211813a06d41084d3984b634de0f38315060134d669186c69a67140c2a946cd8a1e0de22d7c68b0b5b1c6c34b40cf8b5a138c2d740cd819a003c06746718ce21b32698c65304421cd4352c7110d4934be2cd8d2d8976194a695c3330cbd34a607880149a4f05a40c04d2587f610a2691c7230e41348602380c89a3f1b1468ec72f0d05346e39b86878df21a1a396c72f0e5934661678d17861e0d3a1a5c31504150d26396872f0d890b661a582d9069134560b284b9064205d2689c3b307a1) (ReplayFast.packedGroup 6 0x1a7433e8e970245047e67c811f0a3e04860908c38823f03fc671804d171203b458b803b000e2b4c0128cf918f207d461c821703821a6434e86d30cfa07f403a813d0d42331c08f815d0d9a3262350c6e91d0107f61c58e7c83eb048467c40ff81fe33e208fcc05023e2d82090c1d31b7503fe7448b8881db001c5698b8919f203b407f8c3903a6075c74640ff8716050c60d80ff19c60e8c1d38cc71a0239fc28f8e8281ff010403d80470a560e0437086a11ce903b667c8b89000e2b4c0a18c1b008e31e40768ca903a6077c61c8d01008213cc225839f0e323a52076c047004a01d409e807b1712189468081d71872010414980ff0d3a19f400a80ed024105262968e4a81ff387c0de40b383ae30e2003cb8919f2001c58b80b301fe050e0ec81dd1d1903fe0a18047010e31e460d820d003607e43bb8399198e00ac03a813d029232a40ef815d1a022d84612845701de1a4433d80fe829304f401581490d9a188c6874149855e306c5b080ef04ce1dc40d082890d22143c33d8379080a04020a3c4ff034a35ac1b34143828631e2059ccf918f202cc0a1c0e1180902ce039838b171231e40598c39028632a40ec81df1836340400d81f909e6147c612868d0e06171c2a24143855e052414982a90e7d02ce043814718f1001e0438b8919f231e403c80d7000e050c0b78073016630e40a3c1d3039e32a460d820d029207e439e40b398f202cc295851f19c60e9c6804143971231e406b8c0502e21d12045c1471809001e63c80d7010e2e2467c80070896013403a8029004e306c1068b6103f2050c39e401983be32a2003cc7901ae02ac0438b8919f2001c5b0802702ba3014654833f02e21d7c3b3876500320c441a782ef041d006663c80d7171230140b8833f0eca022c60d80ab153200640fe81f50d6a345c6f081dd198e0e7468046b586360ccc19887610ec6086c14886b50c9d1d7e260817c8117035c0558087033607e410680198eea39743af400798f2035c03c8b89007603bc00c8e5903b2306c0fc808b0cee001a74bc171180939f61d18e7c9d2b39346864e93873e0e4c6808e919c62338a747c395071a34047078cc69d1b36ec6804e8b809a10ba744c11908a20df42254e819d022d82743c67b0d213a163128d009d07008c27985450e061b4c3468365034a0ee40f98df29d0318940ae8ca89cff171c63c4e7d998e2c5c1ed8c789b77189465446c380460d9c0d384050d850f6e28f8dba87ab0f5424083da9cf714ac02286da9cf314ac02282191a7539de29580450b5a39d670f81c09ce7161c2e84e39844e14e40e6441b9c72356220cc41b0831010e0218380859b0b341a74e7183de13a2737c0f9002939b6271858c816f00ec05b4e6b866a0d52734c425022502de0b880b6823f03bc08f4da9877636a2322c4ad0c8938fe0208e3e86a70ccc1a94c37807a30da6ddce0b0b8e36ea733c4ab07a1399608380f89ab300746ac44fb89f60d9a710ce2103851fe63fc8e450f8d398e015850506ed398624484d29cbf085c05a4d8181be360272ec33502f5392e2e68552927324e472288ae9c9312ac1e986d58912133a356c6ad0da9391625f817c8d9b108c3664e3d876a02124f2c9e513ce126211ac337046938e66b38dee9b7736ec6f74e2b8da60d9a714c51d06fd382e01e8e3c9bdf13c42a24db78a3a171c1bf8da19b6e0fd26c0c03d042e07046f780b69ab30ef46d44d3b9c1632b264ac50b06ed305e2e385c5182d30de656852b042e382a610cd5504e92f0e32d83568e5f12fc69347238a5a360205ac0b51bde0702387c5550e1d1c760ab8e4a854314f415040b3807a02ca302c18f0c091c6628f8e488e2713b471c4711808a38aa102c55704091c3661b8c208dff2f0c6ac46fd808a38a237cc61319291bde3178da082ef05940bb417982ca05e20bac16502e905ce0b281728ddf0cec69d46e9873a3912371c6f90ded19a637786688dbf1bbc36f46bf8e221b8a358c7190d610b8639182e08d671cbc35942598e1a0962356c7130dd119d638e867489b71bfc26d46678dfa136a170c6bf05c109663568258800f199c00346698cd2001a6fec6410a1237f26f4c4611bd1384e0228e12995b011465640a982d202a21acc62f06b135de1998d4e81f305ac07c4d15831e34522afc6330abd191e31786468c8b18bc322417d82d205f20c1c169030505ee0b4817a8c9718bc325405780ae35da6a1c4b31a85396e17a82ef0549084e2d985a6841b083417382129cb303ec0b14e5787460e2272ac53b071139160108e449ca7004c04f4e51874a393e0268e4d8a6e0e2213cc50b04f134e619b8d388d87099408946a18d861a82725c0271b3d392610c85bd1b79391e04180ca8e371c0436dc71b0db51bae39186ea9c8b13c46fa4e4381e61262720c21f038138fe28f8e1c9c2f142470b4e3d8a3e383271dc4f10a3216f42a24e398b86151271bc4210ff611cc32a85969c6b14c41c583888833106424c4deb808237aa719c4af085138c62988e2f809a0e22384c71d0e1138b634b824c8e1f168435086c30e1d383e282841f1c1d1af639786bd05c138ae2958e211c530a4c7094e2782be389601380749c471764308442f8a620e9c1c4442b885611fc2174e219c120e026dcc1c1049e1a5e6dc86969c3b0a4c0e1427980623872139c27904e6)) (q (ReplayFast.packedGroup 6 0x1c0c2e38545072a10ec6714103800e31e436c83af0206051c56980e503ba105c60d820d171207e421d815b0eee338c015838d198d105e08c8c79028e2b4c07281030db20abc0ee81d71836083461c82a903f20a4c3b941478206051c00386d9075e0abc01281d7187207740ad8b8905520a4c3488cc71bda14147078dad1a1e2d84144846f04d605043ee415b82b6105a348c6d903ba306c01184ff0206001c0eb8c390d720abc63c8119052619f415486990d1a1a240d38b61057e057c350873e82071b6463c81dd03ae01b460d8c390d222c5c0748ad3041a30140fc833f0d6e331c1ea8103077a234c15c82bf1192233c38ec3311a311ade36c80071c1e1d82348c0d3000e1b6435c8c79007a085c6c08c05067e05c46dc8b890d2210ec2828ce3198e0b0e1c68c36828f001c36c86b918f2051c58b81d7187200f47068d810d3e1b7c1c18ce3180a10ec0b88b88828f001c36c83af0d7231e40238147004a03a40eb80751c4e30140ee8c39027a056c5b0833f18362e2413382930cfa1adc161414795a6011c00386d9075e31e434a8ce30e3a07740368c1b041a11cc0fc801b080a1d847078e8f028e331a3b0cc0516c2052c3d5471d98f22b4c07280070db20ebc7138b610d2a338c1578799071a331c6f68d0f03ba09ac144878a8e3705c444f46e186ca359c2a246d99a02001c3108d0f1bda331c63c86b90b8e0e6c6f7841b0e022b4c36c83a519c60dfc61c83db162e121e02380e900f639da1bfc39b18f2171c20d8ad31bde1c04695837f007e121a36cc6d918361b840e78c388dc331e400386211a1e37b466386b90736171c20d8ad3004a37bc38085ad07b619f458b8b890db7011c074815b00e91b6635c8c79000e18846878ded198e0e6c2e38def0e061a34688866b1b46008c0d38b6104ca0afc0af8e368d73001c35c8d010a3214746868e5119c51ae600383af03ae30e4295852519c6393c68646b5803607e40d24691800e0ebc63c85bf1a1a052468846898042099c0d3467d8082387233dc43b171119ae00384f109de331c6f68d0e890f2c5c74181cf18350fd612d8337054d07d623e844883430e2429b85d082470c546a4411f81360f52059c1091a4900ee09280f8800f001c0918c1a80330ccc68c4007800e33e463c819b003200ec0748ad3041a006c0fc80b319c60e4c08f83ad1a0213cc2e38c250a3a066634687030a89047e67c800700760064074819b041a31e456981f90166338c1c98c05098a066446e8b8900da047c0a68b611bd21c72059c0470746393434a8c791a1a16fc68085d1073e237a01dc03b17122c5c00c8cf90166131460240b3809202cc01e803f1872338c090c53f1cad02ce00380d30342012467c8c790242340434a8ce3072630dc0594121800e034c67c8c79073e171c1fa86e50b5a382c090403b962e006400380d319f200ec60284c5034207d4680848707263a42243c4c502e2046449c41f5800e034c00c8b17007633e460284c5034205c408c839f1271068663c838b07460eb46718db71a01066608c844a823f3a4c3e94019800e01b400c408b890e133a00cc019171233e40458cc719f20e6400c8b89000e040c0748b17180a05c426280710ff1040e663819b18f22b4c10683d503f20ef43ea4019998e001c0698cf918f2012400c810315a603a458b8c050732131408f8ca9067e053c0d086890d7206640b781fd16c2055c0fa41fd804613fc6fa82670db219ac0d341f58c0235f4132828f0585068601184ff0da61a346fa8367034e2d84202826503fa376a08fccc719f20e6408f81d31871047e63c83db0227077c680410398f2006401184ff19f207e40d286930dae040c6fa836716c210140ab8d9e82070e6467c401980c6001e67c8c79023e338c0918c1b000e005c0158027004a331c5b08ad3071e10240fc8146800f33e408f8ce3072633e4003811f19c6048c0fa8d011836012463c801909d613fc27e8cc71a1e0eb433e86cd00ea075c1bc8b61027a30e4202801f02260684348867b0205044e6028cf903e607e45698c3701ce131458b8b030f3500660fa8d0118361b6c35a8113198e03c40118b611bea1b6433581a704ce006236dc1f51a02306c63c82650db6055c0ac8b610512007c28181a70d161a4c2d686d71a2237d466383ad03ae052461c8d0d008a14ac6ff46db809201d40eb83ad1872331c022852b0046069c36d868a8227044c36e81d7195a30e20fec15702b207f235acc79075a19f43c386a181ce3012089c0490da61a340898cc7075a19f403a81a702ae007c5b0411380460d9c202840916c2055c089467d80920eb403a81df02ae07f6654826716c107d660d8dbb09e60e5c28e8c7903a630e402285c702871c6c2a24123828633e208fc007009233e463c811f002e00ac0148027004a331c60d8b6115a610240fc812303f207f41ce814682470e2c0a3411f800e33e40918b17009231e40fa8c39023e0e2c1d183a7198e3404278851f0b8e151420d870315a61b4c03d86e91a522d820fec6951a0107d6024853f0712074c65483a71d09048e0038cf90156047c1d38d0103fa048208fc04900ea056465480ed1d0903fe01e82170a3e36e2076c0490d29001e63c8b89000e2b4c01280ed162e00ec07f8ce3009a047c68083a703ae01d461c813d03be085c6548293037a) (q (ReplayFast.packedGroup 6 0x35645004da79316085c50549db93b6085c4bc45ab8aae16aa548c06512a6039417882fb04562a424a9c2f105f608ac03289531292037c10b8a9182d605b43c18a4b80c6005250ec217118527861c68a54938f05ac0b6802b002926660fc89e092b305ac0b680290029253e038886e8ceb19d404647d58412164a3cbc33f14951e1617482f1069d1e063c0877d0eea08ec3cb477d846e08fc3be47818ede1e1412287808f13369c046467b808a1c622edc07310dd0a7e14f861080cb01945158ebb0bb600ac1cd8a208bb73aec4ab8497090a00ac51083d3077a01ac436406582d605b4032801487b3138c2ca40658056005c280849705f60ba424280650b92155c014820907b101960158a21004e00a403243d987a61642032c9570bb60ef44ef899905f60ba417882f702da05a403181d703be08b450e8283018e099c4c080d90f11005e75d801700ca00ac5104065802e255c5178ebb00ca080401489de80cb121424b835b07b2005c4ab8a2f07820ba417d820f1051005e75d82e905f6083c24b8485002e25ac01583d914b200a474e867b0faa01943bcc0e50ef11f5653683bd071a236233dc01705d20bec1078ebb005629640148e9d090a125c1ec896b0cf61f544c780d71c9a01943bcc3bd0ef11f560b681690d9a0194064467b802e3aec01489ef005629644b58a910cf61f541cd8a848fab005c75d802913de25ac5488e350cf719ec54283a710dd005e17482fb041e3aec00b81ff00561f544e380e100c61d1a3eac485092e00ac1ec8ec2802f005c24b82e9090a0bdc0158029004e0f644ad8e9d129e3b244b38eb500ce077c3ea895905060afc4644ec9984a1a4c36b8da89d8f1a343544ec589723a7a761c1ff078220a274ecec31d3a25aa761c1f903fe27ba760cec10436085c5094ec1892e1234242849312fa3afe10c89909403280410b89829d7b0c841a24ebb82d605b400a4eb983ba2a1275bc19918493ad61df83bb12b53a760fd894e8def12c418b86f68aff065c74e45758aea15fc2744eb3832a1cea758c12f026a0052757c58309660fec231836b1d42109468985ee9d5b07b41184eab8be217dc2744ea9896e392c63484c69d4f0ce4260813702fd180e27284dd0c053a96260812702f93a8e260812702fd04ce19c813302f53a862a3838507611226247848908913a7e0bb86838d06131a74ec18d101d37c62ac83b682f30cbc0bc42339be20a0a117c23305de08ba74dc1c505513a6619b8e97838a396e72d822c9d2b12f423484ce9d1312b47444e93866608b26b1c4a11ac53a4620180f89d1f0c4c32c835499f70b5467d440f881e1c92696c32f1a5934be1958d2e9d1b0ccc68b4e898cb235ba0bccd1b02f1360e0558d828ff312a43fc4e878a6a16a2742c65706ad36762538d9c9d0312f4269440f8dda103a73fc5810aee13a273ec3230ca10b3619882cc9ceb0b2c1a74e598de239463968e4b896e24e271cc60d0c5133e618c8cf89c6f12ac2674091812e0242710c5330aa5194e2cd86528123024400a4d0f8136162c6874e1d8a160de26ffc4bb12711f4e25286290fa618ea6edcd350c79376624783d69bab094c358c30b0d6133e62568cf89b7712a42378de699f3195467c4da38e3e358a358c26f0d621c9431d4d81835636046cac641041536060d5828495a70c445694d6787f6111a694c1ab0415344616a8bc29a1f1b541eb4d0d82120a1a680c4e109cd33e62c28d6e99c70ae430689390bce116458b4cc78b0e026c1074ca9894a358a63cc27f0b2d237619d88dc98730cbc3288d1b02ed1cc63988c1b9a46358a602c2f504151b06360834e971312942f3863a96c3354431d4b178c522c0e337873295a70ccc1aa4a99866608c249cc3290c1a19423fcc4bd0ff12376060872e919f12a4268489f85aa0d5a3fcc46109a11f4e33787248f3715ac44647878a7638ba3bbc7250cde18b22c6c3b70931139e273858c8ee710842cb47718232181c1534767838a08aa3b2c4ff0d691d8e0278d288ec314ac0e0473f80a238e236cc4c102fd1b360298e4c89f7102c27d428f851e3882361c5b3019d19e628986788d7313fc36146b78982349a2eec5dd04c51a8601681148abb13cc35a41f18aba07c2348c4e709be180a33dc4f30a3216f40cc86b48cf300dc1bc4435886a10c424c40b7816e069a335c41f1b29050e28c85bb0285157e27f8365034a0ee40f98dd4806b00d4366437f89fa1ad20a3c5251bfd044e27f836482070ecc2af410184b60a9a05bce870201001e00381470226338c0268025020632a40b083a500ea077c6808c7903a630e40748b171c161a6c33c821701a6301405b867a8227040c654837f0a3a044a1bfc1031952044c63c866b06fe012c0238c39162e382c2d68701082d0dfe0a38025000e040c654816118f20dfc03a81d301d230e458b8395186d0dfe3358147000e31e41c583ab198e105c1bf8701187216b40228c3703822c5c10a80e91bb1051e0818ca9000e31e456981d903be074c60d8d01187207e400d8c250d16051c1c583a51cf6338a0a3c1031952074c61c8c79028e2e2402081df1a02147c0ec8c1b15a6006c0fc8c250d1616b47068b17008e070410c8d0d0d1a1c0c3358e4d19c6105e2e383950a89051e56981031952001c63c81d903be074c60d8d01187213cc28f86b50d1a) (ReplayFast.packedGroup 6 0xd6264cc58704150e1e09483870895325e4c38aa99a3605d23b8c9870ee205d253ecd2d1b0627aa536c4bb14d928be4c08a2e92030c1c53e834685bf2aa4480429b8356078210ec2df043a0a6a634c32b02ed2a560b5825d1a6d03160628a948fa7179c22c87d29873349c03d8a5c949f12bc5274c059a3e0d1a580ceb102fd2aa605688ba952b030c00a4a9184ba0052542cd3704be13a253ec6c71a46253a06ccaa9156a03645734a7184be0c02536c0ad02ed29a618081eb09d128c618a8a3094bb05fc693804f0195296634681a2949f0dac1e8447186d611c42154a31841609c61388300945f19c41a24a2b8aa217420dbc315036e28960f3820a9443168c2d284e882870e540a140b5807a02d24adc0df12b5284e2568d0e882f147420b43db87360f6a329c32d0ca515f60c2857c891b13f4246477d847a1df2507c1971d65282e25d8c38940b00846fa4a01807a38324c3c4bb130d044e0118112934714d44d14761808a1d8227dc02109f527ee64c86130c36186464b46ef82d21bba1e5c50d0795277e1898e8893230eb47314037806e37824c5c3351d451cae6c48279041117d625d871f0e563474396867102ee34b410d85f4930f0cbc3284983838a2c02266c4ab0999260625d8d1d0e5a05d414b865092fb12dc2634979838e16946af496b8de2131a4b2c2c105b1258e4b2896309310d0e11f834291430ca445049678cae35d24afc4c718d219423b3c3370ecd254e18a8c050509253e1838b8891e7162c1ac43cb805e081c0dc43c5878a0f2c24c4897875a38c23cbc02309fe0d9a364c5091c3115f60c48758891b09b40d342f784ca165a0a1c04502850b0e023896a84eb016400a4017912e005c24684931d760134024844680cb13fc4bc4017802e0134527403980ea05840f04017912e3aec44b80650072005c17482f70096011c13a857d140a261c70582170b8e037c34d82c30d56259c126850b1bda36b413c81f312be107c0dc81d9050d15f601c80650a470e5443742c380b21e6213ac2f100960bec023822b02d228944c0839511e622bc02c80ad0f31019613a8a69145600e400b82fb05e20194025804705861b241158da701be01643c1406580ca09e44a7886e8073148c1d5889700710b0e0258047141630dc4c54039807201c400b816d0f2e081c04f40398f2e0e2c00b82fb091a0bc4249816d00e2027c05081f30afa254c75d80390096011c02482c304563a1c2274979804628024a9c9df1442008c50745238a461e5e03080648a47005c0128071145d09d61d780170a021e5c7108797002e140413a879705f60bc41168523149e011c760897912a6016406a82fb05d21dbc0ee820892a7035417482f103e601640ef895292f3293c004816d12f207cc02c809e92f3005c52780090a4600e413c804700b20b0e161801702da027c10389788587125c24684850926284c52e8a71058626424bccec105f60bc4116878312f2260c4c7868b0b5a051c06f897c9307037c4c1497981be25e24c7c02309fe0692291ca2513f6148c5278a25008a28c4023898f14ab1a7c36f83828f2f1e5c527c06502d605b451cc02500291e5e00b80090f2e0164517c16d013e161c0504797802e035417885cf05d201640ef83510e9e1e5c51c45238a4614ac5094a0f802e05b4050809f077207cc10389df09fe28061b28d6b034927be0c787a88d1313fc34449e18e9603f439d49d3801235924e3c51d09e2105a4dac4f106c9268e2ab85cb0b51263e29281470382087c4c0496b81d201924a7c9e114d1225e004802500c91e9e6e5873a816f13f413680b680b70bec174816d01420294017820a802f005c4b5805b05f60ba410587a713a6253c500898f145e29b4507805b13de0ba417b8169072a0e4c5428a7d1bda383c54a828b134609b444b8171138e01244da4a2f941e005c4b58031009a3aea507c05b090a125c1e8801712d60bec174816d004a082c0534a0180b6005c4b582fb05d2082c07487a7892e12140b680a5013e00c41e8405b802e25ac0b6802f02d600545008a4f141e0bec1788047131e28bc11580df0f4e0bec17880ab042e08ac02d88f2940328040268a6d072a3ae2527c04b140305b40b5801712d600bc00a40179402263c043801688370e6c20d4a0181b2125c242808707ae28040268a6d149e29643aa804d14da016c4378e63072a2a12527c3bd071a1e7402d89349403125c242808707ae271c52c83bd10e902d610f8525016927ae25d8176802f011c00b49c3801203424ccc05101a125de68f83448d93262c1ca898686831b1c1a046a38d461b224adc3951b6d256625d8dff1a36363a4abc55d129b3b1c1264949843238b40a340d5929a01944a4895701aa011c4c0494981c2036c0238948929b01944e1894d01ae011c4bb4765804613fc4cc876492a70d3c3c04779807a397a032c497090a254c4e383d300ca0bec0b582e902da256c07281d7039e082400a806300d61d443bc839b12b21d1a3bcca5513d607e43bc49999ad60d920ccc55d09e606624b3c3950736293a4adc953138e256c0eb896707363aec035886e92b326644ad47978f2e275a4a9c95312b235924edc3a30d99257e24b848d090a124c4af81f913c925660318eba92a70bec4ac8065002e0bc4115895315223b042d589db1b4e157434986d7138e)))) (q (q (ReplayFast.packedGroup 6 0x3ce630d8a809e6f37b430d8aa289df13bc51f8a731c7618843128a5114ea37b453344ef89de29143108a9d138e297c6f6862514fd13be28e85bd1c7615142778f371cf2280a79bce7913fe285c3128ded141134961898d249e6b01146de4f3383f60692763c03d042e36f2562c1fb1589343676382508a1f143c6864dbd8a3e36f2633c3230942319a798c453093a25f2797c5870ba50c7615b831c86d313fc1b44e15828a3852796c0450432051c34bc69704953cae02289489e53011c03a41a9804606a2390c4af08490da639083689dbb004476e4b0181360832193c3351601047608e832702e9349632c86469a1b12a42308d2498e7091474e4c67860e25f44af86f30df6348c3388d830c2e0d1261ac25b0592343238bc7171b050b3618882cc86b30c4c32b83588af3130c33141038af2040a111c3030445307633188f2881f32a42f6840e95570cb44af4471821211c206ccaab01b1256e01f895a891b007c2464b1185f6005c2b082e9041d157e011855e8beb0c7c2fa4afb896e31cc2634af7983a2bdc588821915f5307661a8c6718393c9e186863a820b114c40b403b820a00ea792c50f06f53ba60568ee898d302b46344f23862e192a790c4b71cf93c7e17682e305093c7636582d88147004c00680a281e703cc087486d894221ca2bec3e507d621b21ffc4c30af909761ff825c9e37161476b4f1987d60f743a94f178c22113a2b7c4ed0add37ee33c83d48077100c01d4835906a209411e881e906b090c11c88348b2b14246fd85949e2b140c28382849e2714141bc457d89ae15f426184d70e8915f62be873a9e230c5c755864a92bf12dc4af4f0f8d063af2786c32b02e9399604c801484bb0974732403b84ba00ea1ecc4dd07b13c2e2fd828490bf128424f887a8ea3217c0cb875094d30c545344f09894212744434e6f93de39bc40789ef832a27ba737c1890f650dce285837284670c541194683860a0c1c418427782ba0564737417589721a0c0ba427184ee09c2507c4c3141e19243a74f07887a05fa71ac12708d6111a027c04f00a238d22bfc57f0e9e063c3a2429b85a60a6a5d2c21b042e2e9261ac21b042e30d2633c21f18cd3a7e27284dd0bf934fe22e84530f9534d61838d351b05303e4a783071a7d2b1e5638201181d25de22e8e9e82ef25dc0bb4ee986563b1274fc4530fe1251625c83211d3d2496008800902290fe630383f9089d17be25885ef0c8d245628885fe9227244c4a28914922717a4489426385960b3c131413b808e249403a40c7818e04ea75cc00b1d71368e0ac817e8193002c00480c8818f004c00880c6843b08746d14e0d90ce062c40c4b0189822c02536c32d14d9373e19b8ee89227179c48946398ace18e260fc21f183d11e6183863c843b0c2c396821d08f224e22efc53b0bbd325e16a8e848c7317a431c48eb89ba14340e64235815608d245dc337038a0cbc25d8983192e0a9216fc8eb05be383445d4d619ac2155c6e748f3863223ca782c319060138662a68e189e07004c00880ca928b17ac4a245e18bc2100c1314f01838a0cdc2c0434986460d2277fcbbd1dfb037c57a4efb802600340504a7d9a3a1cb453e4ef986223bb2358c5ed094a03f4358464d8b321932778c3031de139d61988e74843b094c10e4ef7847a2ef277ac1ad013a0832779c0250141352e19a8d4a843b183410e4ef18646088a777c2d71a1d08d608c86070b3208d2776c3331ce909be2f5826e83070ce40c14e53805a394c35045d98bb2180c3084967866a259a72dc337038a0b2c77686870e6e261c69686070b32396a776c2cb065e12ec4f58175015604643b3c76705ea260a111c2bd068907c611181f09dd70b9c1a741c9839208aa774cd1d0e5a1dc417a8a7c9dcf0dbc28a431d863a0d1253ec32f14f93b9628185fe9dc71acc3314ee18666259a76fc04718913b76004810e9db708c4116805118913b6625d832f02e93b5e18b85f90962192a4c0c32f130127ae19789ea9af30dc40858d789dab141c28182889da707741444d21845a08bc0f68d209da31664055822e9d9f118c1fd8ecd86d635e2765c50d0b1d3b260e3822e9d870fec23184af06d61092760c4e30b1d29c63188a70836300b40d84eb98012032a0f8c08103e13ad62ec8d5b0bf93ace20184989d3b0c141a3477189760cbc3b84e898c1a1f4a3b8cd1d0e5a1dc231fc4a70aca18fa0e6c1e100960732743c027021d1ace25985830c9504ee027813a843b0c9439686b3043a1af2101c1e5040534d669a834684430cb42cd82208307130409b81829cc714ec3084e5f8a8e17426dbc047009608aa0dac315036a36da64bc6070232325a554c32f09762aa46964581865e160271ac25b054538b60bf804f1a4d2e7e5cf8ae7043e2eda710c049027538662a484e89c1b18345054df585ea08226f0c02500e914be2978610924b002c06348eb91d624944528d1b8656346a6dbc025041116060f3822b1abe02ac2cc858113d5369e19a8d188b6b319c63185b518c9346e2cd8a6d0b03346c696427b84f608220dbc581036d0a2e17a828a9b070c1c31d4d819ba62762327c1cf045509f60f383170b0a192c13e820a843b08743274d75824e058a6b5c109051135960d5820c9a6f161c1064d1f862e3602687c663179906c60d8828288e317e423843598b06) (q (ReplayFast.packedGroup 6 0x3ce452040c7806607640e781dd1486283451680c714d601142958299049e0a5454682ab0a6a2a2452a8146849f290c31882eb09160bcc241862f05fe0d3c5478661049e354c54684cf0c2e2a2c23085110bf9093e5168a0d05fa0bcc1168a890432093a17fca6b05e60be4152860f05571d8452b843d071e29ea14cc1dd039e28340638a6b03b2290c17982f9054626cc37e82930d3a1aec5168a430c620bac179862f069e274419f8e15123609942f489151515031e0ee8a2d039e2834019838b03b2031c14c8219042e2a24366898c8533283452189b305260be417982a307160bf414c86cd045a093a14cca0d148626cc14982f905e60a8c17e822b049f28b452182eb05e6093a063c0c703ba073c50681d91486110c546829505f20bcc1528a2d05fa0bac474822d049f0d3c4e8833f11cd031e0ee8a2d039e283410c88e9151100ce0ec81cf03ba0aac2d680331486283451680c713660a64535843b049d0a6601981dd0556073c73d8a0c849f07740e781d9006628b436182ab0b5a290c50680c7136618cc17e849505fe122c179848311d208b45448525043206fc12782950bbe2a32127ca8914ae29ec5168483092214342888a871516109420385b90ba223fa063c633008219f414981470a2e06f44d18a8880670aac69585ad03b2073c319899b09de1c0c3698033018e147c14c824f091612444d88381137a111c319849505fe122c241853b0bbe1d842868511135a26dc27a89ba8703122c248860708910a66705851f053226ac4ba8381137a0a5470981bf135e08641d286cd13710e0621c8cad135d0a6628f8633049f010433e82990382051c5228a49042a271a063c1cf00660aac69589a7018e3d040218a06849705fc0664033839e0764155899b09de1c0c36980330a2e147c1258f408067073c0ec82ab133600cc26284fb088634ac2d68147038208543198381049d13ee15585ad028e34ac0ec84fb148a23a46568a3e89f70aac2d681471a56370c54f88e9195a29da262c033039e0aac69580c70702281a063c1cf03b227fc155899b09de1c0c36980c71e79092e0e780290c6618c424184910ec213a450185110366285c27d899702ae03c421d8e68818f18cc24a82ff0916120c29d84390bbe1d84504850d0a22280c50884f5142d00ce2628443098a00040e781d90556266c27787030da618cc06380450066092c10c824f938e29ca125c0450e1a0bac179834f0efe0cfc3ec814f087a299a019c2fd05e608b429a876114a210f4278836714ce10143748df9133e29d40ab8032818f073c0ec870d098a0004155899b09de1c1435587030da600a431982fd05e6281c01f897f018e085411685350ec2280c4da83b90efe0cfc109824f049603840f98df312a9031e0638a0710de00fc4bf80711d4e0332063ca07007e25fc38682eb09160bcc1a7877f067e26a42ed87ed00e2031c3a080e1187225523ecc8ed00e61f62262c1cf03b2131438689931e7926a6024813d029e052c50489971afa26a403a80b91d6126a62318d9e9327011430d8a768eff273402289c08e1b28fc02289fe898b073c0ec84c508761dfc38648e985e6076421d81dd0c6618c4175848b090614dc2d384e90a1a175c1a787eb899e374a3bfc43b0efe26a4524477f88760a543128a80898b0be417981cf03b20a9400082ab133616b431982fd098a08ac3bf87eb1c1608644fe89928fd718cc4bf821b13fa28523bfc1bf11d225fc03880df0efd131617c82f3039e076415282ab133613bc38186d30b5a18cc17e86310fd606fc4ff84c5045a14dc4ed84e9140614346d48a10898b131447447eb839e0764155899b0c6608543f58a1904322a7c4fec5370b611fae0ec843b1351131621d8a090916120c03989c1099e13140a787ea9353186c30c8a40933716b44fe8a1f1c7e26a430d8a370c4a10f451442ab83b2077431786d1055628b450f8621146a144430d8a370c4a28a46f68a231ae613c42028367084200844cd44eb8b7628ca155c7010da207640e781dd09de290c50684eb14d6011415581dd039e076438084ef141a1b442758a6b0a56011469d81dd151a073c5068633042a086454489c78a6a16c23b0c6330c62144c27444f589ea271a275c1dd039e0764319849505fe122c24186c314ae1d8454685df087213ac286851114f62a1c54589c7880e0eec1b1476183ba073c0ec8a430c6618c417982f90c0e0a943b084e90a22185c54549a3842a16c23b0ca0d052a0bf41798537045a2a2410c838511d11b0e5068a430c660bf424a863105fe122c179848305f2144c1d185df09d22a341528537052a08b4544821911d113be319849505fe122c24184ef0d86144c2ef8f368d8718cc36189ff147a147c71d8def148a16cc6e046c38c66125431882ff0916120c36185df09d214dc3b0861b14c51d8671d861b153d1b0e28685110d86147c3108a168d871c4c3108a9689df18cc2778f3f1e821b0c10a89a30ec2280c79e8def0a6a084a3b0c76114a2171c6f747618ec21a7c36f8cac934728fc4e38a3c8d873d044d18a3d0d8637ba7a0c51d0a3e281a4d1c6330e263d0429a85a90b6637bc52d89a314c93d0630d8a63138e29da79fc6330c62144c27485351e6d3cf630d8a189e6f3cdc79dc6250c32292279bcf37148229246f68a478c26291a79bc6211e6e) (ReplayFast.packedGroup 6 0xbfc21084390c26298a0d3c483092a0f440ef8033034e0a7c28a82a3054a170c01986330c620eec1cd8937054217444fa84e90a6a184c4fb42a580660bf4175820b0c6618c44f681fb0776171446c88e1071a17441e084e8854718cc31882a2853f077c0d38483092a0f4401982fd05d6082c17b82a50a36147c1cd83bb11b207ec4fb829f13b90bde2f1803305fa0bac10581df055e122c17989ed03f60eec2e288d911c20e341cc85d10c5a29ac2cc86cd0e2a349c3968d2d11210a961cd85c309ee0a841dd80330c5e1514370870300421b4c4ca836304fe10142cb42a18b8613dc01181fb1d6d069e019862f13e22a1c2e3802309fe0e6c15082a51bde1c0c369868d06ce069c20282f6854b146c28f8007053e2842150ca87006618cc3188515152e0a84151c51709d10a8601989f109fe008c6f787030da61a341b385eb034d0a3e0ff895084d700cc4f981fb1525031e06382a5151d031e1478a8304d6031c14f8a1b054629e41508aa1051e2a0c1cb803313f213cc28942a1854629e41478a830c62122c248842514360a84147826b15051096135839708490a3e1518a79072a0a3a1a8c21911890a3e0638351053e286c01989f909e60a8c53c828f0a6a2a84289c67b14750d46553886f054629e42a083910a262992151c0c711d20d441518a830f0e2a9c2a085139bda144a1a8c86f14ca0a941cd8a8e8557035c4ab42a583be031a151c7870916124422884490f0e2a9c30c80ed151d09ae30c8aa6818f0d4413580c703ae0bcc17c82a5087a0a8a063c26b06a200cc17586310c5e0be4063850305563b92063c0c7154e293430b8aa484d729341a8826b006627e4317826504d2099c5528773134909ae547835104d610e453c851d006627e42798a3b0c5e23b46f68a6500460e440d386930d1a1b5c381836706ca15143898405077216cc3648a9a91db2a3c526862115490d461a88a1b080f35fc318848b09220a842224351950629341a889bf080e29e41c98710880f0bcc17c81bb0546101c245849108910d465418a4d06a2110c5124351949a28ec54181bb05d60bcc1a882fd14f228cc50f8aa1045a08641c988ed067e2762519ca83149a289630e8aa6943f14d41c9828e942f009c024815700e9109629a828e83930fec23084248363083c105807b1af5013e19b81e704b634e454a816d162206c400a804f0391285617a82e70505255e0fc895693ff024c732410d804e0432361c3b907ba1b0c49d49fd93fa0efc1dd8ac893fb2b341de8cba87eb0b241fa477184b61dc24eac30305760d124e3c3070c092716260877e936f02ac4db410186620402329c4b70ca5270657f8c1f18f926f61998d5e9377114c75449b9862233ea4dbcba5173d26d61888e7482030b1408049b18bce3c9a4d7c16102b2112a4d6c66d0c7926ae22e84c6932f0bf44cb41838182060a4d4c18d14d9269e55683bd16350aae155828293470c446a5499f83f613f23bfc0c10efd26761de83bb157d266e1908c72932f00cc10549938fda074c6bb497f80660bf4175820a92eb1b2c1a2497398361bca4aac585144924d616783569237130471a4907865a2bea474c1df151d239e25e84468d6f0cd435b48678c5e197a40cc5b30aa51fb61998db08fd7077c1ab47d986763a8a3dec1f915990da601183688eff0cec693406583f60192145c31503560a2c69e476586460d123b0c3bf17a916460c487be8ae31374271859089b3280426c85708eb30a5410c81be8e8313cc2a2470d8bf230d2382c5090c822c5237ec3bd0ec9007627b801c89fb13f4134833f1a1a068a361c3e312691aee27c8f328d3b12a4267467d89e6105a1b3c02306cd177e2568d248bb7122c24187ea84d709ac54745398c660bf417985a7019e14e4115453d8a7216c2297c9710c2625ca14cc03f1c51007600e8298853f18c429e829e8a272a3c3098aa489af135c1ff87588a1b037c3c144fb94d60e3452b44f5953e184c54e44ef8b7a00f44a444eb8b8e13aa1e5c281079513163098a16889b18cc2d844078c62398a1e0c53714d505e625d8178851f14ac0228631051e184214cc3c106c9093e17582f30c5e0d3c32f40c78c6214ba019c1cf03b200cc1c580c7049e0a643c3840688430e7c1cd8a52880f101c2458491088d101e21c84211bda0e542038a3e88433d0417c82f3054611341c889ad140628f4318862f0c42184453084dd0bfa37ac210899c889b3d0417c82f3054618c43178a3f140e26bc6f5899f0c42184453a84dd055710842fe4299818e00cc0ec82ab0532113426284ef0c3628fa277c39109dd131653b839114c511366f6844d14921884551444d8c36291a203c62114e90aae127848b09221124026824f018e00cc1c581d900520bac24582f3069e05fc262839b09de144c22682ab00ea11bc20342ab80da39bc6f482aa89df298c30d8a3c898b271430d89d4880f15fc7068758870339bc155c7bd1032061c433426b949a186c553424f84d610ec0ec826b0886031c127826b03b2110c79d80c684d7031c01981d9039e09ac1ca82aa84d70e2c01482ff0cf2056c21e841f04d50bfe1ca839b14a109ae1c5802905fa0bac17c851306ee37b414381b9198e0e5417582f9050e0bcc1528a3f144e281c53b899f14ea0a5413585c7120d0a6614c82ab873e299a14cc397049f))) (q (ReplayFast.packedGroup 6 0x23c12785b305fa08c40d385cb01be0e540198a3f13ce29d44cf8a6e84ef0e544e6426d894a103a135c02b06e9094620381a181b61504001803303c105c63c384468277165c589842681c3038409d88c90aca232a09dc56b0ace2432070c90f119a15a448b40db81b6031c179800301c1043616087d281c30bac1a788670c6618c470c40db8006043406d803305f20bac1418a2d14860bcc4e8834f067e210206dc10d006607844f68a43145a0bac179802713a20d3c19f81a102be01b44378a7b01c2036c0fd8a8704f20e6452b40db93a228b419f80e101b604ec0b88a5681b727443ba80db1b9a2632070ca2d006627b417e82eb12d208240fc80e10ee90686013804b00ea068452b8a2d1486274419f82f305d60d3c01989ed05fa1254241825101d225a410483d303f20ef4469425194ae2744521848b05e60be44c6886f1a4e03fc1cc8a7b087210ec54682a713660a5c38d41a1945a290c4e8833f05e60bac1a7803313da0be409d8035050a231c13581fb0341043601989ed1486078402582671342094452b886f05d60bcc1a7810d02be29ec0b8c38f1afe29aa086ca2d13a20cfc01989ed04ce2684013826509160bcc03a826b01d22634693810d01e226cc0a281710f8909ae51689d1067e00cc4f682fd05d625a410481f90c021f440a289b284a300cc4f6826904ce2a2c01a89a0834309e4543400390de077c0018a2d0006077c047839f073628a451184391bda36ca07fc2ff09f5023e5168395144d000e0ef80c70c6618bc07f813b005606842858279192a163c1dc85b30b9621bc0e984950916120c248800312d2084c1cf8963087237b429740038066125424584830922094400189ed073e0e544f4826b13c9000e00d81f9011e283407282191292093400186750d51023e0fc801b0aba1a3c33b80e5011d0946544839f072a29fc53984391bda13d2109c969072a25820d0c86f03be0bf417981a10096013402382a3045601640d382170a19069e109898c8343031c0ef80ff04a200ac09d803305fa0bcc0d081d3051e00e4151827704da2a1c0fd84f9034e08ac50e898c84db031c0ef80ff027609440d081d3051e00ac0198039054609dc17e82f309e6069c1158213042e207c0fd839514dd084e1ca8988834f034c6f6802b0c66125424180e907ae069c1bb837509ba107c136868f0d56113410a8213049909b635a81a312e209b44a5427785fa0bcc31785d1045a197c19e82a5053e13ac0748276854b2a1c5358a8903f6171479642a3941a0e54503428f834218c424584830c5e124426785db059619742e88d5308890686128813b05fa0bcc0e9828f150e28340fd85c503421b342e88a89045a0d420d0ca870b8a07ec50682fd05e62634115821703422312147c1d3051e0e7c50484391bda131450c428f83a600ac09d82fd05e60a3c1158e4d053f174427588fb092a122c2418491042e3afa147c2fd05e61b342e8822d051e13ac13b428f89160bcc07482a284ef125424183d7034e2384462821915260efc4b74251827600cc24a848b090612444f6827713ca09441cf89e904d710e46f689f70c2627d2128c491092a00cc245848313da09dc4f289f109da305c17e82f303a62774763897b0d9a09442e8826b045a086447a427780660e544f884ed082e1c04695829912f6011c12881a701d201ec0e98e7713b90946023803313e21254241827707ae25441df88d8834f00cc0d3828f13e1069e0fd81f912d904ee01982fd05d6082413c899681ff077c07f8a5702760bf41758033041207cc4f684ff0046074c50681a50d161a4c2d686d704a229ac0d3816102ba29ec4d0839914090946695838d1959069e012804d00ea03a44c6886f14020e642948a7b08722a3209dc1df01fe295c01989ed034e031c24a848b05e6120c317886f071a0e645358a7b02c2094414f82a5087605fc09d80e912d20f4c0fc83bd10510a96544898d043620e214fc5cb1ac1094617e82f3054a08c42e58251053d0a9617e82f30d9a08b429f828c853f00cc17e849505d6120c317829e81ff069c0ef80c7028603fa14fc3d30fa90946128853904ef009417c849101d201ec13b807484a3011c29c4143873621ba07fc5c70066278c0a181f303f225740e98a030066278c279802501fe3b1c4c280e91b9903fe0128a03006618bc17f8421009a10e401c8a6301a603a44c280ff067a374c3098a610712118474f414385fa0bac01982510412278c27985c7004a0a7c52f81d31406050c528804d054a00e4210886e854b034c07484ef13090a7e2e580cf03a60a7a151c0751b46375a14fca030066278c27982fd05e6085411586cd14a20bfc79a42518b8e18cc17e82f304a20bfc4e480e7053e14dc2e586cd0b52074c115429f9afe297c01989e305fa0bcc501822d043213bc3b78957130a03a44ae425185fa0bcc46f85cb03a6297c501822d043223020d3c1df018e00cc17e849505d6120c10583d1034e278c52b8a5b0b8e13e40fd825111b20efc4ae81d30545094612884dd14ae38bc17f425194ae00cc4f18a5b03f613e42e386310c5e0a94210829f14c227242fe85ff01ce09940d1868f0d56094419e84611ba50a9652b803313c6296c0fd84f90b8e120c24a83d105fa0bac10586330c62236446f83bf0ba225746df82a39be6280c7638984853f) (q (ReplayFast.packedGroup 6 0x10140f9859480a30104028404384c23a42020cbbb00822f9c05b8bfd0a3e007c5ed84f1082e171c380841b03fa2b0a020cbbb008601045794043803e2f6c05b83db17f901060208b9b0086001c5dd80b717fa147c00f8bdb09e21b3460487190b7a38ec00087010dc216b41dc814708362b0a021c041173600a405b8bfd0a3e007c5ed84f10086151438187010da616b400e8ac303b22eec5e58e0b1c7e2bcc5b280e9005a056c59786e917e5010e05b8bfd0b862eea01ac01f17b60d9450283bb077a2cbc00383cb1585007e00f8bfd011a007c5fe81dd00f1007e0638b9b006a0e2c0778be70a3a007c09087011a56010c14c8b6515e600b45dd8199158504860638b9b01de2f9c33e8bba818f00d400f80c71816108c14080730221031e01a83ab018d03be44b83a3006a2ff203cc041173500d600f80351816188400f8035181601e45cd8679083e031a03ccbcb03a601e2063c61f17e501e60208ba8803f007c5dd40519afe2ea200fc0b717fa01446f68c0b003e2e6c0ec853c80a302dc00f8b9b03b205645fe4039981a0814605401f80722bcc05b8b2f003e00145d48bfd00f21a3438180510cfa2f9a028c051024101e62ae8c250d762b0c0f98007079e37ca01cc0b717fa031c5cd84f300720e8c5f382991c02105a01cc0c7173600145d480b717fa2cbc00f8079000e170c35d868d0e0602dc5fe81d3179603bc28e8741072e00e203cc0c7173602dc5fe84f30a1609e456180d700f207e40d283b900560dda0cdc6bb03f62532077cd7f17cd031e0e780ab016e2ff45d482171c161a7c36f80ef016e2ff40638537045e07645e5819b087614e20cdcbcb175202dc5fe8b2f16ca0aa40a082930c421f5c6058ded02c505662978bf281df0a645f340b7816e07745cd40b7808202360eb8ba8808300145dd403997e637b43108c0a800b00145f3808d17b6225c5fe85c7016e2bcc4ed8c09043200e406980e912ae2b0a01cc08d17b600145f380b715e6276c604889717fa00ac1d1804d033606ec01c8041073e2fca05bc00517ce02345ed889717fa171c1d182171c160aac06f869b15861aac13c824d03f6001a046c08d15e600145f380b718121b341c583a70dfa2ff4561851f0b8e3a0a05bc08d15e600145f385250b7e02dc37e8ac3004a03a47418bfd074e056205bc00517ce01341c5839b0d2a2ff2046c00517ce01341ed842f17f900160e08005071a2f6a002c1c1071609a429580450056264428283790772101407780d307262fcc6f68e0f18162cbc00f848d0d161a3c2d686771402070c57980e9158607e40468005016e077c6d540ef84d214140e0838b00560de4202839317e6056c0ef8ded1c1e2d945e58c0b165e007c0778141016d09a60e0839517f907f62d684871c162bca0e0c52b186e2bcc0e08bfd09e6105c0cc8701090e2b0a0e0cc3715e607045618025090e03a434586d10abe2f6c1d68279000e077c27c86bb03f62f2c00f81a3165e09a401a8c0a838339e4604852b008a066c04386fd03f22f6c1d681fd06fe1a2c2d681c1042a16ac10688df0b9a30321bfc01b0a5a1aec1bf80071816172469941fd8a5606645fe852d0dfa2f6c28288188333171c0cc41599c6207f4024815b00ea2fcc0ef815702b22f2a0fecbe703be2d943888bca82b307f45974041809a066c0dd889707462ff403a84f30e3207840ac804116c9051e0e7820717762ea46f9814715e514f63108bca8a7318945f9452f8c4a2f2a28ac2bf0bd21ddc28a40b388ca02ca294c31106a5072625481c889ff0c5c3864299872a0a620d4c4ff035103fe1e480fe8a37063c4a24515861218e2138c50111d500ce01982708a2725d4263450d813634da27ec62f1e09125624a8ebc89f727ac10d8d2c834b006c3c481a489db26dc27644f581d20822277c31912a913b65728aef04322b9a13fc27f05ad0ab619b82ac89d711a46ba416182b2058422444c59ca21b1217ec2c705f912563628d1d0e5a1082245c46709a90d8e1a88abf040308041b18ab28907094c358444d8942360a212c45d1d5110864f58ed11a59103e2298212880f348c6b143d3897211741e8c4a1098d0f0622a8212877f117463343678b32270410d821915f10d0608c8ed885c30b841a0436383f62ad213bc27705b10d461008b9703f22ed2100c20103fe2e3a059c5f901650d1e3cc82ff87d60fa43d142fd838a364217cc80107de1d0a17bc80107c61ffa152c3ef116d0a8e06282308143003c00480a0853f0cd47474297864208f46028c68820707bc081428f8ad60942125c33b04950a162818d7284ef1b2c2634251860e376c1a3424f896e12743368ca8849712fc397876302fd01a6191895e80bf01a402f8014805b01ec0168762822f14d46b78557022d051e01e81468427127426341a78956134a0d0c5210eb103fe2ac807f076d036e1ca8da10531031e0268e56811f128425b89ac80070684001886e8097009436d4003834e031c00180db04a215046bf80ff1bda023c12785b300660bac179834f04ee374c025824b01a603a41098395147e279c53a81f909f9092e015848b05e6056c125404b8056012c14285d11c3a09e423780eb00e90a16319853c834f031c001825101b621bc2a08d7f01fe093c3198631034e089c2e8850b038e13a20d3cd7f04ee0bcc2a080ff1bda) (ReplayFast.packedGroup 6 0x3c6c330436988ba1d0a14ccf1b06d1013e027875484230ce42a540a9824e07d42448587070e0f5c14c803b062a02a429e82ef04210a6604a80ca809f123404684c3009e0a6478d866d0b0e36041b786610a732ef44eb81b70ba6168c2d280df150a08a457a436f809e0a643368123011a123426180cd1e36198477f41fd8bf60dba091c4c3011a12346c08587095e3c6c1fd81690982048c24c83b514ba0c6c26086291d6209740be801500a607f4231853886d3130c3304299809e12342a2829907720fec202848d04ca02340f984c30cca0bfc761836b17ba0da42318ecd05022e7233ece4b124119d6229888684fb0adc42e404f891a0c5404684c30cea1bc43798d1d1a4619b433e8d8110fa2054334849d129e26a44418839096623cc331827d1d52013c42a467d8cda19d437d86710de6348c246808d02d219f4091887d1072253c11e888305b218bc6a185f70be20abc16082b70f722154093825b0672152c153467d8cda19d43798d23098621f44a78c1d110519ee75388548cef12cc7884675811a3cc443e466d87ca21d2334c45310f9193622d8872891b12343aa463b8646144a246c8630c7602341f783e5108e220443a8ef10d8e1234691887d1ac63abc441448d88a61274246463b8c4a1d5231cc49d10c918b605688ee8c530dc404e83d48c4b0fac4374279824e130413c8de485ff0bfc1f7893a818f044459483eb018d18860158c948c3f05ac759461585ae051c687453d8a7a025400a45db93c21d5a2d5c083076d051e2ed81470b55176e0a385da827304e409880148bb70b0415e87dc8b571f9415f89048b5324cc48585e71211157e19186f1145e1bea0fac47f03e915762398bf48a7b14f400a4559864627522abc401089d152e12d860f14d115161f783e5127d14fe1c2854b0761056607e81588a7314e425083eb12790dbe1b787208a7b371c71e453987f613040fe844f08a2181c4af452f8026100c2c6448382560fd2094c129090514a6229892c8a3f16146a4451d88ba377a28cc1ab09dd13ee1778e2d1b8d0316260833b1a4e05fc09780c489b70f94494408d811a1d5224ac1210e990236046849489a304ac0804495831a2052241c12500290d0e725860d056a2c5a192c2b309050236046833b1d461d540c987b8811b3a9c260808d13160c4419a817f1a320d3c08c82af0686064c3d687b1064a1eba1a1c7490e9a1d2c192c253064a0a76306829d1c9502360468a0f00e60fac3a8408d941e3a940558ea305de0b8c75387490e9e1d3415b860d1c9612dc39987390cde19c4046875b0686114423584650c521d443ab8f190bc6179c359875c8687392c399866f0c1a1d3c15b8a0f06860b4c3a581210eba16140ec820a8687283c26180730ea2116c64d86291e3219842f186b2811b166c11f808d06850ab650a8d950511095612d81cb0559059e0b3825503791236365897c833f1174576419d833a067c243c66909b50b7618684b7081d023616e808c88ef06ac1a542a38a5207544de4123867605a42c3831503ce06dc0918a7112fe02745108a95054511d632f84d288df11744b5442f9b9e1bc2211c45d09420e8a20fcd511c95106e1608512881f2e246b6840e87a31b14378871f068a0f44311844c882f178c719441384b60b1c45d441186620b143b843db862617ba1e5c37f1a4d0f0630a863a805b0cd4260802d0d6d0e9e03d804714710e8e4b984c6805b00b40bf437f817a02e400a4133817a04ca150c0fd05410b8616582a8855712b432c84d0854317ac0f242998bf2350a146cea5024e37dc1fd8279888e14ec146426d8bce36ba134cd1309d1098616083071d7909461608c0e84430924253856504a1081e68e86870d8a1cdc75e861d1cf90816255801e83fb13046b341e5882211d420941c38bc63c9a0e0c45d0fdd06f619181e5060a0b820d2c337038a08b424a82f5055e22ea0cccd1d0e5a13ea0acc455195209b439484770dc60f020a3c2b705720ad43ef4035895a192a017c02f0069048625087311c95047619b82cb1d2d044e19889831d36071417a86070c9a08b2077c323060e319c25083450c3a188c5b08f20818f210c3da80fd10e102de10b803d0379028e0c4811c811b0cb4698407988de1a72032c611000101063068d04807307941104035933a2ae2017c99d0ec1008e2ea85570bad007e2338de6803b00a40f04001816e2ff400f8bdb07360002002c02f1b91000600080071776008c5d48005173600a405b8bfd0a3e007c5ed85c708360f6c5618af301d2081c6e64001816e2ff40118ba90a3e2eec00f8bdb09e2170c2a28ec70e062bcc3698047003a2b0c074807b1b52000470f8dbc80472eec00f8bdb0046001c1dd806500f1008e05b8bfd0082008c28e8be7074a2fcc28c8c09016e2ff430f803880472eec05b8bfd0b8e008c020801f17b602dc5fe84f10a8a1b8438083b91a560eec20d8007158600d41d28be705322bcc7418df3040e2e6a01ac01f17b602dc5fe802309e2151420d8ac30dc21c0c369868d077201045f9861f140a302c5978035173601cc4c781f3004a1ae403880a28047007c5ed802300f3073c5cd40518c821b22020c041175201445f38bbb016e2ff428e801f17b6073c5cd82a1000e074c5e586211816303432080790e0619f203cc6d30d1a044c3cb898f0772))))) (q (q (q (ReplayFast.packedGroup 6 0x45c43a41b58f4a06d41868369011d0f76002877a822f20e408b82a711060e1425b849f098e1bc439683dd1d4e392c42a43dd893e12dc26386f31a461bc43968e4b1ac60f74406871d10150f7655586071e1a046442a8101108d0f6e0448806870b11743dc436788ba1f32196c45d0f910bde40e8d9d100d0a86031837e8333116c22e87c6822f045c0cc83dd08ba1fd20ccc2a70542045c1ee883712ce195c24f84c3096e0cb42638afb0de216642e985d50ae6066423983db0a660d9c0558ec5102106666358199115d0a863618117854e147c150865706260bdc25884631ade15cc1ed83850a8e17542cc811708960464554881485ef0a9c24f851f0542195c28e8839065a2bec2cc85510ba90a861f1849f054e0bdc47d88b712b2117425b832d1d8a05d405880af12462aac2638afb0436046408d86070c161824379859d02021bac48882a11286118c5d8451f87c6127c4b382f708ba3a9c28ccea9124513f63fd80a31161136e22e845b08a61fda1a3cf0717e90a8e26d8794853b0ca414e42438b9e0a8a0d8c24301a606c217fc2ff068d00e611d803887a706241e944fb832a1562279c3190a3d0bf619b82fc896b0b3c2cb40339aee079c1998b11062200ca259c97f14610a5e0c582968837128420d4479894211e2153c2a710e9098624f845d0972131c37d867104c2220a23cc3070a250a9e43182a713de20e43dc8863054e0c8c24f881508ba0b0423c8ec512fa086c78e435f86be0efa20dc307077f117420d42a790ea218c25982a710c61ee41df8882854f218c15384b3832a1ee2153c7b910c60c8c24f848708ba25f437d867113aa25f437d86711d52259441c884710aa08dc09b82a71055121e1f18880883f107c6ce447988ba2bea1b0c56508f10d7e18288c285430a841b0835f090d124615f80fd02a90a9e2c2825b08ee06ac16382ef03d6254c153860f1d550ede0f481eb076d123618f82371d391226048820e88fb18343f243558f46166c3c14243848623c412388be8487090411c88d6839f166c49841b58f3a15ac3bd41b184921df412188c482b31e943a181590f1500160028754827714c4222409d9d3e173c0e6408d93f633ca030c02b06f5016e0888b2c8077166c483400580760014569803b000a0c441aa8335011a2ef40668efc809f371c10440318a560e0a016ce4b0fd1001601d80611372001401d8061098603546b4809d03ce0c441058333018a00b46db8c48805b073c3f640058076018477c808d0276018401d805b0666001468c8ee109820ccc0bf812f0d6e030c06286ef03ce0c44261804f036206b44bc85771cfe362c1db8631005a00c424c8301096a177421584630af9001601d86b701860314260833303ce130c32e862f09fa001423581b50bc100160f38311000911ae321857b0b1903562c38dd080b7005c06a856100b50dbe2f588b8806700cc104433188fa381a18dc4e11ab50a4e27084dd1e2d018603086250422023401d8311069e01cc2a88e8506360a4c2c38e730b320cc42318a4f06d614fc1d985b086633c2428e8afa85270d3c19a8331027502de10b82930d2e02da156c60f055104c62ff84e50399037e1fd813101be01d2098c02b004e109a06fc049009a359a063c4a10c9902860d582ac808704c402140618076037c063806108c60d3416a846b0076195c231845105960b5404686b703be0284739859907d621b44508afa81bf031c030846305fd0186063803b069a0c4404682110cae037c16a84c308e615441888451059e0b2c35b806100d6076409d85871ce614f410581111e12166417a8e9102322aa457d8329114504ee1f287ff1166256448f40df9d72033478184c11c5a30e46e3878e818f031c1fd803b04220d3416782cb05aa037c2a8836f019a0364012866d0b0e39cc7618ecd149e3774300848881bf031c01d8211069a0b5423583fb0cae0d3416782d50142161c2578ef500ea0044024804d1b8a112c09d8428818f00ec1088657069a00ec16782cb05aa0234063836f019a147406f8bb0818f031c22e83eb0ffa1f8409087e688d73ae406684c11c5a01d206fc0df15d90dbe18884c10d6e05fc097806b03b213ec758807b041100166b4800504150c9e0158f2485330cd4260816902fe0c9c0418e0284230fbc440412389ba39b2054c493009d015e02b86cf0895028606c80a11bc1008e2ea80230b61013e24885e1060100ee027874f042200ec027848d011a18b42c389d9024614e405441238c5a0844091804f0e9e084401d804f091a0234261862d0b0e0a640548d810a710a6601d862d11e63c24027808d1d4e24642948ea88423013c3a7804f0a8902a606684f315e900ee01d8579091a130c02fc5190cc100ee24684c30af20dbc02787950af2130c33085851ba60a64027848d011a18b42598d430be217dc314846b007614a42a5403b88d600ec0b480a90422388c29d891b00be123c04a83d68c53013c314462d809e136a314c3eb124d0a6624685790532013c3ca804f011a25dc49688ef093a12dc75484c712321bc47538d1d135222aa2a5c0cd09e62bb2059c4b1016515161f7893089e718b445543a98b6609940f981ab0aa209345ce8bff0d5213cc52c41a997ba1a340d441a384ca07cc0d58b9d0346263c2798bdd07522ffa1f8c1091d9d0e1e1c583f086df) (ReplayFast.packedGroup 6 0x12e41ed88830cd2128469a83fb0212105c1ee44d7847e135c441450d8a1a220229fc49d1109143641c853f0a8a017c059850d10f914fe41c853f0a8b19a405983848a7f143443e832d0a3f0fa4437450d893a00ea279c19710290a96152876889df0c1414b436b86b2017a134c81f048a20f20fec4af06d60fec7618ea103fa17cc2ba826889af12844e344d3893a23da0cbc197108d131675c8f2889231ebc0c9874a891306cc78544838fe61fc44d887d0832f065c2414487857238e2241cda710c511c649c885488df194c4404197832e211a16cc09b0b0e37ec286419790720b640cb43dd890e21d2150c33d05820a8216cc06d00be0f7419e84c305b2198c37b88f308dd0b6602f847105b20f72238c05f07ba160c76b846f8f7212dc18fc41b032a0c7c23783be87bb1ee40ca83dc883f161c7978cc70bae07ac70843dd896e0c7c1ed41d5846e075216cc58501363592101c305046e080a0cbc839108e065c3aa4261863e098411b874684c312dc6cd8261060a1cf20cbc0050cda0f7416c841f083608f40cb831f0cd212dc6cd846f860a20aa20fc3170bf211c435982fe880f00946e642d987ba017c19e84c307ca08f40cb841b080e1bec338848d05b20b043d5441b893a21f2203c1970a3a25f21f2c3170bf23b8c37b43dd87ba1d521f1c4a101dd0f7619e84c30cc2065c77b43db8f72106c44143d18016270a0f4c319198e07a404d858b1a920f06075805901a10ea60f48eb086f701640484369871a21ba1b3c6b30be217dc2c18a21020617442a4867686a3156c6df417b8c3e27fa01bc087006e0d42099c33902660d9c0bd4037806e0f521b3c12d13fe03aa1b0c23b176d0d161898e7485b70b6c339432d8bf23b0a184c607090509e613c8ea4859301b43dc425b8592096c0958982843b0ad410e4181895a196426941358e5e060472282ef026a04bc24442f786e6364c2eb428f894e0a3a158c2b10f610ade0008d4117e218645fd42a38b7e2fe2150c7e9056e1fba147c237063e0a3a13bcdcf0f9109be42280fd10ed098622e82c104ed096622e83a2844b0fbc42d41b183621e020eac23f105d074e17a82e7050d06d612c866681df0c1c19184b718ce03bc1e886c70e5a348c1e08f208353131418e4117880e1bca02fc87500be045c1b4405f80be045c0e98305093e06540d4405f822e017c0c9875480bf045c02f81d307ca0014151851f0369074e1f283dc836f0ae4184825301fa09ba089c2cb0225045e02f84c10efe045a0d4c4b706460efa02fc05f0f71068e2d28ec880bf017c1ff81a3035212440db41a980be00140d181a903a6029440d83db156a091c40341d38352068c02f83e30ed5068e02f84c309ae068c02f8005022e1bcc69181a90aee3b8417b41a98986017c00284d7022e074c2a381a883a71bc4261805f09ae045c1998a7d05ce0d3c68e872d03a610820d1c49f08ba25f205fc0bb017e005202fc05f054239bc0d1855903aa06dc37d86711036203c2b982d9048a201a0eace6f097214fc25c86f10df6107c68e86711b1e21444cd882283470a8402f8117044a07540f984c31cde034c10a86630c2a2ef419682610dee34fc5fa847303461a3c35583e304990cb673786f3036f12dc24f81b684c3127c691854b101e0d8440d41d58972130c7378663092207542378bcc83ab1bc468e872d1b1e2ef42108d2d03aa2ffc2de885a844b045c1508e6f1e0220520dbc3e306ce131a02fc2a100be15dc02f8559054239bc0d4c45d12b2214416083a880bf045c26182a11cde034c02f82a11cde15640d4849f096e0cb437886fb0e5a19c42a284fb101d06a608b82a11cde15640d4822509e6025c2c284b9093e09840db8f1b06f60d14237851d098d11be3788981058221421a2cbc707762efa130c1170b0a13bc31a84b903e616cc069849f042a051c5e38bab049a1aa4384846f03e616cc68e872d084234b40e885550ade2f12112c1170986198413082250de1098625c849f098e09840e0422583ce34743968a7d084208940eb85d48353045c2ac82a105ae0abc2618e6f01a6017c1a282af08ba0ea202fc05f03510ea625c849f0146131c37d867110a21d94182882283532ef413285b3042a07cc0f381ab062a0ea41268477173a1cac0d486a88ab3156440a4577868a15ce160880e868b39bc22e84b7093e131c37d8671101e0c8c1a2856b860a201a2acc2a11cde117408b84b9093e131c2a3c6f10e5a34740e28420885f10bc263441f8de234746c7885a8543107c2a382a08a970f8c45e4547831212e408b84910de234746c788550312396a248c189097214fa20fc41f022e12440c485468923045c20f84910a8f3b8440e44918972107c24f89ab022e12e419986f10dea34743968a7d0d02363c21082e703de151c42e845d0cae0d4c167883f038e12442f788568a8f396c08b432d865a131a2a2ce4b112914fe24f89aa883f045c20f853908ba127c25b8ea9098e1bcc6918d9d1ac6208c38e8820883f14e419981e708ba107c3788a7d1029107e24f897c854f03ac01280a6822f21d408b848685430f8c40d4117854e0a844b387b90a72045a150c2a1022e1ee429f88831056107c42a453f83123a9c40a42a18f720a9c08b80050a720cd4260817f0d6e04bc150453983122052295c5690f350da61f28742822f)) (q (ReplayFast.packedGroup 6 0x28c0cc81fc83ef12dc19184d683330894784800d046a3a3418684b90332103c43241998972131c3798d23061a18f479386f11a3a059419086050a3611e468a81f70156046435e83710522066211ac4b9098e1bec33886f11a3a0034746886b060a146c68a80ab02320dc418e885c844b3c2400686751d1a03bc29441fd903a0b7440b41e388a620b20e5c4c707de14fa0e1c4a1106106d6746800c8333179c42b410b8bce2192083c2250e99040e20a83c4818f195c1a940bb8aae17f2051c33b1d46003602f800d04ca00b405180050019028e0f3809b1a79023e57d895f1d8a08d40ba400d80be02ec047800d08b6028c22881fd0f69028e28e800d898602ec05180c7011e00344018c670fdd003600684c30176028c063808f020610441628265005a12e421741038986031c20881019d521ec2006c00d011e1ea2063c35907c9028e04780a302020034132802d051e12e426386f31a46031c24181010972131c378832f0d06144c2af82af1b9e1ec2080c4a1093a2012063c0a3011e104400687a90972131c378872d1a3a3b644c381190c0e040408540a3817609941b3802c811f11740518103018e319c4ac8265005a214419b882504ca023c01641038146256408380a3065e12e406380bb04ca00b4261810303320f941ed4199893a25640b9c41310ad040e4ac832f09723b1457d83bf0156166434183050206160c411822f039619da083c0c70986041c1f2886a820f028c19780c701760994016886b0c72160c0ba8afb12be04642cc86070206214412a86768147028c063810682370bf44064107801a319c40740a3818e003408384c307ca22b42a380a2820f105c40780a3864612dc2b583be811f128425c84c70de21cb44c386090de6348c051830d1e4e023c2f285630235031e22e871d018e041c25080a310a9046e3968d1d02ca0cbc53e8ed91a5a261c0f1811b0a4206d435e41078e3a031c250800d084a2032063c71d018e02ec1ac895910b9031e05d8359001a151c22e8ea9052d02ee02f836d085a107c132802d01760034144845109b6066425786f707f612e40638059149609740838119084e0ecc05581730d0a348c22d81c287672ef44eb89d901d60f3c70d8c07088217145f4839312750a26132802d06da2ef421689d713b2107c05d800d09862fd42ae8405095e1bdc1fd8059149609740838043087a10dc21d8e03166200045f483b30a4e1134025846f17fe077c0ee8ed50512163c20e83d488df171c1ca891d10da13f2226c9d713b22bd4075803f1c360f241c18bdd180e1b7427b838d004238aa216c071083d0fa62e38956817707b405d83b5012602120f7c47f1bb1068e18781a303de15d417a822b0462168c6df85fb03663b9a17ac2f5091239c20f7c30f0b9a2a6411782f503de14cc78a84e886cf0c5c1b34371858e1d9a1b6c4c305f2198a1a3c5b5068e16e42de8cee868f33dc2e18cf0801b003417cc265003200b2085c6f10e5a19f424e83e2801b0034061c265138a00b2006c265005a017c062810b05f20034228846f0a3900362618265005a130419d8d27018a3a9c37780c3001a104433083470002200c077847c801b017c132802d09860c5c2c183e50d6617dc2f88a2102063aac238800d09b60db475042f985f2042e20f845d09860994016805f08e60314260833b02fe00143308bf508762fa41f484af02160dc4231842d17ba178c25b849f0942131c3798d231e4e1134412449f871a24f21f4cea71e1212dc26383e90de111ce132802d09820cec69380c30dde031422e800d80be0c5c3598265005a17dc2f88a2102063aac28b84c307ca160c31a85b3001a0ee410a847117da2fbc2aa84730ada1c1c38585a088e713dc27c8bd11b1a2e52238ce5f08e511be1fd8d78883f107c108875a883f0fbc3aa441189421f021f8c49f0f6d0fa6396847087c721543348ea880df208c4dd882c805b13cc016806f031a0cb6036875480df00b4036802d107213cc03784b90eaa31a43438737130e11c430384d0805b13cc01681890f7100b603784f300be0cb41ac838509720f8c40184a1098e00b437843e38972220c25084c701460f8c378402d8e5a104401643e388222152196c839065a0e1425084b9098e1bc43968411005a028c6978922865b0cb42a283f0865b220c02f83e3065a21bc1f4888087c712e420d83e287e3117440141c387f63b3c719893d0386236a1f1c4c70de21cb4237431f9d8621ba14bc71d11510a3e3e187cf05ba1f2a037c4f310c620e4037805f063e0a5c1ee818f093e0a3c07788e4851f0a3c4414297852e0f760368004852f063c24f8545052d0c7e037887484c301b402f406f832e0f8c43184f307ba20e40cb84c300de19841f88261063d0fc618a841f00090c7e19584b907b509861958261063e114433483fb095e04241f884290bc6193469a823708b6236a18fc6830c0a08dc41542618942220a037c4c307ca098420d86691dd21d5414b806f0a91098626183e5097209840f4831f0a3a0a5a18fc49d063e1eea14bc4b9098e1bec338848d10550986002851d0972098424e879f052e0c1447142619dd209822a4c2d90009151e250881c8a1b114c44944d78ad6366a20bc49d102d0f760cb83dd07c7218c0c7881487bb20e4279850d10c60f741f1888c87bb135c11f832b08a2) (q (ReplayFast.packedGroup 6 0xe1401d8005006e271440a403b800a00ec164895910a900ee0028261006e00ec0608814807701a40028037030600ec01b8863060613ec362872d034a2052034ce5b006d00ee1648005800a128425b83a2800b220c034800503c61d5401d8237042100ee080822506b2033a002c00500d21d54047803b00de088a01dc1e30f6200ec13e408f80d2078c3aa8107019e0acc2618eee80d301a41898eed006d01a60f180050eaa01a420f806f9d5e1892034c223044a01a43d94005800a3c2425b84c70de6348c0378ea9036901be25b800503c601bc3dd8423110d01be0028f0903c601a425b84c70dea1a04378872d049e1f040a8886a800b023c0f18005060601bc20d81c680df0aec15840058836023c0f184b7000a0404063887d02ea0d6404781e3022200143aa806f0a3203f41238b24818f131c37986af10ca20940db8850811f023c20d8068811f078c25b8175011e127431c87550f760d640e586f10dea1cb43408112811f12dc0ba84c70de21bd43968681018e023c1ac8117022712dc01b81511cb6044c09b881682a303f425b8037057e054c08c8112822f078c067c3ef0f7d023e01b8ea7101e0cbc04740c783c612dc01b874f0e76176c063406986460c0c01b8069038e2bec30382af0b323a62063c6f50d021bc4396811302320542047c1c5011d00ee18181a8806f20e40578037032e00ec0638237019d031e01b819710c60c0c06340cf822e220a063c1a90cf502ce34a85d0807702bc067818d007602ba058c3130b160d3c0ec8b00815f078c3dc4037902a20e401b80b301de0b2412f8846806f02cc03680ef02b21ee44418261097205941ac858303d2211c431882b06060aec0bb834902ce06f405880af0b3e167412b819d006e031a0acc0b302b20b24067818d9102166c22e82890a3d0566164803b8836220443e8455007502ce0598814822f128425b8258816720e408b80ef0165045e0f180ef02b2045a059c9a91a3a1bc43428d23019a078c0ac80b3031a0f4c4d481e30d0a348c0c683eb015a24f4231819e831b1f8c6b18802822f1e943c581170e850566059828702b205d4757874907d620da0acc287000a05641ac817482b300b41958755135234743628863091a070a059c83902b202cc7848669031905663cf80b3000a00b40f1815881670a1c0ba8755000a0d6405984d3051902ce0f184b913523474378851d031a084c059428d83c60cbc25c87db06be23ba144c46317dd0a1e1528839050e346c14680ad0a7e078c14480cd05fe118c576428d850e346c0c681e30513117440042878f061e8c002859b019e0d843bd427d83c61eca134c7af0312202a12fc815022f045c1e9425d866a1b620c7c18f0f81047e2c5811e8267026c2c583191a910306060813284b701b4261838105f2202a0c7c189103900ce04d803282ef12e419082bd031e05da12ac4dd09be2c12129c5e30bd6192c25888648487164440d41fd898207f20eac1d5111108de09e836a846b1724121422587e2088e09e805e840f18bc235420385321ada050c3150141059e11b816683ff05ac29741fd88ca0a320dec237037907de0cc8822831b063477441e380e621bc1f5832c83ab206c0c6875a83a7074c56381ff1589074e60a87bd18c9071e25b863a8387088c41041b590ba32a442b41a59a5a16640d241b3822a05ac72141a38232066615a8253053905d63368754820b12543ae40a383aa09a2016c2f9005a041450780a2805b0994082802d05f2028c26189c5070105ce30688a6820b01b4051826505f215fc3ec819681df099401640b3816620b2063c48d0d46080a059c49d0c7213bc3ab40a384ca00b405980c701460414403830502e6151c077881c82e7003427f81a910190416059800d01463a3440740b3801a01b408280b3018e05cc68e86c51e1e003412d8175094209f20bac0c7016604140b98d1d0de212e42638683040d05ce00682d30212345408c846502c50416431800d04b6031c1fd846502e60b4c0598109061e0ccc1a981050936128442f842910ba18342f98a0b0156068a082c30f018e0fec0068465033205d40b982d30972042426381b5061a041438f8f270c7a178c2b08d6b050e10ac71981b304be36245108a2a836b003405980730c99041600682d3018e042408241998de2347400680c708ca0b4c084834102c50416199830f0e5a347453e8421038e04120bac0b3038612e40ba84c7001a116c039882682eb003412d8e5911a105ce006807305fd046e2b080170789041617a85f303a502ce00680b3018f028c0638105082e00342868ea904b6223a082c0c703c6031c416849d001a0cbc4af830900dd031e0cc80a302e6105c0ba810501460034063880f060a01a40d48607023505d60518173082e206c0da880f048a041405181f682e707f40ba8305044a114c0b9422583fa05d4182822502e706a40b9422583fa05d419083050972127410985130de20abc6e783e282eb066400680c70c7205d2063c31705a2031a0fec225064200340fe888518e61b143968e4b130e0c2442b4225844a06d44324225893a00347468175801a14a4197895f1d5205d4303885102320fd20fec49d08a60c8418284b9098e181428d851302ea1bec12280ab055e04643388767063a216a0ccc1991e1200340fe8e8d01de20920fec8310333) (ReplayFast.packedGroup 6 0x5e60bc8d2c82bf30f42df8c90826b07ec27c8217049a1aa435387090b5a136208fc1e706220ccc1804113822606b42dd85c118ed043e6e581e90e9d03de031827481a3052c0a28b20812302441bf80ea804f047c0138071018f031c43740bd8a8621ba050cc9d0b7e3102017c2370b8e0842013c02d19f2047c12180a1004e0c9c43c81a9063218bc25e8e810c8200bc02c809103fe07ac69486908143047c06887b9004e00b467c81a9063218bc25e8e81030219040618135017a03a4106820f005203dc6e34027805a06a46f381a90632192c2b080170c8e090c08f802d09920284013815f021e03cc10340a1805a119c050802d063206a432384c90486047c325858900c2158400b857b19f218bc437806300b201b43dc81ff01220054075828b0106056421a81ec814306a418c864b0b12191c016824319f2034c0f98e8b03be0ebc0a4806d0142075c3dc8159031d013e048804e831f072c59b8b45167a3cac5a1411f805a284c0c7811e84a7020c075424f8b8a16fc65242439bd200b2068c02d03523a52008c0130022034207bc2ef076e03da04bc0971b160f42103c013040d08f61ef886e8457171c115423785462eca115c5bb188908962858dac81673934059422385820ae4428421d86ba21ba109c45f10dd08462dd8bb684171d2c044884483db07b45a9838d169507b61ca81ec83ef2c645908b1d02022b520f6c39b169107a60c3874483c7171c68141d586ee143c1ba403380da00cc01d41af835e2132006c00d047a20e20e7ceb1089d072e15f884c810b07b47568085045635546ab8350838f35dc0f383111326076427a41c38e7e35540a481b903c107061b1882a837b36141c441b78bd217ac44341b58222106446741af8bd217ac4a341ad98da16dc63741a9895a00b2077c3bd1ab21ab407741a58a4a39020d1c2cf0505067e306885681130224415419d984632ac10c8c46833320042cd87da832f2fe47458be4831306244094195902a061c431408b88fe022a0c9c65f034d063e6f68d42831b21bc1ef80c28313061c430418386fe39120bbc4811cc105d66848143199d05ae24086d482cf07d474a4165910a179c446413388b204ca0acc84d01fa22120a9cc7b0b8231d2099c2b90265054646e8838826f179c25287168267183419485e7090e1f4c16d87148263137476041219052159c43d411d905e14ac43c40958586274c0b5816d0129045e1888c98822717142df85c719f904261728df4820b026c08283d4820f334c1b48cb8820b19e458040db875a3692002c00501b50406002895a81df00141fb40dd800a0fca06ac31b1ab9033e74f8d32818f0f7c43a40c390d2061c40d40c187c221ba05bc111008502c61f3888c815f01ec0748ef2815b21ac0c3881c813b18c431984e8812b011c00a403386220b546a682cd113e26e417682ef006606ac68f8f1f05060d2c084809d0cb900ce00289b9059a0b544d18033012a0b7c00288f9000a09045d58d1b114a0ad444d409581a600cc4d181d500e6017e1f6886e806726e44d180d3012a268c05789b905aa3a14058805d00be034c6eb80dd000a034c6eb808f08ca244c01980ad15f902c66a682ef113e0c4405840af9a9a227c1778311015e02c62e781dd041502be002805f13460b344dc82d51d0a16cc19e81f301a6019c057805d1bae01cc37f815b08ca244c5e48b6317722bc45fd80b70c362e9c3678000815f26e44d180d30129017e4d189b901a6017c04ac0cd01b1023e002883a80bf0b54742859706220b3444f89b91a9a0bbc047891507fa13940d78b15035a034c232807300be058c094809506ee109c24d800510762164445821d1095017e2328a1700bd023e10582710b9e04c2046c5a90f1a062c037c06f1132179c44e406f8bd20dba034c069011a27ec64f861d1a0d01a62f186f913f633d43118ca080bf38bc2254055836230fa01dc0050f4100ce00288b4805b001443f400d925e0016002800d032a02ba006c005001a078c43180550076017c01689c504d100b613080330059017e02a803b138a001429c803b00aa27143d4832f096e01540908d630f621c7c39686511a5a181c2cc811c80770154199800509860ffc0b4803b092200b40f38d7715a612cc06a805e807700141ff826500761ee202ac0050f72062402a8069032e096a034c069024219ea034c7b90a72001202ac0050f7203bc1ff803b800a064c31a8ea7020a1d2a006c005001a064c01d81e30f8100ee006803b000a130c02a864912ce365a02ac03b192e218a01dc005001a064c08b403980a6015472e4037839e23ba006c005001a1d7401b886a801b003401c83590cae088c130889f0e7500e6006800509861d3c036826103820e042c180c31d4e1304420885106860664129811905c605fa006c00d0eba21ac002803780da063c061884f1d4e09740d1885c801b218c3aa800d138a0984099802d000a0c4c036824304d239d43dc8189101a392c5818036801b0d140068197007200ec42d4039868a00340cb8039106600ee0d1825c807300ec32987350d4a1adc12e80ab023200e40fb403b866a02c4130400d868a01b40778261000a090c134800d0ca61ccc33782c90312203401bc2b3000a0624306845d068618ac2f185eb0a860c7c40b400d90120016002802d07ba0032002c84703c6)))) (q (q (ReplayFast.packedGroup 6 0x2f441b48bde85db07ec0c78c4a85d733bc0c78cc083c7078c63142e984e238ba173cc8b06d23202172cc5706d23132122c245195e148c65c424586d2050c669402d848a00b20dec1bd00590b86688802c806700cc016417182e200b216fce67005907560ea802c836b06d4016429f853e00b20b3c16700590b76740802c8307060c01642db9c9200b2168c48b005905de0bb802c8117022c016416b82d600b203cc079005906060c0802c85570aac01642cd9c6e00b200fc01f00590b26275802c8497092c01641a7834e00b2162c4cd00590af64ef802c85771fe401642b9978600b215bc46d00590ad66b8802c856712f401642b1899200b2156c46100590a96254802c85471954016429d897e00b214cc65b00590a5e32c802c85231354016428f899e00b2144c4cb00590a1e255802c8507063c63f427d83f6063c5e742718ae2009c0914267976a17045d94103820638720a9c02d1bd212ac00f8d7107ae018c70e4085810a054a11bc0c7046e1d4a12bc0631e250426084811e80c3142c03042458806239a11cc073025508de11e80c70eb501be505806e8317062c3ad41f3997e33640f98cf2846335fc1568388825707f4095422d9d2a00b2095c02d025605c210fc0151ab908460a5814516b2285c5bf41e9994632240f98c9283c7063c0f58c4e829300540a441d38bce1db20e6c1cd031e07ec65941cd99760da466a41c9802a154a0ccc3cd02f5064e0c9814306d2336a0c9ccc10a4632ca063c05f018221e2022c1d3105500c602280308073137471740158a9a0054440403597aa0da45f14015805a15342808505006a00e400a83310c6a064a00ac035002a140428280390a0e2c0419885030a8238dc228806d03be07a43dc882b0a2a211a01dc5c50b6e078a01cc54f018d00562a7823d00be1e742a7805f007600d431a85050a02153419884ab08ea153c02f85010a0a00ec2558331006a141c281854d09ba133c6aa8199002a08440e680ed071235fc01c843903921da43cf84bb19c60b843c941cd80be0f540e68de103ae0da4023822f06aa332a108c5e90f160b3c0f4cf1f1a31073667085b719cd066674a803a806b00d4281802d0bbe220a01ac02d0a9e08f402f85050a02140c01a87531cce0f541da87a51a86009404f40358a9e08f428285010a0600d432281cc806b07a42a6865f0a0a1404281854d0a9e1374013803505c60b9c6aa8e2f042201b40ef8199048a08fc461419983c606642db82c1188508460eb822c83d3153c11e85050a02140c2a684dd10d624a4013803507aa235417182e71aaa38bc10881e90461084647780370476078e629836918b907364a08331034d070e58186268243096c034c44300d1047608e882b0ad204820dec3a10cd60752086c817030e2192073c1950f71035e5ee836917d103565ee814317fd033e0c38307021a205a044c27d050d021e0438bd306d22f82043c1430a462f3a042c5c503c5007612b823703e6084462b401580be1d0a006c0e7005a00340fe808505aa007400a8000803b344400e807301a9007616a805d0d9e0c6c00e80731bd20de472a81ec810b00b416a83570cb202140008de91d690216016800d03fa181c04282d500ba12f41ab86591bd23a7c0e685110bfa01cc20083890889021616a83570cb234446f48073019d00360068dbb005900566a38bc90c3a2fc2006c02d06660b541a782e71aee2f0c7478d1703fa003406981bd00e6058c02e8067002a017c2cb81af109a2f245968ac104ce37343278b98802b0ccc74785971786005412381af0512221200acd770112021c1998e8f0b2e0d3c17582e905ce0d5c5e180d301ae20a400a84ab097a02141da81c30932348421f81d7056d06f603381fd005a0ccc6bb834f05ce345c0698e531d1e165c10f800d178606f4492811500e6035a0decab70c462af206bc33301a6035c6da81bd153209c46aa8378843f00340698ac101ae2bc40338db50229062e434818b103504260128029021107f6234802c83eb16bc34441b385062182093c8150316218a047c36915d1003600687d901a6262c41a80339d463a9475c8f0305c60bbc01983a70f1d00ce75182f305de3a940938469097e011c2758015051e01cc0418d3d03ea07f40d9400d8fb2023c019800c811f1f644158239011d069629281a5043e1c3a102c20500590a3e03d8c49018a032a146c46700590a261078bf0850f2f4c0c78bea8507204c0c5875284370a0c143821b042e2daa143cadb04322b82141cb6716de087c56e4275830a204a136c26d129d07b613a8be117d607b45e9427d828607ac5e8427584ea081c1088bce84eb2f7c0f98bd083eb11fc0fa878711cd09c65768aeb03da2ba2110c87511020884441426990fa303c441426190ca205c0c5875684bf097c107881684bf083c3ab818b10c9042e12f818b021621aa12fc7570bce1d7212dc25b03f60da465f425b99b2063c65a42599986063c6794171897a022c0b8816684af313c62c81ed18c508de6268207189508ae1c5836484230e74437420f88ae21ba103c39710dd07ee1c9886e83e70e4443741ed871e21ba0f5c39f10dd028611580a0812f025c064416788d2059a077c39b01dd068e18781a283d303a420341a5807a06920e5cde30059036e28280da82a3054401641ad83523c8a0c7c39910dd) (q (ReplayFast.packedGroup 6 0x309a04bc1d71afe0152044c089012e050c0568d7f186502b67458088812f02246bf8c288113007402a8097011230a204bc055003a0da40448c2e81232c1c1b48b0a808b078c0a18c4c803b011414885cf00da1ee4109801c808b0114046c2b3051d01161488055009a0a1c00580b2803b0a4414c85cd1d16007404681dd00890236074803303ae077c1178af705060cfc47740898a66072203cc2130f7101d605685e70219019e005820c80c314c40e4402d86d22dea00bcbf70a462f8a005c02d00ce0a242b08003002e380c048815b001637c202ec339025a0f2a016c02d00c21ee2028c07917b100b602e80510546173c14c806705620a2401682ad0112025c43580751256179c06285091c2e02ea03ac02d00a20a64151806705120ac42e7805d012e21ac0448087055a11442b0800300ea1d7c04880b901190316062814306d23372062ccb50a46330a03ac4a7021a179c062821d0e4a1c9c37686bf03ca103407d847b00ea0f0a04bc089010e0ab42288187012e002c0098183102e062405684a3043a033c1fc826c8153313c2918c4a812f000c048808d8c3e03da044c561002e000c048843481032f140a18bbe80f3050c5fd407580ea04fc1de809680eb0ef4037cb750a462dda029c6990d361a34355898f049a2eb2016c05d00a2172c2e78067051200b402980030ac2005c04384351afe03fc276822f01b21d22029c00300ce0a2415880510b9e158400b805d005a01bc04380531b0e10d2037c075010d00b6028806705620a6409e802d0ebe05fc19d84c480bb019c156837280a308dc03382b10512000c048861f055a07f4743806703fa1ee414482b10006024430f805d011201e4043805101d605f4060829706f6164a028c06705120ac400180910c3e03dc02e808900ce01e407481fd0f720ab402882890562000c0488561002e126404380b90102022c14b859305160c444da80a9069a023403780979696148c5a4409181fe094c6f8408b81821ee2027c097009d0226174823680eb05a43af817f00a60cec723843480df056411e826e80cf019c14c8297024638bc0338299052e048c0e4806e80cf019c044823680df188402a4067811218842e782a30b9601541be806f00aa013412180751bc238940148e2f1afe0f6474f806700d20a2c26280d90f19022631080ed0b9e0a8c03687b900aa01340458e2f0f0e0f641598449011206540978063012103b6310827100ba037e7178054818306340c4408d86d2050c0688c8c80f3018c64a40679b160b8c6af405d8b9e09c40e4400d80aa0acc045801d051e01e413c81a9001a0a640b0808c80af0acc15280de80ab074c122403385da0b92016c10f0f4d007613e82f2801b00b412c81fd021603b41be800d040e0912006c10b06fa03b40fe812b005a00340fe802d056601b4095898b05561d743ab874d0e8a179c3068dff041e070a006c00d003900b60fe802d01160482016c10b06fa03b40fe81ed00da00b43ec825f031602f4083402d80ba019c076810b06fa07f4036812b0066055c0168057022a007414d81b08067017403380ed0066042c1be81fd03da000c03682c902c6033409280c10a7a04a402a403382160df40fe81ed00da04ac4d782d302ba1764033801d006609840c5825f017a07cc5ad840b197104a61598129087e04ea085c06f00e6090c076c26b050e08b2062c4a50c6d0306130818b0366097c05e821d197102360d98261043a0232019c0c5006606c204fc6890b5e0682037c0ed00e6027c12c81d703be07f4148808b04f20acc14781a9048601840368121029205842d98597011a2efc5ea8ba117ae2f640d2861700dd02362cb825f011a32fa04fc1fd00e601f60b5806105be01b403e82e1046d01f60fe82b3051e01cc044808b04f206a40b5806105be090c033806d04be06cc06089fd02163bcc03e809f00d211dc2cb40ed83fa01cc045827902d6018416f806d047208dc17080ed011206ac17540ed83fa0acc036816b00c20b7c039823705c2063c0458279051e06a412181dd03be058402285971df61a840b180ed04662f7a12cc1fd01160b84090423980e6050a119c261011a2d5c2048cd8814b171c2e28cee808b0834022409f813e029403f82de83a707ac0fd818f1961030603980c083570eec0d941619d1605820b3c20d0381058612182b303fa022c222822d03520a140b082d31da505860fe82b30116055c223413b850e05b46a241218566072410f813a80d309640f58143197d01860fe8291045a06a414382d5048601840fe8291011605740ab81671c2e0484034807304f104860fe808b056601840ab844702ce14ec0ae822d050e06a415c82390636139c308406983fa0cb409386fe80c30184284812102c208b414381a9048601a4119859480d301841218121045a0a1c0d481ab0b2901860b081fd02c608b4143824300c206a414882d500d20ec412d412183fa05840b1822d050e090c03082910352165c16a81210572048c0e98e2f04b70a0c122862304b50b562e7812300e60722090c22d0352090c2cb8161059207f40b1828700c201b409081d380d20ec2090c1a90b2e0224046812082c308b4143824300c20acc0fe806d052206a4045816105a601cc0ef82d50e0a09e4044808d04be32fc0a18cf28217042c0e9826085070b9c0fd828285e7) (ReplayFast.packedGroup 6 0x27c5ac402586d231841ad80cf000a00340e481df1842145c299802100c633a46188d9f04320a540df81f516b10026002843b004a002405240258012001421d80250046034c65b8c55161200fc01680dd0dca34ac21e83830a4e3342016c5b30b7e30846664025800a10ec1dc8991196e10f466881df0042075c61682950061008e15d8005009600340bb815304d6035c3dc802302860da466f80250296018c6cf8b5880470aec002804b001a05dc0a9826b01ae1ee4011814b00c6367c5a84023996e148c0118cc4804b0d6c14883af0047077c010cc9306d23222002c0730f720084039829100120014011813f028a00940ef802d009a389c023402d80e6032415d8106804b2d1c6448e2506d2013405d40238522035c06a804d03be389c5e6814116610086010802d0d9a008c0168177003a03a40a9800300420b0c21a81a90049011e5a8814316bd00960308025024638ba016c021001a00243af82b3034e1ee4023806101aa030415d82dd035200b41ab4047809a3934011402d926a12d404a817480473a2c2ea4021801a002400280210f72033c06b814503be324a010c2b3057600340048003000a0b740bb80d708fe12140d487b9027e05142278021008a07a463c81b5059e02b401685d50a6a01d44e28022805b002406b8005001a0acc0d387b9027e051416e8021090a000c0bb8045036a0aec0f482cf004a06a42c980cd0181009604285d7110100861b481df1911002615982bb034e09aa002c00516f60b44010850500122dfc0fd8b81057636b2004c02105a200145bd869500120aec789402185a200145bd8b850a4607ac5bf8b811bda10e45c5861317190016010800506b600b2010c1250202034400285510202063c0448b80800b00940108004804b2e1455880e516e100865c285c716e1001604e8b8501de00840578004804303bc5c284f1013a0ee41c386e70da608ac0108b23170a0094002cae3000a2dfc1d28290804b0094074804700f63b7c12580ca81df027409280d301b20342072c5c701ca03ba080c29106b6040404e802d9d1600b2080cb7101a60e941d78b7f170a04042e38ae301de03a4558408983fa04a40448b7b013a2dc421c8b8d009a37840ef81d715622dcc1548b6d01ca0ef414a879082532dfc016852313222e12092c2b3051a0b12047c08f15d5039e0fe80e682431714133411f9396148c4e741178b8a04d202ac05503fa051c16b802a8063384c7048030822b089c4cc410f844a09546d6410d8192021a085c1590f7d041e76e8e2480e701cc0fe8170818b025406240ff839205242998e9281db22042cd883881b30364076828705b903b607f887d0216041c07f80ed01b221d443188830572179c14682f7043a12d4667410b820e03fc06d80ed08a20cf416083230216220c1348137032a183433d410b81fe21f2083c0d903520b7207fc0d9057503b614880d9801a1ee407680d90532065443183070582090c753887d1d12215206cc0d901db0a8c44140d981b20c8c12182a3001a0c1c0838c0f171203fc15782c105421c7c0768ea704ed041e121887c81ff0c1c1918c0f17120b0415085f51d4e1f22076c7db11fa094447b4057855a015a06fcce506d2332206dc00d0f7101f61398110801b0acc0fe82cd001a01cc121826a801b01cc03e81fd003a0acc7458291059a003203ec1fd00f9036614c8862803f06a400f40d190ea22041f38754819f337c0a18cb6819b0a7436c817d01920b8c17780e904f60442064c06f027e011205dc211192502b6667836919d502760a18b8480df027403740698f72052c03440a9808a052c043405d867201740bf402d805a2dfa04ec14306d22df2027c31100e207740ef86c100160d5a007c00f009e03a40664095836e21242f3884e809f02540e38333001e079c76d852d002a027408f8db5019237246bb81db04c6045c6ab400f8622003c6b481e7046a08240e887231379003e18880cd00220f0400781dd009d029665b85231989025e5d08369174502465d7836917590236054836902863162015c02b06d2050c6464079977e0da45e0406d80c60de2015cc830a4631fa003c02b00da0a3400381931c9e044a003c02b00da16cc14681df043e30840e480070a62180c03c8c5b06d2314203cc5bf049e185c685406d80da00ae06d8113051a00ac1bc85b31aa901b62d9828d00da30840e48531007501b62e08113051a01642e28c4f06d2393462c40698f7205140a78b1f00d20e941d783ab00e201b455689a701c61d4a036c0af03ed01a63dc814500d201e458e40698f72053c0a28b1f011201b40a18e8b00d1022601581bc80f3148c1b4806913222c6a036cb1b028a2c9a034c0d116550116022852302862d22022cb5306d22d2a019cb3f06d22d0200ec01d0566090c166826a803b0a44036801d00d203a416d800b13fa21e402280330b8a0732022ce31008901a6036804500d23a2c048404580da01a400e8045011203a414882db00f102265878143160d01e600580a5012d01a605682b3011206ec055807900aa14dc117806d008a085c00e808d059a090c0d482711d3e0d1c03488ff0bce240a056c07901bd025e4fe887880f300740e4806d011206ec055801d0a6214b4019822f15ee23ec2df8cd706d232f2036c06d00f102260448097031e07ac0fd8c2b1d16))) (q (ReplayFast.packedGroup 6 0xb2c4da8593194d00260058009001a3a9c13a83e71b31002e2f680fd04ca165c006805a80130c9442983e710b5001e000813d00ad001606c8880800301c40028003003a0a2402c8063000e0acc2188ebb0932000407b80830015000600e8005000e38bc27182ad0876000c14482b3002607fc000802705b2197c04d825d038e0f02000c01d000a001c1598e2f09c6004c26e8431055a01647268d7f08761a54031800903c206e454880f90502003c14c818104ba006476580110226000441e81650339000600687b900b2001c7268d7f003a10ec34a8439002e0054000861700a100560a2821b1079003e0038059003a10ec118800d0f72088c00680d90f72007400380590d2a10ec1188e4d002e0204050801b0185002606c801d000a0a240018007056638bc27181ff00b2018c75d843109320abc00482cf001a10ec0098a9101f20b1c13f80fb001e0f2400a801b910227140a88059000e393434a801d087202f400d8919006e010200dc23f01da31ba00ac00d0f72004c1e08195001a1ee400e800700b239346bf869508721144000802f02aa19fc68e872d084205ca007c059000e001405981ad0cbd002600e8005000e0acc71784e309ba0ab402c8e4d08761a5400b800d016e180c08882d7053206043dc858f0012044c0d78050800f00540d4862f01b2001c0e4800f09c60acc03180591d76006c01080eb0b563acc1bf40218566018c00780150036017401381a90c5e03a405380230ebd006e00381dd01b2018c0e4800f04e2005401385330a2e005c069801b02ce024404b80e9014e023c03b87788037001c06c80150392003c13882bd001a022a00ac00703be0364003800f002a006c002811d009e197a00dc0d9000e07240078271002e00d200ac01d01b2001c0e4800f04e2138c00680170566000c00a83570f0a0a24027802101d616ac24c8e030806047400d82ad1d0e01a2010c00f000e0054027801d06ae0a243c2800301b207241388533184200343dc801701a603a408e82a7003601dc03f81451c062b7c5b480b5170d006e6428369191d005606c865f0009003e15980d9000e00540e484e31842005c00d83d501d600840ef800f004a018c00687b90056057c1b48c3b0b7e321a007c181001e163a015c2b3032a01741114025800e036400d802103be018c15981a701d6005c15a83b5091e0f540e4821f001a1ee40128131052e073c0614025804e197c007cd4f066a003a010c01b000e03640e485331842087c00b80d30122025c00081df03ba01e414a802506d2384c5c88ab917ae07e42df8020804b005c00380d90036077c03c81dd043e00040e48533012e0244610854101a62e4c0cb8abb03f216fc0d080218432014a00dc0210036000c04c809301b2001c14383b9039214cc10f80170566034c015805901d203dc75d840309320f24012802d06d22ccc59c8b4d022e2b5a016cb3b16aa2cd408b8ad88057001c06c821f002e0acc07b840300660096078844e8043001c00687b9002e0084048814b03be30f41b48c3a8043000c04c8093050e001c06c81c90a66145c610800d0f72005c15980d303be016407480f71d76100c24c83c90042023c04b84ed00f200f4012803b0b7e3002012c2c11b7100860a5824f1101006e0ee8007801a1ee400b801d055a00140318289010e000c00d8d9f015200ac0108007058e008c758819480470074006801302da388470180b9001701fc07540078042005c00e82ad001a006c0318d9f008a10cc002800301b20acc0858055000e04e409d800a8043005c00e800d0f720ab400d80631b3e02a401582b303020b3c2cb80c48037005c00687b9003a021c0378145005604341568111059e006c4e281948037005c00680d90f720074043806f028a00ac156810d02220b3c046801b018621a406680a2803703641598017003a001400687b9021a018c15680f3089e021c0378145005604441638e05059e3a1c0098059011a044c00d83c1019a054411d823f11a9006e001801d05120acc00583c902f5005e00b801d0cd6018c0ea4017803a005c159800300c6124c08181ef0806024c07b4017803a000c6f682b3034e018c01182870042003409d811b004a19e4036810509c200b400b85b303960a642e8810f0b32085401c83d701d6125c05581f1022a02fc11481e100fa010c6a9844f0232006c0188075038100c60068179102e179c3e7401b8062006a01cc3c71c36066417882fb1b6d00c60698523159630441f48c5e8037034c6388c1919fe2b3c00d819a802f0acc001802300c604ec012806d002e00b61598ea71d620a4a00bc02100060acc0118063003a37b408d80250cf201b4016803101ce048400b40318042000c159802300c600746f6811b004a19e4036802d001a1ee408280c3023e005c70d8201105500b626f84dd003a0034159813b050e080c0c085a7022600b4227831b0e3a02dc07b402d801a01246cf813901ea068c08581af16ba148c5ab4025855a0072011c01d055a00e40364021803a0ab412b4009812a002409f8b4f02862d72004cb8302862de2002c29100e2001421d800906b60da4067802103ae30c2010c005087a018c21d800906d20d6c06781dd18260aec67680250b66318400680d3004233a42e480df077604d40118b0c80430da400281dd18260d6c0ef8d9f0042) (q (ReplayFast.packedGroup 4 0x2bc19a800d06220d3c0ec8005062209741d48208801b001414f85970036009c01b809515a10016006800b0009003609e8001000b218c43e800508b2005c008800d0071001e06d8005007a008c00780210046007c00e86351056159c5da80070035008600e8023003e20ac43e85670026179c5da8bbd00422ee2007c01d0026003c46189591cb6234201ec03d0046007c002882b10c6004c190890110fa002c01c402381b6007c31a801d0046218c19082c1007e09a4003c205000d008e00e800500460ccc00e89590b02071442a401f9106001400f80388047008c41c403d82de00f2006c28d1761002606c80090019010e06c80fe80830364063800c8003000402b403f801a0364110403d824e003201dc0011e5100e602f800c806f0004105403581b206ba019c0d902b100c600084c4805f00046f0402d80023ae2015c001142d009e06c80e0804b0acc71640239a360032010c0d91bf900760c2800c803703642c940178322003200ac0e30019004e123800c80230924006400f84820036000875480170acc15b4009801202c443d4009801209942cb8877012a221415f85650016002444288770aca099404a800d0b2e300c0918d01033e0192006c87704ca025418588850c7e1c943378565094e0afc2cb800b10ae37540a684868017) (ReplayFast.packedGroup 3 0x36c0038815000a04f414f825d066a00940068265001200ac0178003001604f400480008007002405e813d000a1adc01d8003001a099414f8169001e00c400881090b2e0254415801318e10026002800d053e0814004400b8b2e00cc01a8aaf002a2cb2004c00b00110036007800504ba046435b829f027a3a9c00680310032213c4248133107d004619a87eb0086077c775400d840a0032007c13d00160002006c00d00160102006c0050d6e02bc09e800f007600a4008800d0622019c7354011800a1adc09e803b003200b2007c005066a01ac68c80050d6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22039 : (runProg 6 (evenMask 217) (s22039,get4 s22039 0) p22039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h39 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have good : Claims4 f s22039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5032 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z6410,Z1114,Z1114⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z7479 u80 80),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z6648,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z7690,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨Z483,Z5577,Z483,Z483⟩,⟨(R u93 Z1499 93),Z7121,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),Z7835,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩,⟨⟨(R Z774 u80 80),(R Z6122 u88 88),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1789 u33 33) u43 43),(R Z7382 u64 64),(R (R Z1789 u33 33) u43 43),(R (R Z1789 u33 33) u43 43)⟩,Z2773,Z4815⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5089 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,(R Z6454 u88 88),Z1172,Z1172⟩,⟨Z2178,Z7581,Z2178,Z2178⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z295 u78 78),Z5248,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1406,(R Z6700 u64 64),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z7721,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3506⟩,⟨⟨(R Z536 u43 43),(R (R Z5680 u39 39) u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 Z1556 29),Z7182,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2586 49),Z3874⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6212,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1846,(R Z7413 u80 80),Z1846,Z1846⟩,(R Z2810 u39 39),(R (R Z4878 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5116 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1211,Z6508,Z1211,Z1211⟩,⟨(R u107 Z2233 107),(R Z7637 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3195⟩,⟨⟨Z334,Z5421,Z334,Z334⟩,⟨(R u60 Z1432 60),(R Z6943 u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7754,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3596⟩,⟨⟨Z568,(R (R Z5794 u39 39) u103 103),Z568,Z568⟩,⟨Z1627,(R Z7229 u88 88),Z1627,Z1627⟩,Z2628,Z4740⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6300 u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1943,(R Z7435 u80 80),Z1943,Z1943⟩,(R u40 Z2852 40),(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z5139 u14 14) u78 78),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u93 Z1292 93),Z6560,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2269 107),(R (R Z7659 u64 64) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z367,Z5477,Z367,Z367⟩,⟨(R (R u29 Z1483 29) u61 61),Z7064,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),Z7788,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩,⟨⟨(R u68 Z611 68),Z6068,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1730,Z7285,Z1730,Z1730⟩,Z2734,Z4770⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z6362,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z2043 40),(R Z7455 u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u113 Z2939 113),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5059 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z6424,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,(R Z7484 u80 80),Z2151,Z2151⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z263,(R (R Z5183 u14 14) u78 78),Z263,Z263⟩,⟨Z1357,Z6660,Z1357,Z1357⟩,⟨(R u109 Z2319 109),(R Z7696 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3470⟩,⟨⟨Z501,Z5601,Z501,Z501⟩,⟨(R u29 Z1505 29),(R Z7136 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),(R Z7841 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3811⟩,⟨⟨Z784,Z6136,Z784,Z784⟩,⟨(R (R Z1814 u97 97) u103 103),Z7390,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2778,Z4829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5093 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1194,(R Z6468 u88 88),Z1194,Z1194⟩,⟨Z2185,Z7590,Z2185,Z2185⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z299 u78 78),Z5256,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1410,(R Z6886 u80 80),Z1410,Z1410⟩,⟨(R u109 Z2356 109),Z7725,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3546⟩,⟨⟨(R u107 Z547 107),(R (R Z5717 u39 39) u103 103),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7195 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2590 49),Z3878⟩,⟨⟨(R Z908 u17 17),(R Z6248 u88 88),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1858,(R Z7421 u80 80),Z1858,Z1858⟩,(R Z2835 u127 127),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5120 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1221,Z6528,Z1221,Z1221⟩,⟨(R u107 Z2238 107),(R Z7641 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3208⟩,⟨⟨(R Z348 u103 103),Z5434,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1442,Z6994,Z1442,Z1442⟩,⟨Z2467,(R Z7762 u64 64),Z2467,Z2467⟩,Z3617⟩,⟨⟨Z575,Z6030,Z575,Z575⟩,⟨(R Z1631 u64 64),Z7248,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u84 Z2661 84),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z979,(R Z6312 u80 80),Z979,Z979⟩,⟨Z1960,(R Z7441 u80 80),Z1960,Z1960⟩,Z2867,(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z5144 u14 14) u78 78),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1322,Z6578,Z1322,Z1322⟩,⟨(R u107 Z2275 107),(R Z7671 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3325⟩,⟨⟨(R u68 Z380 68),Z5522,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u93 Z1487 93),(R Z7072 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7793 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3691⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6080,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1737 u33 33),Z7327,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2750,(R (R Z4776 u39 39) u103 103)⟩,⟨⟨(R u93 Z1076 93),Z6376,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2047 40),(R (R Z7460 u64 64) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u60 Z2959 60),(R (R Z4994 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5063 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z6432,Z1146,Z1146⟩,⟨Z2160,Z7536,Z2160,Z2160⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z276,Z5213,Z276,Z276⟩,⟨Z1363,Z6674,Z1363,Z1363⟩,⟨(R u109 Z2323 109),Z7701,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩,⟨⟨(R Z508 u78 78),(R (R Z5628 u39 39) u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1528 93),Z7154,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R Z7848 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨Z794,Z6154,Z794,Z794⟩,⟨Z1821,(R Z7401 u80 80),Z1821,Z1821⟩,Z2783,Z4840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5100 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R Z6478 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2217 107),(R Z7604 u64 64),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z317,Z5273,Z317,Z317⟩,⟨Z1414,(R Z6931 u64 64),Z1414,Z1414⟩,⟨(R u109 Z2361 109),Z7735,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3566⟩,⟨⟨(R u107 Z554 107),(R (R Z5728 u39 39) u103 103),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1580 93),(R (R Z7201 u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2604 113),Z3882⟩,⟨⟨(R u84 Z923 84),Z6268,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1865 u104 104),(R (R Z7427 u80 80) u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5127 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u20 20),Z6536,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2242,(R Z7647 u88 88),Z2242,Z2242⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z5446 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1451,Z7028,Z1451,Z1451⟩,⟨(R Z2484 u80 80),(R Z7768 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3632⟩,⟨⟨(R Z587 u4 4),Z6048,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1654 u88 88),(R Z7256 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u84 Z2673 84),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u84 Z1019 84),(R Z6328 u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1971 u104 104),(R Z7446 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2889 u88 88) u104 104),Z4955⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z5150 u14 14) u78 78),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1335,Z6586,Z1335,Z1335⟩,⟨Z2283,(R Z7675 u88 88),Z2283,Z2283⟩,Z3339⟩,⟨⟨(R u65 Z434 65),Z5538,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),(R Z7079 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z7819,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩,⟨⟨Z729,Z6092,Z729,Z729⟩,⟨Z1756,(R (R Z7342 u64 64) u88 88),Z1756,Z1756⟩,Z2757,Z4800⟩,⟨⟨(R Z1091 u81 81),Z6384,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z7471 u80 80),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,Z2979,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5068 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,Z6444,Z1155,Z1155⟩,⟨Z2166,Z7554,Z2166,Z2166⟩,(R u60 Z3060 60)⟩,⟨⟨Z286,Z5240,Z286,Z286⟩,⟨Z1380,Z6681,Z1380,Z1380⟩,⟨(R u109 Z2328 109),Z7716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨Z512,(R (R Z5655 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1535 93),(R Z7176 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2576 49),Z3861⟩,⟨⟨Z802,(R Z6186 u88 88),Z802,Z802⟩,⟨(R u40 Z1829 40),(R Z7408 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2787,(R (R Z4860 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),Z88,Z88⟩,⟨Z1204,(R (R Z6490 u64 64) u88 88),Z1204,Z1204⟩,⟨(R u107 Z2223 107),Z7625,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z328,Z5296,Z328,Z328⟩,⟨(R u60 Z1423 60),(R Z6936 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2386 45),Z7748,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3582⟩,⟨⟨(R u107 Z558 107),(R (R Z5763 u39 39) u103 103),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1591 93),Z7217,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2614 113),Z3886⟩,⟨⟨(R Z934 u81 81),Z6280,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1924,(R (R Z7431 u80 80) u88 88),Z1924,Z1924⟩,Z2844,(R (R (R (R Z4913 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z5133 u14 14) u78 78),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1278 u17 17),Z6550,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u60 Z2258 60),(R Z7654 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3306⟩,⟨⟨(R u40 Z357 40),Z5464,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1468 29),Z7044,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),Z7779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3641⟩,⟨⟨(R u68 Z599 68),Z6058,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7264 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2713 113),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z6348 u64 64) u80 80),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1975,(R Z7450 u80 80),Z1975,Z1975⟩,(R u113 Z2921 113),Z4968⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5161 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1345,(R Z6600 u64 64),Z1345,Z1345⟩,⟨(R u45 Z2305 45),(R Z7680 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3385⟩,⟨⟨Z455,(R (R Z5561 u39 39) u103 103),Z455,Z455⟩,⟨(R u93 Z1495 93),(R Z7106 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),Z7825,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩,⟨⟨Z750,Z6114,Z750,Z750⟩,⟨(R Z1762 u97 97),Z7359,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2768,Z4804⟩,⟨⟨Z1107,(R Z6400 u64 64),Z1107,Z1107⟩,⟨Z2083,(R Z7475 u80 80),Z2083,Z2083⟩,Z2991,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5034 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1116,Z6412,Z1116,Z1116⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z7480 u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,(R Z6652 u64 64),Z1354,Z1354⟩,⟨(R u109 Z2316 109),Z7691,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩,⟨⟨(R Z485 u14 14),Z5582,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1501 29),Z7122,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R Z7836 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩,⟨⟨Z776,Z6130,Z776,Z776⟩,⟨(R (R (R Z1791 u33 33) u39 39) u43 43),Z7385,(R (R (R Z1791 u33 33) u39 39) u43 43),(R (R (R Z1791 u33 33) u39 39) u43 43)⟩,Z2774,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5090 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,(R Z6456 u88 88),Z1190,Z1190⟩,⟨Z2182,Z7585,Z2182,Z2182⟩,(R u60 Z3068 60)⟩,⟨⟨Z296,(R (R Z5250 u39 39) u103 103),Z296,Z296⟩,⟨Z1407,Z6704,Z1407,Z1407⟩,⟨(R u45 Z2334 45),(R Z7722 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3531⟩,⟨⟨(R Z537 u43 43),(R (R Z5683 u39 39) u103 103),(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7187 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2587 49),Z3875⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6214,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u68 Z1848 68),(R Z7414 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2817,(R (R Z4879 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5117 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1215,Z6512,Z1215,Z1215⟩,⟨(R u107 Z2235 107),(R Z7638 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3198⟩,⟨⟨Z340,(R (R Z5423 u39 39) u103 103),Z340,Z340⟩,⟨(R Z1434 u20 20),(R Z6944 u80 80),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2435,Z7756,Z2435,Z2435⟩,Z3613⟩,⟨⟨Z569,(R (R Z5819 u39 39) u103 103),Z569,Z569⟩,⟨(R Z1628 u64 64),Z7239,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u60 Z2645 60),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6302 u80 80) u88 88),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1949,(R Z7437 u80 80),Z1949,Z1949⟩,Z2853,Z4922⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R Z1304 u81 81),Z6564,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u107 Z2270 107),(R Z7667 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u40 Z368 40),(R (R Z5481 u39 39) u103 103),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u93 Z1484 93),(R Z7067 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z7789,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨(R Z614 u80 80),Z6074,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1733 u33 33),(R Z7304 u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2743,Z4772⟩,⟨⟨Z1042,Z6364,Z1042,Z1042⟩,⟨(R u40 Z2044 40),(R Z7456 u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2946,(R (R Z4983 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5060 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z6426,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,(R Z7486 u80 80),Z2156,Z2156⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R Z268 u14 14),(R (R Z5185 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1358,Z6664,Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z7698,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z505,Z5606,Z505,Z505⟩,⟨(R u29 Z1507 29),Z7138,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2554 113),Z7843,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3818⟩,⟨⟨Z785,Z6146,Z785,Z785⟩,⟨Z1818,(R Z7396 u64 64),Z1818,Z1818⟩,Z2780,(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1195 u88 88),(R Z6470 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2186,Z7591,Z2186,Z2186⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z300,(R (R Z5260 u39 39) u103 103),Z300,Z300⟩,⟨Z1411,(R Z6889 u88 88),Z1411,Z1411⟩,⟨(R u109 Z2357 109),Z7727,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3547⟩,⟨⟨(R u107 Z548 107),Z5718,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1567 29),(R Z7196 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2591 49),Z3879⟩,⟨⟨(R u84 Z920 84),Z6252,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u68 Z1859 68),(R (R Z7423 u80 80) u88 88),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2836 u103 103),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5122 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1223 u20 20),(R Z6530 u64 64),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u107 Z2239 107),(R Z7643 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3209⟩,⟨⟨(R Z349 u103 103),Z5439,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1444 84),Z7006,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2473,Z7763,Z2473,Z2473⟩,Z3618⟩,⟨⟨Z577,Z6036,Z577,Z577⟩,⟨(R Z1632 u64 64),Z7251,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u84 Z2664 84),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨Z980,(R Z6314 u80 80),Z980,Z980⟩,⟨Z1967,(R Z7442 u80 80),Z1967,Z1967⟩,Z2868,Z4930⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z5146 u14 14) u78 78),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1323,Z6580,Z1323,Z1323⟩,⟨(R u107 Z2277 107),(R (R Z7672 u64 64) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3328⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5527,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1488 93),(R Z7073 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R Z7795 u64 64),Z2522,Z2522⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6082,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,Z7328,Z1749,Z1749⟩,Z2754,Z4780⟩,⟨⟨(R u93 Z1077 93),Z6378,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2048 40),(R Z7468 u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u60 Z2962 60),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5064 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z6434,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2162,(R Z7538 u64 64),Z2162,Z2162⟩,(R u60 Z3054 60)⟩,⟨⟨Z277,Z5215,Z277,Z277⟩,⟨Z1368,Z6676,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R Z7704 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩,⟨⟨Z509,Z5633,Z509,Z509⟩,⟨(R u93 Z1530 93),Z7155,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨Z795,Z6156,Z795,Z795⟩,⟨(R u40 Z1823 40),(R Z7402 u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2784,(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5103 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z6480 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2219 107),Z7612,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z321,(R (R Z5277 u39 39) u103 103),Z321,Z321⟩,⟨Z1416,(R Z6932 u80 80),Z1416,Z1416⟩,⟨(R u109 Z2363 109),Z7736,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3572⟩,⟨⟨Z555,Z5736,Z555,Z555⟩,⟨(R u93 Z1581 93),Z7205,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2605 113),Z3883⟩,⟨⟨(R u84 Z924 84),Z6272,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1905 109),(R (R Z7428 u80 80) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2840,(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5129 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z6544,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2254 60),(R Z7648 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z353,Z5455,Z353,Z353⟩,⟨(R u84 Z1453 84),Z7029,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7776,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3633⟩,⟨⟨Z588,Z6050,Z588,Z588⟩,⟨(R Z1655 u80 80),Z7259,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2675 u124 124),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z6330 u80 80),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1972 u104 104),(R Z7447 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2890 u88 88) u104 104),Z4956⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z5155 u14 14) u78 78),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1336,Z6588,Z1336,Z1336⟩,⟨(R Z2294 u124 124),(R Z7676 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3341⟩,⟨⟨(R u65 Z441 65),(R (R Z5543 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z7080 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),Z7820,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩,⟨⟨Z746,Z6096,Z746,Z746⟩,⟨(R Z1759 u97 97),(R Z7352 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2762,Z4801⟩,⟨⟨Z1095,Z6388,Z1095,Z1095⟩,⟨(R u40 (R Z2054 u39 39) 40),(R Z7472 u80 80),(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,Z2982,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5069 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R Z6448 u64 64),Z1158,Z1158⟩,⟨Z2175,Z7559,Z2175,Z2175⟩,(R u60 Z3061 60)⟩,⟨⟨Z289,Z5242,Z289,Z289⟩,⟨Z1382,(R Z6688 u64 64),Z1382,Z1382⟩,⟨Z2329,(R Z7717 u64 64),Z2329,Z2329⟩,Z3501⟩,⟨⟨Z513,Z5661,Z513,Z513⟩,⟨Z1553,Z7178,Z1553,Z1553⟩,(R u49 Z2577 49),Z3866⟩,⟨⟨Z883,(R Z6188 u88 88),Z883,Z883⟩,⟨(R u40 Z1830 40),(R Z7409 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u63 Z2796 63),Z4863⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5110 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,(R (R Z6492 u64 64) u88 88),Z1205,Z1205⟩,⟨(R u107 Z2224 107),(R Z7633 u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z329,Z5303,Z329,Z329⟩,⟨Z1425,(R Z6937 u80 80),Z1425,Z1425⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7749,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3585⟩,⟨⟨Z559,(R (R Z5764 u39 39) u103 103),Z559,Z559⟩,⟨(R u93 Z1593 93),Z7218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2615 113),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z936,Z6284,Z936,Z936⟩,⟨(R u40 Z1936 40),(R (R Z7432 u80 80) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u40 Z2846 40),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5134 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u93 Z1281 93),Z6552,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2259 60),(R Z7655 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3310⟩,⟨⟨Z361,(R (R Z5465 u39 39) u103 103),Z361,Z361⟩,⟨(R u29 Z1469 29),Z7055,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7782,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3642⟩,⟨⟨(R u68 Z600 68),Z6062,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1712,Z7272,Z1712,Z1712⟩,(R u113 Z2719 113),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u84 Z1030 84),Z6350,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1976 u104 104),(R Z7451 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2927 113),(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5163 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z6632,Z1347,Z1347⟩,⟨(R u45 Z2306 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3417⟩,⟨⟨Z459,(R (R Z5562 u39 39) u103 103),Z459,Z459⟩,⟨(R u93 Z1496 93),(R Z7111 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),Z7830,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩,⟨⟨(R Z771 u80 80),Z6116,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u97 97),(R Z7361 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2769,(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z1108,(R Z6402 u88 88),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z7476 u80 80),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,Z2992,Z5017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5040,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1131,Z6414,Z1131,Z1131⟩,⟨Z2136,(R Z7481 u80 80),Z2136,Z2136⟩,(R Z2998 u124 124)⟩,⟨⟨Z244,(R (R Z5174 u14 14) u78 78),Z244,Z244⟩,⟨Z1355,Z6654,Z1355,Z1355⟩,⟨(R u109 Z2317 109),Z7692,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3462⟩,⟨⟨Z488,Z5587,Z488,Z488⟩,⟨(R u29 Z1502 29),Z7125,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),Z7838,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3795⟩,⟨⟨Z782,Z6132,Z782,Z782⟩,⟨(R u107 Z1799 107),(R Z7387 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2775,Z4822⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5091 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1192,(R Z6458 u88 88),Z1192,Z1192⟩,⟨Z2183,Z7586,Z2183,Z2183⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z297 u78 78),Z5253,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1408,(R Z6708 u64 64),Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z7723,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3540⟩,⟨⟨(R u107 Z542 107),Z5698,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1564 29),(R (R Z7190 u80 80) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2588 49),Z3876⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6232 u64 64),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u68 Z1853 68),(R Z7419 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2820,(R (R Z4881 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5118 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z6520,Z1216,Z1216⟩,⟨(R u107 Z2236 107),(R Z7639 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3205⟩,⟨⟨Z343,Z5427,Z343,Z343⟩,⟨Z1440,Z6952,Z1440,Z1440⟩,⟨(R u40 Z2453 40),(R Z7758 u64 64),(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3614⟩,⟨⟨Z571,Z5845,Z571,Z571⟩,⟨(R Z1629 u64 64),Z7244,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2651 u20 20),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u84 Z967 84),(R Z6308 u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1956,(R Z7438 u80 80),Z1956,Z1956⟩,(R u40 Z2856 40),Z4926⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z5141 u14 14) u78 78),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1307,(R Z6568 u64 64),Z1307,Z1307⟩,⟨(R u107 Z2272 107),(R Z7668 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u40 Z369 40),(R (R Z5486 u39 39) u103 103),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u93 Z1485 93),(R Z7069 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z7790 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3689⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6076,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1735 u33 33),(R Z7305 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2748,Z4773⟩,⟨⟨(R u29 Z1044 29),Z6366,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2045 40),(R Z7457 u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u60 Z2957 60),Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5061 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z6428,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2157,(R (R Z7488 u64 64) u80 80),Z2157,Z2157⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z270,(R (R Z5188 u14 14) u78 78),Z270,Z270⟩,⟨Z1359,Z6668,Z1359,Z1359⟩,⟨(R u109 Z2321 109),Z7699,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R Z506 u78 78),Z5621,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1509 29),(R Z7144 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),Z7844,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3823⟩,⟨⟨Z786,Z6148,Z786,Z786⟩,⟨(R u40 Z1819 40),(R Z7397 u64 64),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2781,Z4831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5095 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z6472 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2187,(R Z7596 u64 64),Z2187,Z2187⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z308,Z5266,Z308,Z308⟩,⟨Z1412,Z6901,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z7730,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3559⟩,⟨⟨Z550,(R (R Z5725 u39 39) u103 103),Z550,Z550⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7199 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨(R u84 Z921 84),Z6256,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u68 Z1860 68),(R (R Z7424 u80 80) u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5123 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1224 u20 20),(R Z6532 u64 64),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u107 Z2240 107),(R Z7645 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z350 u103 103),Z5441,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1445,Z7017,Z1445,Z1445⟩,⟨(R Z2482 u104 104),(R Z7765 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3619⟩,⟨⟨Z578,(R Z6042 u80 80),Z578,Z578⟩,⟨Z1639,Z7252,Z1639,Z1639⟩,(R u84 Z2667 84),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),(R Z6316 u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1968,(R (R Z7443 u64 64) u80 80),Z1968,Z1968⟩,Z2871,Z4933⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R (R Z5148 u14 14) u78 78),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1327,Z6582,Z1327,Z1327⟩,⟨Z2279,(R Z7673 u88 88),Z2279,Z2279⟩,Z3331⟩,⟨⟨Z406,Z5532,Z406,Z406⟩,⟨(R u93 Z1489 93),(R Z7075 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),(R Z7796 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6084,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1751,(R Z7331 u64 64),Z1751,Z1751⟩,Z2755,Z4782⟩,⟨⟨(R u93 Z1082 93),Z6380,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2049 40),(R Z7469 u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2965,Z5002⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1148,Z6436,Z1148,Z1148⟩,⟨Z2164,Z7547,Z2164,Z2164⟩,(R u60 Z3055 60)⟩,⟨⟨Z283,Z5235,Z283,Z283⟩,⟨Z1369,Z6678,Z1369,Z1369⟩,⟨(R u109 Z2325 109),Z7712,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩,⟨⟨(R Z510 u78 78),Z5645,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1531 93),Z7160,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2574,Z3858⟩,⟨⟨Z796,Z6180,Z796,Z796⟩,⟨(R u40 Z1824 40),(R Z7404 u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2785,(R (R Z4851 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5104 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z6484 u88 88),Z1200,Z1200⟩,⟨(R u107 Z2220 107),Z7614,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3158⟩,⟨⟨(R Z323 u39 39),(R (R Z5287 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u60 Z1417 60),(R (R Z6934 u80 80) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2381 u78 78),Z7738,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3575⟩,⟨⟨(R u107 Z556 107),(R (R Z5753 u39 39) u103 103),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1582 93),Z7206,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2612 113),Z3884⟩,⟨⟨Z926,Z6274,Z926,Z926⟩,⟨(R u109 Z1906 109),(R (R Z7429 u80 80) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2841,(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),Z6546,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2255,(R (R Z7651 u64 64) u88 88),Z2255,Z2255⟩,Z3304⟩,⟨⟨Z355,(R (R Z5456 u39 39) u103 103),Z355,Z355⟩,⟨(R u84 Z1456 84),Z7037,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7777,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3635⟩,⟨⟨(R Z591 u4 4),Z6052,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7260,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2682 49),(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103)⟩,⟨⟨(R u84 Z1024 84),(R Z6344 u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1973 u104 104),(R Z7448 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2891 u88 88) u104 104),Z4957⟩⟩,⟨⟨⟨(R u68 Z189 68),(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1337,Z6592,Z1337,Z1337⟩,⟨(R u45 Z2298 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3373⟩,⟨⟨(R u65 Z446 65),Z5547,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R (R Z7081 u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),Z7821,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3760⟩,⟨⟨Z747,Z6108,Z747,Z747⟩,⟨(R Z1760 u97 97),Z7353,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2763,Z4802⟩,⟨⟨Z1098,Z6392,Z1098,Z1098⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z7473 u64 64) u80 80),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,Z2989,(R (R Z5013 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5071 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,(R Z6450 u88 88),Z1161,Z1161⟩,⟨Z2176,(R Z7571 u88 88),Z2176,Z2176⟩,(R u60 Z3062 60)⟩,⟨⟨Z292,Z5245,Z292,Z292⟩,⟨Z1383,Z6692,Z1383,Z1383⟩,⟨(R u45 Z2330 45),Z7719,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3503⟩,⟨⟨Z518,Z5668,Z518,Z518⟩,⟨(R u29 Z1554 29),Z7179,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z3868⟩,⟨⟨Z900,Z6196,Z900,Z900⟩,⟨Z1832,(R (R Z7410 u64 64) u80 80),Z1832,Z1832⟩,(R u63 Z2802 63),(R (R Z4868 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5111 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,Z6496,Z1209,Z1209⟩,⟨(R u107 Z2225 107),(R Z7634 u88 88),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z331,Z5308,Z331,Z331⟩,⟨(R u60 Z1426 60),(R Z6939 u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7750,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3589⟩,⟨⟨Z565,(R (R Z5766 u39 39) u103 103),Z565,Z565⟩,⟨Z1606,(R Z7227 u88 88),Z1606,Z1606⟩,(R u113 Z2616 113),Z4736⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6288,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u40 Z1937 40),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2847,(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z5136 u14 14) u78 78),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u93 Z1286 93),Z6554,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2261 60),(R Z7656 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u40 Z362 40),Z5468,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u29 Z1470 29),(R Z7056 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),Z7784,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩,⟨⟨(R u68 Z605 68),Z6064,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1723,Z7280,Z1723,Z1723⟩,(R u113 Z2720 113),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z6352,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u40 Z2041 40),(R (R Z7452 u64 64) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u113 Z2928 113),Z4979⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,Z6634,Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨Z475,(R (R Z5564 u39 39) u103 103),Z475,Z475⟩,⟨(R u93 Z1497 93),(R Z7115 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),Z7833,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3771⟩,⟨⟨(R Z772 u80 80),Z6118,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z7364,Z1765,Z1765⟩,Z2770,Z4809⟩,⟨⟨Z1109,(R Z6404 u88 88),Z1109,Z1109⟩,⟨(R u109 Z2115 109),(R Z7477 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2993 u124 124),Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5058 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1140,Z6416,Z1140,Z1140⟩,⟨Z2150,(R (R Z7482 u64 64) u80 80),Z2150,Z2150⟩,Z2999⟩,⟨⟨Z247,(R (R Z5176 u14 14) u78 78),Z247,Z247⟩,⟨Z1356,Z6656,Z1356,Z1356⟩,⟨(R u109 Z2318 109),Z7693,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨Z495,Z5594,Z495,Z495⟩,⟨(R u29 Z1504 29),Z7130,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2552 113),Z7840,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3810⟩,⟨⟨Z783,Z6134,Z783,Z783⟩,⟨(R u107 Z1800 107),Z7388,(R u107 Z1800 107),(R u107 Z1800 107)⟩,Z2776,Z4828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5092 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1193,(R Z6460 u88 88),Z1193,Z1193⟩,⟨Z2184,Z7588,Z2184,Z2184⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z298 u78 78),Z5254,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1409,(R Z6712 u64 64),Z1409,Z1409⟩,⟨(R u45 Z2337 45),Z7724,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3545⟩,⟨⟨(R u107 Z545 107),(R (R Z5709 u39 39) u103 103),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1565 29),(R Z7192 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2589 49),Z3877⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6244,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u68 Z1854 68),(R Z7420 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z2834 u103 103) u127 127),Z4887⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1217,Z6524,Z1217,Z1217⟩,⟨(R u107 Z2237 107),(R Z7640 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3207⟩,⟨⟨Z347,Z5432,Z347,Z347⟩,⟨(R u84 Z1441 84),(R Z6975 u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2458 u64 64),Z7761,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3615⟩,⟨⟨Z572,Z5848,Z572,Z572⟩,⟨(R Z1630 u64 64),(R Z7247 u64 64),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2660,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R u84 Z969 84),(R Z6310 u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1957,(R Z7439 u80 80),Z1957,Z1957⟩,(R u40 Z2859 40),Z4927⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z5143 u14 14) u78 78),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1321,Z6576,Z1321,Z1321⟩,⟨(R u107 Z2273 107),(R Z7669 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3321⟩,⟨⟨(R u40 Z373 40),Z5521,(R u40 Z373 40),(R u40 Z373 40)⟩,⟨(R u93 Z1486 93),(R (R Z7070 u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),Z7791,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3690⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6078,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1736 u33 33),(R Z7320 u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2749,Z4774⟩,⟨⟨(R u93 Z1070 93),Z6368,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2046 40),(R Z7459 u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u60 Z2958 60),Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5062 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z6430,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2159,(R Z7505 u88 88),Z2159,Z2159⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z273 u14 14),Z5210,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1360,(R Z6672 u64 64),Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z7700,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R Z507 u78 78),Z5623,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1527 93),Z7152,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),Z7846,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3825⟩,⟨⟨Z787,Z6150,Z787,Z787⟩,⟨Z1820,(R (R Z7399 u80 80) u88 88),Z1820,Z1820⟩,Z2782,Z4836⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5098 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R Z6474 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2188,Z7598,Z2188,Z2188⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z314,(R (R Z5269 u39 39) u103 103),Z314,Z314⟩,⟨Z1413,Z6914,Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z7734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3564⟩,⟨⟨(R u107 Z551 107),(R (R Z5727 u39 39) u103 103),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7200 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨(R u84 Z922 84),Z6260,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u68 Z1864 68),(R (R Z7425 u80 80) u88 88),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5125 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1226 u20 20),Z6534,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u107 Z2241 107),(R Z7646 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z351 u103 103),Z5445,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u84 Z1450 84),Z7024,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7767 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3620⟩,⟨⟨Z584,Z6046,Z584,Z584⟩,⟨(R (R Z1653 u80 80) u88 88),Z7254,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u84 Z2670 84),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z6326 u80 80),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1969,(R Z7444 u80 80),Z1969,Z1969⟩,Z2877,Z4935⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1330,Z6584,Z1330,Z1330⟩,⟨Z2281,(R Z7674 u88 88),Z2281,Z2281⟩,Z3333⟩,⟨⟨(R u1 Z408 1),(R (R Z5534 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R Z7078 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),Z7818,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩,⟨⟨Z724,Z6088,Z724,Z724⟩,⟨Z1755,(R Z7339 u88 88),Z1755,Z1755⟩,Z2756,Z4799⟩,⟨⟨(R u93 Z1083 93),Z6382,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2050 40),(R Z7470 u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2978,(R (R Z5004 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5066 u14 14) u78 78),Z35,Z35⟩,⟨Z1154,Z6440,Z1154,Z1154⟩,⟨Z2165,Z7552,Z2165,Z2165⟩,(R u60 Z3056 60)⟩,⟨⟨Z285,(R (R Z5239 u39 39) u103 103),Z285,Z285⟩,⟨Z1370,Z6680,Z1370,Z1370⟩,⟨(R u109 Z2326 109),Z7715,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩,⟨⟨(R Z511 u78 78),Z5648,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1533 93),Z7165,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2575,Z3860⟩,⟨⟨Z797,Z6184,Z797,Z797⟩,⟨Z1826,(R Z7406 u80 80),Z1826,Z1826⟩,Z2786,Z4855⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5105 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,(R Z6488 u88 88),Z1203,Z1203⟩,⟨(R u107 Z2222 107),Z7616,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z325 u39 39),(R (R Z5288 u39 39) u103 103),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u60 Z1420 60),(R Z6935 u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7740 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3581⟩,⟨⟨(R u107 Z557 107),Z5757,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1590 93),Z7216,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2613 113),Z3885⟩,⟨⟨Z927,Z6276,Z927,Z927⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7430 u80 80) u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u40 Z2843 40),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5131 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1261 29),Z6548,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u60 Z2256 60),(R Z7653 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3305⟩,⟨⟨Z356,Z5460,Z356,Z356⟩,⟨(R Z1462 u124 124),Z7043,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7778,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3639⟩,⟨⟨(R u68 Z593 68),(R Z6054 u88 88),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7262,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2708 113),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z6346 u64 64) u80 80),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1974 u104 104),(R Z7449 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2892 u88 88) u104 104),Z4967⟩⟩,⟨⟨⟨Z194,(R (R Z5158 u14 14) u78 78),Z194,Z194⟩,⟨Z1344,Z6596,Z1344,Z1344⟩,⟨(R u45 Z2302 45),(R Z7678 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3375⟩,⟨⟨(R u65 Z447 65),(R (R Z5559 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),Z7100,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),Z7823,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩,⟨⟨Z748,(R Z6110 u80 80),Z748,Z748⟩,⟨(R Z1761 u97 97),Z7356,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2764,Z4803⟩,⟨⟨Z1099,Z6396,Z1099,Z1099⟩,⟨(R u40 Z2056 40),(R Z7474 u80 80),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2990,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5088 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z6452 u88 88),Z1167,Z1167⟩,⟨Z2177,(R (R Z7577 u64 64) u88 88),Z2177,Z2177⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z294 u78 78),Z5247,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1395,Z6696,Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z7720,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3505⟩,⟨⟨(R Z534 u43 43),(R (R Z5672 u39 39) u103 103),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u29 Z1555 29),Z7181,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),Z3873⟩,⟨⟨Z901,Z6200,Z901,Z901⟩,⟨(R u40 Z1835 40),(R (R Z7411 u80 80) u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u63 Z2805 63),(R (R Z4876 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5115 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1210,Z6500,Z1210,Z1210⟩,⟨(R u107 Z2231 107),(R Z7636 u88 88),(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R Z3183 u61 61)⟩,⟨⟨Z332,Z5420,Z332,Z332⟩,⟨(R u60 Z1429 60),(R Z6941 u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2412 109),Z7751,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩,⟨⟨Z566,(R (R Z5792 u39 39) u103 103),Z566,Z566⟩,⟨Z1623,(R Z7228 u88 88),Z1623,Z1623⟩,(R u113 Z2617 113),Z4739⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6292 u64 64),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u40 Z1940 40),(R Z7434 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u40 Z2850 40),(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z5138 u14 14) u78 78),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u93 Z1287 93),Z6556,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2262 60),(R Z7657 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u40 Z363 40),Z5469,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u29 Z1477 29),Z7063,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z7786 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩,⟨⟨(R u68 Z606 68),Z6066,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1729,(R Z7282 u64 64),Z1729,Z1729⟩,Z2731,Z4769⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z6354 u88 88),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u40 Z2042 40),(R Z7454 u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u113 Z2933 113),Z4980⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,Z6640,Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z7688,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨(R Z481 u14 14),Z5568,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1498 93),(R (R Z7117 u64 64) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),Z7834,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3773⟩,⟨⟨(R Z773 u80 80),Z6120,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7369 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2772,Z4814⟩,⟨⟨Z1111,Z6408,Z1111,Z1111⟩,⟨(R u109 Z2116 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2994 u124 124),(R (R Z5021 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22039 ok22039)
