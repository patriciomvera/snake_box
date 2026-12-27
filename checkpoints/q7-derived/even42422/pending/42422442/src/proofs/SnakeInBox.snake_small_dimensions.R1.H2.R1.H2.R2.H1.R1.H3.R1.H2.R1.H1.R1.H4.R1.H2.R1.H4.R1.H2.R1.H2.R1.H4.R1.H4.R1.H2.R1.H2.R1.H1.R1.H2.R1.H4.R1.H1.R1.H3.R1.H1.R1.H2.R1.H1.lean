import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 1071971073811923024) (lf 57349)) (node (lf 127005875364007) (lf 774706004842872862) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 116555749441620) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824881924623630434348) (lf 891802895702589454) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11342520455) (lf 116559508168788) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 1135012670488936512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 85222217744406) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 9003056024455457079316) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 107215269527616) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 864786790799114286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007699) (lf 129755660902508) (lf 1007699) (lf 1007699)) (node (lf 3244303) (lf 936856480001851424) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667656) (lf 92369177870360) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1135012671898681516) (lf 954863184077553718) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990819) (lf 1062958372838277128) (lf 1990819) (lf 1990819)) (node (lf 3473723) (lf 882806686598234160) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 878307490654584856) (lf 8781695128555888640080) (lf 1597587)) (node (lf 1044928033423917192) (lf 864777995645616158) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 828747552714588168) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076637231) (lf 8707836058382994440206) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5167751181) (lf 94563235029036) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 123156577386582) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 118757658394656) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852597337) (lf 9076536757075279380502) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615582834835) (lf 112161125417036) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 1008901981559586862) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 1108016360619688046) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 1108004263508508704) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613844549654) (lf 6715425574329711493144) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1564831) (lf 8265060184905422045248) (lf 1564831) (lf 1564831)) (node (lf 16443613413) (lf 8559964867118130970636) (lf 16443613413) (lf 16443613413)) (node (lf 3391821) (lf 130855172161584) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 1135014318682636312) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 1008893184392740894) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 828747552983023628) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 972858889278324756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 98966985883700) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 882796796832153638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1139544861982818492) (lf 8707800033984021921814) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 48929945346069) (lf 116561319690324) (lf 48929945346069) (lf 48929945346069)) (node (lf 499763) (lf 98963563282484) (lf 499763) (lf 499763)) (node (lf 6376054863) (lf 8707538817509052563464) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 1098968476816900132) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225560) (lf 9298023787849274884120) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 680003) (lf 1135012667536048192) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 108861046784012) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 891820490707468344) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 1008893184392585246) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 95668786823214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 936833944174329870) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679221) (lf 8560117993903508357140) (lf 7852679221) (lf 7852679221))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8265096202707324796972) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 134150821412912) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 107756703318048) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210772) (lf 138551552344176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855787295240175770) (lf 864791188845625398) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 876645) (lf 108860778348552) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 8707908128071660404772) (lf 3211569) (lf 3211569))) (node (node (lf 125906229502117) (lf 83570400608280) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 954875278705459276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449976939) (lf 8707908114877520871436) (lf 7449976939) (lf 7449976939)) (node (lf 3211625) (lf 1062958376864809028) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1071975471858434136) (lf 1138821)) (node (lf 101716168335525) (lf 7084360459103108497438) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532535098593320968) (lf 138546787516502) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 130307900154029) (lf 9076536752677232869390) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342651529) (lf 11275624560) (lf 11342651529) (lf 11342651529)) (node (lf 35737416622125) (lf 11274993736) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158293) (lf 882790749182656534) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805928259766) (lf 82466593570838) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7822230218758660702340) (lf 112163272884296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 864786791738638382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 135253219041398) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 1107993268392067104) (lf 3162391) (lf 3162391))) (node (node (lf 1269899) (lf 7527046284777389129752) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 9298167919530025418806) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 8707800026287440527368) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 108864805044272) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 83568118751256) (lf 9076861048134287851600) (lf 1409359877)) (node (lf 3154485291) (lf 86867190546462) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 972862740790706184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 675621310113693716) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 107213927350316) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 138549740404848) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 130852286480416) (lf 121510599237781) (lf 121510599237781)) (node (lf 860217) (lf 891813891355901974) (lf 860217) (lf 860217))) (node (node (lf 100615985488019) (lf 112157702848579) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 8264961099116549947444) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 6789068426640514777096) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 1099008059235991584) (lf 3440927) (lf 3440927))) (node (node (lf 999886538786652302) (lf 8264952076524132401176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543153) (lf 1008911876090347584) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 936825693675978764) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 1044949469739221040) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 878296495940796446) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 1134993975838375966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1044920335097200652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722499121) (lf 1107966880112705556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783713206178758790) (lf 98966985949236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 918828887084433452) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788950) (lf 1062940781927301158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16510599358) (lf 8707908120375079010326) (lf 16510599358) (lf 16510599358))) (node (node (lf 31337759301641) (lf 123158389325910) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007679) (lf 918833287546896436) (lf 1007679) (lf 1007679)) (node (lf 15101321375) (lf 882780298318970888) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 891820489365291044) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 1134990677303164952) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7516831816) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1098955282677366796) (lf 16577781927) (lf 16577781927)) (node (lf 3490135) (lf 1044943977549987896) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 107212987826206) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 1008905283852566580) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192783) (lf 698140415546802196) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852433461) (lf 936857584076980244) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 105564055601216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 94565516886060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 1071957876786708536) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 127550328537120) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 6641539518842936737816) (lf 101715094462613) (lf 101715094462613)) (node (lf 532541) (lf 864791191529979958) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 1062924286098276360) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 936839987327270950) (lf 3375413) (lf 3375413))) (node (node (lf 8412490009117514285188) (lf 1134990677303492632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15436669122) (lf 1135019264605601868) (lf 15436669122) (lf 15436669122)) (node (lf 16040943819) (lf 8559955861018387841038) (lf 16040943819) (lf 16040943819)) (node (lf 3195245) (lf 8560226106682844512324) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138823) (lf 92369916723224) (lf 1099005865715728488) (lf 1138823)) (node (lf 128105521160359) (lf 810734801861902366) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 1044913185855242254) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381430828) (lf 1008918477992099916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 90170355646496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913337) (lf 972859988789952534) (lf 7986913337) (lf 7986913337))) (node (node (lf 47830433718291) (lf 116553870278723) (lf 47830433718291) (lf 47830433718291)) (node (lf 3825655861) (lf 1008901980485648430) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 1044953871208480856) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 129755660517408) (lf 3408153) (lf 3408153))) (node (node (lf 1279072873855746060) (lf 6715398552731947221016) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12953575599) (lf 954868679756546112) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 1062957271447273520) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 1008895936929988632) (lf 9003056061838852423768) (lf 4630618117)) (node (lf 11745452171) (lf 918821192918990878) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1098963530357309448) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 8707538824106122330132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891447050372) (lf 95668450951214) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 828752501791981604) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 8560172038198548529174) (lf 2072701) (lf 2072701))) (node (node (lf 819742003801809042) (lf 5772001347) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101716973658265) (lf 7822284277342989189172) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 8707529810309797806088) (lf 16980386013) (lf 16980386013)) (node (lf 3178785) (lf 747687701318516772) (lf 3178785) (lf 3178785))) (node (node (lf 2214846489) (lf 8264961083723387158552) (lf 2214846489) (lf 2214846489)) (node (lf 106115624304824) (lf 8265096213702441074752) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 738667307924226060) (lf 7986815079) (lf 7986815079)) (node (lf 3490127) (lf 1107999865461932080) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006706695) (lf 878307491057238046) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 1008900885806055468) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407095882) (lf 1107970729880502284) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7583965233) (lf 9002749779680795328532) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026907785) (lf 1008913530995081268) (lf 14026907785) (lf 14026907785)) (node (lf 9002857885867424759956) (lf 1135001672419442732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 101165472088112) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024097) (lf 108862657298464) (lf 1024097) (lf 1024097))) (node (node (lf 48930482233365) (lf 123156241973344) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548459) (lf 98963563331636) (lf 1548459) (lf 1548459)) (node (lf 106389051217826615441096736) (lf 1044909887320227848) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3457325) (lf 972886382169751588) (lf 3457325) (lf 3457325))) (node (node (lf 10773348923200854310916) (lf 9298077831044803428376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734143692805) (lf 123151745466440) (lf 46734143692805) (lf 46734143692805)) (node (lf 7584161865) (lf 8560172032700990390284) (lf 7584161865) (lf 7584161865)) (node (lf 3440987) (lf 1107994372333289528) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7305658333200028598407) (lf 107213927809068) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 100066833334326) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716465226540220488) (lf 85222083657748) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104664461525) (lf 1098987170662613012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801155093) (lf 105558351306816) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 1135001672419770412) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866671256) (lf 1044942876092203076) (lf 123159866671256) (lf 123159866671256)) (node (lf 3383707) (lf 135247849455648) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007063) (lf 711652309242986520) (lf 119309428007063) (lf 119309428007063)) (node (lf 499757) (lf 100061330079798) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 7969822176946659196936) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 972886382303969318) (lf 3522869) (lf 3522869))) (node (node (lf 10846928735012479320070) (lf 864783498035593246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 1008922871206674510) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 747675606019473422) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 8560262135479863541828) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 878297595049787416) (lf 1099009164250611822) (lf 1204363)) (node (lf 128104447385737) (lf 864777994706092062) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 85221278220296) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 1044943974731415566) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 107213927022636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154988) (lf 123156577386574) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 102762974726246480931749908) (lf 107762541953056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986815033) (lf 738672805482364950) (lf 7986815033) (lf 7986815033))) (node (node (lf 47832447000599) (lf 123158389325896) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 8265096203806836424750) (lf 35737953542169) (lf 35737953542169)) (node (lf 999920077649821850) (lf 1099005862830047336) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3375389) (lf 1062963868517138464) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 7822203197156533583896) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1135012667535720512) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 9076861008551869251592) (lf 15906709733) (lf 15906709733)) (node (lf 3408201) (lf 114362497499184) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9463472261) (lf 83570400452632) (lf 9003083094431732973676) (lf 9463472261)) (node (lf 26941055131685) (lf 954849988193189918) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 85221546655756) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 828743699054985236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961448981879698046982) (lf 819754099167117364) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325524299813) (lf 819749695013699628) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 1062939682415673380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104597410012) (lf 1044943975268286486) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1253401) (lf 116554004594755) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 918833285130944564) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1135030266232471756) (lf 6051207670890045292552) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227941) (lf 108862657396772) (lf 3227941) (lf 3227941))) (node (node (lf 53328528793625) (lf 864774696573861912) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953567416) (lf 105560633163840) (lf 12953567416) (lf 12953567416)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 1071984262045827120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 86866653634590) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 95668786495534) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879407095822) (lf 747682759824424974) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16577880275) (lf 1062930883168043028) (lf 16577880275) (lf 16577880275))) (node (node (lf 13959807116) (lf 1135006073083625524) (lf 13959807116) (lf 13959807116)) (node (lf 1499191) (lf 918828889500385324) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 118757658394672) (lf 53332287348761) (lf 53332287348761)) (node (lf 925793) (lf 91262686642208) (lf 925793) (lf 925793))) (node (node (lf 31338296188937) (lf 1135030259721961539) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564827) (lf 98963563397172) (lf 1564827) (lf 1564827)) (node (lf 123709958095064) (lf 891802895299936264) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457327) (lf 1098987171736354852) (lf 3457327) (lf 3457327))) (node (node (lf 95119098552453) (lf 954846689658306584) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 138546787516488) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542568) (lf 1098987170125742092) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408225) (lf 9076861034940148318264) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989884648439812) (lf 107215269986368) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91277957943849737030778894) (lf 954868685393788992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15034097868) (lf 1044920335634071572) (lf 15034097868) (lf 15034097868)) (node (lf 1135041812513980596) (lf 8560262109091584475156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108257235091) (lf 1008911876090257472) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 810743597954924590) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 114362498113616) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 972878680487821344) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007049) (lf 774711505085366296) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980123837) (lf 8265060179407863906358) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 8707745983091911983112) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 8707836071577133973542) (lf 3506487) (lf 3506487))) (node (node (lf 96218610196615) (lf 6641602572536254922782) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 123152819290190) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722466349) (lf 1107963581577822222) (lf 62129722466349) (lf 62129722466349)) (node (lf 3449251) (lf 9076861041537218084932) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 1098992671576195152) (lf 155659)) (node (lf 8486285992611741450374) (lf 9297933719155262193694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 1008922872280514644) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623227781164) (lf 7969732108252646506510) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10268778629) (lf 11275624534) (lf 10268778629) (lf 10268778629)) (node (lf 1071952929991475342) (lf 112161460944968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 738675561106538518) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 9003074038853966594068) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 1135012670153392192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 7527136368864564609070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844770111562) (lf 130855172530286) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3326223) (lf 972885277557686304) (lf 3326223) (lf 3326223))) (node (node (lf 972878684850651272) (lf 1008898685709058072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 1008906378532274230) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1071965572093034504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 108863999639600) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 89620398800920) (lf 9003056057440805912656) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 8265006123018195828766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 882790748243132424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61029808201775) (lf 8781623034677966864398) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9887797121270128132100) (lf 107213927071788) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 11275206742) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 118755510911008) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852597305) (lf 936831191234248726) (lf 7852597305) (lf 7852597305))) (node (node (lf 87421443301511) (lf 112155421147203) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974313) (lf 9298167915131978907694) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369941) (lf 639585917098639368) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 1062977062656868384) (lf 3522845) (lf 3522845))) (node (node (lf 10551960982613844549646) (lf 7084360455804573614104) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1581121) (lf 918839884616663104) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 738667307118886924) (lf 15906676933) (lf 15906676933)) (node (lf 3440973) (lf 134153707094064) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 92369916772382) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 86868935491614) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695729) (lf 1044916484389994516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480967) (lf 98961281540148) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740197) (lf 864785691690139692) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856315822162) (lf 108862792491046) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577847487) (lf 8560262110191096102934) (lf 16577847487) (lf 16577847487))) (node (node (lf 18143619768329) (lf 1135023665269669972) (lf 18143619768329) (lf 18143619768329)) (node (lf 499755) (lf 1135006070465953844) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 9002686722688942260232) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 1107975676205858852) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 954846689523990552) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 954875276826345544) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 936825693676109836) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 7674728341350577111096) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 864790095776448564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434573) (lf 1044920335231418382) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 8707691946493453205524) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1008906378532118582) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 954857686519414828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 882806692436803640) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 13287948320) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 756691609017630744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 936823494652854280) (lf 843843) (lf 843843)) (node (lf 3244337) (lf 9003074047650059616292) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565637) (lf 1134990677303279640) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 9298113888429124780108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235)) (node (lf 3228009) (lf 1071965576119566404) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1098997069622706264) (lf 1204357)) (node (lf 92919941079177) (lf 810734799177547806) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1135030259722092640) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 7969741115451901263886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 756688309476966532) (lf 138549740724348) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688749) (lf 123156577386568) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 108862054252566) (lf 64327403610181) (lf 64327403610181)) (node (lf 974965) (lf 828744798566613014) (lf 974965) (lf 974965))) (node (node (lf 954862087049461892) (lf 10939383880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1044949473161969744) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 114362497499168) (lf 3211543) (lf 3211543))) (node (node (lf 2214764557) (lf 8264916047727113371672) (lf 2214764557) (lf 2214764557)) (node (lf 4228309023) (lf 1135007169977909302) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 8781587002582412951560) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 936856480001851440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 954870333587488792) (lf 9003083079038570184784) (lf 2483101701)) (node (lf 11745468587) (lf 86868935376926) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 1044920334828765192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 891795199523733524) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13758472325) (lf 1135001675037114412) (lf 13758472325) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 7527055302971760164908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 134150821412896) (lf 134704738771141) (lf 134704738771141)) (node (lf 729145) (lf 8560117995003019984918) (lf 729145) (lf 729145))) (node (node (lf 100615985488007) (lf 112163273179212) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107875993) (lf 819754095744565300) (lf 101717107875993) (lf 101717107875993)) (node (lf 1024093) (lf 891794099206782984) (lf 1024093) (lf 1024093)) (node (lf 3473695) (lf 1108015258624950304) (lf 3473695) (lf 3473695))) (node (node (lf 999903581552459926) (lf 810731503327019032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543137) (lf 105560633098304) (lf 4362543137) (lf 4362543137)) (node (lf 15369543845) (lf 1044912086343483404) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 1062963868517138480) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 878297595452440606) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 783720904437121068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1062934733606715404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161873) (lf 738671705970737172) (lf 7584161873) (lf 7584161873))) (node (node (lf 9597722761) (lf 98961818411060) (lf 9597722761) (lf 9597722761)) (node (lf 134702322458773) (lf 954857684640268332) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856315822102) (lf 1071947981182058534) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 15973728446) (lf 8781695096670051434518) (lf 15973728446) (lf 15973728446))) (node (node (lf 48929945346057) (lf 7516897347) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751533025017898) (lf 9298077846437966217268) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826975) (lf 108860778217480) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 7969876235535350530084) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 918817892102406168) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 138546787237960) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 8560117989505461846028) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 1062958376059502648) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 1134996726899245086) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 98967321706548) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418185) (lf 85222083526676) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329169461) (lf 972886381096009748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 105557948653632) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1135001672419557420) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493337) (lf 108864805756996) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 129749620228128) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507029) (lf 7084261376612771282968) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 9298023804341949300790) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1071931485487235080) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 972868784883105830) (lf 3391797) (lf 3391797))) (node (node (lf 8412526037914533249156) (lf 774711505488019486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356253318) (lf 1008918474234003532) (lf 13356253318) (lf 13356253318)) (node (lf 16040943787) (lf 9002677718788222386190) (lf 16040943787) (lf 16040943787)) (node (lf 3244397) (lf 8707800059272789360708) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 774708756306296856) (lf 1071986466974711916) (lf 1204359)) (node (lf 128104447402121) (lf 819741998432305182) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 698136016694919176) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 891820487888896014) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476787339) (lf 819749701120606252) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678124) (lf 112161461239884) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762089264516544363790356) (lf 91269867290656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974953) (lf 1044917583901622294) (lf 974953) (lf 974953))) (node (node (lf 30238650343447) (lf 116561319460936) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 95665028399150) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1062968269717995608) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 134153707094048) (lf 3424537) (lf 3424537))) (node (node (lf 1279072875734892564) (lf 7084333434206809341976) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 12953575583) (lf 105558888218688) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 8781695088973470040072) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 1071964470836232240) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 1008889885857701912) (lf 9076861052532334362712) (lf 2483200005)) (node (lf 15772016811) (lf 9298077834343338311710) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 698136016963354636) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 738671705165398036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 918841538044854318) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 882795697320525860) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566573) (lf 9002893895968383074326) (lf 8389566573) (lf 8389566573))) (node (node (lf 819738705199775878) (lf 123151745400899) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288604825) (lf 8265006135112823734324) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832804045) (lf 8781316786604770230280) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 891803996690628644) (lf 3277089) (lf 3277089))) (node (node (lf 4362346527) (lf 819738702581776408) (lf 4362346527) (lf 4362346527)) (node (lf 106115624304824) (lf 954868681635692608) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535)) (node (lf 3539279) (lf 1044953867785797680) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 86866250981406) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 94569275195436) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588720623630) (lf 698140415144149006) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7986913395) (lf 9002758786880050085908) (lf 7986913395) (lf 7986913395))) (node (node (lf 9530605704) (lf 98966986162228) (lf 9530605704) (lf 9530605704)) (node (lf 9002839869819446395028) (lf 7822338316140471222316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 107762541953072) (lf 5973401685) (lf 5973401685)) (node (lf 1024065) (lf 1062939679260966944) (lf 1024065) (lf 1024065))) (node (node (lf 31337759285257) (lf 123152819290179) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 8265096207105371308084) (lf 1548443) (lf 1548443)) (node (lf 123710025179345) (lf 1062924286098145288) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 1044943976207810596) (lf 3522861) (lf 3522861))) (node (node (lf 10773348927598900822020) (lf 1008889885857792024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 7516897352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 972886380559138828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473755) (lf 8707800052675719594040) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 95668787241006) (lf 1122313) (lf 1122313)) (node (lf 91276186993368266130636814) (lf 105564391145536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396716473473078771788) (lf 882790749048438804) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104664461493) (lf 8560226080294565445652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 954868679756505152) (lf 5704687637) (lf 5704687637)) (node (lf 135802505339063) (lf 810743595270570030) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564360344) (lf 1062957274601717828) (lf 14564360344) (lf 14564360344)) (node (lf 3178761) (lf 882806686598234144) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 711652309779857432) (lf 101715094446217) (lf 101715094446217)) (node (lf 1024061) (lf 1008906378532159542) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1044943976342028326) (lf 3359031) (lf 3359031))) (node (node (lf 10847144907794593103878) (lf 92369580523550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 116555749425230) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129722712109) (lf 78068547059726) (lf 62129722712109) (lf 62129722712109)) (node (lf 3482023) (lf 8707836088069808390212) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 810737553325326360) (lf 1108019662040252532) (lf 1335435)) (node (lf 128105521160329) (lf 7527136360068471586846) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162629) (lf 738675560167014408) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 1062958373240930318) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 11275206734) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 107760394469408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958569) (lf 6789140491931134230550) (lf 958569) (lf 958569))) (node (node (lf 47832447049751) (lf 13087146056) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 954858786031042606) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1071986464089030764) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 1107999865461932064) (lf 3391773) (lf 3391773))) (node (node (lf 18144022421519) (lf 8264925054926368129048) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564855) (lf 918839882334961728) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 8559928838321111941132) (lf 16443580645) (lf 16443580645)) (node (lf 3424585) (lf 118760544075824) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 107212585173016) (lf 9076870070726705397868) (lf 10000343173)) (node (lf 24741897609229) (lf 8265096195010743402526) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 738675560435449868) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210993) (lf 882786895388737556) (lf 7584210993) (lf 7584210993))) (node (node (lf 9961593105863866925062) (lf 98966985834548) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1071946881670430756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104597409980) (lf 1062958373777801238) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 18143619768341) (lf 1008922871206674499) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495894168) (lf 98961281581108) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826911) (lf 675614714117668872) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 972867685371478052) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 864774697110732824) (lf 4362346521) (lf 4362346521)) (node (lf 12953551032) (lf 1135012667535835200) (lf 12953551032) (lf 12953551032)) (node (lf 16577798375) (lf 9002749775282748817420) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 1071986461069115440) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617434119) (lf 954849988058832926) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 918829992770109486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339945998) (lf 85221681004558) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1098959680723877908) (lf 16577880243) (lf 16577880243))) (node (node (lf 13959807112) (lf 1135006070465912884) (lf 13959807112) (lf 13959807112)) (node (lf 31339772698647) (lf 9298077842039919706156) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 127553751547952) (lf 5973401673) (lf 5973401673)) (node (lf 925761) (lf 1071947978161569824) (lf 925761) (lf 925761))) (node (node (lf 48930482233353) (lf 1135030264486920288) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466539) (lf 1008905280094470196) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 9002749773083725561864) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506479) (lf 8560226089090658467876) (lf 3506479) (lf 3506479))) (node (node (lf 125905692598437) (lf 8265096191712208519192) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 1008918473160114252) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542568) (lf 8707800028486463782924) (lf 128108541542568) (lf 128108541542568)) (node (lf 3514795) (lf 936857587298205764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989885655097350) (lf 13087604808) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 131403384971407) (lf 105564391260224) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1062934734143586324) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 9002983966861419020308) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516071190661) (lf 1008913531800387648) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 819750794525327406) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 118760544624728) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 1062950674377408544) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 783718704340123672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 918834387058524214) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 936857583271673864) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 8781623047872106397734) (lf 3359035) (lf 3359035))) (node (node (lf 127005338443943) (lf 7084324430306089467934) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 1135030259721961550) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 738668407435853838) (lf 68726792233005) (lf 68726792233005)) (node (lf 3187075) (lf 972891882009591888) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 1044953874094162008) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 8264925058224903012382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 1135023662652325972) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 8560027918612425900046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520453) (lf 123156577935456) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 11274928200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089987672217763986) (lf 747682760361295894) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577880247) (lf 9076861015148939018260) (lf 16577880247) (lf 16577880247))) (node (node (lf 954846693886673028) (lf 1135012667535679552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 864786791201767470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 134153707413620) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 1044942872669356064) (lf 3195157) (lf 3195157))) (node (node (lf 1302683) (lf 92369178198040) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 100063075024950) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1098987169857306632) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 936849882931986480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 107212584845336) (lf 8781713142954398154832) (lf 1089541)) (node (lf 1044936279962452104) (lf 864777997390446622) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344237589254090412032012) (lf 108862054137864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110620845065368920025317422) (lf 8707908115977032499214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988683) (lf 94568939651116) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 123156577517664) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 127553751547936) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852466233) (lf 1044917583901753366) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615985504407) (lf 112163272900684) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 1135002771931398190) (lf 101717107974297) (lf 101717107974297)) (node (lf 761941) (lf 5534689829625983565832) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 1071984262045827104) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777367054) (lf 810731500642664472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575921) (lf 9298077853035035983936) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 76969035431948) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 135253218738224) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 107213659291678) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1008893185466564638) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 108862054170636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194641) (lf 1062930883167911956) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222791) (lf 954862087988478004) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996333166656897046) (lf 936839992360697894) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16510730462) (lf 8707836062781040951318) (lf 16510730462) (lf 16510730462))) (node (node (lf 31338296188951) (lf 1135023662652096579) (lf 31338296188951) (lf 31338296188951)) (node (lf 1007677) (lf 918833285802065972) (lf 1007677) (lf 1007677)) (node (lf 6375989279) (lf 74770012176392) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 891813892295426084) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 1008889885857742872) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 112155958018120) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 972854491231944716) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 936857586492899384) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134610055) (lf 89620801781790) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 98967321378868) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 1062934733740933134) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566517) (lf 891820488291549204) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9298113870836938735660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 108864000450616) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 114354578391072) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107194376) (lf 6346391613663047041048) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362575925) (lf 7822284278442500816950) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 972852292208689160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260721) (lf 9076861023945032040484) (lf 3260721) (lf 3260721))) (node (node (lf 6641602578041397330052) (lf 1008889886931681304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 1008918473160179788) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 9076861010750892507148) (lf 15906726091) (lf 15906726091)) (node (lf 3309929) (lf 1098987173883838532) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 734173610880778264) (lf 1062977068696698984) (lf 1335429)) (node (lf 128104447402149) (lf 810734800117071902) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 10402881584) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 108861181001742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 11275206728) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1044920335768289302) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913385) (lf 882787994900365334) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087250813060) (lf 5235081283) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 864786793483468846) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1062963871671484496) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 118760544075808) (lf 3277079) (lf 3277079))) (node (node (lf 6241394709) (lf 774702706307989528) (lf 6241394709) (lf 6241394709)) (node (lf 4228243487) (lf 918839882200711232) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 8560262102494514708488) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 972885277557686320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 89620398915608) (lf 9076870055333542608976) (lf 4630585349)) (node (lf 11611234443) (lf 1134993975838048286) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 1062934733338279944) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 7969669061156398088212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758734477) (lf 1135014320024813612) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 783720900679024684) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 747687708499165220) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872483031964266987576) (lf 9076626829067826954262) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 6715326495144419672198) (lf 1135019264605519939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703145) (lf 864790089333997620) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 7969660047360073564168) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 1108016358136594464) (lf 3490079) (lf 3490079))) (node (node (lf 999903581552459918) (lf 9297969744653746339864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362477601) (lf 1135012667535769664) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 1062926485121400844) (lf 1892455) (lf 1892455)) (node (lf 3440975) (lf 1071971067906097200) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7231862348606289805445) (lf 810737553727979550) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 864785697729937452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1071941932861472780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161841) (lf 891802896105242644) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026924173) (lf 1008905283517022260) (lf 14026924173) (lf 14026924173)) (node (lf 6936804533563976614036) (lf 1008900880974020652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 1098969578946330662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135255903944894) (lf 9076861016248450646038) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 18143619751945) (lf 138546787303491) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 98961818501172) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 936823494652723208) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8560172045895129923620) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 8265060162915189489688) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 116555749425224) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 8707691942095406694412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 1071965575314260024) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 1135014319085289502) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 864791195288076342) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 738675560972320788) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576213) (lf 1044943975134068756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3556974613) (lf 107215269199936) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669491) (lf 1008900882047959084) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034163412) (lf 108864805494852) (lf 15034163412) (lf 15034163412)) (node (lf 3514795) (lf 130849266073632) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 711652308840333336) (lf 101715094462601) (lf 101715094462601)) (node (lf 499765) (lf 918834384642572342) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 1098953083654111240) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 7674674288259443916838) (lf 3424565) (lf 3424565))) (node (node (lf 8412526040113556504708) (lf 783718704742776862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 9298167931624653324364) (lf 126457193447558) (lf 126457193447558)) (node (lf 15772246187) (lf 6051207674188580175886) (lf 15772246187) (lf 15772246187)) (node (lf 3309933) (lf 8781587035567761784900) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335431) (lf 878296495538143256) (lf 1099008064738984044) (lf 1335431)) (node (lf 101716168319113) (lf 8264961087021922041886) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053954476615417994) (lf 698139315229851656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 8560172033800502018062) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624270987) (lf 878307491996762156) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660497452) (lf 1135019267558703180) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400632852) (lf 10402267168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974937) (lf 1062931982679539734) (lf 974937) (lf 974937))) (node (node (lf 47830836387863) (lf 5771952195) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 1135002771931070510) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 1062977065811017832) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 135253218738208) (lf 3490073) (lf 3490073))) (node (node (lf 1279072875734892556) (lf 783709902878392344) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 1581247) (lf 1008911876090298432) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 8781713103371979554824) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 1098986069003108400) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 1008913529116033048) (lf 8781713156148537688168) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1008893184392675358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 698139315498287116) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211049) (lf 747678904554356756) (lf 7584211049) (lf 7584211049))) (node (node (lf 25840603750411) (lf 1008913530592428078) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 810742498443296812) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 108862658273316) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 936857584211197974) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 819742003801809030) (lf 13087146062) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 864792845495992488) (lf 864790092018352180) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353237) (lf 9002677715489687502856) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 828752495148138532) (lf 3178789) (lf 3178789))) (node (node (lf 6509830175) (lf 864774696171208728) (lf 6509830175) (lf 6509830175)) (node (lf 106115624304824) (lf 9298113881832055013440) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 891802895568371724) (lf 7449927719) (lf 7449927719)) (node (lf 3244369) (lf 1071975465952673840) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 918841536971112478) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 1135001675372658732) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551566) (lf 85221680873486) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577896691) (lf 936830091722620948) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358739894408) (lf 98963563241524) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857884217955877012) (lf 918828887755554860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 13288824880) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389533793) (lf 1098968476816801824) (lf 8389533793) (lf 8389533793))) (node (node (lf 48929945329673) (lf 123158389456992) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 954862084565925940) (lf 1564851) (lf 1564851)) (node (lf 123709890961617) (lf 1107960283042938888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359023) (lf 1062958374717325348) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044026257412) (lf 83570400542744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 138546787303496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249700) (lf 1044943974597197836) (lf 15638249700) (lf 15638249700)) (node (lf 3318163) (lf 8781587028970692018232) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496369373188) (lf 98967322124340) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943850287122169894) (lf 918839888374759488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078755400) (lf 108862054236180) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104664330421) (lf 8707800032884510294036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83418980840614172431630340) (lf 105558888177728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 7822230230848925761582) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163352) (lf 1071964473856475204) (lf 15034163352) (lf 15034163352)) (node (lf 3211529) (lf 108863999639584) (lf 3211529) (lf 3211529))) (node (node (lf 119307280490633) (lf 8264852997332330070040) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 100063074910262) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 891820487486242824) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 1062958374851543078) (lf 3408183) (lf 3408183))) (node (node (lf 10847144912192639614982) (lf 1008898686111711262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 123151745466446) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 108861180870670) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 8707908145663846449220) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 819744752580083736) (lf 8707836094666878156880) (lf 1597579)) (node (lf 828755251310133384) (lf 864777995108745246) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388872717) (lf 747682759421771784) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1098987170259959822) (lf 1957999) (lf 1957999))) (node (node (lf 3020005387) (lf 918841537910636588) (lf 3020005387) (lf 3020005387)) (node (lf 3691421747) (lf 138549740404814) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 13288824864) (lf 119311307530437) (lf 119311307530437)) (node (lf 958553) (lf 891802896239460374) (lf 958553) (lf 958553))) (node (node (lf 84022336846697872777953286) (lf 138546787188803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825639449) (lf 1008901980485763118) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 1099008061853302892) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 1044953867785797664) (lf 3440925) (lf 3440925))) (node (node (lf 52229017165847) (lf 783709905562746904) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819226783) (lf 7822338327135587500096) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 666609712812425228) (lf 15638241477) (lf 15638241477)) (node (lf 3457353) (lf 127556637229104) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 1134996726496591896) (lf 9076897092324469669996) (lf 11074084997)) (node (lf 59926403964941) (lf 954849989938020382) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 747682759690207244) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 108861583523860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593105864873598982) (lf 107214463893556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93089501971846011145191444) (lf 819749697698054188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 1098968479434702884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104597278908) (lf 7969930271034297679894) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 13745439023113) (lf 1008922877850550356) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845361676440) (lf 954862082686779444) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338135) (lf 891795198718427144) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 1044925280483147812) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 8265006119719660945432) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 1008911877164236864) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 828739301008605196) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 1108015258624950320) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 86867190505502) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 95668786544686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 882790748645785614) (lf 1712209) (lf 1712209)) (node (lf 1108019665060905138) (lf 891813891221684244) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13959790728) (lf 864791188510081078) (lf 13959790728) (lf 13959790728)) (node (lf 65424767508503) (lf 1008900880974069804) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 129752774836272) (lf 48934106505241) (lf 48934106505241)) (node (lf 794689) (lf 1107976775717404704) (lf 794689) (lf 794689))) (node (node (lf 48932092911641) (lf 138549404860528) (lf 48932092911641) (lf 48932092911641)) (node (lf 1466523) (lf 9298167918430513791028) (lf 1466523) (lf 1466523)) (node (lf 123709958062288) (lf 891803994811580424) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522863) (lf 9076734923155465437220) (lf 3522863) (lf 3522863))) (node (node (lf 99517145063557) (lf 954846691403137048) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 112157702864972) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638249640) (lf 8781587004781436207116) (lf 15638249640) (lf 15638249640)) (node (lf 3342691) (lf 972886384317235268) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188989885655097348) (lf 112161461657676) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 131403384938639) (lf 1008911880922333248) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1071941933398343700) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 8707908119275567382548) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 105564055928896) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 8264961095818015064110) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 127556637646952) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 1107986671322202144) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 810740302104395800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091061) (lf 1008906378532208694) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 972886380290703368) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 8707908129171172032550) (lf 3391803) (lf 3391803))) (node (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 138546787516494) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 6789140487533087719438) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3219847) (lf 1044949476047650896) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1062968272603676760) (lf 1106053)) (node (lf 8486322024707295297670) (lf 783713204097630238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098593321028) (lf 123152819290198) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 139104127639725) (lf 9002749776382260445198) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92919001325701) (lf 123158389915744) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664227982) (lf 116559507521608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 85222217875478) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 738672804677025814) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087250813074) (lf 1135014321366990912) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 134153707151476) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1098986069003108384) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 7084324427007554584600) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 1008906379606097974) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1107994369112064008) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 1062950674377408560) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 918841536568459288) (lf 9003074071839315427408) (lf 872488965)) (node (lf 1400875) (lf 9298023791147809767454) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 936833943771676680) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 9076861011850404134926) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472331) (lf 94565516730412) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 1135030262674980960) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 129752774836256) (lf 134705007239381) (lf 134705007239381)) (node (lf 860249) (lf 1071939182068629526) (lf 860249) (lf 860249))) (node (node (lf 100615582834823) (lf 112155958018115) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719529) (lf 7084369478396991160372) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 666607513789169672) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 1108013059601661984) (lf 3408159) (lf 3408159))) (node (node (lf 855771350710796430) (lf 810731501045317656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953509409) (lf 954868679756595264) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443547845) (lf 108861046652940) (lf 16443547845) (lf 16443547845)) (node (lf 3539277) (lf 972891874627551280) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074183301) (lf 774708756708950046) (lf 11074183301) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 9298167906335885885470) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 936833944040112140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194609) (lf 1098959680723746836) (lf 7584194609) (lf 7584194609))) (node (node (lf 11745353871) (lf 954862082686738484) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 864785693971841068) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1044926383417786406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510730430) (lf 8781623039076013375510) (lf 16510730430) (lf 16510730430))) (node (node (lf 48930482233367) (lf 123151745466435) (lf 48930482233367) (lf 48930482233367)) (node (lf 516147) (lf 8265060178308352278580) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 828737101985218568) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 8707691955289546227748) (lf 3260711) (lf 3260711))) (node (node (lf 1351843) (lf 83570400493592) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1135019264605519944) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1044912086343614476) (lf 16577781959) (lf 16577781959)) (node (lf 3473751) (lf 972886383511928888) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208351879) (lf 86868935335966) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 954862088324022324) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 1071941932995690510) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852564533) (lf 8560172037099036901396) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 100063074869302) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 1008900880974135340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288921) (lf 1062950677531951160) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 118753161773088) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 6420178589958019465240) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1044909887320358920) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 108862791614502) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113757855906) (lf 9298167903037351002136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 112157702930508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726059) (lf 666610812324053006) (lf 15906726059) (lf 15906726059)) (node (lf 3342697) (lf 1107994373138595908) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 878288798956634136) (lf 1071984267951456360) (lf 1597573)) (node (lf 101716168335497) (lf 8264952079822667284510) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 107762542403652) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 972855590743572494) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 878297596391964716) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 138549740404808) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 1062934734277804054) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913369) (lf 108861717741590) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 13086867528) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 9298023799943902789678) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 1071971070926241872) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 127556637229088) (lf 3375385) (lf 3375385))) (node (node (lf 1279055281669701644) (lf 9297933715856727310360) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12953575607) (lf 105558351347776) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 8707836055084459556872) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 1044942872669356080) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 83568655622168) (lf 8707908156658962727000) (lf 2483134469)) (node (lf 15772000427) (lf 8265060166213724373022) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 1071941932593037320) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211053) (lf 8559964871516177481748) (lf 7584211053) (lf 7584211053))) (node (node (lf 112711552835717) (lf 864786790463569966) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 810742495758942252) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 90170355744804) (lf 134704738771093) (lf 134704738771093)) (node (lf 1024123) (lf 891820488425766934) (lf 1024123) (lf 1024123))) (node (node (lf 711652314142883974) (lf 1135019269370642508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288703129) (lf 7527136372163099492404) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 8559955857719852957704) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 1108019656671526944) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140077751713934) (lf 7084369463003828371480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96716463925156082222497824) (lf 954868679890862144) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449944167) (lf 1107962482066194444) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 1098992666072973360) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 864777994370547742) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 918828893258481708) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 1098963530625744908) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129454063665) (lf 8707601874500905631764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026924169) (lf 1008905279020490804) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759972) (lf 94565516771372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1107976778201088038) (lf 1777753) (lf 1777753)) (node (lf 1024113) (lf 90163174998048) (lf 1024113) (lf 1024113))) (node (node (lf 31338296188949) (lf 123152819290147) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 1008905279020580916) (lf 1548467) (lf 1548467)) (node (lf 53332287299617) (lf 972852292208558088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 936857585150722084) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 918817894384107544) (lf 1351717) (lf 1351717)) (node (lf 42336097181701) (lf 1135023662652096584) (lf 42336097181701) (lf 42336097181701)) (node (lf 1908841) (lf 891820487754678284) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 1098987173078532152) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 94569275613228) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 100066833006646) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 747682760227078164) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664576181) (lf 1062958373643583508) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704458261) (lf 918841539252813888) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091751) (lf 9298167914032467279916) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671256) (lf 936856485035114564) (lf 123159866671256) (lf 123159866671256)) (node (lf 3547567) (lf 134148203610144) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507017) (lf 7526983234382605828120) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 100060793208886) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 891813890416377864) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 936857585284939814) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 819747501761806366) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 1135019264605814860) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986469458493610) (lf 738668406630514702) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3162479) (lf 9002947964452679057476) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597575) (lf 783715955561054232) (lf 1108015263993741420) (lf 1597575)) (node (lf 128105521160357) (lf 819742001116659742) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 698140414741495816) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 972886380693356558) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624500363) (lf 94568939323436) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667154990) (lf 116559507521614) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762974708232082422267924) (lf 101165472088096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974905) (lf 1107967979624333334) (lf 974905) (lf 974905))) (node (node (lf 47830433718279) (lf 123151745351747) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825655833) (lf 918829989012013102) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 1071984265065775208) (lf 1663131) (lf 1663131)) (node (lf 3522841) (lf 1044949469739221024) (lf 3522841) (lf 3522841))) (node (node (lf 1279072875734794252) (lf 783709903281045528) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12819292335) (lf 105560633049152) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 1107993268392067120) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630814725) (lf 89620399128600) (lf 9076861061328427384936) (lf 4630814725)) (node (lf 1417261) (lf 86868935426078) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 698140415009931276) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 81367081943060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43433863667727) (lf 107214061568046) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 1044925283906158628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664527037) (lf 972886381230227478) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 819742003734659206) (lf 138546787237955) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864792845495992472) (lf 9298023803242437673012) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 675614713043927048) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 882795691481890852) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749209) (lf 7527136356769936703512) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953567420) (lf 1008911876090413120) (lf 12953567420) (lf 12953567420)) (node (lf 7986798631) (lf 7969732107153134878732) (lf 7986798631) (lf 7986798631)) (node (lf 3342673) (lf 1062977062656868400) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1543626759) (lf 89620801503262) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 864786797241565230) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 738675560569667598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1044916484390125588) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358739894408) (lf 107214464221236) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424645268) (lf 8265060173910305767468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 114359611818032) (lf 6510288983) (lf 6510288983)) (node (lf 8389533761) (lf 1107975676205760544) (lf 8389533761) (lf 8389533761))) (node (node (lf 48932092846101) (lf 1135030262339436640) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 1008905279020646452) (lf 1564843) (lf 1564843)) (node (lf 1013431976714764496) (lf 738665108900970504) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440943) (lf 1071965573972082724) (lf 3440943) (lf 3440943))) (node (node (lf 99517413531813) (lf 1134990677303214104) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 1135030259721961544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542568) (lf 1062958373106712588) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375457) (lf 8781713129760258621496) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143286557491204) (lf 100066833752118) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122169870) (lf 105564391194688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 936833944576983060) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980628) (lf 9002947938064399990804) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516071190675) (lf 1008911880586788928) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 8264952088618760306734) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 1098986071620747332) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227913) (lf 936849882931986464) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007061) (lf 711652311524687896) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1135007169977581622) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 1098987171870572582) (lf 3424567) (lf 3424567))) (node (node (lf 100617059377319) (lf 92369580851230) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 7516897358) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1071934784021987342) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424633) (lf 9003056050843736145988) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335443) (lf 864774695835664408) (lf 8707908152260916215888) (lf 1335443)) (node (lf 1044936279962468516) (lf 7822284265248361283614) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162573) (lf 85221278351368) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856700463) (lf 8560262105793049591822) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3020005381) (lf 94568939372588) (lf 3020005381) (lf 3020005381)) (node (lf 12282405043) (lf 116559507750996) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771155) (lf 114359611818016) (lf 134704738771155) (lf 134704738771155)) (node (lf 958521) (lf 9002749780780306956310) (lf 958521) (lf 958521))) (node (node (lf 87421443301523) (lf 138551552344136) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 95665028513838) (lf 4362543129) (lf 4362543129)) (node (lf 794717) (lf 1099009161364930670) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 1071975465952673824) (lf 3473693) (lf 3473693))) (node (node (lf 10551960966121102950414) (lf 9297942723055982067736) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1564847) (lf 918839882871832640) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 8707529812508821061644) (lf 15638241445) (lf 15638241445)) (node (lf 3375437) (lf 129755660517424) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 1134990677303123992) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 9298113863140357341214) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 85221546786828) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194665) (lf 936830091722489876) (lf 7584194665) (lf 7584194665))) (node (node (lf 10671480971) (lf 918833290969448500) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 864785691287486508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 91269867372582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104060407996) (lf 8560226081394077073430) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 31337759301653) (lf 116555749425219) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 1008905279020531764) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 7969669054559328321544) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 1071946878650023972) (lf 3326245) (lf 3326245))) (node (node (lf 6510092321) (lf 864774698855563288) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 882782497342357516) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 1108016358136594480) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134560903) (lf 1008895937332641822) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 1008901985317683246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523156041) (lf 108862054187022) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 94565516820524) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 130852286480432) (lf 5973401625) (lf 5973401625)) (node (lf 7584096321) (lf 101158828245024) (lf 7584096321) (lf 7584096321))) (node (node (lf 48932092846089) (lf 138546787516483) (lf 48932092846089) (lf 48932092846089)) (node (lf 1400987) (lf 1135006070466281524) (lf 1400987) (lf 1400987)) (node (lf 123709823844560) (lf 882780298319101960) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178801) (lf 8560262117887677497380) (lf 3178801) (lf 3178801))) (node (node (lf 99517413499013) (lf 1008889885857857560) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 1135019264605536332) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638233256) (lf 8707836057283482812428) (lf 15638233256) (lf 15638233256)) (node (lf 3178857) (lf 1044943978355294276) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10268778631) (lf 112163273637964) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 105564391473216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 1098963531162615828) (lf 16309199059) (lf 16309199059)) (node (lf 1135041811574325428) (lf 8781695095570539806740) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136316053) (lf 105560633008192) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 819750797209681966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 127556637384808) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 108864805044256) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667668) (lf 864783497632940056) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 100063074959414) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 1044943974328762376) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 9076861025044543668262) (lf 3440955) (lf 3440955))) (node (node (lf 100617059360903) (lf 8264916051025648255006) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 1008922871206690900) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016382146554406048989228) (lf 7231862345302922264590) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375485) (lf 1062963874557165648) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p27944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4646036873ea31f128428c505f878a417a8c6c53309751ff62de8307878a0c1a3fdc5bd0e190fb62de83c500de0fb23f4c7fd0fd11bfe3fd86fea2d3090c2c7842122d1462e87c8294a2d705c48b55189803203228b9c1c522e5461e01d808aa30b16748a747418e821fec3798074a30714b48a9c5470ab5000e001811ca29f12b48a7477b90161dec1a54f5b9eb6454c7a780170b7a0fa28c0c5bd225945fe1ca83b6a2fb25b48be8994a29307148a4517d873a069a8bdc59900f545e62bc862a89830e546ee44bd897a141c26051778a92156a1f2c3c307c945d62b4862aa2e707cc14b90f9a1f21d028b8c35104fd45be1a783b0a2db16fc109878e8e131fec38451638786458a8b5c2f9026145a62f085fea2cf120428c51658aea15dc0115163808a11041f151618a1e156a102c1c90409457e2de878f8b3a176a03bc78f00ed01f600c80b080f7178c30a400180f6000403e515d85ee08128adc3bd005a0f528acc5e30c5542fe0b490bea2af16e43155155846e18528a7c3c3229d44f689e8610a2a73d6c39f8f4ea1ff1c6c393478fa1fe1e3a8a8c1c50b6e0b7c0fa514f80920f928a6c3a10a961b228a5c3c30b3a0f928a4c26703e5439602090e4a28f0e848a2c54b0355042625782c90211450e34485c1085545062878442a27f09a40f9513d8af219da3fbc3c50fed44ee0379098a273169c25590f4a09b0f0c82647d585be1d1a37cc7d50df144de0b7805f01150fbe2e3830780c60fba182c30506aa0c1a89ac59b0bb543a60e190e88e8f07143a35133838a099c0f980b90e031d143fa8700a263002c003812ca25f001c09747478b66016c0fa470d878a0fa216bc7470fe21c32169c2d7069e0b4a846c06f211944b62ce85d49df30e6c364467f826a38e40aa8ef8826b054c0af8e40826304d400981308cf70384081461b8cfe15ac33d46178c3615a430b512b869a1b2a3a8c7f30ea144a6332866917691d4e3c68752a24f08a413b51258b5607b2252c4a50a310bce32a8678835b0d4c1a6854903590bb617982ed06c1081e1cc839d040d448e1cb82fea2431604011511f81c204ba3f3c7850fcd07460e1802f048a074288ec6550cf93eb67d58fad0c5a3ea288dc393076d41a60c290690a3144660e491178b92081a2afc35106ae0eda2aec55f0a0a15723c1c34b0f1a1e0a3bbc7f90eed445623f865ca227072c1168022a22337741998102a21f0e441d8510d86a60d7c12c510b839217142c15109838a050c16f807503ea441e82486f2a20b039c2425103893a43d2880c0790e6f1cdc87fc7fd0de91d8e3fa8762a1fb174c0f990fba0921f7a87cc7fb0ebd43de40187bd8ff21ef287ac3c30fef00fc1f241d5838642140ea46e98dd21fda1e9c3bd07a543ce0e181d0a1e3329463c814d027630ac02f8c8c982f43c460b813b182943c60a6814318d143be2dc85d4a1db0ef42c583f507a543ae32b8518a1d30acc2c6803303a5439e33a86bca1cb038408250e38a960e84365505187324142870c38b0226068286fc38d016e068a86ec6710cda160a0d5c185035513ee1ca85470d9217041bc85310d7e178c086442b8a8e436a213c42709f610aa86dc3950d95436626390d7a1161ca286ac9e521a71b3c4f350d18a6e1afa086c6bd0d7e19542d08582820f041c005810c8777071c01e85a9058e08540f543b987760d341dc46e380920f82370c0050dc61b82867c5e908290fc603683f08e271fe438943f1878a171c1f850cd873e1b32865c59d07bd43262cf820d0bb1431e2c681d089630e6c36344a3894612c428c50c58caa0be434450c3854e0d82860c29f060142fe0708132a17b0f0c0e3804b00451c163fe87048fdf1fec3f74c6798ce146285dc5ab00960f8a3c9c7d50f2542e63fe8736a16f195434450b5855a0cda39fc5bd21351b9e373873e8133062404c43eb878a0faa859c5c32163172c14050a1803204da392d0a10e4942be22990ad8dd61caa855c5a50c2942a610385c5214f172436650a58392081a851c0e10259428640587d6a13f03e407e8022a13b08ac142509b878a0fc284cc3c50b960fc237ec7f50df9425e1bc83b68f53202c3d447078fe21c1a3f5c7f50fd5425632a86768ee314bc22246ef8dde1dc2849c53121230df435f508f8ffa1e3a846c5cb04091f0640587c08f5f1c6c3ec46eb8dd61eba3a7c8010e9d422684484cc8f931f6c3e4508b8dd21f12844c7c90fb61de2843c7770ff21eb2842c7930faa1cf2841c76d0ff21c72840c78f0ffa1f8283fc76d0ff2200a83ec6e90eee0b9283dc22b050141e62dd85d48bbf166c33c85730ba917762ee85670bbd201e3768806a0ef0ddc1d85075865e1c82839c1cb039a0d82838c22b04bd41be1c19054a0db1e2438dc8010e3541ae0eb837b04b141a607381aa8ed720043b55067878e0f2428c5065853a0b02831c4d308fa1252830c47d098d417e03683eca0bb0a7c82dc22b06f60d8282cc52b0325415e18f831b13491bc637887c1098d415614e82e4a0a70cac0c05051830a04940d5504f8b361752826c5a707c9412e39a90498ff61d023aec6ef0eb91d663f987588eab202c3aa504781c2008a822c1850359410e3c3904190161c92396c7db0e593776196872186ea0ec2376c6ed0e41370e6ed8dc30c66377281fc5790ae206140d581250d11) (q (ReplayFast.packedGroup 6 0x66c0a28057239a3ccc0e082db04ce1cc482481f085af0b5c42b81791d3602246f78dfd1bf60e9c1dc8a729d37215c8d782d709de05e474e8ed11e8a066c0448f39074e27cc5398e4d8726069a42bd1af1c0213bc16b91af01123d3c74e8ed1239a066c54591d113e51e3e8de80d88e670e640d3470b891a46fa16bc13909de3d3c3998f4b02ea05e48d791c11c023a7402b8ed103363d1416b821300c216fc102913505b23d247268f5901be00d415b848f023a03d4382870a85af3d2c0bc8175235e3d1474e8e011da2066c02b81391c9a3ccc06f82db1e72047413382d703e11cce7a787331c02018c39f91c88e6703648b183c300723d3c8d7878f02ea05cc768880b1e8a16741f283e301f2022403f80a70e660724011478fa35e036401c84ef1e9e1e3c0bc913910ae16741f2910309d63b442ce8e9b00720f8c1e1819b011201fc05385db0aee16e40118f5701d20d3c1aa83b1034e28740df8a349d373a6c74f80890d22176c2dd8ea090af1e3c89c91af02f23d148e28f528f1f46bc06c83c3007213bc7a78ed102fe202c74e819b043616741f283e310ae1e3c7ab48578a66202c0bf821b10ae01fc405821b0072029c884802290af15dc42b9135229206a2884c48101d20d3c1aa82a505420edc19a4f5f8f6a1e427a5d10900c61cfc8dd8f4b07ea3d7a8e8c5490351473e6da8ed1031639328e6cf510a9e3b427abc44f1ead472e25a904c8f1f16e43c751c99c0a380c0bc91391bfa1a8c70351c7996a14628e2c6a31eb113be27791c3807203622ecc5990bb14206840916ca1f743ec8b651c19ea60fd47a451bb87fe0fcc7a644ef80be13bc1f591bb2382086c7a251bb80be0fac27791bb2383022c0b68f44a37b46f47a751bfa2da162c01a87e1211e0f528decf531c023ccc79c90fd0b66467482487df0ba645b42c38f4922c63d528ddc05f07d613bc7a2820f07d63d3c87e83eb1da23ce47008f531e6616cc02c826723670eb48b9519d80b246728d3c5b303e545b62c585d29bff38141fa8dfe9c07380c1ff8e04934f0a5c87c81f089df13bc4d351698b321752380c70103e144de20e90ec934f017c1f58ed08ebf168c1f144ef80be3d3c1f584ef226e1d7c2ae83eb06163ce47a883a70a9e0ee45ca475f9e9e202c88480d922c645b4399d10910163ce47998e011eaa0e9c13380590c9245cc2d6878e89df017c27780890e660fac1858f39074e46ca399c3eb06163ce47a883a702ba45a2277c73304263d3c02f83eb101605bc1858f391ea60e9c1fa8f4922723d6427791a71c9a0b4c0a782b70772268a277cf59061613bc2568e4d05a6053c15b89a708ca26a2399c05f0e6602243af51b9874e45a23afc3eb06163ce41d3875f236713d48d38e4d029e45a61dc89b48ebf3d3c8b48f508e673d3c02f808901b20c2c1f58f391e6638041d3826700b21ccc27a91a71c9a053c3af51a781c2447c09990c787321d962a490448ebf1d7c23383b9137d1d7e1dc89b88e670e9c8848f5122c6153c0ae8f550c920a5c3af876520921ccc0f890c7038145a62a7815d0aba271205dc0bb0e0207ca405c80b1ea1452628684baa267171410151099ea20fcc7a450fd9e72193c7a950c783320b6409850a9937a06cc4ba506f837e26fa405c3ff1ea5200605a86e08ff3014c88447f580b244ca3f9c5b321f91fc60c291a68fbb072485447db878646ca084c17702111f4e028919c8fa318cc8b447cf80aa45223d8c1c3218d04d60ac813489f713ec21546b58d5e1ad20e9c1c303a50f5e1de83d68f1b0c3483741f1838a07c20f9c1c503e51cbe3c6872e8e471e3439147178f1a1c5a3c2c7db0f611c563ed8714800b1e1400247038f0a1c0a37dc7850df51e963f987a48f3b1fcc3ce479b8ff21e6a3b6c7f90ed91dfe400877e8dcb200437247a190021e823c0c80b0f011dce40587728e671fc439947b58fea1ed22b2c7dd0ac9140e3e885028f9b1f4c28147818f9a140a3bfc7cf0a050d2e3bf834a8efb1e041a546e58efa0d2a002c6e5000946de2e1870c840f07241035125838e44920e8c59103a144161e49104a257151c89550cf878e433a86fc54521bd1b8e1e186e2a0ef0e4483b51b580da0faa865c3c3219543262df90c881d3061c0744235839608d2101c1c9040510561e3841483db071c0f641eb838e07aa0f3c1c703cd07a60e381e887c30f0c1f043e787860f9a155c1cd055512161e4848483cb071c0f241a9830a06a20d7c185035d069e0c281a687c70f0c1f143df87860f7a85dc3c3217546ce21d83e2a3630d6c1ab830084c7047c011425d84ba0d441314f4f9e9e3d6c8d7c06307d546b603191ab8b86426a1f7c3c507dd46a62f18610a2c7168c8b1505d872e41728aec061041e45723a5c7850e9543f60e282690c7243f28d3c1c9040e069a8aec1c922b90fa62e383e88f7720043dd51a5855a03d2836d06d075d468e2e482f7216d12ce0369098894b12cc25251a1838a09c40f943d5877a0f528cfc6350ba507d60e281f4a27f17048ac511780d6072417e91169ebb07247ae508d838a44fa3e2c5030f8a1fe43e84f5d85ea42327adcf4f1eb63d728cec5b322913d767ae85c72337036c8ccc0692135465e2c585af0c72174a8cac375076d45762e4915c9eb71a4c7ad47e78df61f9c2e951938fce1bea8c3c173230d) (ReplayFast.packedGroup 6 0x3d960338e069ebb01948c481369e9700ac88087e68efb3d2c3a447598b6601548d381f5053a0e2413b87590ef93a7e2d9858d0c9e174a702c5470d91215e03491aa9003123c42b47cd8dd61f323bdc0671c091c262d6870c84df15e433e426d8b1a00ac2d980510dea1bcc85c90490f62074c3e991a703ea0a741b5826d04de1dec3a6824a8ac705dc08341c58ae645e208ec6f30e12412437a81c51d3e0b6c06f856303e2200408e42cb8b560b2a05cc0b9236e405a7a5c6f900f13cae023918e9d9b010408540038336000a742c5ab00963822713c06b05ea08126f2c9d508c227926ccc7c309851fbe02283e08fcf163475047e38122433a312c763052917ae2c680e08b1317ac11a44b58b1a16bc31c80571d4112ce013847180a201e21f3c2091eb90b2e02583e481c31f9c03c40b981c202e476640e1a36a405a05cc0e11bca02e46cc802700a60b2c7a580748597405c379904907ce3f6481b903b00de01a416543e787d6405a165cf7f096a389a070cfd9206e02e46cc80e1080610141fe9029202e40cc7fc8045087646e485d83e10b0a159c2d38f65090e12b482f903d00563a1476682bb027a037c07ac0f503a503867ec903701c23d942c6903b0b5e0f9c16586f90fca467a1f3d0170172366402980551d9a12cc7bf42cb88e202e403c8d9881c311c405c8d9901c2389c028807901c2389c81d8fd9206e16bc37986f90fde1f947de863922da174c7fc85610b0a18948dc844f2051038680b806901c202e46cc8fbd07ce015416543e7a07602e46cc8e851e56053400086f320924204165d0991efd038602181c708e2405c1e2903b1fb240dc2d780b91b320b2c713808f00d2008c0708ecd00a601e437c87e5019a40a431b916d0ba63fe42c483e720790b2e02184711f7a02e46cc805120763f6481b85af0c7209ac03c86f70df21d8c3f2829522da174c11b8ff90b124494165903c896b09c48d34471a0763f6481b9017017236640168ff900563d942d591b9205218dc0148e85004a16bc1f3903d0b1211c42e9844f0fca389c37c808f00d2000479590bd02864232238cfd9206e009405c8d9900563d940168ff900523a141f3903d0b1240ec2d786370ba61f8c3da8471082e42ea1f3c5ab096a0b2c1f380ad03d9470625686e2a37b16748dc4fd99fb2405a8ddc049239546e602287daa36710a48bec7a50f9942360708ecc9c9b083472650818b6a42327ecc7071f7a40ec05c8d991c4e46cc8be8fd9237202e46cc80510de601d480b80b91b32464484051b981723664012802b00523d94742918f842e167c16281eaa2fb02e46cc8fbd2076463c6f2917d004a00ac01680291eca3fe4742859f230a40cc0af91b90de6000420087db205146e605c8d99236741248d98f7f07da405a8d9c5b50f9d452615a9148a31f02e46cc802722fb02e46cc8fbd00a240ec8be90171d9a1cfc0a4806f00ea3dfc37985b520921f3a8bed191202d45262ca81d2a26f103c2f75133853e0c0a884c02700e91c1e2de919881eb1c1c07a51038a621afa87ec079220e07ca87dc5bd0bb542067a58ecc9eaf172c1014f4b82863caa7a2c06101152a0e20e8a829d4300bc11f90f2806b00d415981d29d3f016c16d81f48dff159c84d40b9a35e405a02bd0b90fc2174a001c0570dfe1c2400180b89d3b14342ab4e9b80b2099c2d991729c9b16fc2cf8e09840a080c0f5905d03d11cee1ab825e8e0f1c1c39d478f8b661e3a226c77505c9111e22385090899381e13e85c52149381613e91329c0742045144e018906196c07444a98952463a08ec0df027e04726ffc329076137f614f82cc8d333cd434c8f428c4b09ac3124def8ae218424f0c4e709ae27826f6c50d09712dc62dc85d894e70e6c1b049a78a621ae2175c2eb0265260629684b88f1f467432790fa89df0e84239c54b20890b5e2978442817b13bc16b80bd08e601843c78ded134e083c6fd8dfd1bde05148dc478f88e6018484c82d70f1e022c01c803b239d1e3e27782d7017a11cc3c780612132083c79c89811e8928a6018913693033b440cd8145074e25b472689b48f1f018484c8e9c88e71e3c3fe84731c01215e2c983d488e70b5c27780bd0f1e215c3fe84731d39215e10d87fd1e663ce47a28267196a3a74768819b028a45f2399c7331452044c5b8473382320454509447388e61ccc405478fa35e02f43c7480b93022a2408a89f288e72604544811914dd02f605e84731e9e202c7008e051bfe0fbc89c8e090d1a381a05ec2d7017a215c0308213134f470c0454857817a018484c847305ae13bc7a791c1007e022c10790991e723d1474e8ed1028a066c1d384f523a20ee44b547b7869a0c22380c03f0b3a0f8a05ec7b70bba1edc10d91af09de3d3c74e8057017a119c7a28f331da23ce416d8267074e269a05ed1af1e661edc10d91af1e8a13bc8d78e9d1da20b6c02b819b017a099c79c40bd8e0202f23dbd1af1e6613bc74e8f4f1e72099c3db80571da243f48d947b78b663d4a239c2d71e9e1edc2398e0310171ff470047b79e9600fc03090990116084c40547038b76176a239c8571e9e13bc8d7880b04363d2c01f859d07c6105c74e8ed11e7203648b1819b00ae3d3c79991cd1eaa099c32484731eae16e42ed4473817a11cc38187b690af3d3c27791af1e8a3a747688f39074e))) (q (q (ReplayFast.packedGroup 6 0x79a932c0a10329497e0fb832b0445485e230851d014206548e29216a46f17a428c52338396072413f522b8a3e472a914c3c3078e110a90bc51d245d47ee33786730b0547e62b985670cf947861cc8125034d477622990f78dd61f1a095c3990256069a474c5230cd61ad487b88049047179420a4489904612248f0480588fa135424a4489904648dc24491dc84970d9c144824a850f0d441a691fa85070a1c1ab82828913208c91b88e903662afc1b891f90a3614bc2988b8d17321abc2fd8489242e1ad491587fe891306cc55f91f90a3614bc5c68531173214b45c884890ab9092e114824a891317ec35780a106e211745c78545081a10a43cf87a70f4a1e043918805032e122491951f9a4ca47e40d98abf0a520dc42758b91172611f42a1925f17321abc2fd86630d6a48a43ff525f957e02842948417172e17e42a3925b24be11745968b8f0dda472620691c8a4cb06cc5c6847722a5498e23e8780a4c31b6c5e451b183ee46c4140525f86fa1afc35e85a10c2a19bc2b885e30d961b1492ec39b0d11496e2989152a4b31b4c5ec4a8f819a0a12411c823151e4734546525786520ee292ac66b0581493e1bc8dfea27f0de435f4a8f904648dc92792550d9e47345478ad90a621afc1ca842b0a8e44fc3645255a39a0de43678a8ea4a7371c0c58e56a4a311dc2ae524fa49e0de4924524fa4960ccc0da8a8aa49b0ccc887524b872a0ed2924c6cf0db22f5a8cfc38d0c3e151420680b7233d40f605b827784ee40f422b5247872241d2921c3710dda19ac3918809246509be2d0826f0c2948f617a806b2145208e91b923d248606c4411882509f61b3c4e4524586ea2b62921d2370362271a920c0b724191cb63968276a47f16940f3523d836206d44e2523b834a1cb6396875aa46f48dc5155239a466201c0cb5237a46e1b3c5165237a45a28648bfc37922fd48d6114828b049548ce2fd85270d6948c60fb832b043948be2068428a42311f426984c691d34844474922d8db628aa90ac1ff2245484e04180dca42323a48eb8a18a3ef0c9c1d851e3865e0ee2474d1e323ae06cc4da91dd242a133c2758b93172211f4292921317320dfc29888e90f3e1ee42a3855b0d7e1af422e84770be2197c5c68b8f092a10348fb48e991da23a43e0921116c2481e298837f0a8e0e6c35f86c90d96181c903522b89d62e445c9847d0a8648a63c0840d171d489e23b852f0aad487e054921ea44b08ac1cf8284a42b48548ee52238a6247e2910c5bf0ba9487e0528022a43b143c224521b888a48662d183e48f7f0b04377c6ef0f7d485e29685311722198c5cc5215a3f214c490252138d9e2e5a908c4cf09d62e4c5c8854302361a0c830520f8a5a13ac8fc520d8716150c08d8683034a0b94905c7770e5148262d383e2a3f707e48fd52078b820432902cb9724071b3c5cc52018a8e155a8ffc48101d147f60ff91fb818a09fa8fcc5470ab147de0c58428a3eb1c8c3df51f38a8a02dc0d251f183ae0b3a8f7c37715b147b611e855ca3d7103422b51e981fe0b428f3c067004546262b59188a3c704e48f1917f23c1470e10a91c2a3cb42b422b51e386ee47868f081bb036625b28f0c9b5036228628efc54920a147760da81b3172947661bc8ad8873b0e748ec51db8b8e1c3211ec23d23af0ddc8bf51cf8a8a046c85781a4a33f467c22b51cb81da064a83fd07f058145e616a835b04b540ce21583950a8e1b248a185c122f108f611e8d1d86ea45fa11ec477047a14c41bc86bd0d7e168430a857b0afa13ea56fc7bd09212b661c883b69537127c28c447f82320b9211ecad908ee185c54d845d072a151c364823d17922f748198b5117fa17ec8e58bf30a5a2b7c33291430816195423f8d1d0a31472e1e686ed238a109a376c36b0a4202841a5c0f3032d08f62a3839515b22a6c23b91cb16f62d245f7829d06e214ac18886af0cca473c3b7876d0dda200c35a91d7032e08f41a5838b071228c458b91d9818e1d928ebc0ed01e6273c5f091d589d6474e2968558a39f0dc416080ed139e2a4e54991cd86660ee28e5c54715b211748e5840d16822d7c2948371014217ec21487a30f4e1e943cd8723100a065c0ca86b50d361a743318b550a5a156427589ab029a10228e5c40d0856187456c845d06d62b7c29480a115520ee419989e901da065c38c87a9181215042284adf8bf6149c1b586650d6a20143d280a108512b6654d847708ba2b6455e8adf15e22ad42068527053a0dbc529842b072a18741dc830b0666263433280ed05821da43b787a90dda064c0d88a010eca02cc22a519fa15a069281ec75d0f652a6e1c7911f207a0edc1dc836306ee0de4194832714a611dc4c2876508ba2a4c8cf8a9b155229ac29480ed014210342fd8193239310a48e2c7a50e3d470e01e808aa33f26140d889f69c3f387c78e819b1d85423638d8710a07b11dc066908d2079463e024875ea31315e4308511f871e1c861908720a11b0e3c1db83b906ea0ddc1bc8329064e185c4c28a8d14d6294c554866501da13a405085fb1bbe378c6cf84af0c35411e2fd8aa8a07b11dc1dc83271525079602381e4a07707dc13f50378b3e079a819cadf01422f726ffc38f1bfd40a62cb8ea0a02f059c88f4ff980a201d201ac153006a1cdc0004fd98c5615a42ea4fbd80ca411a7bfc58906c1) (ReplayFast.packedGroup 6 0x1cf437c8c1f15b63354164d05f05912b6e288835919aa46ac2e386cc85934a1464341018e6e01d203bc0b5187e337444d858f084201dc1228caf007a307c012810107a61e5437d804718e200f460f8187030a000409c813d025e321a03bc50b0a2e0f2c22580b5187e3374210889b06a60d7c12f8077007a307c564810187fa1f7c66d40778a16145c1e5844b016a30fc66e8421113600941a9835f04be32bc2c38c1f009a310403b810105922b4c3608adb19c131062108a4f044a1f7e39f8cd480ef10842c787df027205dc0b48cd9190e0fec029807707a51f7e210858f020e121c1eb87950dce07422c3c03b18e2062c64a40b5816a34048d580b511361f7c616803d197231042c38cf31896346c81492790e721d8c39f8d1507ea18e46868989019e319293cc1850912329a3efc0b51136161c6798025250e34541fe92891a0249e468d919723321f7c2e5904903ba332293cd1bf04fa49e46645289816a226c2c38cf318964a1c68a83fd18ca12cc3799049233a4a22943c73f1a01161e012804b007e012465c8c2d18f6161c9428c8f250e01d402a92899a0242646645287830e061409c812ea50b014c09e80748b0f312c37a90b90fce34548c08d0083cf023405140b586a60d7c12f889b016a161c0f39281a35630920f3c761007e00ec0f38c73031632620f3c50b0a2e00fc225824303cd49de10d85dc8b0f02d42c38761a35631122c3c0b511360d4c1af825f24ee00948d5824319fa190c2c386f50e861d8414a82652502012463a91bf18be46747fc8cc3027a054c2e290a519164a0e17a8ce4a503145c285844b19d610841fe8ac88b0f161c28b81870a22142c28a8189211e42e40e891c7217a33ac21083fd07a51d9e37c8766a4f301542d990fca4ef49dc05a889b0e7e49e42dc850b06a61b042c88ea10e7a1e4c121802506be097c68285170a1644b42258ceb08420f5c56dc66315b549fe67c840119f549f62dc912ca4ef02d42dc889b24ee49ee2cf85d4a4ef090c1a9835f04be142c93c86c1197a49dc2dc80730a2e142c93d912d089549ee56d912d0cca198c0268ab102022b4a93cc59b21dd49de2dc8421225a32ca93ac189030a09f4064519380e6034a608c59f21f51f4685c8760816b0d7c1ac80b505020a14132889b004a1f446208c110b2243cc39c8763052a190c3198d170e0e340a3e8c35f06b202d4140828504ca1f42853c2f522611f460c48187217a464c3e890a71a05464e8538c448fa318cc12182950ec21fa43e88ceb214f172c8cc4c118a2e144428585151822429a658c187030a04e40a9813d1962320c17a812ca14f46648e34c118b9632d2451d19300f102d605a87ed831206142ffc0c901a5077602a9080816b0d4c1af825f1136077405a8c410fda30ec2c8803f0c66178401290f30e721fac3b185ff1146033c4c48c328fdb142c28b889b007e112c1a9835f04be077405a86330bc231043f6859103a21ce43f587630fa217fc4518989019e31724c4c26b05291fb601f8cb303cf10840428a4e816b310465d80b5189a145c28581e718fa01242258cf50842293a0f3c1e7189902d62c88c4d004a074439c873d0dfa1be43c980b5007e01246178c7d0a2e14442858515031206143f68ff90192319a3f6c14d195102d662680250a2e142c0c2844b19ea108455589fd07a60f5c05a8c2f0076021c63e80ef131102d628b85110a1614541fe80a31a06345c05a870718cd077644d804703ba313463e81e7831632a20eec50b0a2e06240c390bd0896226c023803d004a0d4c1af825f0c6607743f68c43182230d42c79275187a080c2d685bf03ce31223f6c189030a090c3f684211556429c064926ea14f14441ac90a704051fb612187ed1982080c2e58cea8fdb09a452541dd8c66011c01e8189030e42f401281dd24ee090c3f68c2324f2330413485b500aa0a5487c81f2a4f306240c390bd213233aa3f6c2430842163c3e88aab15621fb4134879307a60f5c0798c6f182a08341fe8c78a4ef18cc023803d0312061c85e80251886304461a858f24ea30f41068c490b5e079a93ac189030a09a42da805503e61d2437c80c918663fe4622813d236a30da939c51106b21b2a620d2731882312a939c23f048632e2937d26f04d6099c665526f8a2e1444285851518b209a463351bf83120614064489b86a60d7c12f8517030e142c0c491bf19ba30fc937889b08960f0c011857724e3426c66a489b995e09140c381891136108466983c3004615bc1f1526f830e06240e38023078a3352936ccc104ce3172935c187031249b28dfd26b030e06248df8241048630ec0e38208a1fb06240c280c904ca43f2936c1e9038e15b401151bf86a60d7c12f926b030e062493691bf004549b632388a49137061c0c4889b113a008a451c8a3083e106c62148a3988e10846774899830e06240c280cf24de008c451889d109221c444c808908be49b440a526f830a227c423889b10de225c044845f102649b60d88c9ea4d7061c0c49269004615dc84d8d00a4d30f14680405780ae1ec28dfc6471151223e0c38189111e22340114c41848230ea104c023078a31120f3c189030e42f4621803d008e304461a83fd237e174c24787e5189e1be42d4800102a6310410481e6a4cf04540cf50e78a6a0df48734e858b9601bc74241e7858e)) (q (ReplayFast.packedGroup 6 0x176463b47ed80460f1467c45d9896600bc0e4929303a2061c0c487ed0bb2084c105887f078a2a0a43fc87f19f9225e84283d290ff145c288850b0a2a33ac51487950dce1f9c8e3477b87ea33aa2ecc02f0ef617623f6c02f0bb21fb43bdc77b01b11fb6259802f03924a4c6218185042631241fa87ec8bb3145c259802f0a16072494984450bb20d4c1af820b04b201dc04288988bb31764259802f039207440c38189112e21fc6238d0f1a1618e447483c51eae008c132803d1e9e2b263f386258c4a1ce2474ccf910ff12cc01781c92526061c0c488e9007a008c1e2887f159210746224ac9878a33aa43fc5170a16111443f48e983a212cc01785d9112e0724949835f06a6096484c85170a1611146228ceb083a2b241fa8cfc9133061c0c480230ada15ec30a4897846e225c01e926a912f426444d45d9805e16fc25982130bb201da446c0f111d1211e1d683a9192d00be0179117005e0d4c1af928d04b212cc0e8888d10ae327444d8846911b00bc0e884b324e24a341a9835f04b2223428b850b088a4a0c44c8c39193232941fa88969133226442b889aa4db061442181b11021226e28b85110a161454622823f238d226644c803b10ae31d40c58c44911b226c0174847a52600fc4388089108d00be1af928d24e212cc0e8807706b209fc948888d24de296c8ab802f047e4a5c3f387390e7a1bf43c99299145249b294cc5a3007e0f8c20b81e718be00fc52e529798c6099c6635157995a099c62b4a5b8bc6455a446c1d125220d641af827f06a64a3412c8a5b0aee223411f9295a13632d252dd27106b20d7c13f84b30a2e061c2858189252611149418a5b00454a4e0c38189078600fc011529186b20d7c13f9271096607446228c3d1866099c52d8a5d95b6426a52dc5170a1600fc222808514ba296422f8a5a950702140114897830a225c24480851506326244bc1870312008c0c28489112e08fc648489b80ee166444d85d4a22f0d7c1ac9116a51f168c01f83e2a51b49c40c48187217a145c2858445038e12cc01e802325070f14259835306b206146228ceb083a215464e818b036206cc63a882711de05cc1d852718966061c0c48cf9078a31dc91ec1c7007a008a63bcc9f188e12cc0e8835f030e0d4c0c4818504b23d3c11f8c7710e221260448847004621240d88814908f061442381b1102521c60c3818910de21c40114c778076062c63b515584b21852703c33104391fb62448c388e8301e488390808b5b01543a09080896712cc70385ac896712cc3f68cfca22f0a048df50ef804e00b462147ed9c0e01dc2cc835f06b21fb4910828095eb085c2ee42b7856e2bd2703c0771c0e42c62cc90ee9e9733ac1fd8cfa9c0f12cc628d1ab19f91d860c28489194912ce03b835f030e0d4c0c484b324e61d8461f90bd04b21f7a61fd1ab184a0ff46274761a4e61d847a58c248ec312cc93984031e9633e237bc6f707fa100c67746f7984e0fd461145ff804e145c288850b0a2a471c6758d0319f608fc3f385a3251610e402483df0c721ce439e8c7509561d8c37c8d05052a4a14346826504d2322c68491171985161e1af83590312061406490b1233112ce0e88a6718a21d842598587096616b61af83590312061484d85cb050217fa2c3c0270312061c85e81851a0633ac8cb858b0fc21f9484786f907aa000403c84870272015402985871986322c63a812d02a64a0a259cc5114ce07443b080770312061c85e8c4f0b16178c01385a52356193461f85ad0b6618ac661826504fa317c25986f50dee423c3b183d3052a105c8aa4c4fa35633aa3b0cc4f0ec23132627c1d100ee18e462747df8b461f7a628c1d10c9a074453385cf18a2381c54690990441427e25583de98a330ec2c6802b18a2311282fccd119113d2e42b80d69c0f173c28b85110a1614548e38f4b096a015402880531a06330c62f8c8b0ef6381c17a822498a3314437c87e50ba616bc8d58c4c98a3000403c813900a63142627cc45078a061c0c481c70b4a42f40118c43004a011c61a8c4f00024a1409c8c5199a230da627c6f50df2423c3f28801232e45b46278c4d0b6216cc2f18c51187a195488548a3914645b266cc489193130fe013858b22da1f843f2908f0df20f5400084870272161c63a814d1939299e0c2848918311f7e21c807a8b0f061c02381048593178c88541d183a21f7c3538cda83a31f7c66d927114ce07440128cd9187e01dc1af83530a1602d42c38c1f07fa100c6698cd719aa012c024843904b232bc63883df095648f40e9873d0df20b242b886bd0c3133460c38185025d299e2c5858d19a6012c657456383be09620e8d271004a00340078cd90fbe336c03b8189030a16142b385a30b4a16846698caf19c2299c60f804d07fa158c243909f07aa1e5437d86e72292334403c805500a607422b1ccdb183e0ff4657905f0e7a074c8a482ad0ac6334282fc6f900f2014c66a905f190d299e6708caf19a60d4c285835d0a2a00ec63884bf05aa123c15d808514cd49c656d9270a243061c0c4857f22414a2e2d1928988720f8a91ec4ad095631c415d8ce0a2cb06d423a4c418de601e256dc1870312459244dc35f06b206240c285b90b7e0a0406441d1990e48f465f40b5830a122464a4077913602d466e8c3f00ee334c025804918e200fc0128caf03a2) (ReplayFast.packedGroup 6 0x33ac1e1804500461f5402785ea985b10f42208cee908f01dc012802d00561f5628b85110a1614540c491c70faa33aa3fcc18918ba1f5462b4209841233523eac4410e8309540584209998617fc1048185091232a2104c05500ee062431c90810fe608243a4858b046e1be403c80250162110467545ff805e211c8c98067198600bc8c980670faa01dc42385ff0e8230b4017804f00f21bcc82491a71a0609a466a4741805e013c66d8c49198e345c01387408fab211c03b87d50bff17fc3fc8cfc8fab464c03b85e3005e01940338847009e33f46228cc31916009c03c86f32092469c3ea826501aa3422616c02718893046086851106b21b223fcc40319f20ff43fc8cea8bff443466a8cfd188a100c1fe840519f233ac3ef85fe950b336c1fe8cd2950709c462d4a29998e332c8cb8cc090c7178c2e1862a908f00bc03491928ff310e485d47db80861f6a1f4c05d07d11f6e2d2825503d116560d981b511f5113e42881bf10c50fa6065802e84c3001c01c802e83a3061c0c4884681ab1704315407780ee035463280691a0103d62ca82bb01e9035603b80d5191e01b468040d5889e0fa41308cf300ee001c06a8d0d010207448de87db0b5608820e8c077089e02040e8444f81660fa4664835f06b2061466e827f04ce113c4f643e980ee01bc680426184c230b40168d0100ee01b46478017000e248466483e9194e02e42db87f8913f085c87d414984ce052416d8ff9220e07c2130c89f00ef098403b484b8b4e427a130d2871a2a0354686835f030e0d4c0c4818501a230b4653848907fa33cc85e80450876212a08ed04b21e50356680811d01aa312c022826100c62972130c261114524860c38189039201bc011411d823a117428585170886098406a8c4b01b60d7c1a981890072212e12d80b0908b165c01b910121e5098666e811d19720354625845d06be061c1a9818904b609840658c2d194e00ac68080691242008c0e48cc9108a28a442b8c8f1096346a490c0d51896032c6168ca7030a011467983f7091109862858189001e48a4058411da4f209846648921009e2a0c616840307ee10045148d011a2a33cc6898c8f00d246146328c7b0052304410b9285023a339a541c89f124303546258043038e061c0c49269004509864908c2d00c249a41304921a4f2061c0c483f71a0233cc03790bc9147117406d444f8336329a06ad27901aa30b404d8a8281ab0354632809b114509860c381892479035606a8c2d04c2113c68d91ad1a01098606a8c2d04c2227e0318d0084c30354616845d0a2e142c04d8449030e06241308cf3083a2484542426181360d7c0c3835303124a4c85e892104c2028444f4a85924a008c653803b031631ea541c45d0a2e142c224840307ee3454679859d07c6001c03b4a29880634048c88d14817709c42da844f0175035603980b30136117406a4a1d880616cc2f5497992f228740d889b892f306ec0d9897091d3061423288b389123272451c05d00ed226603491be912f001c06443d39ebe0f4a44ac067019121fe37b88a319dd21ce53e81b313e9212e0a185ac9093018c62f4767950a296405b89f28c1301bc7ab4075875201d43b382988bb300bc0e88c13096701a461244198c660826134918b2101079e20c878083a302cc069402f80ee12cc01785d903a20d7c1a98359030a08240f3825903b6076430481c704162b6c8908583078a212464e41e7841201dc259802f0bb207440c3818903ce071c01e820b00460f1456d8c9d06be0d640c28849819e11dc13f915924de22d40da884a83cf12cc2ec81d103ce21240428adb2136226a424c18703120614042884883cf01dc259802f0fda32640e884b3005e082443984170062324411f90290e721bf40f3887e911f00dc2cb8897205121fe0678c5490e712cc2ec808515b6426c622420989661764042820890e333ac67e83f919f508260c381890412211e2b6856f0045082603b84b30bb20d7c0c38353031221c4011857b041208648aa4209841206240c3887100460f1403b84b3005e17640e8835306b221cc03d887f041e082c1d9889b108e225243fc35f06b20a04067926f111e028445948738312061c438802300ee12cc01785d903a20d7c1a9823704b2082c43983c519f921ce1e28873019e330c62f8d0310f3467431c90f9131121ce56d835f06b2033c13f9158841306240c3820910e301dc1af83530a220d640e3825900f61b2a3f6c5a3007e4a222ecc02f096607441af83530bb2071c12c886f0fda08fc06781c9187a0d649198c3304ce21ca3f6c577038e4a522ecc4b30fda00f401d85d910e230ec0c58c6c90e312cc3f6835306be00f412c85d910e200ec0e88879047e30d243cc5d90fda062c01784b303a20d7c1ac80cf010630cc62291ab19a231341428c3704d604ec4bd4871830a27ac0d8808312f1176625987ed0bb207444388c39047e1f9c39c8763193a46ac2c38ca918aa18e44c44871807a3242422c18509111fb60c48187004615b41e284b306b2061442287ed03d6022c83a8879036632723f6c3c503a20d7c1a98259113621c22ecc5d90bba31240e8835f06a6071c0068259196e08fc43845d98bba3124259802f019e318c0c38189030a32940c58c790076008c422819b202e3232017c4b3005e07242ec8187031221fc01e87ec90ff)))) (q (q (q (ReplayFast.packedGroup 6 0x335402f80611986311464e8c8b007316cc01c407980ba2122013c02719f900e6046819b0fe9009e01380390102177201cc001184900d601b859721e5009e000802f004e00e4612402780ee166456d85d4800301dc000807900ee00048588077006a02bc13680271e964a2c93f402780ee02bc1368d03052e000403981090412458c8c2802f009e035c03285ad0e921be42c98027005230d22d6d0811985164e63a92851915042603b803504da340c14b8001030e4a2c2d88ceb1986015484085ad0e8604e485c8c9d029a056463a8ce50212040c57a8d05055a32d42c981d2815f01dc0008599015e16f42ea45ff8b7a45622d8c02b005a062494590ef196610f43a04587841a1f6a1eac1f904fd0a5e66a826d800202d403b4035800201dc01a80b519a900d603b800100f200d2057c185116501e62df9168806b01e401a8cc280f300d4003802f00ee00042cc826d00f2178c2dc80af0bc6003400783530a16304203cc02500aa01e437990492102340a136c007005e01142cc8209087a45a42b880a90c29082667583f719f102be30880af0c2502d62de9168806b001c39f800180e601dc2ff800122c62a1401a840307fa1bdc6168ceb016a001c0128041187e31cc67a82090b5a42646604209827204f482f40b5878a01dc0c4892101623304066823704aa16cc62e8cb30f9e00ac82587b0806b00042ff807722c62a14039835f06b206240c28cf1005a0fdc67e8d0b078a10f401a89210162331c066825504fe4a5c652822110c627b468b81b10b5900d667e802d000e01046288c791a2e00d42d69099198d00d609c813d19a23232000c7610bfe01cc03b818904120f140008035004a00b40158029124230b439b80b1088209547ad4035800208242ff8077006a02d41368587016a0f144908045189d09b62ff8209006a0f141368921008a01040218cd319ea18e43ea426d8bfe08240008035016a01dc0c3818904da42f42208f4f1a1e335c662858d07a909b66698cc1052e015413680788883168c8dc426d99a649bc22040b580ee30b404d8189000e013c0378069016216c412a928b196601e46078cc104da317201ac001041217fc03b835f06b206241e580b5006a001c027806904fe16c421e8863016208dc12a8079108a32bc8ab84408b63335c2d88cc4806b02d400082090bfe01dc01a85878bd6331402a85868bd70d7c1ac8863019a09fa2c3c5b30b0d16c6630877d0fa5161e03b835f06b2218c87e827e806b02d42c583cb000208241e285ff00e60d7c1ac8281006a32fc66b8cdf00aa16c402182210b0e2a0c52c45b180ee10f40c38189004602c40e38237108a32ba01ac29724de00d4028807908831bcc37c90490fca469c514403598b200d41eac0550fe50a5e03980b3006a03342d78639198a015443f40b5a276082201ac5170a22142c28a8c67019a343a000c5ff108e110400380450082010c2f580b50c9e1ed493a87d50b160f548cb916d197631f42d880351a4233a417b911904ca1d643c887950ec61bec37382970002074c1d1813921691d668cb88012346347a1eac0070fc21f9484790b90df20f5403c800100a604e43ac8cd118d11d663ac8cb08fab06146598c730b1a33d42d785d30fc21f9485c86f921d200049428ce30272429c64447b588ba01cc06d475981e2074a2f5c441000e211c2f5807900020154029813919a232122f5c5ff0882010c0208045001a211c104809b0df21f942f587b500aa1d623dac6f90fca1bd484783c500ee32fc6608a2918de193c2f185c3100245b466685b10b42333c32a85828eb3163437a90b903a61ec41b586f90fca1bcc8248e9f143a469c6068637045209b43ac45eb996632bc656858b0c9e16cc2e94441908e08241e285ff00ee061c0c489210faa105c22087b5113201e437a86f3211e41242f590ed196633040e387d3004601a43fc4899830e062402780550046071c65647b58bfe211c3ea80770882105c10483c5124201cc0e7822111321ed403c489980ee110420b86f50df2423c3f285eb21da3a7c66047b5830e06240c2804f00aa008c65f8cc11086193c876879119261ed48b247d584120f1449088470bfe01cc03b8187031202c411b825504421f543d8873d0df201e4000804f00aa04e4011926d19251f5603b8189016209541e28921195e32b432780550b6601e437986f920921f943e991a722da1f52423c209078a17fc0398077004a00b401580291242458c39b47d58ff2099444c4737996631cc2d287db04aa07b41628222841317fc03b818504121cdc012802d00561f542208cd88fab0624058825522c632ca39bc8470faa01dc0c48cf9087a03340588c5f046e09540288cb500f21cdc3d848478faa211c37a807900020154028805318be330c6458f65193a0bd40ac8ce4908f01dc28b85110a1614540c4908f217230cc42390ed082e02c411b82550f62471a619d16300ed211e0c28cd88fab01dc2f180a90156010c0208045030a1f5437a807900020154029813919d631d465a8cc31916162c01a90a719c91f56675908f00ee31d44008d050b4218522f5c417087a110466b90ed19a508262ff8187030a08240e48cd5108e340c2d786390bd6465c2c587e10fca423c37c83d500f20004243804f00a604e4645812d05ea33940a990e518e917ae03b81870312) (ReplayFast.packedGroup 6 0x303c5b34c698b3e166c1694c678232044c5204c658af215c43444c638396072414042d19f0e3cd41228dbc83d30b3416881e898c322c4035827e91630a1413f85c50409162661188b08127024c2c44c5f89ca2ffa62ec53721a21814626447f8d0611fa13ac1ef04e9316e39485a98e260582168c2cd0b520b42458c8b1177d202e14f880a8e5b08a43964a59859e169452c472d8c3e1cb262cc68308fa134c08d84c698af1c8c6224c3d8b7230f2629c683096711f42a184b282cb42340b24c4f8a4a313a628c52506d2313e077819280bb0174030827e989b4534871854b0b82309a3eec7dd14f9312e07788048d770dec339860d0d7531261b99058988f0a7c17f4c4590121ad2621c1ab00ca411261fced91be609c47764c3d8b761b3261dc35b04b130de0778c369873121428c4c37a3ea201261ac7730e3130ce02f813298630c5c4de4c2f850a09fc2e28c2d80c20812614c39f185130ae26a90608c07044c17244738a960e842394601a0da063a2b0c6030ac21802614c6290c4e2872611c6d31845309e833810c98471b6c6054c2182e206aa60fc4db1f3530760e68a28900f201c1734c1b8a0a4872131c22f06c1048e0918262982b061c150905a8497092c3a8c7510e3d304e2a59050982315148704c0f863e0c544d847dd863e260a239c7dd00ce11ca606c78717a3410486f8bf895b7159c8ba4a8582320582541c9df023625d2533c1ab20d204ca52ec9b11706045450a4a59859e0b4402381e892a325444aa858294530a840114a1d86f6416c83982a30b051cb686f838d0e5921263438848881f103c208823492f7075c110492185460d82487c56b0ace1a22161c37b0585242e82183ae91d3006409948b3a096074a458c6cf17791c5e38b87ca9137024c11a4899a29a035487142c384b60b0c1b0488d8c3a21fe2a583a10d99217e314858290931a142c14847870e068a422c627226d202e1cc83609003046c2a181a08ff3144c22142758c3a09d23eac22b04b51f4e1c591ce829301540a447cf86e2485a3dac3f51c051e3e1fa878e8f630dbc4464795837a48aa3bec54324cd1dee01492848ecf0db48e5476186f647c2175c0e505d51d661b885d885cf0dcc173474180da334239bc37924951c2e1c98764852f169414b46fb878a248237bc37922051b9e02591248c1f152c871914d20a217fe2e086888bd70e7c31481fb20f5176629492648b6314a483692648b5f152427585588b5b42ec8b182588b27148c0778373032503fe1be80ff0cea0b422c3c1f72245153e2a38ef8896743640d0448d86ae0d3412d443189120e8421844418a8604540d0443f872e40ea218d04509110fa61ad834f03ae096a174c281050a023c8f342e78a56065215bc60f21a1069e1d081a6852f010c12a81ec84db10c421f851884c31684164420985d20d1c173419f8a8a42bc0cf40d7840e06aa064c54108fa02ee8ee84c480fb010403e8ecc815f01548d3407989d2139c26f8bd0809f168489e402780ca0322000c0af0176036c05d8001015e0d7c1ac804f004e4a041424027809e02ec0138001015e176403b807901ae16fc2c391590b7e080c10885d91826307c617826b184a30848de8c230b7e30a41a9850b06ba14541e289210082413c60a84b9059a30c424682b681af01e400080af004e30a460f85d900ee30ac06b8c2f0c7216bc61283c5124211040208c23182a0fe438540d780f201dc2e2915880f3000405780bb1826009c6148077183a01646128c1d0bb2307c22085eb184630bc06b858b07f21fca027c001015e176403b843d0176009c6148c1f06be0d640c48017000e013c058823704aa306c03c916318460fe401a8c2518561cd44909049183a09fc84085ff185d01e605780788177000405784b3004e00040578c290bb214442858185019a309c60c85570a9e02ec61183f309110426199821c8177061c0c481850786011485e80230392221442f821d036606c447b8333106102be1f4802700ee0d7c1ac8185021209840318061010201fc13f80bb079621c48588c9d015e49bc4bd81b113d902ee03b8027021209840318cfb06b20d7c03b802702120984030827f00fe020402f806301761fb46698c5d1982322464e8267028e25ea05dc02700ee08248b18cf9009e01dc1ff8c5f188a330c67e808d216202ec681426184c200bc56d80d122c6426c104ccfb19f20fcc675410984c2009c0c385110a1606240c28209005e03442ab8489193e09b401183c5123223a4084426d830a122464a8c5506b2072491988b104ce324a104c35f06b20614030805f010201fc13f8a591016321c642826718a502be0318cd4804f02bc013806304c22972057c00100ee009c05780d7816a30aa057c0790002176403b91631846307c01383c503121bdc21e80cd182602bc49080b1183a08dc12a919d18361d0c01b90b90f6102be00085d900ee458c03c86f7019a304c60c8c1f004e001c8d58c2f0c720eb474d9099183901e60008a66804f0004612802700ee061403c80af005e458c06b88b28213061c0c4890b121e008a06bc77b19f102be03c8261004e01dc1af835306b20d740c2806100ba09fc66a8cc319f2317c8ce82670c9e1d1405787630ef60a542d1913921ea458c11b889b095a07a40f6821505a102be040876680f3009c068802f00f2)) (q (ReplayFast.packedGroup 6 0x3f7c1ff8fda8fa308fc62b4205848200d20b3cd15078a059c3e88f71041e3f1c10982048fa30f141e18fdd0aea15b43e88ffb07ea175480247d19a2a033c1e287f51ea2059c68a8e170fa23f1c10d8f9b200a46743a190b90fce03446e947d1878a3e6c1e28e1710e61fd47a88d1504ce22dc18583c501a23c346e983a7047e240483b88a885231f441484873878a1744854900490e3412c3f347f582ce345410c8215078a3f1c102c6a92009059e2ba856d0bb6003c10280170ada15d41e183c510e2382486c8d1501163f748028f7107ea16cc7fd80d1019e374c7868e170316023473587f502ce21ca102c5750ada0f1410285db200908161e28f5107863f7400780171a2a022c09c857507ea3fec06880cf1ba63e6c7868e170fce1cd4824919d1ee2062c10282031cd60b64132816700063ada872c5750ada176a86cc3c51f35344e689840507f63f7a85ec333110d075601b81d49b1b0fe46bf4d159a2a0f0c1e285750ada36346ba83f90baa35fa6c6cd1507860f142ba856d080a0fec2ea8fde9a2b0f0c1e285750ada34542ea8d129a2b0f141e18d1521523632794c6631e5142d62979228a1630f141e18eff07ea3c3a854c5750ada1752853c3fd1af5427e38e87bd092524d61d09194924b427c492846d1269427e2308469125542662a39066a0bf159c2b886149df315242ac4e0f9c1e3582447c6751df112ee0d981bb12c5107620e888e897312e490484ba99f7164482f48739d6e066c70b45578a5a155a2caccfb10e5113e2ca844e9d0b14c483046fb80961bec742441980aa1062846c58b07fa456a842c68d017115863598560a10733cc854907f836206ec5114475874e3a6a1e9c41b0b1e0f4c23a506186f21af282fc24121e536de1208db6a0b3090481f8034a08743cc81fc7d10531035e17a80d68217041483a810aa07716e42e28220a02f03bc2d48c4e8e5b02dc3964fb58a920e4c0d54f7f822643841878c5a83ab165c0ea47c586f6416c131862a899b1f142664f7b873a18aa7b5cae30bf62f827afc9cf014226320eac1d507ad31be0098c6e94ab17e452a4f5b8f5e15427abcc4921fe06827a5c76721fe110277cc29f064a47a276dc39f0d8d3b6678b87fb1e153b3630291369d3f182c33886c09c4702dc8f24e0f9f3a0ff47c44c598a863162701c1b71c0533361c58ccc84f70cac13d4845846621122d7c52d0b5d382e1bb911a8f2b0db43ca4ca9855232a266dc35f000217c41a9825e98c700ac7a742e998c60ba22d8c3710b6109c61388e0b1c4609a4707427199b609c47b54e3986e20652703c011000e02c2701c3870881372e6898d7c9b8b0df43604dbd8d223eba6d4c355069a0b3a690c4211b51347e07181049a370dd4887480b830a202a685c2691a15345e1b481949a27344c8024d159afa344e1fe8fdc9a1f17c40004d0da1760f7c37185a705a5342e2da91729a1303bc0b04d0386fa47ec36042a185420a8c61c4d0187c600342c140ab8156008a67ec56f0afa186254dc13101d1129e2538a9a99f706fc0da89f099f30dec8bc4cf58d5e1dfa679c1b5037e06f44b54cf18b460f7a677c2a105a927be4f8831513dd33ae1cd8685060129ce017851889c3139c27049d98e4a0682270c4d709c22762162c29f14e506060be82c5030133a61ad835105a9339e2b9848499cb0a8407b80e899c7167c3814cdf80ca019c6234a29a0e628a41b04cdd80c6036a135c26b04ce3b6a66dc26b04ce3dea138c2711f6933662b985670ced335e0eb8e0699ab37141228f3a85c70e0c17148e9802223a2669c57f0aea1a22668d0ff1001333e0098007021533362a1811b0349332e2bf856d0cf90aae1d082aa9993022406d45d9814217e42ec4cc79b96062c73041af830a03940d74cc58a6a437435e4cb58cd232d2541c4df022a316c2204a5d95062972301c38b0c05330e36d88fa98cf0f8c25e40e581ca0d82541cc671505317600c82a51efd0bee17c833681cb0bec07242ab830a41cc62e40e581ca196c1554c79871631e21a5c36d0a4a0d2a13dc12104f5330614e8cb4900b41fc1b740f181e22012301c7290eee180a65fc22906d61b92301c29d061e180a1b7c36f0d690ac63b582c084931d3c37282b1049132ee1bf8360997318d47744cb784b2178c2d28610996b0db463a8c7a9967181c3068848989b0e840c29073189a1afa658c30f05c931363038c4c886714cc28c8433097d2a1626f8a84995f32bc71c4c979962325c5994cb186360c445b34cafa26219ea180c2a706010afe14e82be995b07dc1cb907a9953120c32e42b786fe0ada63ac0f318e9329e08a8160993f26f436d89e48ccf1b6c522438f871e47da330c6610cce159264cc0f30cd20b0264bc31516511d4618d83ae8bb348d43a885d8848f0abc12345878b0e10fa649c0b304fd161e1ad85868b5316a438e427b854a161a049c27b0125323e19383b88edf438c8a6903f01a91c5638a876e991b0964644c5a51911322e152836083d7167c0f54c89807a07aa642c59f04b931f6079925498f70db429280f3032520061c5880098f3046c2a182e52416068263bc011046931d684182c098af14ac1b98c5705cd31ce1b3824890bf189c42f4c6f800e041252cc37d14b21b02618c37d0cea14d43604c0f981e31ba390c3970e41303e6078c3098df) (ReplayFast.packedGroup 6 0x47822bdc7bd0f4515b62a3856c8aeb151c36240ff81fe25522b6c6cb0d8a0e6c669446f87361b2a135c0b304d50f262a590da84d709ac61f432186421cda1e3c371189d0b561758360802f0dd400b82d481ff0f241e380ff072a24221e4c89d078f003c21543c5880635d21e1c0ad0889042e085915282cf0ea477d410b8a5a13ca010c3ab075a3e1200ec90b1c05005e1aa9074801f003c07f8017124a005c00780ff08ba15ec2ba856d078e0f0c00e9229088a02b4309893d0d4d007629b8906801f003c00b801d08ba496c08586450ca23baa00ec5750ada246c2ea90b0801f005c2bd857500423dec22e925b0216252484c852d02ce0f1422e925b001e1b3c436400f901e117485a925b0ada003c2bf801d03622104413882b0bea475c33180b1102a028433b8de2878b21a40d8883a82cf11744a490990a5a496c08590b50a8e15fc2448167072a478c3648c7906ee0f144b088a91256250492188d6878b11ac367892e82cf059c2358855036623ba0b3c901036621a2085c57b0ada17c4308852f00024262010c0ff002e23ec476846f0911005e0b380170042042c4aa83c50a8e0f24456852f0aaa1fd47ff48ad801e0074456855b08ee02c21e4c53112b60d4c35f410b802e15ec2b686130c2a00844aa847724b500861ca909719860f241ca801702ce15ec2b68021001e00740858ccb0c26247c297855501621fd46ed8e750316246248fc57b0a8e247a665c57b0aea24f68ec862a923315ec2b686130a8e22b429785550fea3c62456c57b0ada184c1e383c320ce112c03b87f58fea258445685f9125d0f261e4893d02ce246429a8d0f227d24f649e852d1987241c07f493d879215ec48fc57520ce18ac1a98ad88793059c2bd85750ada15fc1e183c90a0a18ac48f917f248e0ee433c8177097d247e2a384f502cd241e36c86d112c1005e00b80ff0db2247a43dc001127a325200bc91f02ce15ec2ba83c5002e0f0c8eb862b073e08ac483855508ee42641a9802f0002034406685f104fe1afc12d887b2192191c7074907a4b6241a63ccdff2285256e298909892ab1a9c07f493d8c863292483c6cf0db6241a48fc91f01fe15ec2ba862b073e242248fc1670af615d4315839d10d224f42aa823d213224040d9891e9293142c8a9493d84560e7c1ce8869129224f413f854723de1b2406d890122ba06cc77b83a91dc925262a38017005e419c2978555129124f6066893c929324ac2bd856d078614c430889490366475c48049499e02348478c493da4b625848eb86d31201247e1e28c9c92330f1c1e183c90952129c48c45d986e2176247dc57b0aea23ea484c6dd0da2240484b8960913b1b6407f46a78dba22720b3c6a701fe059c36c891a91f7208431547af8a3e1eba476c1b510d11ebe0de85510f5e1e52392c7250aa123961cd854b0356453417c83b891a30e347a548b581da0582443c5250cd2418a428c103097d20d663d91f509291da66658fc8889f026c092c463245d03fe4aa8cc307720c2c22788b5024a23441b680ff11da21444438333064e20d4472829d07120b043b4877308fe2522476c021001e42f4081485187860f2432f86650cd2256c48c893c889f0e441db8379089e256a410c0c709dd113e2bd85750ada15fc3678950824b130444340ff81fe20d444380ed11a2130447d80ff01d623b463c882081ff214448480ff089e04940b89146824b03fc48480eb089e23ec48f831511ca221c092808902f5247e0758d15123e05ea68ac0ff1212113c2ba83c50afe0494472868912921a0c7e84ccb9ade0ff47e04c7987860f2433a89198a6a12fa07fc90911f6214448c83c51dea0c6c18a88d111ca0a7c27680ff1041247e0448886923324641958886923323942ba83c50afe252434486831e29244e14e83110d0631e2484d0bd077121460b3891890431b4c4ad43e987d21d82407c82110a206ec40748ed927a03bc41a42d585aa05dc16748bd8f521c6244ec6d9120120860d981b1104121ee484891b0af615b448f86110bea01dc84c48739df2122240cc53124011a9e3539223103120967bd90e29033059c48d88ed0dae247a353c6a707711fd63fa892b0bf622a23fac5f50bee2272353c1670d4e0ccc43d46a782ce21ec0b388250042003c19688bd020603b47048ccb122613943348e7a83db3e7c79c82451b81059e854816707860f140f686a71fbd07b63fa887302ce34542b683c5002e003c1fc8eb70116033c0688f0f1f3a38646ea90d91ee6099c1488f53042a3f240ae8821103241dc68d81ec852308fc1489028a1b30f146ea8f9d1e1e083c1058fc91ea6057411f8821102a0ddc1d8835704b13ade1e2816707f23adc86c8fc89d6f059c1fc87f51a2a0f1478780d101123ada86cc6ab02cd1fd60b383c521b21fd41fc83f31ff9436668a816721d20fcc87283c521b143a62ba856d0bb6345404483c50786345410d8fc110e6059c77f815d0772208286cc21b0d563f12825c21b0bb53ade1e28dd5002e461c0c58e6c90e7059c43990e51d6d3e061d483ab1dc53b8677083ab075a3e02770cef307523b8275bceb707f20f14825487382ce34541e2887304363adc1fc904b9f3a0eb47874eb7878a0f0c735cf89075a3bfa704c3c307922602439c3c510e622de7c183ad1de921ce1d483ab078a3b8a3fac3c50786))) (q (q (ReplayFast.packedGroup 6 0x3722084c151076e0ee41ba8109111621bc157c5f7111104262b7800d003e16040848327222219e41d181c7055e0d8c67584bd1dde090476a44bd838e183c25e8d5a8c1f09046b684bd829a20da1b1ce511cb634d42c88647048200ac82142af802a007c0e38d031a021acc46c80ed047220240d889570fa221aa11cce37048238ca0c6c01f001a040c0e38ce118fe32f41208cea82bb250c33288c482a30004839818d06ea0d8c0a8810910ea042467183b90652042444588770a561ad43ff877310561604307415186ea054400f800d020605741dc830b06c6005425e83270c32201411c82af107a340440e852b0d6a1ffc3b98133105a3ed462d880c855f15f42b7861301da15bc2c08679001a006c7418e59055e08fc3c14805803e005440d81b1109a1f460998fb48c33007c00681030afa15bc0e3801b0fa206c4402884d1122307430c80b1117e02846dc47d1838e15bc2c086790afa34043e848058ade160433c81c701da394472782af19f912f61ba8875111621bc409881082a305741dc830b06ea0d8c4218327097a2334418815112ae2384076852b053a2012421c885037a2042404c1bd1a0106362bb856f0772412c0c644bd837a1b4441e418d800241cc1ba836307720634404830b0afa15dc2b785810cf2205c0b9816d02f2495c44588770a560a7433286b50ffe200c3b9876d18fa220425e891b231a14340d5882b9106316c4214817801a00540454813836203b42958665108620ac60e887c90130dd443a418d800241cc1ba815d07720c2c1d1857d0aee15bc006801f01120c9c888818d1122206c45d81b1037a2134466870b183a230406580cf0c3222fc22f80a111a63dec6e1418d8ade160433c800120e60d8c2be81c7047206344048d01055e03b430c8e4e901315f42b781c70fa3184c7b14239915633ac449852b053a1994402418d8afa15bc006801b031a340415d8239047e0abc30c87838162367a157c1b1037a054460e866510d508e634d8e56831b15bc2c08679000241cc1b18577031a0c1c7d1418d8ade160433c81c9039608e411f87d1019609fc40382af01da20f440e8817031a1abc1c487831889201e7408e531bd6193474d47d18afa15bc3098de286df3d1c7c3823f1b9905761ba856f0b02071c1b7815d10ea222c43786790cca1f420aec3b900e60dd41d1800d003e0c2c10d8333064e444440388d91122206c45c88bb09d20574173871d0e26058c08c88c88fa33bbc3e88ed4900f15bc2c08679038e201c4048eef1c8e3b54076823f18ae20f2404c1c9038e34040768e371c6a38cc721823f0c9a367474d80cb1bcd201e6758e470d36390a1b7c3750392003400f81c706de2244437821d02124444404881286df0dd41b181c9001a007c0e3836f043a0424193911102ba34b44038d289a5b20f440488d882bb15f42b781c702b934a629585770b021ad468088090da22334692c68913b120262be856f01da184c722436f86ea0d8c43a888b0a56349439188090cca0dba692c88b0a5615f42b781c7032a05763098cca821307240e3810882a323343328956826b04d40a8815b02ba34a209ac1351ae2053c6964135826a053472f4147828e34940a1814d1c5934960a38d2d027634fa0a3c15102b6051c692462b8afa15dc36486c5073e18aa4bec543022a25f26eacd2b1cd20fdc7324d218a8a34826e0c37f0c29348620691b29a2b23642fb88d292bb1b6c4ae4d03912219944554d019036199441e4ceb912203b44094ce38cca222a669c6cf115520de41b85f71079332e6628ed3047e3baa662c24504863b3a4a1c8d90cd2250a462c663118932c614e8cb099832124258430d861a3302661c46323d5021e04381d9043932ce0fb90c0939715344e58de5139d272e234846d13950b2614282c904fd31e61c9909698b7046c188868307164152629c4d318a530a635785230efd30762a4893c97c708cc7664ac98dba2da255bc59b21292ac64ad86c8801f02fc0074a298da22e2a3fac22b213a09fc83887f504b12876272831f202d27662a383950d9125fe298855892fb06dc1c38c5b0341258e1be86bc92c3151c29886c912b61b2a41ace2321bd07d629280f3106904760158055023a07d2127c24f04a60d82020c08f0082003a4adc5c10d7e178c086495580d20faa4a4d19d220e3fe24a0c051221124f629784770ab524be0908127015524ae29f89d90aa124961628688923f17940488414801f003c7de491b801e340248cc00f1a05242e0078c1c9213003c5144907801e3312480c00f1965048e007812290bf003c42f48fb801e30a2477c00f14392126007884885d3003c17442c9801e0b22130c00f04c123b600791fa91af003c90f48ad801e481a454c00f22252276007910a90db003c86e44fb801e13ea086c00f0219160e00785828047003c0114869842e338a42ac6b3091e2f8a023c0471c99210601f83e0907720ec4208ab10bea2ad2420c5fb0bee2d2241dcb4b156e17e45af467ba1460c8c33d40578c86163c01b824100ad0646077819090570dcc0509238859b0d6c1a882cc904f08fc56440ab801e029c0554815902a25fc18d897c902b0c7418f8a62901f258c0d9897e8feb003c2d282c88d4f002c8974677801e33ac42f40ff8d22409a007c00f01fd15b61929132801f003c2b6457f818e) (ReplayFast.packedGroup 6 0x2d6050824b0eb102be1cf84bc80af076c3ea405383be242a016c1491e4e10740a48f2701be3c2401683fd1aaa0fd478d8f15235a3cb403183f91e42162c0bc80d11de236bc31c91c31dae3a84057823f0e723b743b185cb131246646fc402d82923c9c20e8f15052e037c78481491e4e014c05c802d1dae015c778402d9e2a0a5c06f8f0902923c9c2c581f3016a35541498f2f03d6423c2e987e50df24234243802d058e0fb2029c2931e5e3c5414b81f302923c9c06f8f09016a3554016858b236e074c7968daf0d523bf477884b501c23b5c02a80531dba0f9c74b4293829218920e9c1491e4e074c76b82930839074e06f8f0902923c9c2c581f31e2a0a5c2e987e50df202d46aa802d03d6423c84684872172074c15683eda3f246642388df8852f052479385b30b190a4e163829683e70524793864d1de107ae77887e10dea037c78480b51aaa00b40a48f27232e11c47968df910ae3c5205acf150b1a3c5477881491e4e16cc06f8f09016a37e442b8f2d03d6033c31c8daf0f6a3c6a05ac0df1e120524793858b00b21fcc05a41eb82923c9c06f8f0901a2032c78d8ef10f1e37e20a4c1491aaa1ff478a414983d63b740a48efd1e2a3bc40578ed70b3e227a0a4cf150292464474b41499e2a07ac76e80df1e1200b43838ef1029237e206fc0df03e63c9c8c282931dae3cac7908efd23761a94797429383e60a4c79341f381be46ec79781f31dae0b2c25686a083e707cc1f646a18d423c8206fc0df1de1189634d8f268b1b44ec76e40df81be37e44aa8f14883b1aa477e40df81be3b5c05783ec84cf33ec120862481bf02cc7248267005235542c680de84cf10746aa82670b1b082c37d8f1484cf10746aa80b301bf3b741338f1501be3c9c18385c31e5a0a0c31c858d236a3bf476e80df1e4e392474b8305027e0b6c35189911e5e44e40bf458d842a298220ec0df1e4e392420e813d1d2e46d478a441d92920fb676e81eba2763c5206fce49083a37e47788f150ffa355401483ed1dba02bc76b804b0e7e0b2c03684871d2e04f406f81490ef63bf437a82170e0a46940f5441d8e0e3c52149c1f31dba0fb478a40f581be03d20f9cef1015f3c540578d550ffa3c9c1498f1b0c9e07cc6fc88571e5a09a406588271b5d07ce0578d551e2a07cc78487fd1e4e0a4c78d864f04ce467441387451b5e1d8c8b18295048202e2149c0af1aaa3c540f98f090ffa3c9c2c691ad0fda3cb405c82690c7209042f0841d1bf246743a187450fd21d8c2fe86d30525107605780cf1aa907ce0578d5503e637e420e80cf1e3510760f98df9015e3554384841d10111c2678a80af1aaa018c1fa870883e702bc6aa8f1500c607cc78d878f0e131cfc79341f3815e35540f980d11b5d07ce02c80af1aaa3c5481487352092420405ad1ad1e5902be78a802b03e63c240578f270e0e02d46fc40af83e63c242cb80551e2a16cc1fe8057015e1fcc05c826510c63cb20f9c0551e2a07cc79387092102467479688571bf11c26015874321721f9c67d8daf22c602e20f9d1811e2902d61338f1503e633ec05c80af016a3c9a057c05507fa02bc824880c816b02d478a41f384ce015439a90490e1207ca406c02b188120260658dae900f001c1f54805812210bc86747ff8b36166435c443787c60f9421b842d0feb127428c47d18016001c099403d807a3d123c1c18711ae336a396c6cf14fd12ee40781b1097627c20ffc397045609fc0ff837f0e5a235c0c38c8a8e5b0dfc1cb822b19b6430c3fa418d871606320c8c525032119e607988868c570fd4853461985161cb2309c1bb18a1183e1be888e886b14dc74f436b886a247a124c36b049116066218a6686bb061c62e42a186ba0a8223fc31708fd15f618b8a848aef0dfc626456f86f20e540e6cab121b5003e8a2800f09dd04261cf8360803f007c08486cf1205007e08488fc803709ac61f8df704d237c200ac015003623f41ca80150036425c47e401b8db2005400d917f11ed006e2be856f003614c40e58547127a105400f86bd1b821ae20e5c53106a6343c35f40158afa15dc2b785810db61b744a885470c1e18ac432925d0aee15bc2988015213624f400d857d082a072c0e681b3193a0d841bf8615003e1ae2307c57d0aee209225ec5470d95007e00f85810ab2129c61c43af86d214a40c942af88fa07d213bc61f04ed08e61918cb28393332c6d68cc51b4609046d241c785120eba0c6c11b18a5057614485b082a3137c4be412d89ca405a084c6d312b900361ca800d039600540e6801b02120de41b08001005e17c486880b0821315bc2c0815102120ee4307812d06ea063433c8613074615dc2b781c702ba0d8c065904b039220dc11c80ed1a2908e64038e5a82bb184c680815d0d66071c46c84bd01da14b411c81b110d61c2c2a480cf0ab506361dc860f02a20ccc157888a825b183c1dc810902a217c42b7800d039600542c081cd00360d8428a850b0a2e00bc05880d1088618643098679025a05e48c683e4825b071c3e8856f0b0219e43098015030a007c0c687ff025a1e0c68047ff864e205a3e8cc91048232523c1c783048231b409d8c828f0731c409d8c868c33003400a832d065e022a309c00d003e05cc081460f99a6229225ec1c711b2255c07681bd04710d8e1b1824504863d021b1cdbb0482)) (q (ReplayFast.packedGroup 6 0x445412544bd81760e0c4ac8535128e0f04499854108b623e41bc84bd0a96439c43088cf099a238c6ff88330362045426f80ed063a131438b8160899b0f04341811b2112316a22dc0bb0dfd0efe2a083c1077e1ea43e084c5021e069c26180b30d02223422d449987361a1436641eb8d9649cc1a681eb0a32179435f44558a4a0db414e8669062203cc3df8498870702ec22a852b0d5e02ec4a38383106619dc43089330a82067426643838176251c1ca87f711c60e0c29d854320a221821c1c3290a561abc05d84cd021e1bec340838309b6245a37dd16f0605133629586af099a1a5437d47f781761a0c3fb88610a86046c26647f78176451c499810f0a82133629586af07820efc2664499877a0f0407984988fd303b418e90648fc324ec2718916801f0e84007479d956e3c1237fc6db12a51ade06180bf0045197636e86d911fd189609191468257030c0954503847e0af224bc0630dfe1fda22ac6d311f106760879146817702ec281891509c6140c0ce80bb0a4a0ef41e086b708a906760ce80bb01de03cc41791e3119511563128503033a10ac30e84970f5624c41df84550a8a02cc277885c8c4b140c0ce80f5129a10ac30e849701760f041df8c290f56114449845038a0618942a180bb0a4a06741de83c101ea276434084c307061f0c35787bb0cba20fc24991e301e6236a312c4d30175140e05d850310a6134c31245038176125c0ce84d10a0618960ce870b016602ec24b83bf1f6a043c0648525077a0f044ec868109921f0c3dd849301de03cc41491e31185140e21589d90c3a1a044098858892f117424b851b22a5125e24b891508ba1574267819d01ea276448e86810d5e201c1c1449788ba454c297853108ba1574267819d092e140c2a0845f125a276435786810705140e29789230a62067405d8937072a475c1db88a106ea490c4614497924e117c498419d833a23c40ce8503109e125c482925b08ba02ec47a88eb09a2189405b88af073e02bc702861d0d02204a312c19d11ea140c4278543092e241492d845d017623ac26883c1077e114c3e987ad11ba422c312854e8a07067424b890524b6117405d88f511d613441df914709de043c05980c911e1125e05d85230d5e067447a88eb09a2140c4279147021e125c37d45038176067447a88eb09a2150c281470589e6488a24bc54111e102ee0ce870511e2067438288f511d60f041df854111fe119c3ce881f09ba125c427914709de043c05980ba8f3b1c140ce920f11e5125e0ce870511ea150c47584dd092e1f1c3ce88ff0fd223c2382c7050a5a0f041df8547085603d44ec861d0d02156c2ac845d099e13ac3f0881d101a15144098451129a1eac2958cf4903b20bc41f85430a561abc1c1480d8a5a151c2ad8559099e1f8407a89370d5e24c429586768fc310ac30e87e1122a217438580b31262203411e47e188ba2764340842b0c3a1f84409c3c1077e150422890f709851f864ec868110b20f047da810f09921f1c3ce890d08ba1f8411e438387820e0a382c0f513b21a0438283951026478c46389450d5e244449c83c10c36136c332881d10b6150c1c1481d9272244426d85470ba6477c80588df18420c447e7481381ea251427986cf10251f861de87e09037160c42586b8902f1b3c11e4813a3da067447f46fb87821bea408c52f1df10b7e33482de833b20240ce86db1251203e61e85d4901b0efc23387e908aa1ea43cb48098a8e24f2403c54112191fce87b845a8fd30ef4203c5d108ce101a3f2c4a70d711c2638683eb0ace001c1f1419d8db6067491187088e470eac7e046258d02130a2e9d1db22990e0e2e98d98833b0e0c92d845d03390e0e36d8708833b1b6c294894b099e0ef41e083bf0706239c0a4854f114e1a0405084250f3e1e9c3e087230992130c68b810f033a451c43343838db614a44a58383107213ac49f87b510ce15ee0d9818c8707252c3418383027206ec08c862509e6439c46a4423884615ec24847e18ba2101a3dad0e3229a17047bd85e321c617a42bc83a10a9206142989223246e1ae4834849f09091e3e40383e08f070da418c906d0ecd1d161cf83ec8e131b4c4af41f58cd207d2382c52b0a4a251237dc5d30f86131237ac7b909211ade3dd84928d4b1f043dc46a1a2fa109233bc3c1077e150c26f877f0f86125a2b6c39b0ad9140e29185028cbb150c24b87cb0e5e174c1a481b10881140e1de83c1077e1abc331849b95be140a24bc3c1022a131216fc49709f2126a08ec2df023918963b38c351961174e1df83c10efd172e1cb91b08b670c5418b83111345163629886c08b1714c42c186bf0d720d341be85a7223a38122c1c43919e107361ca83790a6e07322b7c2310131082e1cf907a83ff07fc07680f3138507fe4d280ef167900f6105803c801b00340ff44fb801a1e0a0e6c00d039912f6006856e801f00340074041801a010225ac00d198111c6006892e883b00344ad43ed801a2582055c00d01550f9e0068676858f003448c4297801a241a149c00d1201048e00681228497003442f41f3801a21220f5c00d184d077e00688ec83a7003446b4149801a22b2086c00d10d903d600684fa81c30034086405b801a160a011c00d004500ce02d9150803f0d3c35b865c802b00cc07a400d801a005400f400da3ae003206fc37d0cf9) (ReplayFast.packedGroup 6 0x14748eb86750a7119de30d8f288ceb1b3c11e898d0bf6454c7af852d18ae198c4ee466b8d9e273a2d4d0df13a914e64f489d10a52475c4c7888d0eb2028438f87a5024a275a28ec46d0da61b3c4df446d93d21b6c4e04469826216ca196c1bd03220cb4431433f822a1182196d17f065a0e542a5904521c645342e0882f228e310c2a688e50a720ee2196c33f06ea0644925832d0da22a521e4c30f08c10cfe0c8833f079111863358766867f136428f88a5022a1b445a5833f0ecd0f263688be8861313e437842cf879208d213ac39b0d9a09d4184424f986219d42f382cf049e42aa1a4d0ff078d0cfe076831d0b51064636e8190838f0d9c1c281c684c70c6445a41918db2064419f851d17722b1c0de853d09b20d220c8c6d90cee0cfc0c88bb9037a13645dc85770a6a2ecc23e90e3229a0e840c281f5166a098c1e043498eb21c6c3ec8348867f0cfc0c882d59c160b5219fc1bd0db21184234853d09b2147444f87590e361f6419f855088d3302457485fb0f9e2fda230ce0b03210d262348550867f118443041918cee064467988650db22ee4234811509b214fc28e85510f5e24ac3eb8b350692439c3c04191837a064436c91d7101a0cfc230853f08da439c19088d90e4e1c6c4448759031a2282236c76108d90cfe08a84d90a7e1474495833f0a3a15443ec871b11ae313c3ac90e7114120368eb86d90a7e147457489e10eb21c6c3ec88d30aa1064640686d9115e136429e851d0aa21ebc3eb87d914221c6c3dd90e7032111b6230846d0e3a1c4c46880ed16a119de0de883d23ae223c33b48d78a3a15443ec871b0f5e1d6455a488f913e235c26c853d0a3a154444787d888db11b4230851d0ece2d4246cd0e116fd235e230846d10c123563e184c68cd703b42d4458186c208d444d85808b6716cc19b8e8a86270c7446840f18cd603c2104c31304110fc61918c468323064451e41e786fe079a131c3a1030a08ac60a80c720ba069c1f8827e83cf0a7c13181e68b0323a40d345398fa242fc86285810a72243c27a8c6691a7118446947818a7a14745d9847d0f0210345d543c98126235216ac54b0742310c8a384ef030a0de41e4873701260b5246acc6510fd234e2368bf68ec30c2c39b41e7853e0e6c191876103be1a1c0fe90c0832311f4627819101de079a1a2c66901e1079e249834503cd234626c81b9194d218e36e8862919f1b745d548cd8dba2b1a465c5f9178108ce4178233082923262f28614918f1b644df48c58db21b744df48c38db226ca460c759131922fe50085fb149122be23088ae846708cc14048bb8182031401148b98dba2892457c46d146d22b636c897691570a2c114838d081a187c81e48a78db2281a452c6d11465228636c8ae2913f1b4436c8af0912711847ad4891810a0882447c71b0eb117b62f68414911b17d42fc898e911717d42fc8a0291131d6455e41e383a61f8412f825d045e22a40f1805a854f0a9c3f04843863a22d22f6c5ed06c11e0e0dd878282af19244214135826a055a3f4c36d0fd10c061cb8300910f166483c4589907a1622442c22b087d08e61cb8238910706c4468488183623d2a43ec64320b121de1be81df0d7911a62348ba308c22eaa234c46908da2e6a43ac603137121be116822f082921b6144898c90d7439c59a48678db22c32432c6d91449218e36c8ba28b5b42ec2d6825a8d4739c473686a31cb921863688bfc90bf1b6436889e88abf0ddc2af825890bb085c1dc485b86ee157c12d48598da21b6459248538db21b44554484f8b323212282c50522810b36166906a8c23097c41f86108cff088c93d821c82af19fc6938d4702ae353a426c5671bdd21267d68843203e18e481248438c66190c810483f84be169412c483d8dba1b643688bc085bb0b7441ccb6516c60f345b047f98a0e1fe241bc537058d20ce165825c90633bfc78783fd1a95165e01f804902f904261158108823b16dc2cb811c905f17a4416c095082916ce41785b3105920be2d9831f06362682416c9af063a2c9a415d129166e198c5984829853e0c2224ac663092920967fe862b1fb5207e89d885720f520761528cba90271b4436c8a48901b1b64521474f89c2317c4ef430183ee0cac1804601863203b430042478e9e0d941c28229048e32fa403c61f224d1fde2f587e18c1a181c02d47bf94ba3a2a36fc7c50dbe1efa3e2c6d917711efe36e8bb88f730a741888cb48aaf13ac2ab4425879a109238bc5f50bee2b52330c6db181102ee05d8660800b02ec002456581761592370c0bb0dc11bfe29587668df72484492468589c213c477346778da2197636c8c088c07151422d44bd86fe0fb222dc61f016e437c8568cc288ab180c87043f180d604ca1e0c5c101aa1f1414f8c648707171c1c143bf8b4e0f7a05dc3bf22fe02ec36886d912bd0efe32e80ba877b14d408686b88707426c1f88069034d02ee05d838312b212f449d845b11f20de41ca83b5077a20cc1978329119e115447143bd8d0a19dc05d84bd127614944a383bd078206c4077893310c2124c1df87b88d0b02ec25e87e08cef02ec25e893b128e134c05d845b11f20e5425e893b0a4a251c1de83c10d0a233c83a883301de124c3dc87c10cee447c4714685878207d233bc6830782137c08c84c8899b14d435e86b9069e182c30281f3096a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c60a81e105d218a431388fb0a160b1a043c087177a2ea4231819716ce0dfc13b822b073e17ac3ea90710ec2075c0ec809b1666325c14e81a5176214d4360866d021a092c2f7922504162a3c28b80c51c9a212213bcbbd1752118c206819716ce2c2c13b830b066209e45994277977a2ea4231840d04ee2eda043c08714f909ee05980b709de288a043c5f1177a2ea4231840d032e2d9c294808706160cc45998279161620845118bb7053a316c906877501661e84227831a84f30a745db86830a820e2430f9241144613bc8a380b3021e115c84382e4810f17c4000860d0c0e2ef45d48463081a065c5b3852906fe09e4043822b10420e7c08485eb05361f8447782a9192e288c5b38bb70d06046c9068ead01660f5409b408781122ef45d48463081a2c2c043861f1446151405b84570f561e84092809b08f2037213cc5f100020dfc5db8277021217ac32d87e084ef150458580870c3e288c05b8457215a33320fec36d193106961b6834b0cd231d20cbc52906fe2ef41cd8c1303c6288c585838d1752187c2a280b719861eac3d9871b0e5e1d740d2810f03fa29f45858a23175202dc1c68089065605ec07582770136065c1a1836d04f22ccc0f783f084ef097c069835b045a225417f41fd87360a4c53e832b060a0c0c0fe82a6849b0d2c8fa8678844f16245de8ac50bf209dc4108a23044e2d9c4328529175204943cf87730f8209ec5db4227977a2b142fc8ba910ca14a41b881250f4e1d4c53e839f011207dc92f832b043a073c2cf824d07ce089c140427b98b631644474277958a2c2c1148bbd051611cc5b3838904f6288c2778bb7016609dc5d4427b958a2ef413d8b0a88e72b145de8b0b1826288c13dc6bb1751030e0fb827b110a0cac378408789de451c6098473018602fc08f808682cf1dbc1d681668edf3bac1d58f86834701fc01141a19846068436d81a3104229140d981e3059a2e1a0d1c0b50b0e02d40cc81b303451bc606280c1010f021c01141e3873e08ac1bf800d018a13ec37890c303c60804314820a834302d436d8bf90ede208452281a115d91dbe5fc8aed0342161e52283af8a960e843b741a18366068218dc08901a503ee07b80fb00450b364468c06834729145fc8b2121be02dc393871b06ae0ebc04d80eb154a0b345ad831b03462e1c14e920d180d068e1bf8c7b180614d455286bf0d7a022419586070c1a19b425a889d14b6088a0d0c7590e32410486f8b210a8a0e1c0d0810f034602cc2c38b871002301a2c3caa50656161a450c9ff0b5228d2436cadd17ea21b45be42cd83ae0cc4166489f851a297a447cbb121ce2cca446c18d1226222660190e716b521d60fa8c0290db33443ac486581422b120fac47d09a607d2430d1ef0c2d125633c91f50dd902d605a91d7092917a61ce842b13b217040e288e50d11125605a87cf092a273c07a86cf13a112562f4881722a614b424a45e981ea10ac4f489e3131e275c30e888d0a520284092879f0f521f4c4e44495892a1b3c4ee44958d9e26349218d1d135511b623e849484df422c26540b590c21f3c05a826f08da26fc1d084bd0bd1218605a87cf04de11b41d084bd0db6203636989e88cd7150493145e98d9e2702236c46d101a25da236c6cf0db626dc4e0837f12d6052492d8745135e11744c989b9016e1034335426f8f9e11b413785e90f9e11b4367826f90c209bc4f448618db62704137c39d04dd09de2a0840d08c609da236c46d0bd21b3c23645e98da626fa236c0b508da26dc0d9896e884b1484206845f084911b63e780b508da17a44bb896512ce17e4057861d12e2122429480a1024a1e7c3d487d312e517a640686db130e264c2fc80af0c3a26e42448529014204943cf87a90fa626ea137c5e904dd207640e886d137d2076146828b130d20360d989be88db0994406846d04df151c29892230396207413785ff8d961b240e285fe903b488c87384f284df0d3435e86bf04de129c33888c8901b099423685e98736151c298922307da072c895854f0b8213cc06a91590bd21f923ebc37d07d91f4e2a0840d08be11423e7cc9f13ca45fc86946bb88c61514455466b8fa626ea2d8cc2911a914e60f9854e8a3b19ac38642e38a72276a05ac2e3016a27344f2851d13a616a4705898a8b5314a42fc80a10eb247140924539831a277a28ec0b512ea14741718379139a27944e9860315b2266a1e0c3a121c645340c286bb11f60f02171cc9f016b147407a80b4857f0afc31d8cb8857f3bb43268f24816b147415f8539137e26344e7853105c626741448385016a16c42f8831b0d7e0df44d542e3939e1d141cf835106fa275470289ab11821a0418d871920821dcc171839d12ed0b8e1c3854503462614059843f04fe26cc0f7829d05c514e636d89b7130e17e4294875901421c7c3d2812513710d5e2948d16857f0afc29c8984857f1f3c28e8539139e267429489bf06fe14c435e865f029226cc18a857712ee0fb41ab82bf0e4e16a215fc3690e361dac68b809b20d609644d581cf057d14e629c86db136d1f3e28e837f0e891d861bf87608f03426c8cc8cdc8ec3183402b466b92aa19aa378c22b072e207233acd131ae919ae2e1913b050514e628e837f0e8a14c429c85770cd5098613085c90ae919ae36d887512d514e636d89928a3b435428e85390cd6) (ReplayFast.packedGroup 6 0x1de43e48229972a07ce26d84ca8177077c08b8139010e016c05d859483bf001456281171616073c1458b33182613bc8a38ba9176e2d9c059810f192e0e2414e88070d0641f43ab41cf800a2c2c511838d158a0a2c5db85431752187c05b91270eb61e140d2c3db1729045e002811710422c2c562828b176e2e5427a85d3183d045e002805b20fe26f202dc05b000a45fc562405ba2fe016a088c80b23c215fc44d405b822e044402d81390556021a02dc005022e04441b88821161608a42ec8ba100b62c2c5b38389181e0e844de837d030a2edc5d484df0232150480b8bb1186218140d2829b0b010696341811909be11fc3ba87790dca1f2428084c680b7001429b83a10a960df40c2880b081e451c12485190252121461884350c0a0d2c02d887f0b8a43041918a7c822f044408b8821075e044208bc11718f2044208bc11702220cdc8a382f92299045e0888821022d0686184870e822f0014585828b000a26f4599831d1dbd044608b8005158a04440e78117156604440028ac513fe1cdc19481a51575045e08b81a1022200140e78a22822f06840888117248e001409c808707aa2d9c5db818d21ce2ec20e7c32f0e6d068608880050342288c1bc81cf140a49344fa41cf86f2283c14589f506663b7c1c7831114290686088811723b2001459981a116ce244c5db41a1800a29f409c808701770cac04481f70175045e0888117239a113a0c7d0e108aa3dfc393868f04e5045e002818f16150446002811702222b144ff90e715c2073c0d08aba839f0df40e74111822e044487381df12ea28ec1e380ef0e3a1c4c1a1412d82260c5c09641df822e04440ef81f321ce476417f834907e1080626f874e83e7439c17189b083bf044400289bd14462d9c1c5811308c60b245db872909be1a0c1374111822e0c8408b8005144604445d48619161629f429b823906460d2c0ef8dc48223001408841c786ba31dc0974117800a045c29b81c7158a27fc4c58ab3039a418429d865f03e62aec13a90e083e70de40e7c38f14a1071e08b8537000a073c0e38b33141e26a4594837920c2044c174813116ae0db432f87290dd20c5c26f818d0d062d4c35684730c9a18d475341c78a6e07cc830865f038e25d450a80ed0fd21c541a141c78a6e418432f82010526071c1314293854e2e0c13ac72704e71dac3f4426396fa244c5fa420193be244c4d841f3937a288c5b3830f022603b419b8caf0b65073e00281cf16660de41c78a68839f00140e78379071e27d41bc838f03e62a840e38a9883e70de41c78982839f26f45118ba9176e071e2a2831d01da045426f846102c213e438787c10989063e30c8ba8822f00143e78117158a2b5c4ff8ab30a521cdc1858ae7022a137c23041178f9e071c08b81cf03e6063c1878b78831f03b41b881f317b62de42a2838b053a4384393871b0ed610f4281818e83e716a443641cf914228ba0e3cb470b522d3a08bc00502220de41c78a910b522a62088cba10b522ea204fc6811db5001600286db013e2e1c08881b30599027e36d8005013e04464108a44813f1b6c1518beb000a2a940fb809f07aa022419580bba4be08742cf82c107ce211425a409f8db60a8c5f5800513ca09e40a880ef1806027615e84cd0c0a182c336824b0969001636d8005170e2bb45908293070a0d9c18a809d13ca06ec0e387890e3610f41e38888813b1b6c5768b21000a2e1c2c3831503660c02002c6db039e2914590829315da0a8c5f582ab182627940dd831f038e1e2460384df0f161ba438987870eaa152c16c8229070a0d9c4a78b5b01da08041318bf903e6027c04e810f022e044414d81a704ea1b8400280b30d021d0c89382730e8e188431180bb0d59073e36d8aed1642073c4f281b7063e0c0660681c6839f1b6c5768b2104520a4c1b382a317d614dc0d9844906fa183c1928c030a4a116438c874d032603ac6fe86bf039e0c0222cc6db03662f4459044498db62c841498aed03660e141b38b5b0ea21b6c59081b318190aae1be82aa887b03b414e81f285d30ba450743db88ce11621eac537064a0a7c0ef8dc514b20d2c11c41df86fa0e7c33981de83fb19e437781fc86370df41ea43018be231ca160c60b069648fc180832b0496172a15ec845099a0ef43388629096909260e28498848f111c22483db0822008a11dccc9087a0c6a100c71b1c72063c27e824683e71dac38d8193031e0af416084fd048a08ec12441df8cde07cc12590c117c608040ef44738c4e18a414b44638a8615145fa41f38a6e10745f181f2889f297c30c8a9886db2ca44008b5685ff0db440082fe87e32c6430c8bf087ab0e6c29b832522660d2c35f436d963a18645fa434b8c0a182c0f94151863e05421a1ca150afa290217fcafd0c322df2174caf70c322d3a172c60b106d0b2622082a685470a8c1d18417010e1b6c5768a45180e0d9c18f84df0a5206ec3ac871b0f12071c59080c7034e043c230901711110a8e15183a3082e021c0db86db15da2d6c6038367063e439c08a84df202e300a154c41d0d910a9e5c18c1117e90a8e1c383a3082e021c294888104f10a4e146828915d909e636d8c0684ef316486b8ccc844f0d54105c35b05460b220d2c91315cd06860c68ae6810f021c5f586db1741021e2c480b50342089c0438a7c832f0dfc115825b20e2)) (q (ReplayFast.packedGroup 6 0x1b6418bc1bd20dd0c5636e86d9119e0c54586831716d2304c51284d70a3e0a0c5cb4317862a20f41d78a2510021ca4845811b0a7a1a0c908891310d60baa18ac6d9075e06fa05dc31d01750c2607983cd213e1bb2181c11907910c068d783eb05ff01a406942eb8db22eca174c1b5046a003c4b441bf836a06fa16fc0f3079a0b7a172c7691c1e0e9c4184227985e034a0cbc39f04d630540cb88bb0be21834113800120b507c601581f084df06d413741178a66045a0a5c147029507ce2a081f285c715041ed42cf8a4611b2130c57304c10b362a2883480e3031403842ad8a4a312a078c52301e109ae054826a83f70d4c0fd4235855a08d2164c139065907ae0f586c4858f05a433d42c5819e30ba161c19b1d490b0666a82431b6d0af62fd88ca856f0fdc6c242ab8112497a12fcfd304823e120fec29d062207f20dfc1bf1449093e0d78e07214202c206cc23101b203140559213004508be5dd811b16d5082e574871715d50646117819123ae23120c8c191045e153419682b70b1102b61cf8c1506f602b41058cdb0211082e1bd822b015a08c4135825f107e082c0114191855a49140c8422f855608bc196885e845f0aac87384e1049e0cb428f88ad0a7e272c2a887d90e361b6411742ab849e0ab40c8854d05564914462858905260df487390d10a6e0a8c30288770c5213c43428f1f096a18ec0988e91022a044c5c242ab8556139c42f42aba1ce1382154c6d9145108c611880c10822029c04c420b818a082a153c05d011507c602a88b303e10a8e2b3856905c901c604081f900e10a6e6e586751a26363213dc64314a509ae115837b0ac5093e1568821032101b603680d4846b003c0c88d1d19e5064668e8190838f1b6450b4191907a23140e382b70321071e41e800f04f606e412790e70a9a0a6c11a881d065a14dc26c839b06fa13c41358ca1058a1afc1a58605038e1b1a14dd0e70262153427084f11d22045408d86dd135d09ae2a684e109e21a1474881151039093e0078292846b0e6c14f837d0a9a1a1464a853518620b142f3889b046a37cc0088019025e0a6c20e834b04d60bdc127429b853e0c0c41483230c123b8a0c8c19110c50a4e36c88b881b3036c06c807f01550a0e29f90df08ca1c920d1c083034509ee68e86de84df06f44bb41e9811e008a0dcc26f0372478c0f441b9837209be36c8af88373003c0f481b90da245fc4cf41b990b2229c87381b9065a147c15b853720c2197c36c8b1b155a2c7c61b83c683d31b7443341cd8516201a007c3af001e07a40e6827b05aa09ba13dc6d5135606445a441cd801e07a42a581cd04e907a600786dd03d109d636886d916bd091e3a5856483d31b6459a400f875e003a06ac383235621fa007c6dd001e0dec06a400f926a231c1d0827506ea377488f84ef017e0e842a58c43228e1f44123800f121607a213ac32d0a9a0aac2c4422f9182273a06ac3a1030a438c8a680d50b8208bc37d4273879a10940c5849284df2d2c0c889ac84c7224c3ac4247830a0bac1678360803b0e1c00e40e5830a0e84871914d09de03948a34229853a0e2465f844c84030e348f9401d836e00720f3c34f0f6d06be0058007026d06866b98efb029a398a072c09301c9052e7208e290296349a0b0c04907c5021e0048896801b159c3864005800a0adc0b08005078200348eb8004801b05840d0800d010e04e4841800504560dfc1cf8c0f026229740d78c8106760b0c49087f6835f04c43df41a18342199c51141a1810e04e40b0908321ce00340438139034204c4043813909e206bc74884df17fd06be09c84f11d2213543a741a1801a021c08981ae801b0584002800d223e0682006c00d20ba031427d41a182c2021c09c800506fe0e6c84190e703f6079c0d089f483f7142c28882a924e5068609c87dd03f613c40d080ef1dce2ec444f8c0283f707ec0a88a83071a2c2a0d7cafd045228520d0c1390401058600291d702c2091c04381a1104241fa0d0c161073e0014115837f0342031c2a581af2299068604381390341091e0f18004847721bc28c4229970e2de43018b7c82c3021c002816104522ef45858b3317422ea4511861f0a5209ec5db854119861eac3dd8345176214d42bb422982c2021c00286db04f22d6c5228577037614d443a4161810e06640b08bbd16162e845d4907f0c0505861c380870db609e45f5816116b507ee5fa8463163a301c22d8be483bf049c09081d2839f02246444087839e45fc04341cf856e00120d2c1b303e9068652e846882c314a444041178156091a088c759117a1f4a05dc0ed02c20684230405b81da0542002c05b000a45fc5de405ba2fe044441081110176045c09c8087000a016c51183d508c62d9c5db811b0d0616540d2861d039e02cc66681df0e51073e5f1853704760a0c0fd82c6834b2edc2318ba9034a02cc0e741a5999a1cac37581a4839f2edc29b823b186221145ca84ed0a3a0b1c26d8629201104460028ac5161604445b381cf07120a2c277914717522edc059810f100e1504341875703bf422c114411181760df408b8139010e14dc00281df1446044440585e72121077e00280bb022e04e40438b0b071a2b14145831b08c62ea408780b72476201a05dc1df104202ea11cc08920a502ee00280bb176e2ccc5b38a231752151408d868318b6) (ReplayFast.packedGroup 6 0x3c5df80f7183a289a07bcbc1001e2e6411a8bbf047217442758bb5175a119c1848273174a11dc07b8b371056186c0798e772046400c667873e81ef003c1898bbf04722eb41848273174a11dc5cc8467046a17442758bb501ee08bc8da816b02e23ff47348c69091e175466c9002845f3ad43fd8ebe81ef003c11c8bad05ca1f1c3758b9908ce08d45df85d1099e0c241398ba508ee0c54204807306260f2c2978543021e08bc0cd829f064a0b8c229817b0c3e102c07b8b0f088a485405542e5801e2e6411a8bbf09d62ed423e8543099e0b94261810f045e1a042b64315801e2e6411a8bbf09d62ed423e8543099e1e5c3cc87c10f760b942618679021e08bc340856d166d0c4e0078235177e08e42758bb517322eb4292847d0a86133c20387970f321f043dd82e509861244087822f0d0215b44154273801e08d45df84eb176a11f45cc84cf079a148420387990f421eec1394309801e2e645d68467046a2efc11c85d109d62ed42678ed908ee2e9416483cd161e101c18987970f521f4a11cc00f138204542a1823517322efc5d682390f8e1f2c375872f04022c3c18987d30a8e24f45d24239801e133c5df84cb0d021a0c2a78b6a846b2e645dd84db001e2eb45cc8bc108ce08d45138bbb177e08e44e08115061211dc18a81b11e190c568da870d109a170c2de8ec51d8e18b476143099ff646d475e4239801e2f0411a8a2717762eb42a08b99177e151c9138ba506120c543e987ad2116132c087822f047217742e88e1f12aa401218ac00f177e151c5e08b99175a187430f8b0f219a476c2e890050bba41e4044890f0b3e48c2184c00f177e151c5e08bad0d020c2430e861f219a2c3a184c00f0d022efc2a38bbb061211f48ea8bb48613003c5dd8bad177e151c9138ba517321f4c3d6908b046a289c2a084c50a9e08ba11ac00f177e15249138ba5062a2ed42908bbb08fa08d45d6839d161e15045cc8bc10c3e1f4c18487aa862b003c5df854923a50c4e0078bbf0c3a02ba188c59923510c2620687a10f761dfc1398ca286070e7444c42eb873e3812174c34d0e750b962a0847d09a2131216fc36f0482090c6d942d5881a1f34661427985ca12220d2c08901a23232072c00f05aa09e416a81a5046e0b7c072829d07010b7e174925b244611dc26784eb05d61b6c5f38c0117a61bb48fa82de85d728345ac8b4d168a06cc2d442e98da6198216ac11104eb003c00285888223069411b811101ca1ed41c041118db6069413a86d30222292492d922308ee133c2758a31145628f429482d48223151c0d981f51226483c6028b8124b60e6c23b86cb17e62f845e6861d02210b5623e830884eb1b4c5af853124b6488c22e847709d6206c5088b5116922d045aa85430366103429480a1079a11f464d86a0834b1b6c0d282750da6302213ac00f034a1b4c13a8c0a8593150c86f840d08be02dc85742758da609d40d282c923be2e2c8a3868317fa043c3c687790f9207cc5ec42c99492151c0d981f523aa3012157c821075d09d636d8274855314bc1e14275834a1b4c5af41a5834a003c002827501c3003c1bf80050e8a0dfc29886bf0d7a181c8fc80e122b215d2151c1b3147906960d286db156906960d2829d801e0014149c39d075d0a0e0079223000906960d286db140106960078005034a09d62759222834b1b6c57481a515c509be2fc8a1a84c7174453f4235973213445da41c7838e1b4c39641e38aa614620e3caa90db62a020dfcf6b0bee17d456941bd821e08a20dcc6cf144906d62fb85f51581064626982ce822f1b6c524410d853a0c44920409f86720ee200fc5bf0609003e00f917f0da2003c32e409d905e146200fc6dd0f8a003e36c801f001e0274410810d04de064404f410d803e003c923809fa3b209d204ec01f0a9a162404e810d21ce027a086c3170321027e08b84d7001e15342c4801f013a065c466837d119e14f44108293037e043443182a30a6e0f5435e8ac90cde0e2c08d824b013e12ca04ec6dd1669007e36c800f003e20841cf809d04de4764007885f037a204c3ca871910a641041c781f70efa0d44649412b83ea277204ec00f24ae476415482c91025007e36c800f10420a4c2a685890a7a233c0da82c91592078c466801f013a218c26b810c803f233c2a68589073e14f426b810d10c614dc08b82af0cbe1ae435e860b069612c4364824b0a1a007a08bc6dd05d5043628f8262801f04ac11a810d001e045c1bc838f03721b6453541b98db20434095800f022e0b541bc838f0a3e27dc0dc888314c106e6086812b022e0b540078379071e27dc4f0826f0a3e26744ea8283138d045e007810d025608d442f885904ea147c44188e51025003e0958235022e06e400782e9038e1b6426c851f14222d441418b40838f1b644d54117825604340de82d506061e5407681170e3a1c4c18981c6860722b416488c2837b217c1548117837a045a174c1bd05d1045e28f811682571b6409542c9836a244a095c10d025637fc1bc91cd10a504ae086812b075e0e5483a91cd14d647344fb891314e104ae08681b5075e45fc409410d8db21b74086411789b20c0a086c31b062a08d441e853d137e2cd458684d90592147c3d78883060611745128b69030a14dc2a5914d21c604ac343834b03ea1ae4175810d022e120491b431b862a))) (q (q (ReplayFast.packedGroup 6 0xe6c1cf8b7b16fe0b2457f419382c60674095857b03660e8c088815110121b4c5c58bef064a153c1e68d0d1de61a7c354879d1e0d058e095819d03660e8c0888151084a151c3eb893d073e064a095c151033a13cc0d9812b02c603bc07686d3001e30143eb8819073e11dc0c9cb1b17c20b245f9416389e6151c91380b482a306741c7819903660da4095815113ba137c18f81151c06007407686d30e52003c60287130eee1ba43eb83f102c60e6c1cf865f00e62e0458d8683051208243568a9f06e207bc2044151836615ec0fa80ef1366003c1cd87d7101904ae1b481b302a22774095857b09a6149400789b303260e6c38e87d70f7a0b3c4f4438f833a0e8c0888bcd0af62dd41cd87d724b10676211819d0526108c0ce8a3d09a611f41d181110a8e1b4c524853107e20df449e865f0d7e28ac51b8a310be207ca0cec423033a25dc51e84df07aa06ec30980ef071e07d438e839b001e1ef43eb82cf149106760ce8705084906760ce80b508ee496c40644358da62922212c6d31809108e002834a881f00141a244098b9e25ea203c4df01750fc6298896287133f9480883fd1b090b1e06784ee839b001415783f10d9e092c17283390b12453434083a1000a208470584ef228e0d2416380b3021e0e240e687570eee32c41398ddd06110fc600288e50b110f9e8098643201d0b566b08f9b07f63e2214ecd611f3610147ce411f87e2152402085e909de02cc36d8b8f0c3e101c14e8b931732150435783e70a56047c5c682d508fa47545c8411f8a920e846219147023e074c27780bf034611dc06e43e787e217a436d8b8f080e2e4c2a0804123be2d841c4861f09de02cc55f83e7224e1d6c3c28cc3183a2e32203c3f10bd21b6c90183ed89de0e841ce8549030a14c41f6925b244644ac23b889909e620bc2f187e487e3001492443e7851a0a2c55f43db9f7e192481642499b26053473f409f8ba22a2204ed195013d01b66788832809b0334067804d10ba40da020c5e904920e742a484ef228e01b408783db0db62c1c5828b090a5a2c0426f85d108ce01042a080b3030a2c0c20684530f5a422c04e84ca808315248a384ef0742061423b804087b7451c03684ef07420924149839d0a92061405a8999132e11dc4ca85d108ce01067fe8c3d225a413c2ea8599088e1fe4020843287ab06ec1b48a1c84931b6c124853107331b3c07b424987aa15241cc81ab0252121c1ce8249090a1d9414981850a320f6c41790e287b713cc40843d5873a15241d085fe87a7001416341bf837e2b921e4c0ed21ce003a1e1c3c3155a17ec58b43c38bee17d455543c1911627f42fb8a32875f22fc518438f822a046450b4385982e31ac60c813d19010de672c8eeb029a35a20d0c1a106f2354c0a78d3086f3054c0ac8e4480a70dec1b0890900a602a41bc438399b244d20abc157109218f4327903486f30d3c61d420380fe0224101437194022b8c0c68ae886df133c1be86bd0cbe1afc2f880f517562ecc5d18bb908fa2e5c0f9c40d0a420f3422f8422801f003c50881f316be057463c8b3482bb05744d58313874603920aec15d16aa003c508819d89ca0c7c0dd8369033a405a0aec313001e28440ae8c1d169105760078a1106260e7457c838506de26ac0f98b5f063e0e8425e8ab5037605720f9c3130da62cd40f9852d055b08f48a941f38626003c50886d3166a14ac1b98b5903e626ac3588b550cc60ab43de88030d6a475c60e883a86df003c50885af062507ce1b781f2801f003c0d889ab03662cd41b7d1cd14d507ce3698b34801f003c59a838706de2ad41b889ab16b21104394908b16a204541898b410da607cc5af868302922caa1b8c00f01ca2cd21b7c00f166a0dbc07289aa86df2d640078b35070e0c4c22087270e361d644048b48801f475c189823d0a8e03d48a9893d16be14b430b883b0cee2d52002c00f000902d600780b486db003c1e9435d801e29721a5c00f18450d260078b22868b003c6054343801e2fb219dc00f16e50ce60078b88865b003c51d4321801e301a0e0c00f03810c6e0078a44862f003c5ca4315801e2ef2189c00f16b50c260078b5c85e7003c4f242e5801e279a171c00f13890b1e0078aee854b003c576429f801e260a139c00f154d094e0078aa484a3003c545424b801e2fea11ac00f17f108be0078b20843f003c5f54215801e2e1a0fbc00f148d079e0078bd683c7003c59f41db801e2c420ecc00f1599031e0578588818708d46568251046a32b40b580c306ee07dc0638253043e0cac13940c7846a030c06e8cad046a09740ed81f7042a0f9a061c235195a22140fb80cf01860764117825c8187221465680c3019e03140638479046a05ac1bb8cdb045641ac41781f711760a7c110822303b642ec0f181e7058e039c152824b1302186a125ccad1952092a152c4f30aa6155425384be83c70bec17982a5020e038c29681e3096d0a96700824a853f32b4128c5b9109e175211ac88503ee08d41bb82510196087419580cd04e71624085c10b0ab908e60dd80f6846b221406284fb03a60a94084422fa3521664110416b845632dc83840f79776003c11a84cf17322efc07b8a27030a15241ce8b0f02d62e945e08bad0a82187c3e987ad0f36422c20383cd176a14b42779147021e07cc04ec4c50d0211ec04e887e82d7) (ReplayFast.packedGroup 6 0x451c03284ee81fb025c1b040ab881e02ac10a80fd05e6046418d81130716079411a85450255046613a81191c160a9208cc0ab042a03f417981e5061e4534340840f023220843578229045d07960078d1d04e9046607e82f30156085408c832081fb001407e85890666094a07ec3b904e9030618e800e8157108c18a800505be0d1204ec3d507fe101c6be407d81720f6c31986311f610136112922104390096230839123de0ee41db834f06a20094199804d013a01f407c80fd117622c4703822680fb47bc1c8909707720edc1a78025009a027430b83330bba46540f2817306a20e7423086e3199e01f41198469091207245578acb0f722ae204ec3b907220edc1a78025009a0d4419991ef212e0e7423080ab18c205c40b680c50466177430b80c108d208c4059809c846314b46f691d481830e7490781af07c102ae1dc8391076e0d3c012804d06a20ccc8f7909708c202ac16285dd0c2e05f4275851d018211a41ef890f1c09030601284eb07720ccc1c88461232a0e742448a8714ca1ee453740ab87720e441db834f004a0134199839d08c2157427581790a3a036c06e80b30fde1774167809d950e27cc53782771511013623b893d01b21574286817102ee03a2012c391076e0d3c1ce8461050a02741438231004a14bc23b893d03e61434098844501d202aa012c461072202741db835107720094026820f019e09fa026c461073a04c48f78391212e009430b80b508c2027414283b706a20d3c1dc814101820844026827f117647fc27940c187220edc1a88461013a0a1c1198231050a0e740608469091108ce859909a818308f40aa863f08a9013611884610722027414283b706a246541dc91ef0422013413f4025816a08c41c883b708c20274143828506a246541dc91ef212e0e741d18233018211fc06e80b1004a44c4021849304221cfc140917b23060db46ea8441027605342128d411a76090469c44419baa055422086450933191c7cc436d891207fc71f8e370ca20db2249c0dd046603040588043073a44c405a889122760b3c30b848902aa1ccc7468e891d0e21f4749447f87220ee41db835108c202741198285069e0e7404288bb087a04c48ff443d89e61572212c0ed036227e2119c27f041e036a118c391076e118404e8287050a0d3c1ce8233084a08c449e80230a1a2a6a212c23308c20f8c204c56b0ace3492119c4610722027414283b706a60ee48f79097073a00240429131008a03740698477047a02d430b81410aaa154c212849d0a3a1464417823304221022212c46107220274042804501ba0a141ce913108ee02d48f790970c2e08f406991950dce432c4488f652276102621e823d08aa102409d8143084910f621e847388e6050c09e8e3c88e73a3c0a68e2a881308f422a84090c763b2a153c03f054d11a67078469047a0b3a234c64d08cb191c80642858722118404e8391232a041c29683b706a60d441dc80af0a8e454c49e8465105e09fc142820f100a034a1b6c1551baa38fc1b68e3a88c30e4422d83b706a211841dc82f704fe0a041a982f9191e47bc92b90970e42151c49e882f08ca151c49e80b50c2e1134234810a88db050c6984469847a1774067837902aa193476481431b21119608384a923a5118e3328669180911864ec845b800a0b7c1dc832704e5115677484550c8e3c8a22ccfb70c623ee222ac391212e11dc430444f8a62001216fc3b9064e1b3c12942d185be0b42226c44d089e295454a444f8bee17d4527444d81e2411c5294397872e47f2224c5b5234110661218418888303b4007443d8c7e18d46ca44359ba6401c2108fdc884b34cc31a8d2e8827078c33281e68813395c0a68d6687ff0f5420383ff1afd101e201840120090f566bd8ffb080a3ff21e4d1db0ae90f160d883c4855311dc15443c58376286a1c7c5071d390e16755813b1cc10df608f89c6859f0b3c412862b0789055674a81551aa50dce3a0838482ab04f4722414b8bba20c20a3c1bb036228920a0c1470296050409e81551d2105066a781411a6d0dc60888c0086d3169c2c6411b8db629b453a8a7714ae29ec4f8811b233d054623b815086971b3c07842cf904a3f7c1fb8d7e859304445e9423b836608b636d8434843f476c8db8574840302dc8f2820084130d7c11d41f38a1245820ccc0e51055064e297893d1836143c90d40a5845a029404c84130c2105460a8823d01e206c405a8151033212240c981b30a5203dc5dc80f117561abc20684db241e2ecc1e6866308fa067633586f4832714c4873837d07e21afc32f85f103662eac5d98bb909c611f40f94151836202d400291e306960c52096c31d150504ae07681b11ead03c60958ba302a202d410f80f513b22fbc340812d1f6a043c0c9800f047a454c5ee852d17ce2f842a080f10d4a30aa0c9c12b1a3a2e8a096c21f02562e8c4ec868102a202d451881b1025a003c5f38543022a101a096c151016a087c0958ba3146206c407a8bef06e608f48a9911f0a5a2dec0968be08257054405a8209099e064c5f08be7063e04ac518819d12f904ae0a8821f07da04aa0c9c4870325082610f92230255067636983c917dd05465498ba302a2064e0888be682c70da43004151974603945d190e702571b4c5f74111884606741d1854702a204ac08881b302c615ec0c987d7127a)) (q (ReplayFast.packedGroup 6 0x336c0e5825910de129c2794107820e347c104906a83db192431e8fd683cf0cac2ee41e588d602820f1ca25022a2ee20edc371176507663af836907c5072e10c85dc831f00140c78588837b383c050418f8d9e063c0028272831f073400286cf03ee347412585450612473417280ed036206f4193818e837b073400286cf03ee0e5468e81b1061203b4125854507660ddc1e981bd08c2063e0c78338837b092c30c8348832f137c421418d83da06046da82411bad060611f82431ea9059680182b71fc9058e3b380ed02c9027604e80a082bb0b3c05041418536028208fc3cd0141045e26584ff0991044e27480a0815b134c08b40a1814202b40899204822f11f420685410b61044e05080ad062e151c29881cb02262e3408b848910e610c42ad914721c6453426780b3105e1174087861d0d022e3c28c8b93081a150423d845721ee131a08bc0a1015a044c5c68529062e045c8738b2d02ba133c27589b517260c7419f81411431045e05080ad1722045c08f8b2c822f028405683170fae0e6c1d08117143206345c9415d814202b49118316823f028405681f51725044e050815d015b044c0568489072646540f183b90616382c0ec800503ce1abc8a688e51042451c3408117037a076a089c0ad03f21222056c197022614b4056811f22ed044e0cb80ad0a92044c0b1818103ca164c279922717861d647058aca83cb065c056854902c602d42799226830302b463c811302c627245e783c71c162b42056c1e5015904b6076812c815b07fc08980ad0dfe0c7407681ef032e02840c0838d15062f52056cd1d03de044c0cb8163015a14b40128af3167620241568603167107fe0b180b51012065a0f7c113032e058c4b681e5145a1bfc5058025223e40ca0f2c0f5032d044e0cb80f503fe1c648208197022614b40f286cf055907965168bcb032e028486f8180822707fc0f781e50e3a1c4c1ca821516862f3c1ba911f09ca0ed408b830b0225085610a8817032d044e5168bcf0226342210ac19702c610f20ffc19703f3058c085811f823e08f20f7c16313921b3c4e341e5832e1c7438981ef01ea07920f7c71d0e26065c0b1852b0d9e271c5e9831d09be210c19f810f1f6a28aa0f2c19702c627245ea84df1086043c08a8fb51459078640480b4832f065c0f1816305c600140f386ff0e3a1db422d811708261fa20cbc4c104a1058e1dc8333065e29941dc8329022e0ccc0b18197150e07f454441978a5a13ac2d7887313e6244c5444163a39a09420aec809062d0396323863f1dd1028636d82c924b202840cb854723aa439c82b89c707da05745158365003a2f4a050c0a103c2065c5898289159e496425e81490742045c51582c917a6439c489815c814349840ff81f9073e065c0f7838703ca0e8c23b8163014203c45e3828f0fae2ce410a8bc30a4a1e0c07280b4842b0e7c0cb854703f211dc3eb8b3903ca03c414781ef06ce475405a8319003a2f120b1c19703f211dc0ff839f0a8e07bc1c381e503c20854294852501e22f1c5e1828f0fae475459c81630169085636d81ef0a8a07840f28e390e32410442380b30e3e1e940cb81f908ee07fc22e839f0a8e2f6407885310e8a1f5c20684290d961b241a8815d0be2170431386b9077a2a3432f8bcd087e0c3408b41ff83f211740cb81e503c21b5c295847701e22f242fd8759014247220fcc6d30db6065c92d8bd883df065c1ce922c83cb07940cb839f097a1b6c92c41e58db62b3a0f0c1e103760df424441e189120a4c0cbc0050da6079a0c0cb15004a2e620a0c11f172d04ae0a080b4824b06c45104117824a2ddc08b86d316c104960928489023e2dd2092cb75023e284c19d8b6f0a8e24f45b6860315f61d141bf85a91571045e5ba811f09120cec0128afb024a2db408f8116824b202419d41179426180c5b740ad83fe31245a140a58c963eda037c463001d014e037826b073e305445d822b04fe065c056837b014a014c0fc8a9d00de04ac01286cf02131b4c5d5406f84d60e7c60a88bb045609fc0cb80ad06f60294029806f00ba42740b5809b024a07942068109022e17c412d81e1193a23ea08bc52b05ce1c7c3d288a3085104260f28125022e09ac1cf8c15117608ac13f8197015a0dec052805300d6069c037805d03f242740d880b5091216b4084818105362dc412d4109873e08ac0cb80ad06f609ac60a88bb014a014c02e80db0256151c84e816b0fc613ac2aa8151054217d4000810883cb02b41a5812584d60e7c60a88bb045609fc0cb80ad06f6029402981f9152a045c0cb812b004a03dc0d9839f045609ac60a88bb015a0dec0528053072e42740b5809b0a520d5c38c871f20821e940928b8b10023022092c197073e08ac1358c15117609fc056837b014a014c0fc909d02d6026c31481250be2096c0f085d710f623ea08bc12b004a09ac1cf8c15117608ac13f8197015a0dec052805300d6069c0f2811701ed07960958025015a0dec0cb839f04d6305445d822b04fe0294029806b034e0656367822d144904ae135839f182a22ec115827f032e02b41bd80a500a601ac0d38397213a05ac04d81ef015616249238d1b016a0c2c09586cf049504ae09586cf03ed04ae2a2812b0d9e0ce2095c1b10716044c87087270e521c6c3bb82e705c20d0c1a085290329014e27d80528233) (ReplayFast.packedGroup 6 0xa7e125900c853b0694098429b83c202aa149cfa30d663e7a146cf9d1f12092c7cd4289869a45c212cc24b1a9102460488258850f3c5c1288f0084e709cc6a54285921e41e213ac3ef04e909b61368ba684e73c3c1288efe84db047c5cd4259885e105203ac25900ea053c6af42599ac602847c5418b8316177410d821104b209b46b088870226016401580a11ece3e7c7c480550b2246f40c6810121e509b67cc80751ac1096634a8fa4831716f40c5915f226a0c1c12c80a10d3a3e520c5c5bd0436062c2ea859b04b31a746b6418b81421a7434a91811f2a3e5c2cd907880b3062c79d82871aae07e403a80a102263cf47a78f391e6e46f4383927d22be36c46fd8f3f12821aac3798f352092084402c8f30831709cc79e826d03163d3c0ec828483173ce41448f37031600348a7418b85123cdc12c843b03150a2613682731e7a0944142cd571e7205e4142425984da09646ab817904e63cf479c828587de1a6213ad13b060909661398f3d04a23ce479b884b1e8209cc79e868d04b109b679c8285050e09cc13a82211e7a355c0ec8f4f04da0a240a18ece851311dc14f426d84e63cf41438d5704a23cdc05a91c104d90a1e79c83ef1e8609cc3498f3c850b46d474c4275a2763ce2139c7fb1e71062e6d88e4b03163b3a136c13d1c9509ae00383e484b3476c7a14173a35e255406d416d8db603c2096c1b1025903be077819081eb28f407a86db143d03d651e832d01ea1b3c51f409f813e2a8a04cc13f013205b41949143085600940e2416d827e276404cc179027e1574135803f019e1fb40b6813f02f205cc12c80d110820f8c85d825d039206ac2d385130902068c04c8ce906262932135c5dd02da05e48d782619e1e3c341258efe8403399c0c58dd0835714b425c416d835605e4129826124ee0804067831302da09b2130c179027e151c911820104b206ac2ab81991082186c2ee825320463fdc0a79030840305e409f81ab235e09ac12985470aae17748028261036608041188bae84d705e40b685dd035605cc06880cf04e6094c13a8a2504d62ee213ac1b313ed094e13181b304a509ce2ee81f724a607dc2ee826d03660a3c14689eb00a627b2136c9f114f609ae1008e1e84c707dc53f4261840208c451c4259827e05e4928425383ee27da0d5c13f02da05e40b9854903560d548e88083019e1adc1c780e881430fec050425187fa0282125c3f90141090e1e880a0846b119c050423388be0282118c4e3014108be1fb80a084530fd40504227879e0282104c4dd0141080626d80a083f7134405041f9880a02820ecc403014107362a2820080db1fbc036405980b211220e5c44f10ed06de2ce90f4834b17a40e6418f87e20012020c041039905961ac81fa82bf1f5c0024159889e37120abc167036e02120a9c0a105aa432c14e414f87e60282083c28f051a292a06fc00f07d22b1a025c6bf01be1ae2014c0a11b0a012c0a790031f9e02ac20181652022461473880291eb20b4c159800e8053041c014414f899e3f3c0558fa31a0e3c4c1dc8159074e26fc275847717662ee405080f1175611f42908541079a103424d404b9b0a402c03a900301421014025901080eb1004050404b9f9e3614805815f015602841fd8fe50b3a11dc05a8161030500a66c28dd91f460b2c2568e710052127485d85ab009634140a7843704da400c80a84030486192480881570bb6083410b8f771f9e01540a9807482af16fc2dc8f77083240620a7c55301b9041e8c282cb093a42ec6828433020e151c27a41079f46041c2cf907915ea406c34b8fce829311dc09fc18f0155041e6c290110712101420182cb2176402c80184eb0872405432180aa81c317b428c408587820eba01dc1571092116442486370c823eea016c0e1235e0dfc00281ef08ee03848eb80a1089e0a0c2a986bf0d7a183401d808909d6021401682630ba207d2042c07f0106069433e8209090622a2016c1ef01c20344141803b02f205d404485dd005a331c77a402d83de0014141837f089e038401d80890bba11dc8eb81d90d7e181c306817909d605bc016810702ea033c0688149010a36840c58e2e810b27bc0cd8de90316366a016c6bd0cde3ba47828e9307520dbc15f841d113a0c1416e802c80770dfc22781ef000a0a0c35e855301c2034423b8085095e31bc01d408586fe113c00281ef08ee038406882830aa61af435f8607039602d466d80cf027e127c2538209082a07e400c8215029e0214113414f86fe07bc227800505061af407084770aa604fc24f820903f202d408391d70142053c77a85d1028d053e00281ef027e11dc87380b501421744060413f89e60a0a042c14f1c8604fc7494081810a0204011414f829e05147174227870a3bd2083c1ef058e038201dc03b020e022a10cca7901e6298a0ecc03f03b1085602f8c33218e04ba09ac183026a02d2070c44f06fe038435e414b81c6039c09540e1800a151c070412b82fa04aa070c0e112fe0012070c00503de11dc227837f0aa61afc2f886070002046c28c874501c1046e1b58095882a025406940e1800a07bc227837f0d7e181c181814908ee212c8eb80a108ba127c32b80e10fc209842798cd7043e17740a58e0f075a046c1b741ff894e43ac88241f981a20eec12c41f78ba202820fac111154507be92d80048397)))) (q (q (q (ReplayFast.packedGroup 6 0x84c89d82c900520b147ff8f990e721acc32382410fd61d8c14c82670bfa0ea413285e115b63f3201ac0351f863fac7c58fef0c8e09041d482b501bd00d601b803504be45247d78241204d00a67a782c9058a45247e2401d827e007400683b901a2213c04480290ace0c1c2cf859d0b32166c2b48477134e02d402a80590d660c0c07b81570d3e3b7a02cc6b30c8e03dc57883a905a101561b1816d1fca10846ec40298ace007418385990b3640542cc800d003a159c183869f1f95007609f8055227600342cc859b000a0074014864707723e0c1498f8101ed00a61dc859b0b3200140b38398803b015400683b90b361664002913b0ad20074788816701ee0c0c0dc8151001e199480a401d88ee007402a800d0772166c2cc8005227615a405d8303005203c489d800d0b3a166c35980f714921a7c770811f046a13ac05a8c09121e045417e8ea8803b015489d800d0b3a166c00e869d0d3e3f1a02ac567001a19fa015cd4b01423bfa00ed00b1b0a02847f240158056040467d400d801a04fc00e80150b3e16742cc859b134e3d247f28fe10482191c3598af11dfe216c1d68bc0803b08442cc801d1eea00542cf8f33040a1ce43f582410b3601e47bb401d80aa007403a8059002a04fc2a9893d0c8e03c202ac13f0b3e166402d8f550b36405403b805500ea016400a85690b0a154c2aa89a71e220eb4049901315b6099417582911bae024428c890f05b20c9c19181f110560aec2508e6e812718ec685407580b6028400a859f1ea2166410d81a5040a1ce43f582410b3601e4805405b802a086c2cf85990b3616146ac8d851b0200dc102873d0f26016c6be848b00e9016e10d859f1ab200542cc8d81040a1cf43c98241006e166c6c2805b00b205dc04985550156352a049c585012502ae3ff86470d660eb4578885b1781024e27b848700e901e600e86470ac1016e10d859b1a56361424780150436167c2cc8d591b020aec120801d03a9016602d805880eb00741eb40598b3e04247a780150436167416485991ffe33ec39a9049043604246bd85990212167c10d859d05923d3c00a82111ede077402b8adb04ca3ffc323826680af03b47f640158422086c084859f0b3a16642cd858500b2015c7c58faf00ea3e9c7b48d631f32464475180151caa05dc03c81431dc901e68c88ea31f563e2c0e1829b23b63ec432985b7023a00cc2f98246802b123c09e801480af015c2cf87fb0155015e3fd82110b32024c0c58079019a015a0c5c13f0aa62b6c2ba809588de243a03cc13f08ee0e7c09f82eb0126086c10885550ffe02542a985990ace15ac066882104fe45ac1af80790a321a2419584f3016a12842394093843604fc2aa87ff012a16742cc85670ad6112c42780d303162b6c04980bb018a0094017868906460e04176418b909e167c02c859d0b32166c0c5801d031a10ac0b6418b9f223e546df8f930d6609143178af0812b15a40488477012902ae0c58f9a80f335a46918d451a76066c04240578512015a00ec13f003a0c8c48780ba80b7086c2b3919a803b16642cd801d000b269c002401d80f2007420b8599027e089c05a8337073602ac02d82b10ff6082c0928f10841702ec17c8ebb0dae04540dc405b80f2089c19b801d082e02d409f839b015617d407b854700b6030c56d846e80b7105c1e0820b00b620ea113c13f0ace15ac1958226834b0b546c04079803a105c08481a506660c9c05a8131055a13d403c835d08f23af2156c327081102ae2a385690ace3dec8a382fb0d99007605585670ad60074113c689017715d41758ada803b02ac2cd859d0436047c3fd8599134e08d429682ad0a8e15a418182270616167c191846f001e2b6c132801d1eb240541338fa2803b105c05589a70186047c11a854723aa0a6c113801d00b23d54359808501ee30241d280ba803b02ac4d380c304ca151c8ea829b05720b9c359808504ce03dc00e8c0885cf051c78842ad855a02aa11ac0ab180a0c3c11e84c100de0b120f2c6490c623e820b6c16d1581065618686490c623e4c1178d6a821311742ce85990b3604fc4d3810903ca08d4367831517bd04262cc859b0b3a159c18b810908ba0ee43c0821b058a1acc1864109827e151c0848233127a03c208bc14705ce1c6482087c1032a04fc3698bab21be2c34175868103c6045c5dc4317827e269c22e8bfd046603c418ac50512790c3e3698bb2861b3f841178d80824b06ec092426f837606c413742b18db603da0cbcd4904523542096c22f1e0903b61179000817706c408a854309be04b4076831d032e02ec1a387110d160ac2184c39914490bce0a0875f05bd07065268a7f0bf229d2001c19b00061cc40e042c5858a400a172d01f045e3642171c22904a23622105c5f904150b86883894085bf40346c081f9200d04365dc8a2517562da4586810d001d0b7616e8d8f1af2092c6c842dd85ba3fcc0fc8ff485bb0944050902e84df27ec1378a2481fb03f428c42d58142401a167ca7b14ea29e4526849514c50b267a78c63006e35da162cfe5045e361215fc1b301090af62b483d9082906d611a81e51735055607b81b5057a2b1a09dc155057e053409d8d40857f11b471842bd8bee0af40784287850e353212ccd5104b2353a15bc1b101e90a963f7884101b90a867858f0f04523bfa104c209022d) (ReplayFast.packedGroup 6 0xedc022815b03ae071a0a6c35306b20edc34d85dd030a0534655415b8002052418981990c3633dc6708647028905361298d18826714641a98359076e061402280d1029203240ca90f104e604cc0a3405b841e2142022c14923721fbc85d804522c615a40d2809100b6070c24e851906a60d7c0e981d08267193431f837880b746f40a487ef0e12070406481a5008a034402d82f3029a04cc321818b03ba06340a3414d81a205248de87090fde46e42b48091038203246bf815b1a223c740a68e79033a12920adc15b1e1d074e12d8e0680b7016c3848f9c80b70f2c02d87091ac1016e0fc805a838305240da80268363059c0da810a835f037406d808f005a02c470383eb02ad06561b980b4805306c4042401d832a007402a8195005106ae0dd80be8307400c7f28229202105a60b9815c82970224129411b82960962050c11b1f1e3ecc0508d6682b31a9c095414b9e3a028478241339a9607e478640f9823200e2038d0091fc602846c1406b87ce18e4319900c80930f0c59240278132050485d8027044a0884198832b0666012416f806b0dc605840b4827b01f215ac2b383130d12055412e848d03a601c456d86c680d702640a090bb004e08941958133055e050485d822100d604de0d7813707c2052c0d5409d85462eca024c75f0232002c0038597214a208409b402781320504134802d004e31e48ec924f03e2089c8c78132804f09a404c8141005a02740ac82f305be00242cb8045009204642c185a30fbe034c0c18e270c2a179c873833518260bc4140802682b302640a08269005a17c40e08c31077e05620e0c313038109ee8dd800484d302640a0826900da067410742698132185c127c44d05bd089e7ae824f01a502660ce8098827f051475741399f4218bc7cf409980fe0fac04c4107820e29341458a568133083c0448099027e3f1c1dc8227108204fc09c808902fa0a341d3826904c63fc2134c139044e21040be828d074e02241344145828a2eca134ca79023e29d20a2c11f01e104fe0a281390112026410783b901120eac1188a78817702ec09f4267a12604fa0d5c1ab027d085610a813e84bf1dc409f424b85ae04fa123c539027d0916404813e804b009409f423d879204fa10fc21f027d05460a8813e8327064c09f41f383e604fa11ad033027d042e085813e84570c0c09f4227a44e04fa10ec2eb027d086e154813e842715d409f42118b1604fa057c0af027d083e8ea813e84173be409f4207927a04fa102ce85027d080e385813e83f7153c09f41f18dee04fa0f0d153027d077611e813e835b06b409f41d5885604fa0e1c553027d06d6275813e834b14b409f419d8a8e04fa0c6c549027d062e2ac813e8303155409f417f8a5e04fa0bec0890bb9059e2ae813e829f06d407882331755051609f9227011202640a285571f8a0a940a78fc0828b3e0c06881451f821fb438090bb1f963f241688166828b092c2ee8fc8827346bc786813f235e489c044813901a2051477187ed0e0242ec7888f0f031a059e12e827a828b17741304139827e155c1528f0b029e3bfa099c17f02fa022404c41299ac209447c4411b82363e341288d64823707e41258d5e8233417c016884c81df179408d40d5862a04fa064c1e1027d02fe09f80ef228e2ee4609829b09be2eac0998bc10d5e13bc09486b7017e02cc08c80d5021e0e842a480df028a055c22e847701e2103429380c9176614b409c415781c205720a2c08114fd04e609f854101660e842a4818501e2103411984530f561eb43bf908b08f6082428c8681105e1b32077c13301de2f02099c7b5027d03be87182af0c3a451c08c829b16d22ee40998bab0a8213bc0599147021e0e843418139176603bc3529210827304fc2a085490a5a41a4104840b0fe504767918dab08423c1208ac5c300c7426c03182fe80cf3e247cd80a11ac1011e0338046821316f43c04101a296038601f80e0805700ac78640fd8bba0cac00680fc803f176c381801e81fb03b400f85d481db1774006907881c3011406e405981be1774006839f20f2016436240df901e00342ee40ab8a8602dc2068452812711f40fd819c80f308ac40f827e80eb0e9c45b405f9f023e0a02dcf8d0e123e6a02cc5b91fb1015e07e80e0808320840208a6080ab0c347ff403d8b7200e601e85dc8007000c01c85b9007b00342ea40398bba000e00191ad019e00d478880391c3646b47cf8f7502de017c068803d238640348ce8dd710e23d5201ed1ad1eea40348d68fcb0c9a11d201cc003235a00d40b78f1100be034406785c5007a015401c803d0b8a01548d680d11f3e375c7aa81811f961f9c1d387390ec607dc14c403984ba3edc7fa8de11c4a04fc7b083ad0072081c3b24055841e389a01cc23f077227ec56180b70521000e8d680d1019e00e403085c50fe23c4470d8f9f1d76066c02a8139011202641018c2d1f96099416c83a7000501566eb8f9f007a09740c0896513d605141078fca80730344067900d1c363e7c7888dd71eea00e475d40379fc240341148ffe806b401c14f8fe0805318cc7cc401d80ae362a006c567001a167c014821d060e042400e8f4f0b3a16642cd83b9006a1ce43b18fff093200dc7c2869f1f5d00de1208295053209941d48adb1eda09a47ea40298b3e042400e8f4f001a16742cc859b0b0a)) (q (ReplayFast.packedGroup 6 0x55416f406180c20064020801b0292005403581a5033a062a035d0bb077e21040a98583075a016a030c0150036052442581c30302011400c8041004e032485d84f3093a06ec02d85f1251e0004077851880b709740e480050da62bc200dc019008201140ee814901e2016c0398063003602d40e0817903b6047c770401ba1c607740a38045003201040398063019e01ac132805b0386006c030846f214901ce0358019008201140ee80bf144a2eac05b80730192051c13980cf1be901ce0a480f103ba2eac20680bf144a151403580190082011422e81c1176605145dc852108fa02ac67687cc80d702bc00c804100b6070c0ee814901e22c34735811f163606d4064821308de0c7c36988b7216e0cdc0c78b2480c709cc1d681bc809f0634110822501ae4292013c0150292009c0e083df07c215ac2b4800b090a013a02dc04502820b1c0384041802a018a00cc1dd029204640208181003203c400a81c300d615cc2b3823d00b615c402580c7048e08ac11d809d02a2043202dc0151e2201266d384211dfd00660a4801503ba01040c081c300d6133c08c8571008a03c40da80c90602016c03980cf0126105400c8215034e051c78885290092099c00780c102c5012606382130d961724174801b0091024e0208093014306d406481dd0356051a049c0450082052400a8181038601ac180811901e2047464e80150602070c253869b1e25016e00a8301036a03240ee8273016206f2020c041227605242b38045004e016c038816107c600fc0ac40718292009c06481dd028e098202dc0410b9221fa020c0450082016c0648093019e01c2049c149008a016c2b380910b9a05040b083e3025604d417c87d081230054180405b8292005402d40418292011400a804100b70c0401340418292046402281dd002a032404880cf0082208402d90bb044209740a381c914a5016e0ee814700b50106067856703ba2c3402081bb00b50106067814907c642ec04382210081024606480150602044c0228149023203c400a9005086a401c70b90091ee23e6c85d82c110f101c6089827080b3070c02c404f83860604027406b8ae2159c1ef83e3093a013e0048007082a29ca022c0390b76084a015c63b00e100560ce804501a200540c0804f00561fec02dc259023609440fc8f02809f005402c8181008a03440a48141009e0464386404f808a060406882dd01420694227851b02920eb432380f103ba051407b8bab17661abc359840d01262ee200ac149002a1f8c11e8015012215c40688045009e00e4139404f802a02442b885690af205243f180d101de011401c81bd075a016c05a81c1009601ac32680f103ba2eac5d98bb9009e03dc0878693015901ae02280d1037a05240358fdf03ba051202dc149002a1f8c048857100b6191c0ee8513075a02fc0f5810480b703440a4801501de1f8c048857100720114809805b0c7607740688015029203bc02287e3012215c401c901300b618ec058c3ad015302fc0a3405b82523eda00ac059008a034400a821f04e5013e06681a7008a03440a480a8802b062c02d80c9009e005406680b101ce03d435c810301c613bc082c149078a051c2fa8238820703340a483b903ba080c14e82f1025e0edc1bb8e0681eb14540ff40e3819a13bc068818b009e0054058805b0192145409881fb09e60be425481a08163087c0c5805b0192013c00a80d1016204ec25084f28163034402280b1019a069c32380df83ba051a058cd610252050c752405b802a062c02d8659042608740e2405b836a011406880cd0292441424281a700260fac139805100b602a604e80a9075a383409482c2815302a40cd8eb90252193409f40a99c32383432681451c250276116830880b7002c00c802d0161014601292570469013e0a4811900a2013c012915903a901460a480f8809f03342778051005a052408c85f1002a11ec02280d1013611743868273009e083c064897904720f14092840d0d5e149c2a091b2809f052408c870d005a462412a82570be211ec882848501c6013c068804504e600b4066809b19de016c189819901ee38740dc819b1d723acc1288d4280b700b40a4845d019225e411c82b7078a051c09286d70d5e148c3d88d21141101460a48015019a185c028818b0a2a06b40d481ff0d790146068804502920464703909b04e6062c00a851500a2083c2548481019204bc0a384731ac219346bf4051802a17c40a4818b0c2e0464703909b01a20114139847b013611742798051013a09b402d8144813b09e41898325031e072c85b85e30425016e2f8805b023e2e7c12681f7165e3e7431d81cb0bc6403a02dc0f5173a14a40fb8cff1a410146022814900a202a4068804504e6016c04e405180a203c2054c4cf0136117421385210f461ef4248865f031e0c4c02d808597720934007405b808a01460fb8fde802b146400085f103161464000835306b2061406880cd0136052426783b70d7e016c0548043010a05540d98c1918aa3254648864700a2090400a811715e1016e28c835306b20edc1af8187031206140a480230162096c06f820f00b6075c2ee8133095e053425d8ca480b7037c10785190312061c01183530d7e011402d81030bbe04ca06fc51906a60d7c0c481490162096c0c380230d7e0d640ad810501be04ca0adc35306b2) (ReplayFast.packedGroup 6 0x57400a816f0196069c122800102ba076c078811f1f12052c7f483ad029d009612282a4803700047808ee51dee0ea40a2401980023e6200ac001036207cc0088083002a064c1f0401583b6000c0ba80890002097c078811f0402027c1298111017d0046000810a8017186c037818280130b2c2cf815c800f35846c082411ab100160d2817f0fdd000e0b38001802a0c0400080cf0036069400c80150292000c380803f0fda07041f1856b0ace002c56d819d01761b0c0c58689000a009c2b7818706be02041534005829200fc1f180cf00360af40088097087e022a001c019000601040a481190072006400180050c9a18d47d04005a01e18ec7ce4003800a000400a81490006046402b85e322b215ac2cc803501761a2400386170186071a003c01b038200040678019052e439c1a8828903ee10fc17b88151f91001600080cf0036121c00c8015029217c416380050382039402980c90c8e3e3c6e38e110b1e0234210803107ae1e4437e80a3046e09bc0f88028800b00f42f880410031000600c8005000e02440048059000100260158066800302440038141000e001400d81a5003200540a481c3036a002c01280c9060203bc0008273037a146431d864d09420922003c0050032001c2ce85a30015001e002801501a600640a483e30012001c41688230ae200e4005c05b004a0122003c01502920f8c003802f0016058400d8709004e04d4095805d009e0abc0f38136809f05240b0801b002a0f8c003802f004e002c09581a5009d01760a4812b003606940e0804f841604ba013c1a503861fd2002c01501a6006c0a48061105e013c2ee80272176017402b83e304ba001c01781a5033a128c28c8005093a093a02ec149105e006c0d283dd15b622ec0ce818722cd009e00d8061009e17740e08015029209cc01380570bc600d411584ba809f00f4030801501a60524027827d044242ec01385a500ad013e030801501a6052456d8057004e42ec1f1903b000e013c0434027803206f402984648037006c01e80270292046401c801a804f009c02e8f9f00ba0064013862f1f41017600c8647003218ec0139012808304e4323863b2025009e00d80150ffa1c1c069401b8032009c00d804100c2016e02d80251f6d010600d802700321194020405b804a18ec81a4041804e3e7200dc0270292046400d80411f39006e0a481190082006c02b8027003218ec80740278292006c1ef801900a617c408c802700af05248d4802d00f5014e00c805300ae000c030864d0251015e31f801880a7006401280190093193431a8fba806b16942d082050abe185a013c64d0c6a3eec2c18f9304a235ac1838fa0804b18bc323863f1f71006e0ce801b012a02ea00dc149003600448678025006a06040308026806b2b6c00d80c50292004c1cf819d0ad60054069805d06b60d441af848500ad0096009819d0ad6113c0b28c3880372b6c00d821d0ace15a40e5844f0ffe00b40a4917f0ad60a0c27983130d120aac167401b95b646ac012801b003200f401a81bd04e60eb41cc403595b6009401a8089038d00d68d584f3004f006c56d8821007a050404c8261019200940898105006a168480582390cc60ada00dcadb1042067400a814907c208440048007219e00bc8d580270a3200940c0801a804f05241f0800b0ad6121200dc149108201b48658583003201ac0a982df051e190c15f81bf04623c7200cc0490292017c00c803f07c6169c163806100e6009c0648053002a42ec00d81dd028e016a02fc149009242ec029801b0032005402f884b00c62b6c1ef80a100b5018e00a80d30032052402490bb00e6017c0e1806300a6212c0028061004e032412e81dd04ca208422681471dd636b476988271e45018e11082251eca0bbc17b86c880bf005406980730292012485d801900be08841128f6504fa0bd456d81610255017e039801900c2014c16f80150092052485d825d00be0efc002844c80bf005400c807300c2014c16f8049004e052485d825d03ba017c09a833d1862113202fc015003201cc030805305be052402490bb04ba09ec22640498032014c00a814901e2006c0308063000601c402483ad00bd01c600c8015029203c400d805300e2018403182c7000605e406480df0091018e01e806280e700f400c407180e6006403882c7007a0502039c0610031014e00c8149023245641cf80530c2e057c007821d089e10741a887df22f6208400d81dd23b60c4c0648147063209cc77a80cf22ba09fa029c149003204648ac821d073e208400d81dd002a00b40b58053062246a400785a300e60c4c064814706323bd4139915d019e0a22039d13b00f1006e0a480f103ba2eac20680bf144a151400c861d08ba006c0308bb908a21eac3d6908b00e6024c0da80c903c607341048b0d0d020872049c0f117660514290847d19da1dfa039c1dd017e006c038c01900c200f40384061802a045200dc019002a0524180801b016a49f4013401b829242ec00d81dd0151006e0ee8bab017e28942a2845d029203c420680190c3a2ee422887b30e5e005418082cd1b4e3b8c7688801161a209c11f8b691e1e2b1c2ee802d018500660ee814901e2005422e80450032010400d90bb004e032403080bf144a2eac206814703c6067c6d38ee31e1e3b4405b882680d7052403688410b06))) (q (q (ReplayFast.packedGroup 5 0x8bc1e5800702da00b40198331070633e200fc03b007206d410f803f079605f40178649045e352c6b783b9074e2e74121801f1ab2001c81f8cfa803f00ec0da821f079605f401783b9045e352c6b783a7173e000406e80db011e3094021802302f634f400f883905b6011c6ae401f807206d410f803b02fa000406d80dd011e0f2c01783b9045e352c6b783a7173e010c011817b01d600245ce847d099e304c00f8a1b041a150c182868109861f0c3dd869f20c60644162851b01ee19540254023973a02cc03281230046286c0908277107100fe0098f111f3e05e40448fcb07720e9c53a403b8072087c114841b002605f48064039848a06d401c8233023e00ec0448a968077000406d803b00d2046484d403b8796000407c815c807308a411783cb000200fc01d8109007200ba01fc00102f2022401f8173077208a47ce8f0f00ea29d201fc0890b322dc438182128077359c01cc65101e100ce00081690026106c189822f0002037404d810903e6092c01c81f1077200cc0bb8d2a80732e7c5ce824d165d00ce30d8855058900c67e0822f1add00be7c4822f1ac100763228012800b00bc000801d0076036c42b815d000200bc06e800503c100760178001007a00e42de8101003900be000802f006200cc01f927701da00e47e980b923f203fa01fc001007d00ce018802f000200cc01fc037235a00ea019c02f24ee03b401e8039017216f48fc8f9f0c7a07b43489038806300bc0db80310ca20292018c0011f56193480f402f8c7e1914000802f036e191c7d4402f800200bc30d8031007600cc3248641235a3e72019c02f0c3600c43238001007646b400c4031800249dc076803d007201f42de81e5006218cc6de8f8480633f54348902a805f07c400084f300fe05d415780890bba0c4c01d91ab0542052c01786491f3900be00082191ce5009e54f824d1545004e0138013000201540d88100804f00040098d811ffe0764806401380021fec00982e305c9004e0098027005e1fec00191db017244ec7be91b51d9200cc3a486f9006212b43bd8e7c805f004c3fd8ff4804f004c3fd8d908027004c6bc8003006212ac01f8d9680270764017802700061c2403b8013006212b473a813d236a3b02013c1d903f2009c80e913b1ef246d48ed870912aa3b1405c843b1c4200cc1708dde804f076403b8027002600c42559027007f476c8424035836a00c638683eb0ace09aa013c0b5036a1e3a009c181038610b4013851907d61c340098ce6805f07640008fea804b39b41148e64802b009400a802b807a0112014cd87045e3f9a012c0010362009200ac001000600440b981b10542) (ReplayFast.packedGroup 4 0x3c420f8dce801706d4003801f0012005c0ba816f003a02240008173034e00047c482a11f8200dc391864903de002c8f18026803b0224000801d034e087c1508fc10e460ee4013c26313de38540cd8eb0803b0004065801d02320ee418382a10e46053a00ec0890002087c12f82a11f82009428984110e46068c0748ce5069e0d540e791450762094c0068f4c802f00040b481b5003e004c00080dd01360b2c070904d2432007401381f5001e005c53f4013844a0b2c0008168801b0acc5314009803e000400485dd01fa003404481270242013406e80db008607a2004c01f0772007c0da800100260b2c15280e1209a486401680dd01b6007404d80a708e200240bd8da919be03ea016c1b50002038490c904d059605d424b82d3000a003c0ed80f30d45004e609801f000e0004009816f011209d415082531fbd004e00080dd01b6057489d80690446426c2e3830508e2077c0d78119089a004a00fc1b5000205e40b88245054a007c07e816880470014004401f836a000412282a502f205a401e82850425002618981b5010a076a003c001079600e406a803b0072087c11483cb0002001c01b8f9d0c9203c2003c1b50072087c1e5800102fa007c0048007065e00ca004c009042e21a42ed85b90425001e00f8177007206d410f803b02fa)) (q (ReplayFast.packedGroup 3 0x560288099000a02240bc85dd005a0054157800f800207bc007401580a202640bc80010112177401681f3000a087c10d8015020e0062007c0010bba06c40078001036201447728f170c9a006a007c0010bba0144010825301ee3fa43678144801300240078f0a801300d43fd8008801f352c0ec8f0e80130a1c0048196801700947344009850e076409640079f8a3f041148fc8800b00040028109036a0404004801f0bba0a1404480310d2e00a2002c009003e06d400b81750112020c00382cb209a48641698005001e29c455181fd153d001e00b816f02ea002400f80070002007400580cb088e087c7c480370c92) (ReplayFast.packedGroup 2 0x44001802b0002001c0da8051000a00240b9815d001603740ab80a70136458c312825300260cc4011400b836a0a92004c0070011001600281731ff9001e0b7801500a2000404c8005104202240f9817502f21774016800f02fe03642228443043e081c06587db00320a8400580070a1a02f41d38ce50019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27944 : (runProg 6 (evenMask 217) (s27944,get4 s27944 0) p27944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h35 h60 h64 h72 h78 h80 h88 h100 h103 h107 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R Z7772 u35 35),(R u1 Z3 1)⟩,⟨Z980,(R Z5218 u120 120),Z980,Z980⟩,⟨Z1836,(R (R Z5839 u107 107) u120 120),Z1836,Z1836⟩,⟨Z2758,(R Z7086 u35 35),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z173 72),(R Z4286 u20 20),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1196 u88 88),(R Z5371 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6234 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨Z505,(R Z4540 u120 120),Z505,Z505⟩,⟨Z1408,(R Z5532 u100 100),Z1408,Z1408⟩,⟨(R u45 Z2307 45),(R Z6582 u35 35),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3385,(R Z7445 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4942 u20 20) u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1552 u78 78),(R Z5689 u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2519 113),(R Z6851 u35 35),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3594,(R Z7633 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,Z7804,(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R Z5262 u107 107),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,Z5986,Z1943,Z1943⟩,⟨Z2803,Z7153,Z2803,Z2803⟩⟩,⟨⟨(R u14 Z267 14),(R Z4339 u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1286 93),(R (R Z5403 u20 20) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2166,(R Z6322 u80 80),Z2166,Z2166⟩,⟨(R u60 Z3066 60),Z7318,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z541,(R Z4590 u103 103),Z541,Z541⟩,⟨Z1440,(R Z5577 u120 120),Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z6694,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R Z7472 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z747 u13 13),Z4979,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5720,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2553 113),Z6926,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3672,(R (R Z7656 u35 35) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5298 u107 107),Z1108,Z1108⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨Z2852,(R Z7195 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z329 72),(R Z4438 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨Z2188,Z6410,Z2188,Z2188⟩,⟨(R Z3209 u125 125),Z7372,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z569,(R Z4660 u120 120),Z569,Z569⟩,⟨(R u29 Z1469 29),(R (R Z5613 u100 100) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2393 45),Z6774,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,(R Z7509 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z802 u8 8),Z5010,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5748 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6973 u35 35) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3716,(R Z7688 u35 35),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4235,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,(R (R Z5336 u20 20) u120 120),Z1146,Z1146⟩,⟨Z2032,Z6138,Z2032,Z2032⟩,⟨(R u60 Z2950 60),Z7242,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5489,Z1381,Z1381⟩,⟨(R u60 Z2254 60),(R Z6482 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R (R Z7424 u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z588,(R Z4716 u120 120),Z588,Z588⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5653 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2491 49),(R (R Z6820 u35 35) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3546,Z7552,Z3546,Z3546⟩⟩,⟨⟨Z927,(R (R Z5043 u107 107) u120 120),Z927,Z927⟩,⟨(R Z1760 u100 100),(R Z5798 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2682 49),Z7022,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3794,(R Z7736 u35 35),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7778 u35 35),(R u65 Z20 65)⟩,⟨Z1017,Z5236,Z1017,Z1017⟩,⟨(R Z1843 u35 35),(R (R Z5858 u107 107) u120 120),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2770,Z7093,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z4298 u20 20) u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1203,(R (R (R Z5376 u20 20) u100 100) u107 107),Z1203,Z1203⟩,⟨Z2146,Z6254,Z2146,Z2146⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z7295 u80 80) u88 88),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z509,(R Z4556 u100 100),Z509,Z509⟩,⟨Z1412,(R Z5536 u107 107),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z6594 u35 35),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,(R Z7451 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4957,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5700,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6858,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R (R Z7643 u35 35) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4091 u103 103),Z7810,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z5271 u100 100) u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6002,Z1948,Z1948⟩,⟨(R u127 Z2831 127),(R Z7173 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4356 u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),(R (R Z5413 u20 20) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R Z6334 u80 80),Z2175,Z2175⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7344 u35 35),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z550,(R Z4607 u120 120),Z550,Z550⟩,⟨Z1445,Z5593,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6753,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3463,(R Z7480 u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z772 u80 80),Z4986,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u64 Z1624 64),(R Z5727 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2557 113),(R Z6938 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,(R Z7661 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1117,(R Z5308 u120 120),Z1117,Z1117⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨Z2856,(R Z7200 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z352 u103 103),(R Z4446 u107 107),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,(R Z5464 u100 100),Z1349,Z1349⟩,⟨(R Z2213 u35 35),Z6430,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7383,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z573,(R Z4676 u107 107),Z573,Z573⟩,⟨(R u29 Z1476 29),(R Z5621 u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2412 109),(R Z6783 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R Z7522 u35 35),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5019 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6979 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3722,(R Z7699 u35 35),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4240 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R Z5347 u20 20),Z1155,Z1155⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨(R u60 Z2962 60),(R Z7257 u35 35),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z455,(R Z4514 u100 100),Z455,Z455⟩,⟨Z1385,(R (R Z5495 u107 107) u120 120),Z1385,Z1385⟩,⟨(R u60 Z2262 60),Z6518,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3333,(R (R Z7428 u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z594,Z4924,Z594,Z594⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5659 u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2507 113),(R Z6824 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3563,(R Z7570 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z932,(R Z5052 u120 120),Z932,Z932⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5805 u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2719 113),Z7047,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3811,Z7742,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4058 u20 20),(R Z7784 u35 35),(R u65 Z24 65)⟩,⟨Z1024,(R Z5243 u120 120),Z1024,Z1024⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R Z7112 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5385 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2157,(R Z6294 u80 80),Z2157,Z2157⟩,⟨(R u60 Z3056 60),(R Z7300 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z516,(R Z4563 u100 100),Z516,Z516⟩,⟨(R u60 Z1417 60),(R Z5546 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),Z6630,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R (R Z7456 u35 35) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4967,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u93 Z1581 93),(R Z5710 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6869,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z7647 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4102,Z7820,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z5281 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z6018,Z1956,Z1956⟩,⟨Z2843,Z7183,Z2843,Z2843⟩⟩,⟨⟨(R Z298 u78 78),(R Z4382 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨Z2179,Z6358,Z2179,Z2179⟩,⟨Z3158,Z7356,Z3158,Z3158⟩⟩,⟨⟨(R Z561 u107 107),(R (R Z4627 u103 103) u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨Z1453,Z5601,Z1453,Z1453⟩,⟨(R u109 Z2358 109),Z6759,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3469,(R Z7489 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z778 14),Z4997,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5733,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6947 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3686,(R Z7665 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4212,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,(R Z5322 u20 20),Z1138,Z1138⟩,⟨(R Z1998 u35 35),Z6094,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u64 Z2860 64),Z7212,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u72 Z392 72),Z4452,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1356,(R Z5471 u100 100),Z1356,Z1356⟩,⟨Z2244,(R Z6450 u88 88),Z2244,Z2244⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7402 u35 35) u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z578,(R Z4694 u120 120),Z578,Z578⟩,⟨(R u93 Z1486 93),(R (R Z5628 u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2457,(R Z6787 u80 80),Z2457,Z2457⟩,⟨Z3531,(R Z7532 u35 35),Z3531,Z3531⟩⟩,⟨⟨(R Z906 u20 20),Z5027,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1727,(R (R Z5774 u100 100) u107 107),Z1727,Z1727⟩,⟨(R u60 Z2645 60),Z6995,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3737,(R Z7703 u35 35),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z139,(R Z4256 u20 20),Z139,Z139⟩,⟨Z1167,(R (R Z5359 u20 20) u120 120),Z1167,Z1167⟩,⟨(R Z2053 u8 8),(R Z6186 u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2989,(R Z7262 u35 35),Z2989,Z2989⟩⟩,⟨⟨Z475,(R Z4523 u103 103),Z475,Z475⟩,⟨Z1392,(R Z5504 u120 120),Z1392,Z1392⟩,⟨(R (R Z2291 u107 107) u124 124),Z6546,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3341,(R (R Z7432 u80 80) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z601,(R Z4929 u103 103),Z601,Z601⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5666 u100 100) u107 107),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2511 113),Z6832,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,(R Z7598 u35 35),Z3570,Z3570⟩⟩,⟨⟨(R Z957 u20 20),(R Z5197 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5818 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2734,(R Z7069 u80 80),Z2734,Z2734⟩,⟨Z3823,Z7748,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R Z7791 u35 35),(R u65 Z28 65)⟩,⟨Z1031,(R Z5258 u100 100),Z1031,Z1031⟩,⟨Z1931,(R Z5970 u80 80),Z1931,Z1931⟩,⟨Z2785,(R Z7139 u35 35),Z2785,Z2785⟩⟩,⟨⟨Z244,(R Z4332 u100 100),Z244,Z244⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5392 u20 20) u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2161,(R Z6310 u80 80),Z2161,Z2161⟩,⟨(R u60 Z3061 60),(R Z7308 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z522,(R Z4572 u100 100),Z522,Z522⟩,⟨Z1425,Z5567,Z1425,Z1425⟩,⟨(R (R u109 Z2328 109) u125 125),Z6662,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3451,(R Z7463 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z724,Z4972,Z724,Z724⟩,⟨(R u93 Z1591 93),(R Z5715 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6876,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3653,(R (R Z7652 u35 35) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u120 120),Z7843,(R u65 Z62 65)⟩,⟨Z1096,(R Z5292 u107 107),Z1096,Z1096⟩,⟨Z1962,(R Z6042 u80 80),Z1962,Z1962⟩,⟨Z2847,(R Z7191 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z321 u8 8),Z4422,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1325,(R Z5444 u100 100),Z1325,Z1325⟩,⟨Z2184,Z6382,Z2184,Z2184⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7364 u35 35),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z565,(R Z4651 u107 107),Z565,Z565⟩,⟨(R Z1463 u124 124),(R Z5608 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2381 u78 78),Z6765,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3491,(R (R Z7503 u35 35) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z784,(R Z5004 u103 103),Z784,Z784⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5739 u107 107) u120 120),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2602 113),Z6954,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,(R Z7674 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4223 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R (R Z5330 u20 20) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2002 u35 35),Z6118,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2933 113),(R Z7233 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4462,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1360,(R Z5477 u120 120),Z1360,Z1360⟩,⟨Z2249,(R Z6466 u88 88),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3281 60) 64),(R (R Z7411 u80 80) u88 88),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z582,Z4703,Z582,Z582⟩,⟨(R u93 Z1491 93),(R (R Z5639 u107 107) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6797 u35 35),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3540,(R Z7536 u35 35),Z3540,Z3540⟩⟩,⟨⟨Z921,(R Z5036 u107 107),Z921,Z921⟩,⟨Z1755,(R (R Z5784 u100 100) u120 120),Z1755,Z1755⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7006 u35 35),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3759,Z7725,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4272 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1174,(R Z5366 u20 20),Z1174,Z1174⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6210,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z2994 u124 124),Z7272,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z489,Z4535,Z489,Z489⟩,⟨Z1396,(R Z5517 u120 120),Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z6570 u35 35),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R Z7437 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z611,(R Z4937 u20 20),Z611,Z611⟩,⟨(R u93 Z1530 93),Z5675,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3578,Z7613,Z3578,Z3578⟩⟩,⟨⟨Z968,Z5209,Z968,Z968⟩,⟨Z1832,(R (R Z5828 u103 103) u120 120),Z1832,Z1832⟩,⟨Z2750,(R Z7080 u80 80),Z2750,Z2750⟩,⟨Z3861,Z7761,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R Z7773 u35 35),(R u1 Z12 1)⟩,⟨Z985,Z5220,Z985,Z985⟩,⟨Z1837,(R Z5843 u120 120),Z1837,Z1837⟩,⟨Z2760,Z7088,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4290 u20 20) u107 107),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1197 u88 88),(R (R Z5373 u20 20) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z6238,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3009 60),Z7284,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4546,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1409,Z5533,Z1409,Z1409⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6586 u35 35),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3390,(R Z7446 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z617 u80 80),(R Z4947 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5693 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R Z6852 u35 35),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R (R Z7634 u35 35) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4082 u100 100),Z7805,(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),Z5263,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1945,Z5990,Z1945,Z1945⟩,⟨Z2806,Z7154,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u8 8),(R Z4340 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z5404 u20 20) u107 107) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R Z6323 u80 80),Z2170,Z2170⟩,⟨(R u60 Z3067 60),(R Z7335 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z543,(R Z4591 u103 103),Z543,Z543⟩,⟨Z1441,Z5579,Z1441,Z1441⟩,⟨(R u45 Z2335 45),(R Z6736 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R Z7474 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z748 u13 13),Z4980,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1606,(R Z5721 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z6932 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3674,(R (R Z7657 u35 35) u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4190 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z5299 u107 107) u120 120),Z1111,Z1111⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨Z2853,(R Z7196 u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z331 72),(R Z4439 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1335,(R Z5456 u103 103),Z1335,Z1335⟩,⟨(R Z2210 u35 35),(R Z6414 u35 35),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u127 Z3255 127),Z7377,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z570,Z4666,Z570,Z570⟩,⟨(R u29 Z1470 29),(R Z5615 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z6776,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R Z7510 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5014 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5754 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6974 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3718,Z7689,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R Z5341 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2033,Z6146,Z2033,Z2033⟩,⟨(R u60 Z2958 60),Z7243,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4495,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5490 u120 120),Z1382,Z1382⟩,⟨(R u60 Z2256 60),Z6494,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3320,(R (R (R Z7425 u35 35) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z590,(R Z4921 u20 20),Z590,Z590⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u49 Z2497 49),(R Z6821 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3547,Z7558,Z3547,Z3547⟩⟩,⟨⟨Z928,(R Z5045 u107 107),Z928,Z928⟩,⟨(R Z1761 u100 100),Z5800,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2708 113),Z7028,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3795,(R Z7737 u35 35),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7779 u35 35),(R u65 Z21 65)⟩,⟨Z1018,(R Z5237 u100 100),Z1018,Z1018⟩,⟨Z1871,(R Z5864 u120 120),Z1871,Z1871⟩,⟨Z2777,Z7100,Z2777,Z2777⟩⟩,⟨⟨(R Z191 u100 100),(R Z4306 u20 20),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1205,(R (R Z5377 u20 20) u100 100),Z1205,Z1205⟩,⟨Z2150,(R Z6258 u35 35),Z2150,Z2150⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7296 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4558 u100 100) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R (R Z7453 u35 35) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z682 14),Z4961,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u29 Z1565 29),(R Z5703 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6859,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3616,(R Z7644 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4096,Z7812,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1950,Z6006,Z1950,Z1950⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7179 u35 35),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4362,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1304,Z5422,Z1304,Z1304⟩,⟨Z2176,(R Z6338 u80 80),Z2176,Z2176⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7347,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z555,(R Z4608 u120 120),Z555,Z555⟩,⟨Z1447,(R Z5594 u120 120),Z1447,Z1447⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6755 u35 35),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3464,(R Z7481 u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z773 u80 80),(R Z4987 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u64 Z1625 64),(R (R Z5728 u103 103) u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2558 113),(R Z6940 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,(R Z7662 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4200,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5313 u20 20),Z1119,Z1119⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R u64 Z2857 64),(R Z7203 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4447 u107 107),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1353,(R Z5466 u100 100),Z1353,Z1353⟩,⟨(R Z2214 u35 35),Z6434,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7384,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z574,(R (R Z4679 u107 107) u120 120),Z574,Z574⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5623,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6784 u35 35) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3506,Z7524,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5021 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z5766 u100 100) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6986,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3724,(R Z7700 u35 35),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4246,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R (R Z5348 u20 20) u120 120),Z1158,Z1158⟩,⟨Z2042,(R Z6174 u80 80),Z2042,Z2042⟩,⟨Z2965,(R Z7258 u35 35),Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4515 u100 100),Z459,Z459⟩,⟨Z1389,(R Z5497 u107 107),Z1389,Z1389⟩,⟨Z2281,(R Z6534 u35 35),Z2281,Z2281⟩,⟨Z3335,(R (R Z7429 u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z595,Z4926,Z595,Z595⟩,⟨(R u29 Z1505 29),Z5661,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z6825 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R Z7571 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z933,(R Z5193 u20 20),Z933,Z933⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5807 u120 120),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2720 113),Z7050,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3813,Z7743,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R Z7787 u35 35),(R u65 Z25 65)⟩,⟨Z1025,(R Z5248 u100 100),Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z5958,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),(R Z7128 u35 35),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4322,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1223 u20 20),(R (R Z5386 u20 20) u120 120),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2158,(R Z6298 u80 80),Z2158,Z2158⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7301 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z518,(R Z4564 u100 100),Z518,Z518⟩,⟨Z1419,(R (R Z5547 u100 100) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z6634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R (R Z7458 u35 35) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4968,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u93 Z1582 93),(R (R Z5711 u100 100) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6870,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R Z7648 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4103,Z7825,(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z5283,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z2844,(R Z7188 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z300,Z4388,Z300,Z300⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨Z2180,Z6362,Z2180,Z2180⟩,⟨(R u64 Z3169 64),Z7359,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z562 u107 107),(R Z4631 u103 103),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1456,Z5603,Z1456,Z1456⟩,⟨(R u109 Z2360 109),Z6760,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3472,(R Z7492 u35 35),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z780 14),(R Z4998 u120 120),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5734 u120 120),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2579 49),Z6948,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3688,(R Z7667 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4215 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,(R (R Z5323 u20 20) u120 120),Z1139,Z1139⟩,⟨(R Z1999 u35 35),Z6106,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u49 Z2895 49),Z7224,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4454 u120 120),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1357,Z5474,Z1357,Z1357⟩,⟨(R u60 Z2245 60),(R Z6454 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7406 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z579,(R Z4695 u120 120),Z579,Z579⟩,⟨(R u93 Z1487 93),Z5633,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2466,(R Z6788 u80 80),Z2466,Z2466⟩,⟨Z3534,(R Z7533 u35 35),Z3534,Z3534⟩⟩,⟨⟨(R Z907 u20 20),(R Z5031 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,(R (R (R Z5775 u100 100) u107 107) u120 120),Z1735,Z1735⟩,⟨(R Z2651 u20 20),(R Z7002 u35 35),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3738,Z7707,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R Z4258 u20 20),Z141,Z141⟩,⟨Z1169,(R (R Z5363 u20 20) u100 100),Z1169,Z1169⟩,⟨(R Z2054 u8 8),Z6194,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2990,Z7266,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z478 14),Z4527,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1393,(R Z5511 u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6550,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3351,(R Z7434 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4931 u107 107),Z605,Z605⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5667 u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R Z7599 u35 35),Z3572,Z3572⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5198 u20 20) u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,(R (R Z5819 u103 103) u120 120),Z1829,Z1829⟩,⟨Z2738,(R (R Z7070 u80 80) u88 88),Z2738,Z2738⟩,⟨Z3830,Z7749,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,(R Z7794 u35 35),(R u65 Z29 65)⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z1936,Z5974,Z1936,Z1936⟩,⟨(R Z2786 u120 120),(R Z7140 u35 35),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z247,Z4334,Z247,Z247⟩,⟨Z1254,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1254,Z1254⟩,⟨Z2162,(R Z6311 u80 80),Z2162,Z2162⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7309,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z531,(R (R Z4576 u100 100) u120 120),Z531,Z531⟩,⟨(R u60 Z1426 60),(R Z5568 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6674,Z2329,Z2329⟩,⟨Z3452,(R Z7466 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z729,Z4974,Z729,Z729⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5717 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2550 113),Z6895,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3654,(R (R Z7653 u35 35) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u120 120),Z7844,(R u65 Z63 65)⟩,⟨Z1101,Z5293,Z1101,Z1101⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R u64 Z2849 64),(R Z7192 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4430 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨Z2185,Z6386,Z2185,Z2185⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7365 u35 35),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z566,Z4655,Z566,Z566⟩,⟨(R Z1464 u124 124),(R (R Z5609 u100 100) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2382,(R Z6767 u88 88),Z2382,Z2382⟩,⟨Z3493,(R Z7505 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u14 Z789 14),(R Z5006 u107 107),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5741 u107 107),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2603 113),Z6956,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,(R Z7678 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4227,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R Z5331 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2003 u35 35),(R Z6122 u88 88),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u113 Z2934 113),(R Z7235 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4463,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1368,Z5479,Z1368,Z1368⟩,⟨(R u60 Z2250 60),(R Z6470 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7419 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z583,Z4704,Z583,Z583⟩,⟨(R u93 Z1493 93),(R Z5643 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6803,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3542,Z7540,Z3542,Z3542⟩⟩,⟨⟨Z922,Z5037,Z922,Z922⟩,⟨Z1756,(R Z5791 u103 103),Z1756,Z1756⟩,⟨(R (R Z2678 u100 100) u124 124),Z7011,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3763,(R Z7733 u35 35),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4276 u20 20) u100 100),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1190,(R (R Z5367 u20 20) u107 107),Z1190,Z1190⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R Z2995 u124 124),Z7275,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z499,Z4536,Z499,Z499⟩,⟨Z1402,(R Z5522 u100 100),Z1402,Z1402⟩,⟨(R u45 Z2299 45),(R Z6574 u35 35),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R Z7439 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z612 u80 80),(R Z4938 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5676 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R Z6848 u35 35),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,Z7614,Z3589,Z3589⟩⟩,⟨⟨Z969,Z5211,Z969,Z969⟩,⟨Z1833,(R Z5830 u103 103),Z1833,Z1833⟩,⟨Z2754,(R Z7083 u88 88),Z2754,Z2754⟩,⟨Z3866,(R Z7769 u35 35),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7776 u35 35),(R u1 Z18 1)⟩,⟨Z986,Z5230,Z986,Z986⟩,⟨Z1838,(R Z5848 u120 120),Z1838,Z1838⟩,⟨Z2768,Z7089,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z179 72),(R Z4294 u20 20),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),(R (R (R Z5374 u20 20) u100 100) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u107 107),Z6242,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u127 Z3038 127),Z7285,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4547,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1410,(R Z5534 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z6590 u35 35),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,(R Z7447 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4948 u20 20) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5694 u107 107) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R Z6853 u35 35),Z2522,Z2522⟩,⟨Z3613,(R Z7635 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,(R Z4084 u100 100),Z7808,Z35⟩,⟨(R Z1041 u88 88),(R Z5264 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1946,(R Z5994 u35 35),Z1946,Z1946⟩,⟨Z2810,Z7158,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z276 72),(R Z4354 u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),(R (R Z5408 u20 20) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z6326 u80 80),Z2171,Z2171⟩,⟨(R u60 Z3068 60),(R Z7337 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z544,(R Z4592 u103 103),Z544,Z544⟩,⟨Z1442,(R Z5582 u120 120),Z1442,Z1442⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6748,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3460,(R Z7475 u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z750 u13 13),(R Z4981 u100 100),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u64 Z1621 64),Z5723,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2555 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,(R (R Z7658 u35 35) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4192 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5303 u120 120),Z1114,Z1114⟩,⟨Z1972,(R Z6066 u35 35),Z1972,Z1972⟩,⟨(R u64 Z2854 64),(R Z7197 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4442,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨(R Z2211 u35 35),Z6418,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7378,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z571,Z4667,Z571,Z571⟩,⟨(R u29 Z1472 29),(R Z5619 u107 107),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2397 45),(R (R Z6781 u80 80) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3501,(R Z7513 u35 35),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5016 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5755 u100 100) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6975 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,(R Z7697 u35 35),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4238 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z5342 u20 20) u100 100),Z1148,Z1148⟩,⟨Z2035,Z6150,Z2035,Z2035⟩,⟨(R u60 Z2959 60),(R Z7248 u35 35),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5492,Z1383,Z1383⟩,⟨(R u60 Z2258 60),(R Z6498 u35 35),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3327,(R (R Z7426 u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z591,Z4922,Z591,Z591⟩,⟨(R u29 Z1501 29),Z5656,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R Z6822 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3548,Z7559,Z3548,Z3548⟩⟩,⟨⟨Z930,(R Z5047 u120 120),Z930,Z930⟩,⟨(R Z1762 u100 100),(R Z5802 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2713 113),Z7029,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3799,(R Z7738 u35 35),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R Z7782 u35 35),(R u65 Z22 65)⟩,⟨Z1019,(R Z5241 u107 107),Z1019,Z1019⟩,⟨(R u45 Z1873 45),(R Z5907 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,(R (R Z7109 u35 35) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R (R (R Z5378 u20 20) u100 100) u120 120),Z1210,Z1210⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R u60 Z3054 60),(R Z7297 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4559 u100 100) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,(R Z5538 u120 120),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6610,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R (R Z7454 u35 35) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z684 14),(R Z4962 u120 120),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u29 Z1567 29),(R Z5708 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z6863,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R Z7645 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u107 107),Z7813,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R Z5275 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1951,Z6010,Z1951,Z1951⟩,⟨Z2841,Z7181,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z289 72),Z4364,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,(R Z5427 u120 120),Z1307,Z1307⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨(R u60 Z3076 60),Z7351,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z559,Z4615,Z559,Z559⟩,⟨Z1450,(R Z5598 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z6757,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R Z7484 u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z774 u80 80),Z4989,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u64 Z1626 64),(R Z5730 u103 103),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2575,(R Z6941 u80 80),Z2575,Z2575⟩,⟨Z3683,(R Z7663 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z87,Z4202,Z87,Z87⟩,⟨Z1120,(R Z5316 u20 20),Z1120,Z1120⟩,⟨Z1976,Z6086,Z1976,Z1976⟩,⟨(R u64 Z2858 64),(R Z7206 u35 35),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4450,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1354,(R Z5468 u100 100),Z1354,Z1354⟩,⟨(R Z2215 u35 35),Z6438,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7390,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z576,(R Z4687 u107 107),Z576,Z576⟩,⟨(R u93 Z1484 93),(R (R Z5626 u103 103) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6785 u80 80),Z2435,Z2435⟩,⟨Z3527,Z7525,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z5770 u100 100) u120 120),Z1723,Z1723⟩,⟨Z2626,Z6987,Z2626,Z2626⟩,⟨Z3733,(R Z7701 u35 35),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z5352 u20 20),Z1160,Z1160⟩,⟨Z2044,Z6178,Z2044,Z2044⟩,⟨Z2978,(R Z7259 u35 35),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z471 14),(R Z4516 u100 100),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1390,(R Z5499 u120 120),Z1390,Z1390⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),(R Z6535 u35 35),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3337,(R (R Z7430 u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4927 u100 100),Z599,Z599⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5663 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2509 113),(R Z6826 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,Z7580,Z3566,Z3566⟩⟩,⟨⟨Z934,(R Z5194 u20 20),Z934,Z934⟩,⟨(R (R Z1814 u100 100) u103 103),Z5809,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2726 113),Z7054,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3816,Z7744,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R Z7788 u35 35),(R u65 Z26 65)⟩,⟨Z1029,Z5253,Z1029,Z1029⟩,⟨(R Z1920 u103 103),Z5962,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z7131,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4328,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5388 u20 20),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2159,(R (R Z6302 u80 80) u88 88),Z2159,Z2159⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7302 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z519,(R (R Z4567 u100 100) u107 107),Z519,Z519⟩,⟨(R u60 Z1420 60),(R Z5549 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),Z6654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,(R (R Z7459 u35 35) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),(R Z4969 u100 100),(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5712 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2531 49),Z6874,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R Z7649 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,Z7833,(R u1 Z44 1)⟩,⟨Z1091,(R Z5287 u103 103),Z1091,Z1091⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨(R u64 Z2845 64),(R Z7189 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z314,Z4404,Z314,Z314⟩,⟨Z1322,(R Z5439 u120 120),Z1322,Z1322⟩,⟨Z2182,(R Z6366 u35 35),Z2182,Z2182⟩,⟨Z3183,(R Z7362 u35 35),Z3183,Z3183⟩⟩,⟨⟨(R Z563 u107 107),(R (R Z4636 u103 103) u120 120),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R Z1461 u124 124),(R Z5604 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2361 109),Z6761,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,(R Z7501 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z781 14),(R Z5002 u100 100),(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5736,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),(R Z6950 u35 35),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3691,(R Z7669 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z5325 u20 20),Z1140,Z1140⟩,⟨(R Z2000 u35 35),(R Z6110 u80 80),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u113 Z2921 113),(R Z7230 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4455 u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1358,(R Z5475 u107 107),Z1358,Z1358⟩,⟨Z2246,(R (R Z6458 u35 35) u88 88),Z2246,Z2246⟩,⟨(R u64 Z3278 64),(R Z7408 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z580,(R Z4696 u120 120),Z580,Z580⟩,⟨(R u93 Z1489 93),(R Z5634 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2472,(R Z6791 u80 80),Z2472,Z2472⟩,⟨Z3536,(R Z7534 u35 35),Z3536,Z3536⟩⟩,⟨⟨Z908,(R (R Z5032 u103 103) u120 120),Z908,Z908⟩,⟨Z1736,(R (R Z5777 u100 100) u107 107),Z1736,Z1736⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7003 u35 35),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3756,Z7708,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4262 u20 20),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1170,(R Z5364 u20 20),Z1170,Z1170⟩,⟨(R Z2056 u8 8),(R Z6198 u35 35),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2991,Z7267,Z2991,Z2991⟩⟩,⟨⟨Z483,(R Z4531 u107 107),Z483,Z483⟩,⟨Z1394,Z5514,Z1394,Z1394⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6554,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3352,(R (R Z7435 u35 35) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z606,Z4932,Z606,Z606⟩,⟨(R u93 Z1527 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z6839 u35 35),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3574,(R Z7600 u35 35),Z3574,Z3574⟩⟩,⟨⟨(R Z960 u20 20),(R Z5203 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,(R (R Z5823 u103 103) u107 107),Z1830,Z1830⟩,⟨Z2748,(R (R Z7073 u35 35) u80 80),Z2748,Z2748⟩,⟨Z3854,Z7754,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4074,Z7798,(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),(R Z5260 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨Z2787,(R Z7142 u35 35),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z255 14),Z4336,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1255 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,(R (R Z6314 u35 35) u80 80),Z2164,Z2164⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7311 u35 35),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z533,(R Z4583 u100 100),Z533,Z533⟩,⟨(R u60 Z1429 60),(R Z5572 u107 107),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R Z7468 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z731,(R Z4975 u120 120),Z731,Z731⟩,⟨(R u93 Z1593 93),Z5718,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z6902 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3656,(R (R Z7654 u35 35) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,Z7846,(R u65 Z64 65)⟩,⟨Z1105,(R Z5294 u120 120),Z1105,Z1105⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨Z2850,(R (R Z7193 u35 35) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z325 u8 8),(R Z4432 u100 100),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1328,(R Z5450 u120 120),Z1328,Z1328⟩,⟨Z2186,Z6390,Z2186,Z2186⟩,⟨(R (R Z3207 u125 125) u128 128),Z7370,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z567,Z4656,Z567,Z567⟩,⟨(R Z1465 u124 124),(R Z5610 u100 100),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2383 45),(R Z6770 u35 35),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R Z7506 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z790 14),Z5007,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5743 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6971 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,(R Z7680 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4231 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨(R Z2942 u125 125),(R Z7239 u35 35),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4471,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1370,(R Z5483 u103 103),Z1370,Z1370⟩,⟨Z2251,(R Z6474 u88 88),Z2251,Z2251⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7421 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z584,(R Z4714 u120 120),Z584,Z584⟩,⟨(R u93 Z1494 93),Z5645,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6809 u35 35),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3543,Z7544,Z3543,Z3543⟩⟩,⟨⟨Z923,(R Z5038 u120 120),Z923,Z923⟩,⟨Z1758,(R (R Z5792 u103 103) u120 120),Z1758,Z1758⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7012,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,⟨Z3774,(R Z7734 u35 35),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4278 u20 20),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1193,(R Z5368 u20 20),Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6218,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),Z7278,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,(R Z4538 u120 120),Z500,Z500⟩,⟨Z1406,Z5527,Z1406,Z1406⟩,⟨(R u45 Z2300 45),(R Z6578 u35 35),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,(R Z7442 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z613 u80 80),(R Z4939 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5682 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),(R Z6849 u35 35),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,Z7618,Z3591,Z3591⟩⟩,⟨⟨Z971,Z5213,Z971,Z971⟩,⟨Z1834,(R (R Z5833 u103 103) u120 120),Z1834,Z1834⟩,⟨Z2756,Z7084,Z2756,Z2756⟩,⟨Z3868,(R Z7770 u35 35),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7777 u35 35),(R u65 Z19 65)⟩,⟨Z988,(R Z5231 u120 120),Z988,Z988⟩,⟨(R Z1839 u35 35),(R (R Z5853 u107 107) u120 120),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2769,Z7092,Z2769,Z2769⟩⟩,⟨⟨Z181,(R Z4296 u20 20),Z181,Z181⟩,⟨(R Z1199 u88 88),(R (R Z5375 u20 20) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R Z6246 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3043 127),(R Z7293 u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4548,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1411,Z5535,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6591 u35 35),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7450 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4955,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5698 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z6854 u35 35),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,(R Z7638 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,Z7809,(R u1 Z36 1)⟩,⟨Z1042,Z5266,Z1042,Z1042⟩,⟨Z1947,Z5998,Z1947,Z1947⟩,⟨(R u127 Z2828 127),Z7165,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4355 u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R Z5410 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,(R Z6330 u80 80),Z2174,Z2174⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7339 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z546,(R Z4599 u107 107),Z546,Z546⟩,⟨Z1444,Z5587,Z1444,Z1444⟩,⟨(R u45 Z2337 45),(R Z6749 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R Z7477 u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z771 u80 80),(R Z4983 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1623,(R Z5725 u103 103),Z1623,Z1623⟩,⟨(R u113 Z2556 113),(R (R Z6937 u35 35) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3679,(R Z7660 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z5305,Z1116,Z1116⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R u64 Z2855 64),(R Z7199 u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4443,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1348,(R Z5460 u120 120),Z1348,Z1348⟩,⟨Z2212,Z6426,Z2212,Z2212⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7379,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z572,(R Z4675 u107 107),Z572,Z572⟩,⟨(R u29 Z1473 29),Z5620,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6782 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3503,Z7517,Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5017 u100 100) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5759 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6976 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3721,(R Z7698 u35 35),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4239 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R Z5345 u20 20),Z1154,Z1154⟩,⟨Z2036,Z6154,Z2036,Z2036⟩,⟨(R u60 Z2961 60),Z7251,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4499 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,(R Z5494 u107 107),Z1384,Z1384⟩,⟨(R u60 Z2261 60),Z6514,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3328,(R (R Z7427 u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4923,Z593,Z593⟩,⟨(R u29 Z1502 29),Z5658,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R Z6823 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,(R (R Z7569 u35 35) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z931,Z5049,Z931,Z931⟩,⟨Z1763,(R (R Z5803 u107 107) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2714 113),(R Z7038 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3800,(R Z7739 u35 35),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R Z7783 u35 35),(R u65 Z23 65)⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z5915,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z7111 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z4316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,(R (R Z5380 u20 20) u100 100),Z1216,Z1216⟩,⟨Z2156,Z6274,Z2156,Z2156⟩,⟨(R u60 Z3055 60),(R (R Z7298 u35 35) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,(R (R Z4560 u100 100) u103 103),Z512,Z512⟩,⟨Z1416,Z5540,Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z6614,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R (R Z7455 u35 35) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4964,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u93 Z1580 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6864,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R Z7646 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4099 u107 107),Z7818,(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z5280,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z6014,Z1954,Z1954⟩,⟨(R u64 Z2842 64),Z7182,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z292,Z4379,Z292,Z292⟩,⟨Z1315,(R Z5433 u100 100),Z1315,Z1315⟩,⟨Z2178,(R Z6354 u88 88),Z2178,Z2178⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7353 u35 35),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u107 107),Z4616,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1451,Z5599,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6758,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R Z7486 u80 80),Z3467,Z3467⟩⟩,⟨⟨Z776,Z4991,Z776,Z776⟩,⟨Z1627,(R Z5732 u107 107),Z1627,Z1627⟩,⟨(R u49 Z2576 49),(R Z6944 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,(R Z7664 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨Z1128,(R Z5318 u20 20),Z1128,Z1128⟩,⟨Z1987,Z6090,Z1987,Z1987⟩,⟨Z2859,Z7210,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z386 72),Z4451,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1355,(R (R Z5469 u100 100) u120 120),Z1355,Z1355⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7399 u80 80) u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z577,(R Z4693 u120 120),Z577,Z577⟩,⟨(R u93 Z1485 93),(R Z5627 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2453,(R Z6786 u80 80),Z2453,Z2453⟩,⟨Z3528,(R Z7531 u35 35),Z3528,Z3528⟩⟩,⟨⟨Z883,(R Z5025 u120 120),Z883,Z883⟩,⟨Z1725,(R Z5772 u100 100),Z1725,Z1725⟩,⟨Z2628,(R Z6992 u35 35),Z2628,Z2628⟩,⟨Z3735,(R Z7702 u35 35),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4254 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R (R Z5353 u20 20) u100 100),Z1165,Z1165⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨Z2979,(R Z7260 u35 35),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z472 14),Z4520,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1391,Z5501,Z1391,Z1391⟩,⟨(R (R Z2290 u100 100) u107 107),Z6538,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3339,(R (R Z7431 u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z600,Z4928,Z600,Z600⟩,⟨(R u29 Z1507 29),(R (R Z5664 u100 100) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z6830 u35 35),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,(R Z7597 u35 35),Z3569,Z3569⟩⟩,⟨⟨Z936,(R Z5196 u20 20),Z936,Z936⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5812 u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2731 u125 125),(R Z7068 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3818,Z7745,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R Z7789 u35 35),(R u65 Z27 65)⟩,⟨Z1030,(R Z5254 u120 120),Z1030,Z1030⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R Z2784 u120 120),(R Z7138 u35 35),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4330 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5390 u20 20) u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2160,(R Z6306 u80 80),Z2160,Z2160⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7305 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z521,(R Z4571 u100 100),Z521,Z521⟩,⟨(R u60 Z1423 60),(R Z5555 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),Z6658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3439,(R Z7462 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4971 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1590 93),(R (R Z5713 u100 100) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6875,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,(R Z7650 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4106 u120 120),Z7835,(R u1 Z45 1)⟩,⟨Z1095,(R (R Z5288 u103 103) u120 120),Z1095,Z1095⟩,⟨Z1961,Z6038,Z1961,Z1961⟩,⟨Z2846,(R (R Z7190 u80 80) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z320,(R Z4408 u120 120),Z320,Z320⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨Z2183,Z6378,Z2183,Z2183⟩,⟨Z3202,(R Z7363 u35 35),Z3202,Z3202⟩⟩,⟨⟨(R Z564 u107 107),(R Z4643 u103 103),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R Z1462 u124 124),Z5606,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),(R Z6764 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z783,Z5003,Z783,Z783⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5738 u107 107),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2590 49),Z6952,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3696,(R Z7673 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4222 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R Z5329 u20 20),Z1141,Z1141⟩,⟨Z2001,Z6114,Z2001,Z2001⟩,⟨(R u113 Z2927 113),(R Z7232 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4456 u120 120),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1359,Z5476,Z1359,Z1359⟩,⟨(R u60 Z2248 60),(R Z6462 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 Z3279 64),(R Z7409 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z581,Z4702,Z581,Z581⟩,⟨(R u93 Z1490 93),(R Z5638 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2483 u80 80),(R Z6794 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3539,(R Z7535 u35 35),Z3539,Z3539⟩⟩,⟨⟨Z920,(R Z5034 u103 103),Z920,Z920⟩,⟨Z1737,(R Z5781 u100 100),Z1737,Z1737⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7004 u35 35),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3758,Z7723,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4266 u20 20),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1172,(R (R Z5365 u20 20) u103 103),Z1172,Z1172⟩,⟨(R u72 Z2071 72),Z6202,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2993 u124 124),Z7269,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z488,Z4534,Z488,Z488⟩,⟨Z1395,Z5516,Z1395,Z1395⟩,⟨(R (R Z2294 u100 100) u124 124),Z6558,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3353,(R Z7436 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z607,(R Z4933 u120 120),Z607,Z607⟩,⟨(R u93 Z1528 93),(R Z5670 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3575,(R Z7602 u35 35),Z3575,Z3575⟩⟩,⟨⟨Z967,(R (R Z5204 u20 20) u120 120),Z967,Z967⟩,⟨Z1831,(R (R (R Z5824 u103 103) u107 107) u120 120),Z1831,Z1831⟩,⟨Z2749,(R Z7078 u80 80),Z2749,Z2749⟩,⟨Z3860,Z7756,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,Z7803,(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),Z5261,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1940,(R Z5982 u88 88),Z1940,Z1940⟩,⟨Z2797,Z7152,Z2797,Z2797⟩⟩,⟨⟨(R u14 Z264 14),(R Z4338 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1281 93),(R (R Z5399 u20 20) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2165,(R Z6318 u80 80),Z2165,Z2165⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7317,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z539,(R Z4584 u100 100),Z539,Z539⟩,⟨(R u60 Z1432 60),(R (R Z5573 u107 107) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6690,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3455,(R Z7470 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z746 u13 13),Z4977,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5719 u107 107),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2552 113),Z6912,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3671,(R (R Z7655 u35 35) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5296,Z1107,Z1107⟩,⟨Z1967,(R Z6054 u88 88),Z1967,Z1967⟩,⟨(R u64 Z2851 64),(R Z7194 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u72 Z328 72),Z4434,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1329,(R Z5454 u100 100),Z1329,Z1329⟩,⟨Z2187,(R Z6402 u88 88),Z2187,Z2187⟩,⟨(R (R Z3208 u125 125) u128 128),Z7371,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z568,(R Z4659 u120 120),Z568,Z568⟩,⟨(R u29 Z1468 29),(R Z5612 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z6772,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,(R Z7508 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u14 Z793 14),(R Z5008 u120 120),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5745,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6972 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,(R Z7683 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4234,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R Z5335 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2031,(R Z6134 u35 35),Z2031,Z2031⟩,⟨Z2946,Z7241,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5484 u103 103) u120 120),Z1380,Z1380⟩,⟨(R u60 Z2252 60),(R Z6478 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 Z3284 64),(R (R Z7423 u80 80) u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z585,(R Z4715 u120 120),Z585,Z585⟩,⟨(R u93 Z1496 93),(R Z5648 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6819 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3545,Z7546,Z3545,Z3545⟩⟩,⟨⟨Z926,(R Z5042 u107 107),Z926,Z926⟩,⟨(R Z1759 u100 100),(R Z5794 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7017,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,⟨Z3793,(R Z7735 u35 35),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4280 u20 20),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1195 u88 88),(R (R Z5369 u20 20) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z6222,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2998 u124 124),Z7279,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z501,(R Z4539 u120 120),Z501,Z501⟩,⟨Z1407,(R Z5528 u120 120),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z6579 u35 35),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,(R (R Z7444 u35 35) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z614 u80 80),(R Z4941 u20 20),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5683 u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),(R Z6850 u35 35),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,Z7625,Z3593,Z3593⟩⟩,⟨⟨Z979,Z5217,Z979,Z979⟩,⟨Z1835,(R Z5838 u107 107),Z1835,Z1835⟩,⟨Z2757,Z7085,Z2757,Z2757⟩,⟨Z3873,(R Z7771 u35 35),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27944 ok27944)
