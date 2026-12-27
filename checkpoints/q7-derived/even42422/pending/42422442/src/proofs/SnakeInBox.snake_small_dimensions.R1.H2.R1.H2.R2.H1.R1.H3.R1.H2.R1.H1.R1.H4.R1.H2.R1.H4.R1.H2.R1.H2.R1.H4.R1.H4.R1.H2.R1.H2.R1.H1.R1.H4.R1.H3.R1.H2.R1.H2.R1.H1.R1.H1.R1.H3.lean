import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 1153030364848504880) (lf 57349)) (node (lf 972878684850667656) (lf 954855489643642896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 1130517864806744072) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1044949473161969744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40133852274697) (lf 3195253) (lf 40133852274697) (lf 40133852274697)) (node (lf 127004935774343) (lf 954846689523990552) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 936833944174329870) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257833) (lf 891787497708060680) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 107212853280796) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 7896017198347805163550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307415701) (lf 2056240) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443416757) (lf 9445624756539425865742) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235077) (lf 12080021539) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512781245633052694) (lf 123156845821996) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827037) (lf 1107976778201088038) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 13153894448) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3342663) (lf 7969885260326791331908) (lf 1335443)) (node (lf 990895282651873428) (lf 810727102596153360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 1130484879725854732) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 684626312694005776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521160329) (lf 783718704608559132) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906414733) (lf 738675560972320788) (lf 15906414733) (lf 15906414733)) (node (lf 1639370194860933164) (lf 7969930263337716285448) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44531361882121) (lf 10940039198) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381430800) (lf 810742502201393196) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 65426915254295) (lf 15973179502) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798361) (lf 7674674278363839266836) (lf 16577798361) (lf 16577798361))) (node (node (lf 5838675991) (lf 116553870278723) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 123156980039726) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 138004682096688) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 118760409858116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 9445795924111591833670) (lf 11074084997)) (node (lf 303139) (lf 756691609017630744) (lf 303139) (lf 303139)) (node (lf 5839069255) (lf 1130512367516958732) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 9445363544462503018504) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 954842291477438480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1071941933398343700) (lf 1712209) (lf 1712209)) (node (lf 17248936169) (lf 127552744914956) (lf 17248936169) (lf 17248936169))) (node (node (lf 114358941237384) (lf 1376419) (lf 114358941237384) (lf 114358941237384)) (node (lf 93089501971846011145191444) (lf 12080971828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 1130511269615927332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019664322756792) (lf 134150485868566) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 963857191877664902) (lf 14362894422) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466523) (lf 116561118134336) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 891820488761327684) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 140751448047696) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 7822194189957278826520) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 1130484879860072462) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 7969669054559328321544) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 89620398800920) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 6420241643651337650206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 972862741730230294) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 90169483231246) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 882796796832153638) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 11006246948) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 702640711539064848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 1130485978969063432) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 936857584546742342) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 9445705833427346587684) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1071975465952673840) (lf 1106053)) (node (lf 221195) (lf 6641602564839673528336) (lf 221195) (lf 221195)) (node (lf 11806208975238779568176) (lf 1130531058946473992) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1071971070926241872) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 117657945423896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925323) (lf 1044920335231418382) (lf 1925323) (lf 1925323)) (node (lf 15638241449) (lf 7305739390291907379208) (lf 15638241449) (lf 15638241449))) (node (node (lf 783705509597364358) (lf 10469531676) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458745999) (lf 7822284265248361283614) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470204565) (lf 13154607172) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 105564055601216) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 864786790799114286) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 138001863180336) (lf 1810587) (lf 1810587)) (node (lf 3358987) (lf 15570108464) (lf 3358987) (lf 3358987)))) (node (node (node (lf 872488965) (lf 3244369) (lf 8560226106682844512324) (lf 872488965)) (node (lf 10551816850382935736334) (lf 7822284257551779889168) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 16845471756) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1130534363923857512) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 774708755769425936) (lf 1006739467) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 954855490448949276) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062970472298791052) (lf 137998641790996) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1941733) (lf 9445705818034183798792) (lf 1941733) (lf 1941733))) (node (node (lf 10035389073414974177288) (lf 107213927809068) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 942131) (lf 963864889532268588) (lf 942131) (lf 942131)) (node (lf 103367511432038939215151126) (lf 16509747227) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985305) (lf 8560181044298291658772) (lf 17248985305) (lf 17248985305))) (node (node (lf 5838659591) (lf 1597512) (lf 5838659591) (lf 5838659591)) (node (lf 516123) (lf 954862082686779444) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 882806692436803640) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 114362497499206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 9002983999846767853648) (lf 13221601413)) (node (lf 1351843) (lf 711652308840333336) (lf 1351843) (lf 1351843)) (node (lf 127008023044231) (lf 1130522263121756172) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 10939924496) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538393350181) (lf 105563585773596) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 16845553686) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709713) (lf 891789696731316236) (lf 15906709713) (lf 15906709713))) (node (node (lf 3422724115) (lf 783720897659125804) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 1008911880922333248) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1130522264732368932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 891795194289455126) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 14227767368) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 972885282054144068) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 135254426697816) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 783709902878392344) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 16845488142) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 9127198728) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 954846689523949592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 7822194193255813709854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 1130533258909286422) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 108861181181966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 95668450951214) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 810742495758942252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 936839992360697894) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 114360215797796) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507029) (lf 6346391609265000529936) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 1044943975603830854) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 7969930279830390702118) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 8560172056890246201400) (lf 1597573)) (node (lf 1269899) (lf 8264916043329066860560) (lf 1269899) (lf 1269899)) (node (lf 11806492703664705568816) (lf 1130534357481406472) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892515) (lf 1107999867945271376) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 6420178592157042720796) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906463941) (lf 1071941932995690510) (lf 15906463941) (lf 15906463941)) (node (lf 7315742763) (lf 7674728314962298044424) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 954849988058873886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 13959913552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259798) (lf 107762072190996) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7822230220957885309074) (lf 954870336271843392) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937314840) (lf 105564793733166) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 138002668585008) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 108863999754296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 9445777908613570691140) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 963849490866438160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1130534364192292972) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 810737552788455440) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 7084324429206577840156) (lf 3154485291) (lf 3154485291)) (node (lf 7449747531) (lf 891797948303196180) (lf 7449747531) (lf 7449747531)) (node (lf 7449960495) (lf 9445831918823750402056) (lf 7449960495) (lf 7449960495))) (node (node (lf 79724190736521) (lf 98967322124340) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089970077883973778) (lf 95668786495534) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804250415303) (lf 17181139072) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443449529) (lf 10066722838) (lf 16443449529) (lf 16443449529))) (node (node (lf 118208171548823) (lf 1008922871206674499) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 116560312827956) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1130517868027969592) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 9445804936808404729936) (lf 7231862348606289805445)) (node (lf 1351717) (lf 774711505085366296) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1130533258238197772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 92369916723224) (lf 10537246859) (lf 10537246859)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712273) (lf 85222217875478) (lf 1712273) (lf 1712273)) (node (lf 130857723298000) (lf 7969930265536739541004) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14161207443) (lf 878300894926897196) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1376328) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 1130533259848810532) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711438234393477180) (lf 8560172038198548529174) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575917) (lf 123159530176596) (lf 4362575917) (lf 4362575917)) (node (lf 106390194929471084095537232) (lf 1062957274601717828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3227943) (lf 135255768875116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 95667712540696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 1130494775464869902) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 10200834072) (lf 3154255887) (lf 3154255887)) (node (lf 34637904994343) (lf 7084333437505344225310) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632900) (lf 1130537656955863062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 130851414065166) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986421799) (lf 7896071249239915102252) (lf 7986421799) (lf 7986421799)) (node (lf 15101272217) (lf 1044926383417786406) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 140748495257636) (lf 3326211) (lf 3326211))) (node (node (lf 101715094446217) (lf 711647910793822224) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 137997836484616) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1071965573368102982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 9445804913718660546598) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 7969930289725995352120) (lf 1597575)) (node (lf 10478164998020038606868) (lf 7895990169053459496976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922748) (lf 1130538755527983112) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1130533263338471512) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 7822131141761518780444) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027366541) (lf 1130538755930636302) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234301610) (lf 7674737322161552801800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 86866250981406) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 8265105202209998159902) (lf 35737416622097) (lf 35737416622097)) (node (lf 48934106587207) (lf 15570526312) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896633) (lf 127553281785876) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 101716973658265) (lf 7896161322331974303790) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056395) (lf 138004279394352) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 135252279214136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 9445669823322025230406) (lf 4630683653)) (node (lf 999886538786652302) (lf 123154966773776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369674949) (lf 1130504670935449612) (lf 15369674949) (lf 15369674949)) (node (lf 15638241445) (lf 1108016360619688046) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559947) (lf 79169669324816) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 7449665551) (lf 1130522263658627092) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 90169349013516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 116559508168788) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 864790095776448564) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 90170355744804) (lf 135804653068487) (lf 135804653068487)) (node (lf 15638143161) (lf 114359276273686) (lf 15638143161) (lf 15638143161))) (node (node (lf 711652314142883974) (lf 14227767363) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564843) (lf 963875879145504832) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130533261190987832) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 127557308317776) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 9445831962804215513176) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 954855490180513816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 1130537656284774412) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 6789077433839769534472) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940485) (lf 810737553325326360) (lf 9731940485) (lf 9731940485)) (node (lf 130303739125925) (lf 92369580523550) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 891797948437413910) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 82472901722126) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 954857689941966892) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 1008923975550238806) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 1130538757407031332) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105569) (lf 8560226081394077073430) (lf 2105569) (lf 2105569))) (node (node (lf 48932092846089) (lf 83572547584016) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 698136016694919176) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450662480) (lf 1098986071620747332) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3359023) (lf 140753863966836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 6912598055) (lf 864774696171208728) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874249) (lf 882790748645785614) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 135249057988616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387275) (lf 774708756574732316) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 8264925058224903012382) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319301) (lf 11141341222) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662517) (lf 828740400520232974) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 963869287243235380) (lf 86321931657349) (lf 86321931657349)) (node (lf 7986274327) (lf 11543314476) (lf 7986274327) (lf 7986274327)) (node (lf 778323) (lf 1071947981182058534) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 783718703803252752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 1130511267736879112) (lf 516143) (lf 516143)) (node (lf 876647) (lf 1130538759688732742) (lf 876647) (lf 876647)) (node (lf 3473723) (lf 1153029265336860720) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 972891874627551280) (lf 90119)) (node (lf 972878684850651272) (lf 1008898685172187152) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 972862740790706184) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130531063778312272) (lf 1892581) (lf 1892581))) (node (node (lf 9739988966106397196292) (lf 3277173) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427527) (lf 10201137176) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 1130517865209397262) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 972852292208689160) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911367) (lf 954852741669879836) (lf 96217938911367) (lf 96217938911367)) (node (lf 96218744414351) (lf 8264952079822667284510) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 12349300792) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705544077493) (lf 7969930266636251168782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 12080930868) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544570589206) (lf 7084360467899201519662) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1810643) (lf 1130538757541249062) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 13288128560) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3457353) (lf 8560181070686570725444) (lf 1597587)) (node (lf 990895282651873420) (lf 7822230214356251344912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 698140415009931276) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181))) (node (node (lf 756688309476966532) (lf 734172510832263184) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828755251310133384) (lf 810740302372831260) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472298791108) (lf 1130493676355878932) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1941739) (lf 8560226073697495678984) (lf 1941739) (lf 1941739))) (node (node (lf 44533509398541) (lf 10603749406) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369129474381414416) (lf 864785697729937452) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 65426780905495) (lf 16846274670) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577798329) (lf 7305793440084505690132) (lf 16577798329) (lf 16577798329))) (node (node (lf 2080563219) (lf 116561319460936) (lf 2080563219) (lf 2080563219)) (node (lf 12416524441) (lf 7896071253637961613364) (lf 12416524441) (lf 12416524441)) (node (lf 794717) (lf 134150821412912) (lf 794717) (lf 794717)) (node (lf 3408153) (lf 127556503011396) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 9445804931310846591046) (lf 13221568645)) (node (lf 319523) (lf 6346391613663047041048) (lf 319523) (lf 319523)) (node (lf 6912925767) (lf 936833944040112140) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 78074452492296) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 963859940119330832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 864776895194464284) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 1130534358286712852) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 135249326424076) (lf 16040927441) (lf 16040927441))) (node (node (lf 114358941221000) (lf 1376323) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025198314593337364) (lf 105564391145536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 891802896575283236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153056760108089528) (lf 135249997512726) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 963857191810515078) (lf 15033172003) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 8265105220901695832128) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1130512371275055172) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 127557845188696) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 698140415144149006) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 8559964864919107715080) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 83567716098072) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763674276) (lf 6641602572536254922782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 1130522263792844822) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 9529851918) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210304249880) (lf 1130511269750145062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 7822122127965194256400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 10402988040) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 1130517868967493702) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 972868784883105830) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1153040260453302320) (lf 1138821)) (node (lf 1286299) (lf 7084324422609508073488) (lf 1286299) (lf 1286299)) (node (lf 96718788228421268288241712) (lf 1062934733338279944) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 1130534362313244752) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277830) (lf 3187075) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1035920284480454790) (lf 123155503644696) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663115) (lf 1130531059349127182) (lf 1663115) (lf 1663115)) (node (lf 1908905) (lf 7674674271766769500168) (lf 1908905) (lf 1908905))) (node (node (lf 783713206245908618) (lf 13087506460) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855780147877691534) (lf 7896071241543333707806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 16845930564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684411689229664342) (lf 9002686729286012026900) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 117110136283269) (lf 105557948653632) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639449) (lf 7822284274044454305838) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 108862053597232) (lf 1827027) (lf 1827027)) (node (lf 3457291) (lf 16509747248) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 9445669822222513602628) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 8265006115321614434320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1099005862830047336) (lf 7315693605) (lf 7315693605))) (node (node (lf 80396297311661228071944203) (lf 774698305241579536) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1044936279962468488) (lf 1008898685977493532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970471896088716) (lf 1130504671472320532) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 9445777875628221857800) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750796) (lf 95668787241006) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12148170899) (lf 1008900885806055468) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 16510050422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248985273) (lf 8560226080294565445652) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301523) (lf 963886874261880899) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 963869282075738164) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761885) (lf 1130511270958104632) (lf 761885) (lf 761885)) (node (lf 3391773) (lf 118760544075846) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 9076770976141740277840) (lf 11074183301)) (node (lf 1368227) (lf 7822131139562495524888) (lf 1368227) (lf 1368227)) (node (lf 126458200121538) (lf 1044920335097200652) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 9664225296) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 954848888547246108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791027728) (lf 738675561106538518) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248919761) (lf 936825693676109836) (lf 17248919761) (lf 17248919761))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 12886278208) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (node (lf 8658002029) (lf 7305739397988488773654) (lf 8658002029) (lf 8658002029))) (node (node (lf 48929945346069) (lf 5756068777307456864272) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 14362001480) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1130522266879852612) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 140751984918616) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7822203197156533583896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 738675560569667598) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 963853888912908312) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 7895981169550786134046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 1071941933532561430) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 114358739402766) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1008901984982138926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825623079) (lf 7896017206044386557996) (lf 3825623079) (lf 3825623079)) (node (lf 14564384921) (lf 1130517866820010022) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 118758262374436) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 6420178585559972954128) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 747682759421771784) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191888) (lf 1130531063107223622) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424565) (lf 9445669805729839185958) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 7674737348549831868472) (lf 1138823)) (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 1098963530357309448) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130538760359821392) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 6641539521041959993372) (lf 128104447402149) (lf 128104447402149)) (node (lf 13624713357) (lf 1130534357884059662) (lf 13624713357) (lf 13624713357)) (node (lf 16040960235) (lf 7969876220142187741192) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 810734798842003486) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 963857187447832606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 16846028880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 108861583835156) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230218758660702340) (lf 963877535526600768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703145) (lf 954858784151896110) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 118757658394672) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 114361557975096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 9445795923012080205892) (lf 2483134469)) (node (lf 105014031999119) (lf 9664266256) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 85221546786828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 1099008061853302892) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 810727102260609040) (lf 13624270987) (lf 13624270987)) (node (lf 7181033515) (lf 774704902646890524) (lf 7181033515) (lf 7181033515)) (node (lf 7449747527) (lf 1130512368053829652) (lf 7449747527) (lf 7449747527)) (node (lf 7449927727) (lf 78074720927756) (lf 7449927727) (lf 7449927727))) (node (node (lf 114908697059469) (lf 105564391891008) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 963865989043896366) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 17181925504) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248887001) (lf 101165136543766) (lf 17248887001) (lf 17248887001))) (node (node (lf 118207768879239) (lf 1008922877850550356) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 117659824472116) (lf 1548443) (lf 1548443)) (node (lf 1810645) (lf 972878684984377400) (lf 1810645) (lf 1810645)) (node (lf 3522845) (lf 135253218738246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3440993) (lf 9445831958406169002064) (lf 1105927)) (node (lf 10773132750418740527108) (lf 810740302104395800) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 1071941932861472780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 9002677715489687502856) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 774708756306296856) (lf 11610988683) (lf 11610988683)) (node (lf 90671650296583557193433100) (lf 123155772080156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15101206673) (lf 1130504671606538262) (lf 15101206673) (lf 15101206673)) (node (lf 140753462198480) (lf 8707800028486463782924) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 14161436819) (lf 14161436819)) (node (lf 101716973625493) (lf 963886879764824148) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1071946881670430756) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711431637323710524) (lf 9445615753738217619478) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 123159664394326) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1130533261996294212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 140753327095916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 810731500642664472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 85221681004558) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 118756383326216) (lf 1908841) (lf 1908841))) (node (node (lf 3154370575) (lf 10939990040) (lf 3154370575) (lf 3154370575)) (node (lf 26941189316623) (lf 783713201413275678) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 1130538756467507222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 135249460641806) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 864790088998453300) (lf 99516339626131) (lf 99516339626131)) (node (lf 7986421783) (lf 8265006130714777223212) (lf 7986421783) (lf 7986421783)) (node (lf 1008925627905638552) (lf 1130531060959739942) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3350935) (lf 11140464678) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 7822131135164449013776) (lf 119307280490633) (lf 119307280490633)) (node (lf 532543) (lf 828747552714588168) (lf 532543) (lf 532543)) (node (lf 1153045214564909264) (lf 1130534361642156102) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277113) (lf 972878680487821360) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 8560226100085774745656) (lf 1204363)) (node (lf 10478164998020038606860) (lf 8264925050528321617936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922744) (lf 698136016963354636) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1071975468972752984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 8264852999531353325596) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832771213) (lf 698140415546802196) (lf 14832771213) (lf 14832771213)) (node (lf 1941613) (lf 7969885227341442498568) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 954849988058832926) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 117658348077086) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 16846225512) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249001705) (lf 134150351650836) (lf 17249001705) (lf 17249001705))) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416622761) (lf 8265096203806836424750) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 129752774836272) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 140749837434936) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 8560262136579375169606) (lf 4630814725)) (node (lf 999903581552459926) (lf 7084252369413516525592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295801989) (lf 882790748511567884) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 1130538762373087342) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888523) (lf 89619861930000) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879407054918) (lf 1044920335634071572) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040960233) (lf 9395634188) (lf 16040960233) (lf 16040960233))) (node (node (lf 936828446616682632) (lf 116561320149076) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 98967321378868) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976533143) (lf 137999715532836) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153056760913527000) (lf 118757322850326) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 12885491776) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 130855843250256) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 9445831973799331790956) (lf 4764803079)) (node (lf 99517413531813) (lf 963862689435271192) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 1107970729880502284) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 7231799291609604079624) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 878300893584719896) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 963862689837924382) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 1130512368188047382) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 675618012652552206) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 1008900885470511148) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460773) (lf 14362673238) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287332377) (lf 91269867372582) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105537) (lf 9445669796933746163734) (lf 2105537) (lf 2105537))) (node (node (lf 10330428896601853558792) (lf 756690508969115664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 1130481580922486792) (lf 499765) (lf 499765)) (node (lf 12987084341976316444752) (lf 1130537660042870852) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3457327) (lf 140753998184566) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 7822284261949826400280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 1130511268139532302) (lf 57730333745161) (lf 57730333745161)) (node (lf 197919140266056) (lf 140746616209416) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 87420906365063) (lf 810737553593761820) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 16845684774) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 891790796242944014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339658901) (lf 1008905283517022260) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437260579666500304918) (lf 7896161321232462676012) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 680011) (lf 1130534359494672422) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 135251071254566) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 810740301567524880) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 891797947497889800) (lf 516127) (lf 516127)) (node (lf 942183) (lf 1153059506604736582) (lf 942183) (lf 942183)) (node (lf 3506491) (lf 936857579513495600) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 1062963868517138480) (lf 155659)) (node (lf 237595) (lf 11275468816) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349))) (node (node (lf 79791760533807327459983364) (lf 3162487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 116558433779736) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 876619) (lf 972862741193359374) (lf 876619) (lf 876619)) (node (lf 1908965) (lf 1152996279987863560) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 954848888547205148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 98966650126366) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 16845832248) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 9445705821332718682126) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544167936022) (lf 8264952088618760306734) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1810635) (lf 138001057775664) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 13959299120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 9445624786226239815748) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 98965710602256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 1130485979237498892) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309946753158) (lf 734173610343907344) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1044936279962468516) (lf 864783497901375516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 990906280788394124) (lf 747682760227078164) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906726061) (lf 9445669789237164769288) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398537) (lf 13087522846) (lf 44533509398537) (lf 44533509398537)) (node (lf 434227) (lf 94569274867756) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151174) (lf 16375513115) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577667257) (lf 7674728321559367811092) (lf 16577667257) (lf 16577667257))) (node (node (lf 5838659603) (lf 1335368) (lf 5838659603) (lf 5838659603)) (node (lf 864792845361676440) (lf 8265006135112823734324) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321693) (lf 138005084799024) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 135253084520516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 9445831952908610863174) (lf 10000375941)) (node (lf 352291) (lf 6420178589958019465240) (lf 352291) (lf 352291)) (node (lf 5839052807) (lf 1130517865075179532) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 7969633025762309292040) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997285959254020) (lf 963849490866397200) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416811) (lf 7896071240443822080028) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416017) (lf 1130537656821645332) (lf 5436416017) (lf 5436416017)) (node (lf 17248936145) (lf 140746884644876) (lf 17248936145) (lf 17248936145))) (node (node (lf 1204243) (lf 1597608) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 954868685393788992) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 1130512369127571492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153055660596461752) (lf 140747555733526) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 117660629778496) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 936856485035114564) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 129756868477016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 1130485979371716622) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 9445408580458776805384) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 107212584845336) (lf 11610988677) (lf 11610988677)) (node (lf 1062944631225090188) (lf 7084324430306089467934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1044920335768289302) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 101164599672846) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465157) (lf 864786796906020910) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 95669054717996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 891803996086911014) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 85771570872336) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 16845438984) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 972886381565771846) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309873) (lf 9445615762534310641702) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7305793459875714990136) (lf 1204357)) (node (lf 1302683) (lf 774698305577123856) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 1130533257969762312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 1098992668690514000) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143287027277828) (lf 3219847) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1035923583015338118) (lf 756691609286066204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415749) (lf 1062934733740933134) (lf 14027415749) (lf 14027415749)) (node (lf 7449976939) (lf 8560117987306438590472) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908614) (lf 774708756708950046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176664260774) (lf 8265006123018195828766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 13288824902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880279) (lf 9932505108) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 107215269199936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 7896071250339426730030) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 138001997414448) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 17180917808) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8560262135479863541828) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 105562780467216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 1130493675819008012) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1108013062084804712) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 783705503086960656) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962452104) (lf 11275567132) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472298741900) (lf 882790749048438804) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941677) (lf 9445795890026731372552) (lf 1941677) (lf 1941677))) (node (node (lf 10035389090457605750792) (lf 95668786454574) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308936883) (lf 11544100908) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 16846340214) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443580633) (lf 9445705824631253565460) (lf 16443580633) (lf 16443580633))) (node (node (lf 118207768879251) (lf 963886881576763476) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 12080185396) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130512370469748792) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 127556637229126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 9445705857616602398800) (lf 13221666949)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 117661100425350) (lf 1130531059214909452) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986815079) (lf 7674512142180183867400) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731940491) (lf 734172511369134104) (lf 9731940491) (lf 9731940491)) (node (lf 59926672416805) (lf 10469572636) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843409) (lf 1130493676490096662) (lf 1843409) (lf 1843409)) (node (lf 17248886993) (lf 972854491231944716) (lf 17248886993) (lf 17248886993))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 116559507521608) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348821) (lf 1130531060825522212) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711438234930479164) (lf 7674674279463350894614) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 31337759301641) (lf 5829855753602429288464) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 15033172040) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1044942876092203076) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 135255500439656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 7895990173451506008088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 1130493675953225742) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 1008895936929988632) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 1130534358420930582) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 118756785979406) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321931657363) (lf 11677319203) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825623063) (lf 8264952087519248678956) (lf 3825623063) (lf 3825623063)) (node (lf 15101272277) (lf 972868789379727398) (lf 15101272277) (lf 15101272277)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507017) (lf 6641539514444890226704) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 1130494775062216712) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 1062958374113345606) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506485) (lf 8781623047872106397734) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 8560181064089500958776) (lf 1204359)) (node (lf 10478020865789331144716) (lf 7084333429808762830864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1153027620231151800) (lf 1130537656016338952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1044953871208480856) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335497) (lf 7084261378811794538524) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832771269) (lf 1098963530759962638) (lf 14832771269) (lf 14832771269)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 864777994370547742) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622125) (lf 10603790366) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 14496784472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896681) (lf 114359142055956) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957683957892) (lf 1008911880586788928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 963865983540854830) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 138003205521456) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 118759604551736) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 7969930297422576746566) (lf 4630618117)) (node (lf 122606218043535) (lf 116557896908816) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115941660810297348) (lf 137998104920076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130537662727225452) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 936833944576983060) (lf 5436399631) (lf 5436399631)) (node (lf 16040943791) (lf 7969633027961332547596) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 11275624520) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 1008901985317683246) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 747687708499165220) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248886969) (lf 107762206408726) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171532435) (lf 14227767331) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 123157382692916) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1130522266074546232) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 140750776959046) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 9445795934007196483672) (lf 1006706695)) (node (lf 10773348927599370608674) (lf 864783497632940056) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453701) (lf 1130534357749841932) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 9445399573259522048008) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 878296495538143256) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 774711505488019486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 882790749182656534) (lf 1728595) (lf 1728595)) (node (lf 140753462165712) (lf 9445669791436188024844) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7748434236364146507923) (lf 94568939323436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1008922876038611028) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 1130534359360454692) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105473) (lf 9445624760937472376854) (lf 2105473) (lf 2105473))) (node (node (lf 48929945329673) (lf 684626313029550096) (lf 48929945329673) (lf 48929945329673)) (node (lf 532541) (lf 698134917183275016) (lf 532541) (lf 532541)) (node (lf 12987084341976450695256) (lf 1071964473856475204) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326247) (lf 135255903092846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 828747553117241358) (lf 57730333810761) (lf 57730333810761)) (node (lf 197919140266084) (lf 127552476479496) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 81604190059559036492267526) (lf 10201096216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 7822203200455068467230) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 11007123492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 140747018862606) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 98966985834548) (lf 117108525670547) (lf 117108525670547)) (node (lf 3422871575) (lf 105564659515436) (lf 3422871575) (lf 3422871575)) (node (lf 778333) (lf 1062940781927301158) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 107763280150566) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007061) (lf 86871082516496) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 1130504670667014152) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214430691536) (lf 1130537660177088582) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359035) (lf 891820483057057840) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 9445669815625443835960) (lf 1335435)) (node (lf 846763051944411276) (lf 95667175669776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906360) (lf 1130481581190922252) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130534362850115672) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 123158389325859) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 86871887822876) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906513037) (lf 10403086356) (lf 15906513037) (lf 15906513037)) (node (lf 7315742765) (lf 8560181037701221892104) (lf 7315742765) (lf 7315742765))) (node (node (lf 44533509398543) (lf 1008895937332641822) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381430828) (lf 123155906297886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 65426915254343) (lf 15838961772) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001689) (lf 135249863294996) (lf 17249001689) (lf 17249001689))) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 116559910174766) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 138004547862576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 108864805060676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9445705852119044259910) (lf 9463472261)) (node (lf 999903581552459918) (lf 702645109585575960) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 1130511268005314572) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 107212047974416) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772016811) (lf 810733699665920028) (lf 15772016811) (lf 15772016811)) (node (lf 12322848423588385046542) (lf 1062934734143586324) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17248936173) (lf 107761535320076) (lf 17248936173) (lf 17248936173))) (node (node (lf 936828446616682632) (lf 123156577935456) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 954862088324022324) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1130504672546062372) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 127553416003606) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 963857191877664914) (lf 1008923977362178134) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2056383) (lf 7896161332227578953792) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 1130537659237564472) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 134154378182736) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552453) (lf 1008898685709058072) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852103) (lf 1130538755796418572) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 7305586267904576503816) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537279629) (lf 864780748853870616) (lf 10537279629) (lf 10537279629)) (node (lf 130304812884133) (lf 1008898686111711262) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 936833944711200790) (lf 14295916691) (lf 14295916691)) (node (lf 7852679219) (lf 7674521152677973508110) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 1008913530458210348) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 15033761888) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972287513) (lf 828753601303609382) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 9445705825730765193238) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573011789929414664) (lf 6641530507245635469328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 698139315229851656) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 1107993270875504708) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506479) (lf 9445615761434799013924) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 8265006119719660945432) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877828) (lf 891797947900542990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 197919140249672) (lf 9445471630853560107016) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 96216999387271) (lf 864780749122306076) (lf 96216999387271) (lf 96216999387271)) (node (lf 91276186993368266130636814) (lf 7084360459103108497438) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510599237829) (lf 393243) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443547861) (lf 972855590743572494) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525703317) (lf 1008905279020490804) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544570687526) (lf 116559775957036) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 679963) (lf 1098969578946330662) (lf 679963) (lf 679963)) (node (lf 3547567) (lf 140748629475366) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667668) (lf 864783497096069136) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228243487) (lf 1130512367248523272) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 972891879123910736) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 972886377069330480) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1153035862406725680) (lf 77978150488493595035746308)) (node (lf 253979) (lf 6420241635954756255760) (lf 253979) (lf 253979)) (node (lf 70922862534705) (lf 1044920334828765192) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 1130533262801600592) (lf 1990885) (lf 1990885))) (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583082487970) (lf 8265105198911463276568) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 614411) (lf 1130522263255973902) (lf 614411) (lf 614411)) (node (lf 15638241449) (lf 7231952413996934955016) (lf 15638241449) (lf 15638241449))) (node (node (lf 711647915559436422) (lf 10940022812) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384938639) (lf 864777994706092062) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 13153894427) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 107762541953072) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 14496235568) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3457359) (lf 7969930296323065118788) (lf 1089541)) (node (lf 1302559) (lf 864770298124697616) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 10403020812) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1071984265065775208) (lf 7852630117) (lf 7852630117))) (node (node (lf 756688309946753156) (lf 711647910458277904) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1044928033423917192) (lf 92369446305820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963874826322060) (lf 1130494775867523092) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906726061) (lf 8560262102494514708488) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035244958226898321416) (lf 94569275613228) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 417811) (lf 954857690277511212) (lf 417811) (lf 417811)) (node (lf 103366625961301253300994070) (lf 16846323828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248985321) (lf 7674737328758622568468) (lf 17248985321) (lf 17248985321))) (node (node (lf 5838725143) (lf 589891) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 105565196386356) (lf 516147) (lf 516147)) (node (lf 761941) (lf 135250333057072) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 140750642741316) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 8560262142076933308496) (lf 11074117765)) (node (lf 417827) (lf 7084261376612771282968) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 972862741059141644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 81372987424776) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652997286160605188) (lf 1008913528579162128) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223377) (lf 1130538756333289492) (lf 6510223377) (lf 6510223377)) (node (lf 17248919785) (lf 7674584201973245181964) (lf 17248919785) (lf 17248919785))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 963875884648546368) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 972867689868099620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 828744798566744086) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 123158187999296) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1130517868833275972) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 130856380121176) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 10403037198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 954852741401444376) (lf 11611119757) (lf 11611119757)) (node (lf 1062952877763674252) (lf 774706002158518302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158293) (lf 1130531059885998102) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 107761669537806) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509573) (lf 878307492130979886) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764505) (lf 1130512369261789222) (lf 119311441764505) (lf 119311441764505)) (node (lf 3219847) (lf 108862657576996) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 756691608480759824) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 1130522267014070342) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375413) (lf 9445624769733565399078) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7674728341350577111096) (lf 1335429)) (node (lf 1269907) (lf 7822194185559232315408) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601584) (lf 1071941932593037320) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892547) (lf 1130537660848177232) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335525) (lf 6346391615862070296604) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027415693) (lf 1130533258372415502) (lf 14027415693) (lf 14027415693)) (node (lf 7315742795) (lf 7305793433487435923464) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071952929991475342) (lf 105563719991326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 16845946950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 101165002326036) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 954868679756505152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 8265006131814288850990) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 114359611818032) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 107764488110136) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 9445705851019532632132) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 954842291477479440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 747682759690207244) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1130538761970434152) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 783705504496336912) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 5436432455) (lf 1130511268542185492) (lf 5436432455) (lf 5436432455)) (node (lf 1957999) (lf 9445804897225986129928) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605734408) (lf 107214062026798) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308920467) (lf 864786797241565230) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 17180917787) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443580601) (lf 9445831925420820168724) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301511) (lf 1008922875703066708) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 8265096207105371308084) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 936849887965347896) (lf 1843421) (lf 1843421)) (node (lf 3473693) (lf 130855172161606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 9445777915210640457808) (lf 13221798021)) (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 126457193447558) (lf 1062934733606715404) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047274567) (lf 8559955857719852957704) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 734173610880778264) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416781) (lf 116558702215196) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206673) (lf 747682760361295894) (lf 15101206673) (lf 15101206673)) (node (lf 140753462198504) (lf 9445624755439914237964) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12013723795) (lf 810742495423397932) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 117659019165768) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 1062939682415673380) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711438234930348092) (lf 7674728322658879438870) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 48929945346057) (lf 756688309945827344) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 117661971955796) (lf 4362575925) (lf 4362575925)) (node (lf 70925010280529) (lf 1130531062973005892) (lf 70925010280529) (lf 70925010280529)) (node (lf 3211559) (lf 140753058660456) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 8264925054926368129048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745221) (lf 747682759824424974) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080514063) (lf 1008913529116033048) (lf 2080514063) (lf 2080514063)) (node (lf 26941189349415) (lf 94568603549726) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 1098963531296833558) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679221) (lf 127552879132686) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190675) (lf 11677491246) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825524759) (lf 98967589650476) (lf 3825524759) (lf 3825524759)) (node (lf 14564368537) (lf 1130522264866586662) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 135250937036836) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007063) (lf 7084261372214724771856) (lf 119309428007063) (lf 119309428007063)) (node (lf 864795044384964764) (lf 85221278351368) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942040) (lf 1130533262130511942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 9445705834526858215462) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 9002902921859335503928) (lf 1335431)) (node (lf 10478164980977407000588) (lf 783705504831881232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231151800) (lf 1107970729612066824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1130531064315183192) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 711654507863588892) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906513093) (lf 1107970730014720014) (lf 15906513093) (lf 15906513093)) (node (lf 16040943787) (lf 9445615746041636225032) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 116558836432926) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 16846094424) (lf 1761367) (lf 1761367)) (node (lf 16577896665) (lf 118757188632596) (lf 16577896665) (lf 16577896665))) (node (node (lf 7822230220957885309060) (lf 12885426211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 11677532206) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 127553751547952) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 127555697705016) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 8560226107782356140102) (lf 2483200005)) (node (lf 855771350710796430) (lf 117657408552976) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910645915652) (lf 828747552983023628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1130537662861443182) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 864770297789153296) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 7449747471) (lf 1130517865612050452) (lf 7449747471) (lf 7449747471)) (node (lf 16040911023) (lf 81373255860236) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 13087604808) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 11678318638) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1130494776941264932) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248755897) (lf 108861718052886) (lf 17248755897) (lf 17248755897))) (node (node (lf 118208171532423) (lf 14228414548) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 954868679756546112) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 1130531062167699512) (lf 1810589) (lf 1810589)) (node (lf 3408159) (lf 118761215164496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 9445804941206451241048) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 92369177870360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 1098963530625744908) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 82472499068936) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 783715955561054232) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 864783498035593246) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130511268676403222) (lf 5839167571) (lf 5839167571)) (node (lf 140753327947984) (lf 9445705820233207054348) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1220629) (lf 107213927022636) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 14228455508) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106505241) (lf 1130537657895387172) (lf 48934106505241) (lf 48934106505241)) (node (lf 8657838145) (lf 7969930271034297679894) (lf 8657838145) (lf 8657838145))) (node (node (lf 48932092846101) (lf 7822104113566684741648) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 1130480481410842632) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450695248) (lf 1130534361507938372) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457325) (lf 135256305746036) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 3154436103) (lf 98966247473176) (lf 3154436103) (lf 3154436103)) (node (lf 48933703852041) (lf 1130504671069667342) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 134149546344456) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365067) (lf 13087473688) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 7895990176750040891422) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530437) (lf 16845668388) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662549) (lf 9445480641351349747726) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228177943) (lf 954857684640268332) (lf 4228177943) (lf 4228177943)) (node (lf 761939) (lf 1130533259983028262) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 774711504548495376) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1107994370387132486) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 936856480001851440) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3293511) (lf 7674737355146901635140) (lf 1597579)) (node (lf 990878240020267148) (lf 7084360451406527102992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 698139315498287116) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1130537661385048152) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 734170311808974864) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447385737) (lf 774711505353801756) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906611397) (lf 16845537300) (lf 15906611397) (lf 15906611397)) (node (lf 7315693613) (lf 9445624753240890982408) (lf 7315693613) (lf 7315693613))) (node (node (lf 26939175837705) (lf 1008893184392585246) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842879504) (lf 783720904437121068) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106488855) (lf 16846258284) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001657) (lf 140747421515796) (lf 17249001657) (lf 17249001657))) (node (node (lf 47830836387863) (lf 116559171977288) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526441) (lf 117659421818926) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 130852286480432) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 114362363281476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 9445777909713082318918) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 85772107743256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 891797947766325260) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7969624018563054534664) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 954852740864573456) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 8264952078723155656732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879407022094) (lf 1130533258775068692) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040960209) (lf 114358605185036) (lf 16040960209) (lf 16040960209))) (node (node (lf 114358941237388) (lf 123158389915744) (lf 114358941237388) (lf 114358941237388)) (node (lf 64324987297813) (lf 1008905283852566580) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 882795697320525860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913395896) (lf 129752439291926) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 963853893275631750) (lf 14362001475) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466539) (lf 8265096213702441074752) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1130538758749208632) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 135253889826896) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 11275534360) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 698139315632504846) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 7674521149379438624776) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611021453) (lf 878307490654584856) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 11275583518) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1130517865746268182) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 9445408583757311688718) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 11543085091) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 783720897994670124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287234073) (lf 1130504672680280102) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 9445804904922567524374) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028832560988180) (lf 7084252365015470014480) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 698140414741495816) (lf 499757) (lf 499757)) (node (lf 141302345490649) (lf 1130538759554515012) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178801) (lf 9445624768634053771300) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 105563317338136) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135164195684672269221896) (lf 1130512367651176462) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908967) (lf 9445480638052814864392) (lf 1908967) (lf 1908967))) (node (node (lf 96217938927759) (lf 878307490923020316) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 810734799177547806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771141) (lf 1269808) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547829) (lf 7305739393590442262542) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 1008913530995081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544570687510) (lf 117659287601196) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 12765570287955020955674) (lf 1130537658029604902) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 12348489776) (lf 3178761) (lf 3178761))) (node (node (lf 7969822186296669536392) (lf 92368640999440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 936833943771676680) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 1130522267685158992) (lf 942187) (lf 942187)) (node (lf 3375425) (lf 1044943972181000240) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p36313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2216125828a811b222c442408b8116000404651c5884200bc21a51c383ce44328e0c4292381454e3d587b6901f454c40751c1809a10f288bc663222d46fe179827aa37b0bb408746578846195c28e844690e3219c33b47d590e21f528ddc58d0945184e33287110c261ae28dcd13b10cd46de17a827aa283108431684e90869151e21591408a8b15142c58546a1cf01ec87351b589b2150a8d9c6df0c82186a8d8c4eb086946be32084ff22852176214885c90e31ff443886749d8f00b40148ec6a35b195c2918446a357463c02d886f235302243c2c84d0f09469e0f6806b01451146335806f08a144be120912e8f2b221c3ca51a5801a00240dc444b8856112a8d1c2a10149468603a844e86d309840c5836586d20ebc1b250c580f643128cfc1b10b96150a8cec17d0b6a143a8cdc53108952d9e1ea83df16cd46663ab8b5c8383070478781d51f2907060e981d91e2d06f60e080150379399e7238e77067e399a8cbc249008e09aa8cac3f70b7e447a8c9c14b0319464600d80d1210d1f5e43f87d6a31f193c33c518d85620c028c5c64504e5462627d859ca30f02b407451858ffa21c212bc24100660b4412b5183873e46063ad80a6a2ff06241b1517d8d721b428bdc0ad021145e6056810491230eac448888ea137083484d859c851b092c336828ca2ef1d742f95175873e029a2fac3b9083117ce2fa85810be51fc644487f08447082c1115173873e104a8b8c5c90bd945be26d86e8a2db21a4440c88d110145ae0568106a2d30d240c65167849a0adc012516587fe104a8b1c0170c35220e2118067088d21f643e8882a2c30ecc1e282e0a2bf01340c7515d849619a430d515b821a1dfa8acc2950cd201b4144515789ee450a8aac0870f871f0c8a9c88d0f01454643587e3910e1f8a8a7c677229b09ec8a5c10d10cd1f7e44587de90332064445877ea29311e422f8bfca28f36f419c8cc4a28b13c444a882d911220b28a1c4292283010c21e46e38c361d1c371859c9123226c3fa440b87ea102a3bac8910eea21442ea513f87a61032219c421086544f63e0913b9116206289cc003018544de1208256a26b01ac04f51338842188c2358432a2631e443e2512f8672189401b8258a25b188c2378678a257052c0c751298362172c11f511fa23e1752893c20707f606741165125840e0ff4079822e90830fd4420512387aa168c2dd91218bae447e207911d90ae2164403423b841a08ea294c529083b1ddc3dc4197840a1754276821883230644006819688370924020864306aa0a6c13840a7883a0eb420d40a5814e0024052511b89c2008c00a85430a8219ac22747678f021d9600387670ec9114e03c8452a233214c3d2c8890f49114e215853d0cd6114a88bc24b052e0a2a7b9c05b023e3dcc7c151158c4a095a87dc42b21f53dce08f805900a6439c7b9450589f214142ce51138c9619ea888c5b30951443e380874090830f54207476d8eda21042b0510d829606fa3f9c87d0fe51136215844ca21710a4124804f0049442626c859ca1ef43dc2b05107a20619e23cec88d0f3944166498c910b39440e8808868902b213440a5101911a1f0a87fc38914a51136299844ca1fb198487850fb8a66114287cc14b0f97012c1ae81928ee71dcc3e540b5842202d287bc86d21eb21f442050f388561132878c42b089d43be33390ed8cde0c32873c42b21cd437685a8c72869b0d3432186e10e091ed686e87b4a1d70c0c1e550e9897a1de43dd50e78cde113a872c66d0515438e125828ca1c3052c0dc50df87da0882412c82521bb226c42750db830e05d401250d982e2060401250d7856a0c42110c5b5044143562d9850ca1a710ac22950d1885619bc22950c38416430a867c24b0cde0a32866c4d90a2520464088791910e1e42865c39f0742297a860c20b2181432644d8824902705ac409879f90fa1e7a43bc88710ed431e446880ea18b19bc1454835913620d2413c7ab10a11de63bc8826907341e442847778eee20e2861c5b721830f9c11150bf902a21343e450bd87ca429a85dc80f111a20fa835c5b720d542e63f588890f5942de407888d10d142d61068211020d42ce15a830ca1631dec44b50af816e1a6c85350ad831610ec28a4395872a41ba855c0e3044542a6126824f0795429e15a82e6a14b0ec4186508587e64212851d08d081942863bc87990255427e40087ab91261eaa84ed08d081508f6081823ca137054411d5099868620043f4c8930fd1425e216842f0b3922f645e88bb00494256072826505d1424e0ab86eb0a1d424615a83e90795423e10285ab0431423683c8800a1170fac0bd9062a11303cc4f850878446087c1f58192a10b0c941bf50838b561d3a840c18304052176320843c90131f04086c88b0f99042e085801302191df63be88088ec71d8c42e86008fb721fc3ed47d991361f6283fc14b004941f6106823ca0f7136428750799126224283bc7ff20eb226c3da47bd90b21ef2839c0b705cd41c61c9906f87c6104a836c3e905c541ae10580e707da088a834c3f507a6081418a840f017e201c10d877b8ef61ec2833c205017e086c09587978f56224c3cb50658b7a175a110c20b02fa0882831c20b0441418610285a507a6086282fc2070b7e0fdc11645db8912128a2ecc5db0aea1762208c3f30821417634c83c50b39) (ReplayFast.packedGroup 6 0x11649548258a2a30c7c8a8867aa57b16042a152bb8c0643c295cc3e9214d4ade0d68154a56b485c36852b385e62cc2958c06b03d6028a957c06d25394ab631c826ea557485c87e86d0a5534404434918ea54f00ec31892a306724a9640b877304b14a8e2758434a543017c179865106414a7e8838856a53b198c442529b8c8a09c20cdc19b0ec14a6651889d5033e27c240ec64504dd1db68fe851f0eda207294bc06b03d6027294ac625220d4a4e03780a0a52344bc947d10110d219d23cfc79f0f8d4a3602180a0a517140c0c9528982f64a1e1f592858b6e418a941c03b0c4a4a0633b886924ff431c21952138c4a19e28ffc03b086a09642729212a29719448a544ad80b247fa253c4a70b0a12b293ed1c924f7006c0df51c98cb6019c08691c904f549e635686d0a4ef0c1c93ac66921c5448e1839122a45348a4928527390d2431c89951fd80ca47f2938c5d50fee214215ec2bd0c3549be0aa8024a4cf07cc933526d88021062935c7010a15204631480a9006a0b3c0618811086549a62858192a4cf13940c752658f564182931c3b1044549863fc87a8a4bf0ffc20b514ba29647ea92ed0c724b721a433d525990ce463a92bc86f0cf549560bb8154a4a7188433c5251806a44ca927c62d086949360d08446a497295c5a7819f15b14926311889aa35746ac7b4524787ce418a922c401046d490e1958154a4830a6403680a0a47f15bc21e523d8b6e087a91dc5b30a1a46c62c984a49dc346c4770467d8f7e15fa33dc67d0bee19ea91cc147006202a43b251b1a46e46c47b445098a12217291bc06f21e548d603790aaa467130c5015231891602d2917cd431a8a1672916c4c315b948ae3b787d2a45342dc911514ba296488a913d2230c4600e443490c7086947ee02f91faa44b194413d52238c4619da8f9c66721a546ce3a286df0e8546c625a8f66a35b19348b6c6db0cea45b437a51ab9eda117c7b35169819200928a7c5c920f945363ae80a6a24719a414451158c46463a856c61f0ce9001e3cf8006a157198486941978b4a065a843c467235542163ab9122a0cf082c843505d87ba419a44dc651229d224e30f8676911b19448a6488b8ca219ea444c74920b9221e03b910c90ff118c8f9486580aa47ea431c059237d218621491b290b3108c8d6414d829a45a242bc241222921362d990ac8433081410c4229840e08a2117c207045d212e2db90aa84ab090412a42538482094a12cc24104b1086e102821a842b081410a4217840a085a21bc421086d21261c490848463081c118422d840e08b2115c2070455111e211844684f7090c13d423d880608f2405c46f23611efe40587be8f67202c3d9479b90161e6a418c85910ad1ff642c88308f4f21643d347718ffa1dc23c3c7fd0f0d1dbe426876e903f213440f476b90fe1daa411c87f10451e6643f87988fd722243f547f791261fda3c4c8930f111fe644d87f88157226c05547ef91361fba414c88710511e3e446878e8ec3222c3b0460190ca1802423c8630c01211643086008aff212c2bf4843908e15fa3fdc8490afd1fe6421857e8fef21142bf43ab8ff60eaa3c5c7f907551e263fb83aa81571e24055476b8f1602aa003c76b000d1da63b480068ec31d84003476f8ede001a3b8c771000d1f7e10587dea34707dc8d151c788ca471a8d0c42b2341462e124918aa2b3092c8ac516f8e8e45ba12bc62b04ad44a61069128a24b1714892444d80f2113287dc07921f5055610781548dd31d1c37442bf849a0afa144c24b05110a1e1258286843b082c10e421f8416087a112c20b044909ce124827284e30924138426d849209b2137c24904dd0a1612582848d331d2434c4331849e0cc2135c24904d508e61068238847f083411f4237841a08da841c3e12105488603b90e4a22f01dc88b521f80f6433a90ec1ab004944b6237912c85d71b7c38842e585ca0ec417550bb82ae07f22b1d1412176158a8d8c0392361486e0c6801b01d1486603792178cce43c2228c42b0a6211423d8c7b1075621643fd521580da0a2e12586690515484e1998192a42301b414a90e4a29b090c88982f52299453e12182f5229d483e02191a6a25b00e489690b7236148368a58678a417002c08451918b6e4642872c24b21c9466e335919aa4132144415c8931055481e199816aa363108431191b0a40b427c20451fd884647f28c4c07b21a1141e2839188886b108421a52038226021a900c077051947fe01581d5011147f628f8446a36f090c8db51fb8ca246fa057c0af0b3947e603a90d2a3ef188c3258676a3eb047c04351f38c42463a8f8d0b7231d46163c391850ced47be8c28786a3b7203c04441f183e2476a8f6d15b0105473603c91cca3d716cc28751e98cc2113e215806f089d21d64468874a3cf010c31b91430ade028a8f2c62d09de1bd23c9c88b0f25478e167862923a147863e6831ea3bf006c087432184860c828eec1f323b700fc05151d98c6e470628091c08feb226c3fa83aaa3af051c0e584eb007205aa8dfc243237d47560f9803f013d431612590c48a2b079405145118a22160c28a51d381f2009221ec42908791f7e2da821e864309ec19087cd8fbe1f321a8c35106920f2a8e8c68d0d41473e1ab8190a39b198487d51cb8c1e184401251c985da04228e3c05b0cad217e446885f0c01)) (q (ReplayFast.packedGroup 6 0x35d416682cf1856388e88584aa9c0b0844106810f216a0bb408892d69bdb456c0434d759aea16242cd84aa9ba30fdc2064d7587660f141738211041e10a4012910b18164fe42cd83bb0b1212a46f689271aea30bc36182a7191a4f846e88c1a9bdb0844107910b19e93746179894a9aeb08441078429004a249c106890d22160eec31582570f8a440443b88690d860a9c64693e1129603cc3508c89197b17e433a4c8d826a42d2605d3f90b36083c2c48211189e35d46058025049218446a790f11bda12a464687cf22024c049fa4c8d8422083432d80671919302e1d983c505ce4fe46ba8c4f04220834214842b1ba237b401a865b00ce302c6a782cb0c6244dc70287c0981735d42158ded00ce196c2148dd1006a1824108820d04de09cc65e8e23053e302c08f845b010e1dfc702c10d191b46fc13d91bd191932f66ba842b1bda10a46e8803508b2188c65e8e05102a10ca702c0670cb6084410687d310de47ec13d92cf191a0bb47028135020932f62148dd1085637b422c86731aea019c01a8c0b0556047c1a98355010e32f47198781218e493a9fcc59b041e1624108824b004a10a425553f78c464bca9fac6c31c45252e10782111296251c01253f3859a30aa9f8c11121694fbe108820d01161d940888107183508ae0cf822aa7db060c1cc81fea7d71adc87853e987461a2c0ff804b05591a8e35186a90c354f9e3ab85a321461d429f2c3f306f610349f1c7f110051a563a486950b394f86126824b06154f7e2d29356a7bb06d40db8024a7b70d7418953d9885210b425153d78b762f129eac5cb036208e29e9c4bd0ef220ea9e8c5cb036208ea9e7c5a527814f362d293c1104e17529e5c4c70b7a4f262d293c1104e175a3cdc79b10b54f1e0718224a78b08bc9e1c7b50ba94ebe2b393aea7830f7405f821aa77f16fc58753bda0523a8c22d9036a777163425484a5009a4e129dcc56926f94ede2e385690bd94ed626b855109e94ece04d81428627190c139430f86260ee418747df82fa1f7a9d1c3eb27454ec626b87f8a75f05f428653ad8b62422a9d5c0dd043d4ea63ac85eea74f1bcc1a153a580e60a129c9d39311294e8e0bd821ca74318fc137536b82ae4daa9cfc3ff07290b0e1618340a73b01dc87047fd872e105a136c63f04d91f763de87dc8fdb1d5405347e781ba430a2bec3430fce1fb43fa87fd0afa13d29cdc6430e814e6604d83a3272f1a2c156539589a617c29c9c82d09e94e463b788468d4b1aac352861aa71f15b49be534f8eb64d3a9c6c3db0de61d3a9bac3ed01b608740b68179011e026c8b39374a177066485d40cb81ae032a9c5c57126f9032e0658024a71316342545387891612a425293858c7a10f29c1d08d0ea14e06287937f8b2612a29bec75926cd4dee0c1850ea6f31fc43dc537789ba0552419c7b310654dd606d821d05ce0b840bc863f04e14dce0bd8362a6e3096c1b0536f87ca4d229b6c4d90a814dae3758362a6d31d6c9b0514d874245329b3c4d30be54d960c18362a6c7024c15653618742029a9afc069021d4d7644b88310ba14cee14d933aa6b71ab406f82e6a68b100c9a253598cd6112a118c5c5034e11048748230a6af057c10c5355877e0b8a9a9c75d269d4d460c49062a69f0e5c053534d905a13c29a5c5c70ad217ba9a4c3ff08314d0e3ae9342a68f0c943fa53438ada4d0a9a2c0ff229d4d0e2d685eea6831d748ba533f81fe0c4299ec7a303b54cee02080a2a67319ac22747a38f561e8a860c5b121814cde03c90f2a66b1e643dd481980b2119432d80891032111a999c631259127364e880f313994a2e31c878b808209ba3b2c0550232020a243c1d3258e1f0c0454377829607a4022928a859300ec96f90bf2281069612084230f021dfc880913b226e111c16482c306ee0dd40d2878b0eca121c3b5507f80e241fa998c12501154cbe0a5910aa65b196c13d532ba592047c8aa53298f0a022a993c07324ed1f2e28187caa3bf01c48ef81c2a64b00b408f915526014c8e2e5823aa64302247b9808aa4271944909531f810e1e14437918ea63b101c0538b42a63701d490b51dba3b6450291fc639009e48fa927c4ef249d4c668639317805e4bba891c07322454c563288678a62703d40d18764a54700ac23892a2a623011c137530f88f219ea986c33904a54bd632292f4a61718bc19f808326131f0c12c52eb80964baa8ffc63123fd4c1e2e5907c8dc31b841984391880e0e42982c07711094c0e025864306ba09c2980c62525914bfe92b808aa5fb495c04352fb8c9e119c01692f98c4a4bca15fc697057d495e3c29256a20f18943259107259146168c292038052015490152f7851e4312868c53321a14bd6027843ca5e74614043452d8a5e14b42ce479f8f3e0962978c78510de444a977c623086514260268508a5db0a4c94e51b78caa46da975c29d0c724ba61a98270a5cf01ec87e52e58caa218a96fc33b25bd4b8e03c90fca5c319848d052d98caa00a408992d8a5bf18bc12c52dd8c6210ca34cc4890d311e7e3cf816aa5b7195402c811b25b30bec96bc08722b609ea96ac07725394b4e3378288a5a301b405152cf88be19da966c1ed22694b2e0348131015a4722964c033059644da963c03906720962962c041053e469a961c533246d4b063218270a57f440c33d52a98076) (q (ReplayFast.packedGroup 6 0x10ac0148bf310d221bc863878527de49449908ca1038a504466e4bf3a3ee488c324864d17e638e297dd25b24ae4bea9f7c20f042209248858025009632d49288cac9997083c1088ccb19ba442c9288cd4a5f700a49909203010e071402c80572822333c6ba8c62a5e300a41659301264a1f143e4805500ae1f8c3c2831f26420bb40e294111b36318a95fd25b188e4afc9788c2b005a495c9f78087038a015c97d52f1a57e10ac1078211049218fc88580251876009c0258c1f25e24fbc65081c525f7504461152f18f021e14863886f249e47dc9118c5718a61934328869318b630bc36f915ca57f083c1088c3f257e193c02d910b187600bc9fb525b824a047c62150cf97c633fc867925b023e309a92dc0c10d7e33fc2cd85910b12165c92d92bf25e248bc8838df0a5e300a402d925d010e4bc46a952bf985630fc92ec05b25f5496e06086bf041e0844885925b1876314c61f802f23ee016c9f9525b8422083c885925d1baa37c4327925aa4bb0844107910b0c96342492dc029244621bc3c291cf810e016c68650cf97c6030435f84d1216a33fc1e283bb0622473c50b90cf27e9473e08c811f183545460a190b4a2832fec60784b317fd304e033889a97e714c4869435799fe083c108835718262f545fb910b17e62f9a609ccff182630ec33d811f005221a443791010f0a4c0499080871a7e076402d80591b52370497b8d60982733fc107820b0422442c6098c2b0c4a00b433d886910de44043c2825927de0ccc0e281cf03aa308c60f8cef809a464a609cbf30422083c88592570052083c1069321038a073c9ff4bf3a57e4c021abc35719fd2f7602d844686af495c5ee925b24ba00bc3118431101610d48a084e51a060d5c08f9321010e07145f98059041635f48e78ca497e70d5c08f808700b64c840e781c5041e08441258bf3051e304c6588051282d304e105820d18250d5e1058c1f18ae0d5c0c881c503ce022402b8c2297e7082c106811f2642021c0e281cf00b62fcc609d39d03220d5c6774bf3a18a32c25eed25b17aa2fcc5ee86490c9619343288c0f182e2fac87290e3264e0a3c1768bd917ce0454165915097bb00d4311820f041619e4896886917ba431c880843522824ccc2728c1317ce0d5c0258194a4b7188c107820b24b619e4896886910de431c8808785282a2f545ee8035266610d48a08be709ca304c025835d0329496e92d86510c9e083c10890c72202202c33d886f0f0a50545ea8bfb17d62f74999824b17ce012ca0bc42b0049505601781d926424fbaa09c69322b95046107820d0a6606eaa07c64d0cf148a62359228a81b016ca05c1d90111472e10782112395502663984b91b3d501e25c8c72a4eb49d46c554038d92030298fcd8b0966363a93acd8f096a31ca8c2c7c30105353ea018256818333fc0608d1c9943015c0e38082921b02a408a80c2818324340608be30b12166c6a7494b9a1a116468c40c1984e252c4868027023e328493a805b018220446448d9b05da0c1c6b8865b04f638143e7845b2202373412b804f1a95204602d861f08ce4c7a060c05b0846047c1678027015246144088dcd009e01346a58cbb0482095c3e087c50f921d843c88785018205640414811823e116c40851858c3e119c3279184a4eb009c90b811f059e37a4a0387cf0fc20c7c1768d9b18fa47ec93a8d64a80f187c2cd820f0b2216242cb8211218e440412b922f221637042398432a8071f243c29320a7e34fc46f084771bc94fc623084651bf9388e40780869aeb08441068307021d32864a586c30b361624254494b878a0eec6ba831105da2434108820d1942500c0138e2327e22f5402180411876252c6158629063e44dca02d1010fc14fc6167831f0fc221d488091e304ae4fc4027804317cd4fc65fb80411a7d388e2cd85891a9e303a650c3c5077635d4186831105da24340138e231296328431591370f8a1f8c18f83c507764fc418854038222041a9fdd1a519a94bce33791a09943009c2cd85910b12165c4a58c2b1aa6047c979831f0fc21f9443a878523c634fc0268ca12802020c02d93faa803083c10681c5038e4ffe0dc8cca9aeb388c6ba8cf4a7fb16fc9e253fba34248ba979c6490cde198c6a18d4b00b6187c23392f2a7e747bc0434d759aea388c690894b04ae1f143f18c4f042208340878c669aeb35d44868e231a42252c0138c2b17aa18ac89b87c1021a4fcc61793f980b246da9f9cc2b0c56009c89b910110d24fcc625866321c54fce325867708ce487c61f4d758b12166c4868d4f808612aa627c2f7022a0c7a605c1590edd1f3617a865500b20c7c3e6827a921b388c486494b9a9e4fcc627490d981624341d983c505ce166c10783bb0b1208442558429004a092c1868d9b27ea252c6a78d75189d353e16582cf1a9d4fd69fa82f705e635e29fac59b0b2216242cb8c6f05ea44126cdc211041a043a605c90d07660f14173859b041e0eec2c48211041a366c6198d9f1a720b442558429004a092c1868d5b12960bec0878c72921b0ecc1e282e70b36083c2c48211041a302c6cd8c331c4634e416884ab085200941258611121a356c87882571b161f0432d8067021a09ec176810f01e631ca711c59b041e16241088e229c6735841798c789aeb30bc60d8c2b05e60b344a54c0b9816166c10785890422) (ReplayFast.packedGroup 6 0x50546e04c9d98960b2c6a54c3b98860b2c7b44bd997b230ea635cd111a1a303e2598d20928f058464e49299a62101c681419b8336300c0cd89292636343240ac59b0b2216242cb8c3f059648ba0cdc929199634440638cff0182303c0cd93f50d76251c01982cb12aa4c043e287c90f22205463592511c6531ae4868c7d0086301a4aacc8905e635c24a3cd3505e631aa0cdccff181e0eec1e2830b12520ecc66582e1033618444a382cb21e2350a0cdc929018e083c108819b12aa0092615c20f042210a40218024981f24a40638c3f12aa301e8e590f092ab166c2c48043094924a64948d11096a319a494c92907660f1466582e11a22031c67f80c10b3616246038c0323da12941078211008600946078955059633d2607c3b30782117c22e93851a96385427f8501059638ac65d8367067e2532601c3c50776300a603c43f185e30ac6038c4b0d76303a603c65b00ce0844106845f2426219c08691bd04f52fee939922297b30b2c69f49298b36162421484a48fcb166c2c484a4833710ac68640c7878a0eec108820d1b364fcc0638de10fca38240cd830d021e12e4640419b9b36031c5ff93f31bc2016c5fd8cff24b6310c0cd8c07078a083c1d98211049645441708f69059624a414b8daf1c22439401284291b8a116c5ec50e580b6466c026845b1b8938466d78cb5226238368c2930c92533da41658de10496083c2c88597042224a40128e0d222e43942a48cdd1c22148c5944e0d9ed20b2c6f0805b07660f046d7919b27e21cb4706836124ef0cec590519b8596021c99587810c6244046e2930d2335454667f8d9b03364fcc60386630fca0f141dd8293051245441884c0fa5e230fa5fdc20f042222ac8858bea91531e3c06140c7818e4fcc5fd87e50966303a3f2ccff0182066c6cd93f30d76301a063c0c119fe066c6cd93f3180e166c10785910b12165c108925b1152118423693f1187e37048ec910b196248bc16580c70fca1aec6f847e584220834627831f237a31f2063c0290fc21f943c791010f0a030c06382530006057c04148a999fe366c0cd93f3180e22a493b8c3ea5e312cc629527781822ace25992fa915333fc0cd8d9b27e6301c060802927fe4fbc4548dc10d765052454d2f127fe10a41d983c504a20b8467f8d9b24b6083c1088ab3004a050c4544ab387660f1412882e119fe00a46cd925b27e6082c026843b141a2acc5bb813d24ee32c40b0816901161f0c12952778052016c259932b010e17dc3c0910104a638140b48ca524ee33029ffccff1b36066c9f98c070182166c2c885890b2e505c91784b327fd505e6cd8ccaa82b12cc6ea52f199fe0b2c6cd80c103364fcc60392f10966332c9ffc6bb1aa54bc6165859b041e162410892f11a85301e2cd820f0b1208446258c0705965052603cc4b180e38046f4925b0b36083c2c4821127fe50569788d4aa7ff016c23080290422083425980872656389c3c085f70f1e24346448e05021e0c1c6b853f3833643f468c53ef88da433e8679332a7b736a40ec8dc8a5f71aec62952bf810e456c8db51ed8d7603028cdc04d196944c665a81d31b5d43b602c91ed236d4346704846d1ba9433e85f92dc9d8f04e44fc4d9b8336500c68c41f5841e082c025835303ea063260bcd791aca12e46374c03861a366a5f5c029005e30ea5f3cd0908b634325ecc63126552f5689880c292db25b4232845b1b9125b66e084711bc922ae016802918550d5e02593da833703044b686bf12da0d5c67f820f04222fdc885819b17aa2f9c5ff82cb00664c0422f87c517f61e4498d890d17b1066e1d983c50422083c1ab8bf722160b844b68cff041a11ec23c846724b637f46218ec71ed2378412082cb26024c6c8f987c10f9204f464085330f0a22ac4f480a900aa33740cd876492db0d5c107821112da2fac8858bf797ee11cc23c8dc497ef2ffc2358bf697d725b41ab8cff042208345f58bd5181e2f9c5ff82cb2602048c3e287e3189e0c7c5ec82ed028604125f5c20f042211ec239847908ce496c6e28dfd18863b1c7048f691bc210a416593010f8a1f243f18785063e0bd46b4824b21a2009466e804d17bf328465a496d86ae33fc060896d17d611cc2338bdf092e30ea5efcbdf1a42351c24b8d3f18f20b2c9809405189d2f7e2cd85910b12165c9178bdf1be12fae4b68cff17aa303c5f38bdf8c961894947930092db0d5c1078211221625b45fb845908de2fec601842b233611348788c1717be19bc1bc8bea92db0844107910b049233fc1e283bb08f611cc2338dc9187637546e08029023e10ac012804b195a351c1888c790152015417b844d19aa32840a3896f12da1d9a6a3c3c507760844106810f21da46825f9c05500ae321487d8c6286af33fc5f183570182084410690cf24b64afc0148bf31996351c327805b24ba3da425984b51aa631ac702810f060e34d26a3c59b0b2216242cb922f264a441c02c80551be2359493b8c7c9997166c107858904224bc25f9cbe3018233fc1ab90cf257e166c107858904222fcc6658d4725e3442c2524ccba64a441c02c80551c3635b46ba8c8497e7030467f835717c6433c95f925b25e233d486780c119fe2f8c1ab92bf25f6496c978842b041e0844124910b004a012c5f98dd5195a444c014886910de431c3c2932119420714a088cca97e7)))) (q (q (ReplayFast.packedGroup 6 0xc345ec8d8b1b3e12e45fb8c72983700bc2508d8697ef083498f813302152f665ec80f51a42016468e889b0c4612742508ccb1b892f6607a8d1d1aca35e424e84b31ad103d668e80c1018e014c07a8c1b00e62fdc5ec8c23185e35946bc80290966021c6b4878510de125c64a4c238182306c0398bf71a3a03d45ec8c2700e2312c0148c33187e308c62d8c5318260dbc3108c370e32315a625c6510182014c0638d1d010e1dfc3c2810d10de489462582f5263e125c9118d869897030402980c7010e1e041e283bb00e60c3403f8d1d041a042c0a1849726323752613c0c100a6031c6cb8c4b1ae2389c01492be97b3309c5ec8de8984f119c6134bf79a3a030460d807100e603d402980c70d7e32ec6728c91193a0bb45fb80c70182014c07a8c1b00e601c46488d5b189630bc62d864f244a1b7c0868c5710ce494a6adc0c100a6031c01480870efe04340608c1b00e6014c68c922519f13396060801700321a8c68e4cbb8cca32ec6b28df719b132ee62d8029197635c467283791c5932ee23392fc98b7308c617837918b5327660d8d1d0d7e01fc1069150992337a461f8de1005211e497e4c1b81ea306c6f48c7d187e347461392572405322684489ff04fa285a613c4791bc211cc24b8dc09837309c68e8c890052306c25c84b518a61afc6214c898182119c02980c725f9218e32d8862984f3224a018d1c97ef119c5eccbd908c238025ecc46708b6125c6e64a03a812362a0fac6bf1a3903d606380c100fe347403d807501ea0a9c0fa813d140626320fac07f018201ec07a82a7077601d41e2830b00a6347435f849703ea35c469a8d5b185e2f646b041f58182014c0fa8d9f1c4e354c6298dd517b311cc99241f5915645840608053018e07d43e98785010e2fdc17d8b1f184e2f642398c9c984f365c2398d8683eb19548db827b05f631ca07ac0c100ea01ec03c8053018e01fc68e8ec7055603d435f849703ea367c6c38d5b18e6365c619847325b107d60fa8c2719223224637924918f1309e613877f0f0a04344378c9510ca4b947134c959ae235e48fb8d6083eb347424b8beb17ee325423991311ac233540fa8865195a1f4c3c28ca0992b2fdc5f58c4b19ca35c44aa8dcd015211c465d4bf7991211cc63c40f580fe030403d8ec705560eec03a83c5061601e40298009018e04f46d18c9501ea322423c8c8081eb01fc68e8da708f22fdc23d8cdd188635a49c28dfd005202a4179850101ea32d43bf8ca09b4f312c6728d7112aa380401480a908ee32ee07a8e150efe07d46508cba992b01d403c807b00a632546258ce5191235c44aa92d2992b01ec03a8c9527ea285a64bcc8119ba310c6b48c27005202a41799294992b005c68e86930c7e0064333861b00ea01e403d80531b4e31bc6318c1b0ca200a4043878510de0de433b8c970c421b7c64a4da780f6309c3bf810d23f633e2613d203184d368e060807500f601e400b8d1d1ab631cc6cb8c3319a2363c328802908f24b6c9018d9f0f021e143498667218e21bc92883791b0e369c43092531b453b1e0608075018e01fc7638d97282e04f4a0a898ca82f30cc060807518e601ec6ad805300fe3474a0b92d9282a367aa0bc473092e361a763c0c1077601d41e2807b0616031c03f941527ea3b1aa0ac0c100ea347435f813d140550166b482f31901500e25c84b51c4e1afc70053ff8d7e363a9fbc04727ed2ffe8728bfea7ef18fc16f826e9c23352c70884b91c114fce85a93ef826203026fbc3791bed4bee004803d01814be60348d8f1c2231ca3cfc62f067e1e7a978c73906c54b4e014920301524a5607a877ea2ab04dc01e80a08f27083c108824b00f600922fed155226d068e1a9850e81eb090c3c9810d04f603d42fe81a30ec149ce23c865125f1496e25a8d0ca3db01cc08751e197ee4fdc6e251bd9b1e38248db8d68a33716ac1f08750a30b41dc20651518286042a898c47308f6372288acb3101e62b62872ce111a95433e03d92d2a0e320042044e338fae2012708c4b71b3712d46f84d4b8b3616442c48597190244142598c7c99eb31bc6bc84b71ad132362ab819f19c1280e35e80c707660eec6468a031a6210643ab89fc991b1af42c885890be1263610689e70b360f142c883bb0b12165c18889f901e631cc640910527ea12cc03d8c7c92af4c04a02831e92970bcc58f48bd85ea47848db4007800e05aa0cdc1cf0a3e2062063c0c119fe309c08a811f18ce01a45f140c181821ab406080c70336125c4a58cff041e0eec1088c8d049218fc020829f04e6009421588bd20e238ac4c6831b12ad22f62158497041e08442688e2b11793236060819b092e342467f80c70336309c01a8cf505964ccc3e28791121a32326a3c03b219d32366468c669a87351c6a1845908de37926a3cdc11b9a118c6e44d439c2237a24a5cd9b0336031c67f83c50766252c12482e1124e2f646a182cb191a092c61783bb27c2306c179892a9a87184412490f11a8624d24a5c3b3078a031c719804105c2366c6a58cff21ca309c68482cb26021f143f18b251296485c6a38d21189e319a872c04119e938ce108820f1c6600926a1c4591a8538ce2158d4b126e38ae4a58d089c23115c70a4d9b9a32352ea01819a9a07116488a4c2ba52a4c023f2c45f08d637020cdc0c70336092c61587e49997) (ReplayFast.packedGroup 6 0x924607802f010e1e048638e050bee10ca5f9c42b03ea1e4c5f9805900aa31ba5f9c42b03ea1e4c67f8211041e305c012824917b203d468e84a10d762fca60bcbd901ea3474250842b03ea1e4c67f805300f201d462586bb27ea2fcc9fb829d182e00bc04387810efe431c0868433237a17dc13d8c6f096e35e260bccd51ac20dbc6d44bf398962fcc60b8dc5237a00bc6f64bf39aa62fcc6ea4c17981e46dc3e98785010e12dc0178c78981f34d46b08bf3805a388c96e4bd983ea33fc55980c1018e2f6402980191bc21e4c03c8075192d2f660608019018e33fc0fa8d1d01ea01fc1e283bb17b21e4c03a830b027a285c35d93f497b3030402980c7156633fc07a8d1d187e00a4043877f021a1aec0298df1236e359403990e4956703d468e8bd900522fac5f98ab318852fce68e8c2717b12fae24b849d17d52f6668e8c17093a2fcc60b843f19fe07d407a8bd91c223474611824b041e0844106807322d600940888429181e016c0438781218e371496e8f6898470a4c9fb4bd980b60f141dd820d061a2f640858111010e1dfc0868c2297b310fc6a590e517b235a2625c125189531ae00c9162986702a49894c1780b6031c043877f021a030467f80f500fe347435d8c37186610fc06380c1041a04f460b8c891a9530de68e86c901e9305e21f8c1727ea4cb2619c073184734848db8cf897f710cc85f913697ef272c0e991a90f9107d668e80f503ea2fcc3648c6a97e703d435d8d1c97b3016413a8119010e1dfc08691b71b3646f24eec9dd08b611b46f049dd9b8211846e24659a36e09ec32c8e38890f18c424349cb8c624b1a432c86513a605844ee486582d2058c4e541f5801243f407acd1d01ea07d468c847908e630da0facd1901ea34745fd81f5005e30da0fac0f517f607d461b8d1c83eb2fec5ec80f51a3a2fcc0fa805300ea12746c788651ad107d65f98bfb1a3a2fdc35f8d6900b2308c32881f51c0a219664081191bda2192611d3ff1a392fde5f9862308622fec07a8bf71b1e127468e4bf798464fd45fb80551866317e08c808698671dfc3c2810d10de489464a4bf798de2fdc02c889a984701fc07590b517ee0444099864b1ad201648f04bf397f62f6421580f500f61e4c0228c33022233fc08c8bf3216a317a5f9cc57022210ac3c980470cde01ec311811917ee308c325886910de489c880878509d631cc04490b517e5315e03d9216989704646404c3381ea2f642158793008e01143118bfb1a3a326c6198cb523ee1afc6604c3397b203d45fd8d1d197610ac3c98045008e188c64d866f00f6021c045805503aa2fcc6ba8c23a3ee2fde2cd85910b12165c8828bf71c112fee5ec80f517f6308c0048049008a011c6198c4b18ae35d464886230cf6326e004820d10d221bc86391010f0a10d4043808b00ae071463991a5193531ce63994009923083469f8cad0c4a3754325867710de1e140458ca1038a4fea62bc0090092312c0238045085634746488d3f195a31e43128055010e1e043c2910110de096433b833f0c9a192c6ec8ddd18ae3752648c009189644cc10688170f0e021c045805500ae07148d28c6298e7058c12c4c578d261b7c31d915c989708340888125023645ac6394c33984600246198111024a046c86e4c3381ea308c022800917f62f6461980870116016402b81c5194a333ca0881d51ad930ce07a8c23008e0114024800f17f62f643c2886f1866312c02c927298971e144378781218e10ac68e8d61192a32943498667249e488c6be864d0c76360436f861a986734fc69a86232629308e5fd8bd9085603d468e820f04221e4c2508c4b1866324404387810efe431c0868c57226634fc6b0824910ca009403a8c229923083c108805300b200941248d34986703d45fd8c4b17b210ac3c98c911865312e68e820b0422044409280e9189642fc62b4c919a3a12843c08785218e21bc89992131ac130ce0438c1b80b233e25fdcbd9085603d403f8d1d004e00bc016802b0f26128469f8cad0c7e4fdc16f827306a60aaa5ecc0f51a3a2f645fd8c1b184f00bc2508d08983734741058211183632446138111093a03a464e82c105be205c6198f68984f324468e8c2700b6021c65dc781218e32769778c36992304946488781239d32468638c9122663422648c4a11a39306e68e80090092011402380d91836431c9778dc1186e34fc62dc12524b9306e60d820f041a1e0440d8087011204640e28d0d0c9e111c28b90b50376317c0e38c6298370844106805b00b201546b28c7d060e04125fdcd1d1b16016c5fd8c1b010e1e048638c57893a12846c791331b0d312e68e82c105be215c69c4bfb9a3a306c0888d1d041608445fd849d01d212846c782c105be361c8998d39102e30ce3b9885697f701246c3864f1a3a12745fd8d8e97b303d468e8bd91866367c24e931e986734740928c33093a3822619cd1d186e00bc8fb8c2f90d2431c9774c279a3a12746f04bd981ea083c1068bd91866309c6f88c2f23ee21bc3c280870116014c02b81c503723362617cc2f1a39309e68e805b010e1e043c290c710de312c9778c269897347425991f7186f12742508dc49867092c68e820f0422009c0178c27185e12e46118073004a10a424e84b31b8930be2508dc0984f12846ea4c23894231e25fbc13321692f6607a83c50776)) (q (ReplayFast.packedGroup 6 0x13c40e4c17853e4a2a607c04f2315301e20093d09807418c11180ad21b52ffe1f085ab0f5641e410c936b21052fee2d3816107c208625f9c4a3094e164c05b851302ae08525f7c5af099a17aa5f5c3d1063610225efc5a927812f66380850e9567036c9d14a3184fe1adc8594a1981ba1f7a50bc5bb0b4a175250acc49188e1672294c5290459280e1179335025927761f58220800f02a4018800693a3170c0cf822c931b15542ec496da14a10524b4c5c90ebe17c24b3c5810b162596380937a92ab0efc1d7825b05c524a61f4935506c122be1f4839b04b64d549b848ad8b56086a1c2c707070922ae039828c902b16dc11147e580da027a24fc36b05f90b7e02382df04e51246248849f0b391e5631d9412870700bc31190870c9e188c8c7802f10d2219c863913b086a15445ee438187060e9c1c047938b82135c9e985268cb300b431290868b3701649124597a18e44048ff459180da0a648f3428989a24902108c06b029607940df41f5867e096207ad20d04f5031e03881c2818303d45f180c7018201a49f740c183ea347410880c100de0a2468e81f50422030403785911bca32146e48497096a37f22c8cd1d03ea031c10880c100da0244035806f0b22125c19045918b22165c0fa854107760f14185859b1bc21e5466e851f1665166e68e845d08ea31f46f486bb096e37c2060d2fb0182472c24e84a121e2166c6f28de108d237022cdc59b1b9211746e2459b88ae11546fe43219a120a2668a84571a19084606392fb03ea347410782110512030424e8c671a220c84012842b24b50c8667f8c670776092c9f0896905e633e2144c3c50b220eec2cb820d00de01b40358091011e0c2c2a08b3124961e4c66840c783ea34741e285910776165c19080c1018e01bc036806900d60c2c2a082890b361f946cb8d8b19a2364c32c851f14611f960fa83210182031c1dd806d078a01a4185859b051201bc2c8859700d6150468e820d12aa19643c989ff01264a623c9cccf05e6318a32ccd43092e1e5422f84751bc9166e03785910b2e01ac2a0820d142e27e450c89eb012632344e842898642030403785910b2e07d40358541077601b41e280690616031c68e86bb05124fd42cd829f13f10a2603782888b3703040378069077601b41e2830b018e4fd42cd8a171432110440a43219a3a4bec19043c18c6200ec45541f58cb207d403792fb180d0ece04f80a103ee0a920fac0f517c607d41d98d0d1a2212d49f98c66876707d497d89291a3a0f141d983bb07820834036806906161e4c4568d651bc231f48fd82f3023a1f444b287e30fca0c7c31e91af2286128416088150a0209bc139829b06c522b60348c67125207d43c983bb00da0f14034830b00d6014c97d8d1d041608441068967222a259404880c7023a128407488af1b8a0b047b486231159259e2118d1d08b2117c6e28d6919ba18f48a184a1048647ec2808c430f9e48e465a4965a22a0244497d089142d1e4e034927483eb07d468e83c50776125c24e8793018201b4034830b12ca24bc67f496580d2319a497c06d1c5633e495982f30122285a494c1f51a3122be105821105be03a2456c03b17f522ae927833f25491e56a028d8e8cb303d45f1459b818e0f141d98a0713f20a7c1704589807618c489b42899b16367c034940683eb19fc68e86bb0d8e1b2407a81f5018216241448321007a45022c4cc031406300c1e283bb061a030410783b3042245049fa803d08321624150892912ca259c0124589841e0844495892f00490a268a080c1078a0eec098829906220a220facd1d0d761b2436380f5001207d4190858900da01cc5ff45898b124be45f74589878a0eec186914100d24fd41d983bb0122106439c8929165d0c8610582110d5a03a20facd1d0b361b2407a858917c6129400b80190782165c8d788ab0d4503d668e83c10b2e03d40fa8ab306421e5432c824b0cc61b244ee8429270a1a8c27f88ab8e421ba232ccd1d01ea1aec68e8ab3064219643cac96d092e4fc232ccd1d15660c8432c83c507760c3467f80f500fe30dc4ee84a123b2030406380530f2a04f403888ad0fa61e1445580290056307a456d1b7237a11846b248ab915611846588ca119b122ae5ef8cdc8f2b083408590e51a9612e46f04793893a031a32ccdf108b611846ea84971c110c865598cff03ea03d403f8d1d078a16441dd8597085619843c98bd90182031c029807900ea0c2c35d8a15027a26342258cf50642150c32c8e0908ee386a32cc7230cb212dc66e836f1b5d1966631836f18e90c869fa8cf5115a22bc10689eb0a6219643e787d10fa61e543c28beb064222f414e88ab1876020c25b819d18c52fae2cd85910b12165c629910519d600a461943219a3a195419086c71251285621581f50f262f640608d1d01ea01e45598497142a358466784711ada1c8439c8d8106e6357250ac0f519fe2acc21581f50f262f6406380c100f201d468e83bb078a0c2c35d849717d619849fa85910b2e28545f987230a86112a5f9cbf308e237549ed90ec97e733841b78db2942b031c03f83b307761ccc39c8415027224a450a4bd981ea4b8468e80f50d762acc68e84a1186e4344688846d096e31e2559cd1d01ea1b245598d0d17b207d468e842b0f26128460b8bf3216a044460d8d0908561e4c108820f004a) (q (ReplayFast.packedGroup 6 0x190c1b1530b8ca219d266accc1014e35b466a8bc6a5f701e40df518b8e0e1cf26b6cd6d23162e3a294c5c30aa214a297cc18920f54bbe1b0863f1b1d4b963dc87a503b54b7615282ad00da438a8c5c319062e2dca7ffc8050f32462a13cc17f1ffd09de13c827727210b4e15882d2a0f7159483d52db8b9608fa96cd08d081d4b562d984a2a0df100483747678ece02226f2cde519954b4e34586d6893f1edc3dd87890fb6127a967c4010729049e05f8126a58f0db43fa52bf966a0c5c59552b3a13e1032095c0f1025504be3cb812e8f471e8c0f152998b524a62954c87710d54a962d483d32533058410c529580d201b41854d3f9a7e2d22945c0110046063a20bc401082d49d62c680cf0169492692487b8998333049a78bc6a4e70f84847525b8cfe1d0a928c4df0e1a1be46cb452989ae14a2927cf7d06e23e6a925c4591d3138b61f08e2c9db7067476d52498f4a078291cc23b00e241f2912c09d244a00fc10e52278b1608ea912c03d01391a06340861aa44700f404f521da34a01ac04e4127915a1e5c093521387c24cf4847434b86960f2a906c15703fd480e03581bea3ff100420951e78622485418551e180da2212766cecd1d06044c77e51cf855a0a948e5c06d051946fe01f8364a37b15740f14c9d8d5632728b1d13322c546a60ce837ea323066411d4d1d8b6a34721c0c1a10701462e078914b898a04b2660ccc1229545fe1f9838d0819458e0528e68a2c306dc11c51518b664e028a7c38d14b9452e66a914187362d7266ac0ab19a944ce5458081179944c61ea874ea22b029473d5105903a0d92872c70103060d9286ec0b721a3096c17250b58dfe098c1b250a58e0222ba850c6ad05c93ffe130836481570e740554ffb80d201c40fd40aba51202aa798c7ff1d9341d469a4e0187ee34d2055cf3101562d7476483f31c021ea483a8d3516393b262018ad31c022e042d587af06361a2c3cc80bf179a131482e812f01d601fc89482ab17a6439c2208ffb1ffe3b2423984991fe9426e97a90918b06164c25550878f560c6c84350898d161b3a843c801081d093e1278d8a9e6302ac15a83e916ba096c763c6ad05c538e685888ac9c5b41e43d585ab115a1d4405b869b257138ae2c0938899831ab46604e278b3e422a711c74905720f2a3a6c3e904ce1bfc1b040ab8e9a2e8494480aa86eb081c83a87d906ea1fd2055cb81138e270c0558ad29c2b1abc3684e019702332c569474d8e9a2e8418c87552332096c700868b055a1d0c0f68f7f1f160dcc798474d97420f5418c8841100241e470a817b0e99386e0d7921c9c2b0f5418c884110021eac70a8157211e2b4a70ac3191082200483c83d50e9b1d345ae4e1180d202823a6c3e904b61d32704c0e70439381685087ba92ab06ac9bb474d86be0d944aa86eb0d361d32700c68b04b637f49b1828c9bfb1a2c12d82a49bef159c26c919c9be302dc8884da38b561d423ebc3fd045d1a7e83c87508963083c1959090865316ac1f08de504310c9e0818da286033fac7ad836f20390b560c293c6815703c41fc82b1062e0f7c10285ab017e417466587a90f5e1f643fa87990fae0bf418083270652049c16a82d30caa09dc35884b10d3e00b405593909bdb03b41fe8cf49bd3042c7714de5a162420a6f0d07d015a352a6eec173030a00926ecc5c5224d375684f840e9b9b41dc2074dc9903a14426e2c3eb22fd37060cc81fe9b674f7411d4daf90821ffc6d4d07522492a1e05b88ac878b0efc1d883c50579293654381a71499369e1df83b106c1368e08080249b3f05bc0124d9b8476426c0df4d97865a1ba26c9c02b03a6421a6c7c36106c6012c137495d92b6257430d47a78f4e201a6c5c32b0049361e37f873c9b030fa484890a9065a186a1bac2fd06ea08a26bec3df0b56332c85887509af309f4081830e9aeb05cc0124d71861a35a418842bda1520af41e54a0381de280a6b6c31906362d8a6b4c0731109359684f84109ac3048475d4d5d865a0f2a174c2e906cd356e15c861a9aa7099c1724d4fa30a449a6a5c23b20fa01c40844d43a0ee102269fc319166934e603682849a6b03bc2e2822e9a4309941724d1d8312089268cc3191081300e2da8c029a2b0ae434c4cff87e6428a67cc77d081933d62e1822e99d70fb407382e699cb1ffc2044ce187e6103242cc3eb10b133760d385c3045933660c1851099ab2a2c668c38d1efd333e13182ac999716ac9e04cc186320c6c5ae8ba11702096c15a906c99770fcc20742e9877e0ba265ac38d081132c63018710995b325c3674ca58cca1c42650c3eb20c532761f4826719370ad41714c978d6a1adc30d423187f608c2559cab326e9325601b930a92db0ffc4b6438388b20e0a648c651112532361ea93e699130164a054c8588ca5032640c0331a9d31f631892a898f3193c9674c7585264b52639c46b229531be005919083eb18bc0fa4c6789b24eba115c5c30455318e0158ca098a70fac9b94c4b87b24d5a624c029264112b623d84ac988f00dc9864c4380664b72104c05f237d02ae10480aa8ed708243b549678ade259a456c3e1115930fe0379154987700ec96e4c3780ce4cb2619c5a72719309e01c924e9847079c9ce48598b6a4d42032c06510b1307e200914e9097082c425423d841a08f260dc3e704410b7e31f82de903b) (ReplayFast.packedGroup 6 0x5296215866b2892434aa51c55f0ab2275a95bc4e1256d2ac6a518ab106322abaa51c31b062e2adaa50c66f0d453b4e16682cb1da518d631a863906c1527e31b843ca93b20e43a7549b9426287418a8a2ca933156c5ab4b8d9cd22e32a4bc72b06cd52561f5824f06c60d841248ddca92716dc251549187e6447a151c2490545523e06c8024a4ab0cac92a4b2f87fa2cba95bc32b256d52361df83b126e1522e40e8512a2df4dec08c811d1ce11bee37d916e92572074286835d0a15249e4958315124d367e0228d9e8547092c1515489a06a411c2338ea0a90b00fc6cf80a2a78700fc1b34ebf870e103271ec119022a38f208bd3c3022e521475f5487834e42a2a42c1131ce1045e08b811b1c79520e0378041014151e63da822ca7873bac75981211c854dee771937b1f0942a62df93c3045940260fd8353040139a67348ebf023e39c2734c123024a38f26b0c3bf07620d9a5c6cf851ac239a256ac31b15a927f618b8b8c93f327e44fe4feda0ea449a6c5d0a91b160f2a591c119023a3a824fecb2f13fa2c8a17bc2f705e63fb24fcd47913f10bee17d9008a5b30f5496c9130902b037440a49eb93d62b8418c89e893d70c5418d89eaa90316fc1fb947f8bae1ed4117547d8052047c408547ba30a08ba9fec3fd27f951ce08f90ec93fb0c5c4fe53c58b7e0fdc9e249f9a8e627e2a3cc31b06322c7aa3bc55b145d51d618a8ff2a4f7157c04084c908fd14962dd85248027004c93d5473862a27daa38d3db28df454c66e546d802a00240ca538d8dee4e32a35c09b028151a61fb8b1ca32f20741369197094d50de2b790d90405368e1f087ab20f222b46d180b7286d519e1929440a3530fec8d450bfa17e272a633c5b518cd2fde0178bf68f8702243e19136963318fc1394105981e09cc31f84a2818f04140634a4d96322932a32cb3f07122d2285ac39b216905e607081790439518e75d8e6902263b8aa30c1eb0475002e0058009020d041600d80150209517e0a786e58dca0cc2a2ec32506ff0fec1bf545b850a34e403b81f8a8b308141038a9aa8a3052c11b508d8b6e05e4a28440b87aa0e24619908d08154d963809364a8af06cc03482009b67172c6d94e0987da3822a01c19d280551562e591b4a5cb4b94116541d864a5072a29c04b05c10d060ab825106815146071821ea89f0e245c2544d87aa1d42a24c70d2891512e386870f0d49512638786a2a88f0bbc1bd54458aca1c12371c66b0dc5510e41a8526a3531ee43f891a8a8830ac41eb8788a4db0f9c9364ceb8d5a33aa8d4c325071646a2a1fc3db0ea54f8e301863f25b90d0e1c5834286fb0c941f98ce127c60df29f3c3891a85423e9f3908e8d031a1c340543d874650ee34582aaa83b0f64a0e93daa873006c00a8108a86f1a6c172534787f24d1aa1ad0b9189550ce625943187f20c943d8542f87b2057c9bc8c4aa74f0f649ed90b9274d50b637384e1066150ae3aa936e89c7138c37454298e3a50a29f2c32527c90bae3a182eb0e8950a639486e8a84f509c09181251c81509e76a811f1d494f961c493e4816302c41735405a11e420c0ab9404a84b4f6c8588c32a8470e3c9598c4a84bb097404c82aca5534aa43504cf9a7de33e2a10c24904960a92a0fc25f0e0950760b49390a837097407282e4a8330f948b95417880250561f28418a457108c9155411833e077aa06c56f03fd502e16387f49d6f05a475b4313854a0c4c15554098cc2186a915c067245630daa03c75522e95016375907aa8070fec3f7907506f608a413a80eb0615335666a87aca437011490d53ef87c24fba15fc305057d0c4e0208312a80301fc09453ff85c6011e02393fb8c7209c29fac6f722dd4fce0af9212a7e31c1c3a153ef8f5641e4847833d21054e9e0b493a69ad3198c6b453e7867e420a9f0c6fd0e894f6e1ec85a902d208629e9c80119c142be1f085ab0f5641e48574cdd87f63372857c8ad215e1d429e3c65f0e214ebe3d58218a537013c94d53798f5a1fac1a0437f834e170c1bf937904594e760348108a72342e41a148919122420a9c6c6fd0c354b0617382e3008e4b02444c88918d54e2621784290a154e062c6907ca6f7046c73453778012063a9bad12b264148961b1804b06c145ae188830d00e645aa8a0c01f002203a2668c43b03164352055d14101553306201922494df16cc25585930a2502ae5378cc119a229bc0555225a44a4dce081806b046d4dc6990804106bd4dae84f8bea99a32e045458bc7063633428a7d14f169129be53783e322c902ae0558bc6a6c7162c11f535785760344918535587e610229a8c81d094d2c660d0819d163109a61348364a67b0934125830ca65b0fac68e818926214c861af930d04dd4c7e13f830ea6330a2c03b830aa6270fec69a52bf8b6641ea6aec7471ab9458e022804706c90a2e188828b061529be6609313263229bc95f839b22c544262d99108a2c704448b142bf81620afa98cca6f01560e645a45313872e29ba95fd2bf072635b216ac5b707d60b52899c4e10b393ffe1e8840e9aeb1ee466ac7a503bd212e42c83eb041616dc944884b18de35d46504a6f94de33543aa9319062e4c4c5e380ab10822f348998ffea5f31c042da92f8a6234c34988835ea63333045c04a6f998233543ad8d6d171e02ac6688a6ea6271d6c66a530d86be))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c7679473208521e63b9836510f210fc22981ff14a64074a7084771d620cec73e487990f221ec81e8461209921ee2328477207121e67548ea508ba3a7a3b9c7731d52075c72a477383b2074c79646d99cfa3f842328fde86030a24004865f0e421c6c18090f10a733b7c81c902508d240f2180c289060200f4364804105ca1c54391803f06ca1c84288800929da1c6c29a89fb0a721b6419c833b1e5d1b6659e8b21059a40ca29cd00b2002115c7fc45358cbe43c2180c65f05120024390871b127a1dcc878853485131a1432f871b0e420a24180871529da1b643b98535218a114c29c8fe506de3d4a29cc4711eb914d6812847120790c0638d87210cbe1c5434294ed05121b64180903d25ce114c7ae43018d0a1c6c390865f0e2a53b414486d90ee611dc0ec8301092e128435d9039200e509c76a905125ce00a48768fea86031a1421e85b30e461c6c18084990d861344246853520024104767904300520b3c08f90ed1fce48844fb89cf05ca50349fd45358d0a197c9ac90fd0e1a14d429c8888860340e422992e706011dce38d8e9f25ce1c6c73f94ed08a60dbc73246d9927a10a421e84e51e0a11742328eb11d4a126424b86c31c823ab47428eaf059e189c34686a110f221ec43e8773259239f412493fb04de0ccc1f486f505ce1b646ad4f05927a3aa4230805b209a126424b86c309a23b5c82a900b20ae0b3c08f89f7117a12e41728fef1e0a3d5603992ec927b24f4754845b205d24f622b84651d2d0a26390871b051224f47e58f0188ae3e9a76fcedf205e11548264edf887e1174a7549fb9fba3f824b3c0dd094d24f632f871b089e3ed2144c68529da1c8c38d843d0b660a244b389fb09a23b7c49e806f29e6529400e80a729ed3b7e26885b30cbe1c6c35684a90da60b942448ff0927b1c6c38a90450d0a197c4fd84d1087a10a4a768c17127a0cec3178ecf006616cc27292df0f8e21f437a86d91dbe4394051801718d61a8c24484a89dbf24c459086a305a241024fdc71b252649049468fe700d63d541b794ec92cf0a24342843d0e421c6c24c89fb127a305c9fd80df1dbe4a4c0528e111e0240e44b3811d17de48ca4fdc28929da1c6c4fd80df252649049468fe700d60dbc7aa49fb85121264342843d29da1c54390871b29f24a4c05290452072532c19d84c513f553e6a7687230e3603340538fb529ef1a1421e85b308521c54390806f246a028c83d90d929963bde499838912613b7e8f49000927b47a47ef42898e360a2449e845d09323f0249ec7210e363f2a144c71b0e42197c76f8ed71dee0a2480591e11fde019c49e86bb0d5a415c60b88bd05963f8249ec71b0e424134342843d0b6610a4254858d09122fbc342865f12793fc69fd92b90d7124f6261844116b224f4386861a8513125c14486c3201641547f79057059e019c45e4ef782223844782811520153b7e22e8ef71dbd3d7e4fc8f8c9def1c6c035928d09a23f0276fc7230cbe1c6c76f91e106013b7ea76871b05121b0c2688e111dee0dbc7af84b91dbd3bde7f884b91ded53d6034809ea9e71a1432f84a926b243f4244870d18d547d601491f4a9e300b404354ef80b2021a441c65b110553b638d87231f35404e8098457201d53ae8158457207153a61668254a9cf49cc5614dd59baa4182a72c54d142d538e3bd9060a9c340f422990c51ebb3d741b78feea9bf055c288505b8b26161428545eb8b1617aa819d03320b5414e2d9850aa03b3da4829833b2039158e2748562a9bb27dc0408a50a6ef00549bb5033a0aa13a48194217842e536e41385d29fbb3f7c22b8fdca9b348242e94db3880236caa6bc19d07f642a2a6ac5b104490ba61f4825b05d120e62d585d11072420a8bbc57122ed534e939915304595346625915313a14fa6330844aa72730cc3799392a7bf0f6410c4dfd873637f2642c02d190931be1058c6e99eb0fec67a4279873209e220bc3e7082d25560b8895483eb00dc0fa527d87b24f7a271c32f09c5069603381a4976f01c493e4a7b81324fa21b3c3eb1bba093c1b34a7994f62edc2ad8a7894f7157c2ac8a7aa98f0f4ca635499a93229642ac8a56a94310ac12594a09d273a4c2358ea69fc714241af42fb85ee0bec7f154cf87be1d3aa66c3dd0435532e0c187011b92439234fc3d50d3d53262b590d2a1cb0e7487249ad8aa615644d654c7a566086a95bc16f256d53162df85bb1635530e28092d4a94716fc4fa546387ee274289fc7ab115a02dc1f482e7077e2ffa839cbff115a0efc839502187ee44fa3ebc0ed0fad3b3642885d69d6719bc30d4e3da8c638f4721811f1d653ad6532855f16f1391681090029c7f3b3471f8e45023e3ad2a3bd4a328ed4dee910853ea2df4dec8b78e43024a3baa591cb232042049472254c19d0e11647445015a022116c80a54bf865a50a2a5ecb510ab22d5a810cb231e052b5656a9020a9770f4c89050219d2640847534e3f822a046471f54b9862e2dd2a5bc31906362d92a5acbbb0ab22f02a59d11d082152a612494a8a9630efc6b8432b801a0cac0bb9320a81b060ca064d1d87d63472a57c479220d495626e9254a95b02040f046fb865a1bea813c473204d51dea3b89d4a9570f4c10d4ad595aa40b422d903aa9530934171502188b23a6a56ac46708e640824f3cad715aa279aa53d2f5094d) (ReplayFast.packedGroup 6 0x4c52338c6230e8e0d54321870509ca10d485b9314895b340402c90330ca23f9414e91b7208a12b470581250ce20d541a98e37198618840158c1d8cee47bca77467180b246dc8fd8c930c8a10a43a485990792163c2c382490ce238ec3718df324ae47d40458c5505be38c464888672276220c0d08ced00e23072338c059236e47ec6498ed50e0e0de43388ced00ea307462a925723e9307602c82df015a38c48858c91029621bc66187850056021a256d0330cf640cc7f2805923f6411476a866520a2166c176925720aa0de48fa88672276220c2568517073640cc7f2829d20ae3f9c60e902f1d59415e671902f18493f9e14e82630b1e0ef403891df23863f9c0888de117193f9e043802b1fce32e4817c2df205d415602c91f51932384c62e8125010e022c01581c5198e0d4c16f8fd11922219c89d88830a2e068467980712219414676a86650cce47ec63f8df91bc60de40928cdb24ae01c402c91f5010e310401580ad265e32ca822c059236e410c437878523ea41147f283c7076a1afc24c82e70736303a256c8830a2e19448fe84ad238e33cc6638c9900e2470a822c49918a9410e33d9032a0831d241e383bd0cce4c6c18586b8a07b125c17350339fca0a7468d502f8e6e1b5a80ec2c11daa01646cc86671c52407462684991c06049445e501d9daa199c71482c100b23664803c11f117940060a583570e8214cc0f492fa9ff31d243a3842b28113fc60a581e9037d3fbe3a485990792163c2c38ddf1b8610ac3714fe7805200ac6104121805204840434fe584c650ea7f0cd6b1ac6125c6bb4fdd9bce372c70e86671da914c629887109e5b119c2398dc288a311446e5846b1bfd3b7e6da84631b59114623784751b8d098e131829b052210566828cc906de33ea131c415089a3b7c131841508a6114414d829110d611bc6854edf878e105476a8667008219142a3829b08a60a7c1da8f2d092e12641738ede9e5b49e476fd10f04e51056148829b04c6114420a8f2d1daa163c2ca8edf1ebb1c3c29f453d8a7a343a76fc0411e5a4bd496685011dbd3cb66858dfb88b2343a20ac041082a08446fd81ed259a06f476f8f2d1ea73d4c22f846b1b853d4e6f184591b8d3cb62c783bd026a41f276fc041078e0ed41e18645235e0d8c9ad82729bf7343c231886b9ade36d41b88e20882b10546bf886b1da935fe6bf845908c6372a6bfcde708de370a435c041078e0ed42c385950c0614f46f3846f08ea370c6f1821125ea125c24c850f05ce1c04139453d88c6345a20ac041078e0ef4966886b1b5a36346b38d7f0cca0c346f982f51b1a36b41da83bd07861c7438b84151bf637d4108840719660d8c29e4d7f82223b546e1871d08d637ec6f18407026a4a8463f486b8e8e116422f87110cca180c02092cd02220f1c1da83c304221c7438b836304e60b046bf886b1b123644717c49709320b9a435cecf0cea21ac3f183231c5e101c6994e2f9abe36ec7f088bc9aff187c3108e85194f383c5c1c4971c6914f619e8b8288a30a7c68d4263853e098c29e84511bd514f6131829f1dbe04341488d731b3244ec0338c37110646dc1768d7f0a2e184c714445184c60a7c76f810d053636dc1488d731b320dbc673874708a2322c10483710c9214f47174451853e0a4414d8263085636dc6b9836f19ce01043a483c70b320f242c783bd0b0e0924228830d1e5a329c1b886e31c5d329e31f86d088a3114c7ae42639dbe44ec086829b0e9234041318ca70ca247ec2288f530e8e163c2ca8cd318ca0dc46798fdd19b615040338711236e19946764fdd8cd64682228cfdd19a611441b88cf288a3114466d8067186e220c8db82ed0a2e184c6764fdd8ca21d247a9c06306de0de413d91b71b7636fc1768ed684c70a4433d8869218e3d4c324865104c63b3a7a9cedf1a021d1c7ee8ca71afe3d4c335853d8a7a1c427a9d13b021a46dc13d82ed0e8e3d4c38886651a453d4e3a48517088e3f9a6bfc29b1ea5329e1488cfa84c70a4421580410e921d1c2c3859504923b5430d8d630c86098c6bf8c27194e08440f2814b0a6649a27eecfdd08a63f927f3ced71be53f961488d0f00ce33ea7f0cdad00ce357a7efcd6b00ce378a7eec29105363d4c67d4f5d85364b0c215829f0e921d1c12486672736186a7a9cd051e5f0dc46964f2d80d604d4085809f27a24cda782c6670d713b7e14f88670cf6346a76bc6650d713b563a48747049210a4322861a9d9f193c3288d669d6337bc24b8de29d5f386424b8dfe9d5b35bc6ca91fb190d3aa66f58dcf08b63022742c6230c42376a404c65b041220242c44e7f80da0a5405040f580ce03d273ec2cd226d39963ea91fa9c83017c17980f49ab71d6c1cb925e93f716cc8d8851281eb194407a493d82c2335494c490d89a2222635686d290f703bc263948090f3200440387ab20f220c441fc19721051f0e0b09273104e53923b9c5c9080208ea38ac19d224e0e2c6ba46d9859a1f0a2fdc76d0a3e17ec2b086f5110220fa28ac06b007e1452013c68b004d14d62fd86f48603082448687910fa10a2689c8082804f197c1448009110a1c6c39094ed05120c0402680430ee61c54391804f06ca0124013800910f21b2436182e50a6a1b6443d8eb11d5a3a1419d82cd164121ee43d846500b641648058f2d1dae047c64a487ba002)) (q (ReplayFast.packedGroup 6 0x68c0fb81f31b56207e8d7836283470d542c385951afe3b7c97a841b0345099e17b806900d601b41338d1b0cbe19741ce866b8a6233b425c8c648a6314c4638836f18ed14c62988d5f06e6360a298c4b906de36ea1cacce71ae60dbc6db4267877a0f1c17b806900da0c2c047801904c61d243a382490c3618e41338d99072a27e217bc04106aa098c1e383b501460bdc214860904de09c4298915505ce19ac6bf86c91c2e37ac22b8dce8cd7028c1da83c30cd61cb468d8dfb0852342a298c3b5078614c47a9866b0e5a1b8e6f583c99b9e115470142f784c6010405080a3078e16641da83c305ee0ddc40f86e307924a6a40fc599078e098c02080a105ee0ddc00d80a306aa0ed41e182490a6247740fb881f01964c44135481f84c6010405183550b320f1c05082f706ee14c40fb91dd1ea604443a48747076a0f0c12480b501f212b49d29371261a0b0430d881f1a161154687481f9c0636446b58fdf0cba22f47054377a2aa04d405a42f784c6010405181c501420d543a483c70b321d1c1da858f077a161c1e18595049200940a283770dc6455409a84ad066652140aa81eb26e24c3414582e70c36516c24b8d7f103e379c70b8d95142a372c6438d6f0cba0bdc01a80a9048648aa40fc81f1ace310463f8dc31966090c02f842109d6001a40fc457187a31ec6b18d89195e00c4054824305e648aa371c2630082028c1aa85870b2a14c494d896525e919c623a845d1bd514c629886711bce11546ff467188d2115c6f145319b86371c22e8dca895b098c1e383b504d609c431f82e686ef469c8ee815486ab12b468583550a62098ca4183c7076a0dda1e4d1af0cd50dde9ad881c86ab12b41bb83551b9e0ddc1248645050235cc131901d10390d56256847908f619c421582630e9216641e4858f0b0e09241aa881d0c8a3b5416082810dc61924333881f1042387471d8379089a33b2410ced50c9219d402c8263103a0b04434886710ea04348e8843f1926163c21582490b0e1d242cc83c90c8a1b8c24b8fd11c320de42268ce8903f3f846bd868d255242b21aac2631b960d548628d6286ab11341aa8cd706f2377a338c4ad087e092430e861f05023f843388dcb1d0a3fbc39883711b5519c6131929b25ea1c043384531895a0ddc1318c0917f24a6c97a85310c421c0460a4531849212b45fc86450b1e10ac2c387490b320f243718c1904c620741bb8c09078e0ed42988e2f180114c697a84e51daa1924131929b066611d460284ff22da3052256c42b0e9216641e4858f0b0e092425684730a620a04371881f00f201bc5f08bed06f2306240fc4ad08e60924298828108de11ac40f8bed0e9210ac2c785870b320f243718c19180a11341bc8be0903f09243a387490856186c333828104c60f1c2cc83c30b2a0104a4180a304de0b0440f91a723ba07dc0aa8025019602d409a8d6b19be0dbc6d8481f822237fc70e8135190e36546b7871780be22f2335d1dd03ee0d8a298c4ad08de11cc95d807900f601bc5f08bed180a0de41aa8c18895b346c1bbc2490c723fe21aac7470cd614c2131c35521ce098c68742818e921d1c2158eb284c7098c1408be486bb12cc60886690e9212d435c830717b50a0614083550526346a140c4670cf60ddc1aa835d1daa19b4140827f0e921d1c322842922ba3404233864f10ce44ec5ee851710de1e1438b84ad238e34b238bc4b31a4512b602d8821005200ac40f81990e2e022c0e281bf095a052c24c8cb68e2f044408c87171852345c24c81e9196d207e40f8c5d00ca309240fc81f00ca126470948218112021c0e281d3039a044408f8119095a1c5c40fc49919bd1c5e00981bf0212052c63044ad98424434612437786aa0d743a487470c8a10a48ae828f1b0a36ec2598db10932125c61c947d1b710d762338355051e0d741bb8daa86bb119c1ae8377805e30bc681435d895a376c1ae81c503b2074c0e68dcb195e335c28190f886bb12b46ed84670c9e016c1ae837717b90d76410881f0f0e21bc0448c49112600ac61e8dd3195e0d7416f43778a2e12b46ed835508ce016c38b8cd71922377c8e38dcb194e30f433d886f0f0a02240158caf06ba0dda653c46724ae3122648c747111719b438847178a3e01946e587171bbd12b668584ad08ce4c5a256c62108ce47c21aaccfb04c62f9481984ad021a219c1aa846720850d56256810d10ce1f3c86390331fca329c64883550862222c6ff8fdd08f2444a648ccc306ab32443a383550c861c142728ed71fcf188c23991c49daf372c445c47b1115330e985861f0cf611ec24b8e18994f12b408688670fa61e1481986511fca1cc4653867500b2187c31086711b4a38d423c91f509423162653cfe50e6212b40868867206632463288e850ce912b602c90331fca12b423c847308ce0e6c6484c939b2247ec8db8c929923329c6c48c911b21329e8fd91b7192632446e190411bad32466488c0e9927382c6f1931b190532461e383b51c5d19c630f8621194d12b68198fe5095a19c4661888a8ce300bc33844ada06612b46488c93198701647f29033095a3404437878523ea219c89d91b723f6166c1768dd718f630f40568cc306f2335c0388ed71b86220c8e485170222470c043802b195d3b5e3a48f049987375c3a48ed71bbd324e81984ad192200bc6174c919d0a) (q (ReplayFast.packedGroup 6 0x107c00c8011113a18244bf81351f023b9c03080a90dea028c47788130a063c440188c0a8a0726a4214803508563e7475983731f46119c73684631f4218244bf86f50bd202dc109928b0a0638e2409c7d30f9247ec98088099eea0a447b246f5813624fa304c035085210ac7ce89a91d660dcc7d184631f42119c7368213066650944d986f50c123c4237ac023002207cc0c6460982be15bc47745e9806a10a42158f9d13523acc1b98fa308c63e842338e6d1f3e006400888ad1d7a1eac3d9813710a222648ea809f0bb2420c78881f712fe0cf47c7403593523acc1b980190dea116c22b84591f723f0c73a88091f2e00d405b8137115a47543d587b31e32214444c85d921060cf44bf403593521bd422c8eb306e63ee422b8fc308b639d44048f970032004476080351daa4754966809f1e323cf40e281470bd221442ec897f118e509430489b28bd317a49f7881312753b564d486f508b23acc1b984d11f7124ee83c85e9210618b421b4809803200440fb809f014604dc09a829b052a3e247608eef1eda3de416588088deb26a42158eb31f520dcc7d68fb508e639bc2378fab08560064008871d0e6e1ca47d98f911f621bd405191dd0ade3c4c277893a8deb1b6c3268623042610ac37a8f6705223e0c7bb8ed508560044966836f1e6d3b56311842b026a399477446f58856008c008803b06764b7c3e3887d23ca1bd49338f1286e710ac1b98fa90d9a3ed21b9ced50022116c22b8ed71f9639ec01387391fb63e6c79691a706e63d12796c299249d3b5e76a84570e661b347db4ed588523e9c3668f9e9d6726a4215842912ba39f43998e851f3a11747d04e8588d211547d54e7d885610a473e8f9d08be3e8a73ec45508d63eb24aec42b08523e9c22a8fb48c2f11cc92546098b6618543078609085a185c2148e3909561bac6f286ad12b938e62168429085e16cc28984ab02ae1a6c6e7cdcf24e5356e12282470f1134461f18d5a8bc7178c6888d131c5e3f026ddce391b7610a42f085e71a16342484b4e3988523e7a717c5e50bbe425a70bc7ad105a13ca6ffc8511bbd37ee1f184189bbf16f42ea497f918e02ac4bf4dcfa162466a2f4c7ab20f249cc27790828bc717a469885e90bba178c69990969b8738e48cd44eb89d213ac1944dbb88523e9a59ec59325a91b6631586d895533b447b482cb2005220601c8631217e10da2ffc621059e19d4434887511021a842ff86f49547058c0af8aa894a72cf4551816114a536de03681f09b63015408d8479010d366602b8d989b4344ec92645fd80b600b42fe4d99805a07340444d63854624ca69cc4ef184e0cf44094ce787ce4d2266fc5c90bdd335e7c38e7302323bb25f2c62917c932de65b8fc31f6e117c7d54caf826207ac0fb813721ce48442a28caf0a432d3c28fc51f1e6e14847d9451f8a3e14747a14cd3896a3bca661c62b1cf932de65b8fb908c63ea265bc47508ba3eb22f6c5ad0bd932be7d58eed096a3eda21ac03b0869329e3368740992747f46694c8787c2428c8cd4c7b86aa47aa63bcdeb096638a2638c4b31b4130966128432983b19440928c1c98cb439c6bb4c618e6e379a624c3791a5930f617a859a98730bb417a90cf17d9309640794ee9843047c02c92d697f3439c8204be5806a10ca449c06d252e04d41458d388edb07443b648218a2e084240fd199169519ae3ad8b428cbf016c01581d301110f265a686f31675098e0068009037d068e0d1826316a10d5602592e885ef348c25c8c6883470bdc32f826325364bd40d18355079247646878be508ca345a32fc1a306aa12b66878be508b6342a1e4c3b50b0e0f0c2ca870125e2143a17bc2f71a350e567968bfd08b22fe217bc355034609ae687846717c9099e8a48c0108ce378a0d1c35504c60f1c1da804105ee068c9fd826b253609c431f82671bd63d4c6bf8395014a04dc173439580da01ac66d8d6703ee0dbc6d6426784c6068c94d804127f60bdc035806d06aa099c2568137014a342c22c84571c2e07dc1ca42679ea60f220d1c2f700d20d5413380190e921d1c12481a31ea619ac6f18c7f1bd618e432f861a8cd70bdc1aa826703463d4c00c87490e8e09241e486390a6319fc30d41a385ee01b4133843104c6207476a866b014a068c410806900d6207c29848219ad611746b781f7112514c60528c651906117422f8c871a3607dc390865d0a61207e0d1826305ee099c40e8ed50cd60294218806b096a337c25c8e0b0cba346c1b788208347098c1aa82f704ce207476a866b014a01a46f18c7f034637ac32fc65d0cbd19ae1e383b526b5197e25b8df284cf0d5413183c7076a099c05281371a1e197c22c8d0b207a207232fc35505ee01a4036806b04ce098c05281371a1e0f1c00c87490e8e0ed4124881f19ce305c31c82e70c36125c32f865d19ae115c335873919c5207e68787490e8e092440f8d7318e218e430d865d097235ea40fc7490e8e092440f8c8b0c72186c32f83791931207e68787490e8e092468d86390c36197425c8d2284cf0bdc035806d00320d543a487470492099c6b38cdb034637ac31c861b0cbe0de46fc41a385ee01ac1aa8cdb00da359c1b78dad03ee068a133c2f700d601b4133846308b220841c3889306de0ed41e18ce3103e335a449c3b5078635bc6b1881f83e6207a410c3b50786) (ReplayFast.packedGroup 6 0x242c01189c9128a404c01a40238b5e26a401185c90859008e4d481f10ada15a44a28023003206ec0ac88df1326264448b819f0852063c7c088fe885326a40f880230ada00442d880dd20cd05664d481f102b216bc21685dd1fba1ce42158019002210a434580a30bbe3d1423684551cdd10b60ac875527290ba675482e9085925163ad894481b7036c1704faf87ba4a6274fc54b03e23a7a79ec39f272d3bc600c8011013d3bae3ad8416885b10b47dd84b91dd53aa6174842d096612d47784e8f8b46131c2eb4be785a20b2c80242f785ee343a4e0c75b24d924960d18f69059a3642307c3c7200512b622f84791d1d10b6174842b1f523ba425b8fae86e710ac21484ad17ce425a0c7c503004600442b8856d031d0ba61748373139216c4105860f212e3fe449287550be210b44d449378eb217c2492c37306430c844e4460f86e6272428189a90bba0ba479e8fdc894b169c26b8163272510b61b989c90856006400884290d86134c04f8ea885d30dcc4e485030ae224dc1b989c9099a0ba4356890b085210b42d784a52282183c214842d0b5e129405b8503115a1ea483a899d11ee2494a318569138124de1b989c9099a0ba435e80a70d760e7c49b501d8ada140a49bcfdd126d1856543813e8c1f0dcc4e486150c1e4d1435c50158e721b5a7fcc37313923fae2b885029d570f9c3aa93489d3f268c2ad88e49d2f1d6c6734d0d813650f24ddc8311bbd261e4c38c331375204e409927c842f156c10b4945a2ea25121b9c94506e6501c80943739a1a1854307842b085a10a47fa8f3d0b6e0dcca4984a50d7a40ac81c904f1ff2193c31192831ed24fdc940802f1d4a0a4435c8feb05da03d21b9cd0d0d8a0dcc4d44e7d9d2e3aac74f4d0d885a10a42608e7d2926405401a8d0c885f03fc21750158eaa130473e86d70d162512809c7571339403605b813e9cfb1aec73e89a89d571164755500383460b8a7fcc42b085240ac81c8459209d2f9e215842917cd3aa61ca8ea89fef0f74167821a9feb00d44854fef83460f1c1da82e29fdb16d49c44fe587aa447a7f0c5a51c713f7ea3190771ba13f7673e842b08523e7c7d484591f713e060b08f069eeb536c9ed437388520dcc7d34f6d88ce3a427b2c3f321093d1621584291f523e7c22d8e709e7b10b421486c30d76524a3d1d29902c21e8a79ac85b1e5b1df44634f018b463b5e3ab91309dab44742064be797ce2f8a760c55b0ba6209c94c4ebda0ea3372759c5a520b93a160b187149c73174c413927c9c5f1ed42e94dbb87fa5342686c4c3120134261c581e299b31c8c36b4c0b834224f24decfed0f5126ce380856f19b120ce9ed883309e923be47790151d1926b63798f1a92ff10b421485b709a20374252495d8ade140a4a8c3e3072e47fa49fc5b701ba089249dc5b7275523bea60846708e6403246dc45b1ce923561ed909d1865231e1ea917e913b1eac6ff47fd88021ff21b9c42b1f6a0dcc22c8fce9027209c2ec46f58eaa4d822f1c85120f230ca10bc161042d14e614f82708a0726a40f8c1f10a061d6c9b08019002245d4051451188024c1a0f8c99d03e21d542f1853908ba144440983730de9204e2f1853908c614440f884290d9a3e8a304c3a3013d14e6214851108563e72288c1f10eaa178c22b846f08d210ac1b98fac83e3178c29c889d0a2207c430445df9f1e101c7c04511918e204a0f8c503003207c400892b10142178c21584290e5e1c8c26985110a8a177a463c46f08ae10ac7d6489d8bc6140c21586090542204c22b846f1f59204e21584291f46118c7ce46098c12178c2158fb508523c02404c5c90b6217ba304c5e3085618247c8842908ae3e3a304c4070852182422b8f808c1310ac7c145398bc614e4215845708d23ea229cc42b085214e42f185030dea202430480110032140c2f1842b08524ac40f8872f0e46151428885f30bbd202637a842b08520a84304c609080e3fd422e8ff68deb10ac21486f5204611d480f46f588c611748144609885610a4809845d2019178e4a2868b0bc517a616685888bcf100c9e845e58b02418a2f1c4291f42178c22c8fc28bc710ac7d545e187ca497a2efc9ad137a153c4d945038852140c2ef846508ae39b22efc5030bbe10ac21484711f39177e2158e6e8a0710ac2148fa11f56116c739442f880641f220fc4b31fa90c860ac89a885d316bc9ec4241841624020acc42b0852056201ac42b085226a401a815982b20ba412083211a1a11542f142e98856343c22c845506e6346a120c24102b210b421782e9083e177c2f2859c883f10ac7428373196d0ba6216842f0bc2179c2ce424182b210ac7da895d08ae178c7e541599b7610ac2148d0b1f4e3e74684845d1c5e3e8201ac9a90c1e10ac2148eb306e600d47ce8f9f1f46119c2318e6d1f4217a428185d910a21eac83c92732106466c375815903ee07b47c78f3506de3dd48f08429006a10ac7ce89a91d660dcc7d184630a06176442887ab24e6119c7368fa11f3e17a483c919b21061bac0ac81f71f1e07b479a836f1eea0cf40ab82911f02368c1b282cf12a1056634d803102ae02dc214842b1f3a107c00c8011013e028c09a8f811dce0b3c03080a9102609043b7815b02b2236c17488d48483090c12088088a0717a401a842908563e744d48eb306e63e8c2338e6d1f3e)))) (q (q (ReplayFast.packedGroup 6 0x163c29f81a301ea21a44339101021a01946a28d67260247ec1bc8c4118fe336c09b803d00d207ac04f4065a276043403286571ade3ab4671813503d62eda32bc1a30a3a195c5a7888300a60e8c69b88f70e174c04618437783460a9c5fe8c050a3a2d3a046cd01000625fc69981a30e3e0ddc87387cd17d230645fe86250c9a11443958737231e305460288670db61474046870a8f9b34cc87386e31a661c7c39b81a319ee34b46878d170c4a471c8dc940e88a311445fe46e388f6119c630445188c626a21bbc71f052a36dc1bb8451014a07dc6968d17193e342c326912c88a30a54036915506ee0f1c1de813508a2433c8ac86710e6e35fa228c6c506210dde00882951b6e01b412583c70b320ef41e1859500864a34449837724dd0d76a208800863b068c31286211aad03d698a86790c9a360a001c0031a0103167a986e2800725fc69985870b2a11441ae804301ea1a6c25093850d7a1f34001829500da36dc05181f70e56143a001c5990b1e161c2ca8003189a311423a89c88007068c49780031ed2353423a8990800700cc16580c51c0635cc09182f5117a0c7c00188a90fc103161c38cfb26021f143f187910f820434165803305ea46dc18e800307e6321c062492f834638a46aa8d7b0c4a24969808651251d1f364bf845101ea128469986bd0ce329646918d1b220e30a207ac45106ba010c2cc85870ce2249407a82951cfe028c65784a881eb19c44bf845114b2264c1e383bd0f9a0bb4186830b26362de41668e251bde35dc31280f48f9b25fc228835d14b2249433880431326251449787cd256a251c17984b516be0b346f74947896a359a4a2c5990b0e19ec254492f991e0b345bc49258ce225fc1ae8a59078e163c1de806d00d601a411f830b16a2024463487cd023a24ba3e6ce031ad6189472046719a6625fc228835d14b2264c1e3858f077a1f34036806f00d601a44a3823f061619c44a282f31296249416684b51bdd252e50380ef15c125164a58c8a8ce32964037806d128e0f1c1de80690616163c03589930b2a024439b86710a822c7c4a282f318fd1f36699897f0e6e1f324a5cc8308be31fa4a3cd731ace117c6b547cda56a32da338c925059a19c470c467b8b1e0ef4098899c86bb11444c9897f1a66068c3e68935128e0d747b48d4d17d2351423c8b250da20a9c25a894b18d90d760d189a304ce2c94153867b10d2440442b802d18020d745fe49a39c0638946048deb024a18ac2fec4610bf9251e49a89930d7a251c63b8e02928f099c5bc4935834624d425086bd128e3da46a284b31aa9251e1658c4d188a2f5c62d8c40926b068c4928a53024a24d46a88e2524ba37ba49ac01114a604944ae804903460b346a68d4508f2187c63c864f00b62044433886f096600ac3c28947096a328c0458c6d015a252c15389351b4241fc666494b8e9219a418386b88f9b11444bf8d3303461f344a58a53134635341668e2494a7068c5f482cd1819268e699897f08a21f344a58925034611e44d18d510c4a00b460e8c649347249423c81a30c3e0b348738d371c821b4498d8c6c924b2494703494b8346268c4a58f69180218940168857220221a433a864d16a5252e3e6894b26361b424a5c9a313261f3452990e717b6068c1e383bd054e0c2c4a58bec94a711e40928a0d0da24c6c0a049a38f9a068c3a48d4d1c063894604862b024a00b489b87c510ee1f8c18f82ed23a23c14714495d8346268c4ae8d5093470b341658c508f9b264c0d1874709421af4a5082a70f9a268c7b48c01188a382c6b5811f05ea0c824d1c3c7077a0c344d181a317da34dc6bd94af1861268e0d1865114a6268c5f48d55185a11e417a80291841268e31282cb13462f5a529cb25163e11e417a8c108f9b068c6a68e03181231347148d73024a0b2c3e6499383460f1c1da82e10942183a228c97f1a36264c69981a314a63da46e386bd1c16192c228928296a71c7c7094a53932634cc68586bd1a46294c52cc1a319ed294e325846b2505272639b8a1493531cdc60249a388f200b460e499d813e51848bc44518e6e11424c9c5870b32128a4c8c7371a91261e314803b059a4a7a4bfc7351a6525761678c2c922f3124676891719d1255e6388d90928f068c6aa82cd1c61251659284411651245e17a82cd163d240601d90c7220210d4379825891ef04dc91148e5822a0c822eec4c720c9140e1c78fde86e70efc1d8835e86430b2c4ab42e980220334a474241802203548b441f1819206320c7caa314a500d601a818f16aa15545a9418f8ab615445ac403594b229742a68a5a80472df42ad8a6480330c6c7ff401180322574008401f898e448200cc01f003227244a290131fe9007e281854b003227244a290130b46377c4289079130e4a2400840199fd600464a280350022404c4e4401180460064008801f0b0e163c04f83731351007e00f85af031d007e28180230032007c2ee85c9020e0ba20c7c023212e082c778901d06e6063c4d18241128e239201ac321006a23dc2a581f1120223dc2a589171fda3a7c47b49178dd623dc2a581f111ca245c2d18ed71e5a226248bc945133923de4a2899d11ee168c485cf351bbd23fe2d18fe491bf16946ef45dfa4ca2142216c0ff0806435a215c3cf071e1032214c403267d06ee1ea919482b3172c217402392fe) (q (ReplayFast.packedGroup 6 0x92c3a483b507863564336886106c22eb20f8c1a30a2e14746488d58811b000c14080f503460ed41e181f10a120d7c5d6801100060aa407a87470e92092c14081f10c82186c28485950b1e19b429f82c9011a096428e8bca84b336b419c8cb2811b02346df41f180220f2400182a90502092c33987490e8e07c431e8ca70c3507c600183c90c4a0aa407a867303e236e46f78e350c9e463c19d886910ce440489d874104b200042238517192107c60d183c3076a000c1b083c90c4a0aa4164828101ea0e0c298866b0c9e463c026886910ce21bc880913b0f0a095c8fe8d050022092c19d8c8518b233c460a80770296079401281f1013d0e0e0d183c3076a000c1b080f517590b2614080f50792000c0d185990b1e161c2ca8d491b6a189420a8de7231e21a4880912f1972142470f868125be09540198a1509420b22140c0f505520f2400182811b96439c0d18d490c4a1d1c6f38c7d231e0ccc3408869218e440421a858909ca1c1431d82c99c320b346ca428181ea0f240018d33082a296468582811b5a193c3128383231e44b45fa886910ce32ac229913b19250a0631282c90502165c1c18df509d200ec3128747218e440421a858904b2139419987050c76104c6f745978c4a2ff48c7853d90d2431c61d42818502343a274c869281e1c4c6fc4281a54e0b2431287470c9e31f48c7833310d2219c863913b086a47f427284e9198a1c4c382863b050113a666484538296079401f8596882b439c1544281997e32a4663864d130d03d615483c9082a34cc00183c905520a0437581a30c42114c6a4868121ce379c327928f1bce117c0d18d4904aa03d46ca445385021bac0d1862108c611d48738d450d1a378c24b8def0d8a37cc32590ad10d2440412a8413859a3632140c24b082636d476f8dbd08de0a043208daa8827092c209846308ea11bc27484530a7a19241408eb11afd1926320863b1ba514f67078b831bb513a62378463049613a4140853d0c822fe471b453d97f2375a274c0110e921d1c6bf8df51be619048ae44538826118c0d1864b21ce35fc6fa8d450a1232cc8569103225d104e70f8413082b439c6bf44138022068c6a4862504961d243a386410a12186c65c864925210aa61e4800308260aa422984151b6a11ec5fa445397da11ec6b74415882a301423184e917fa114c1b78be0882b11ec2338de710d6114c1b78ce285530f2433980030346104c1548b5088270f240018413082a14f467d8d0508a63cba209c3bd00060ed420981a3079219cc1528b430dc6145420a46e387aa000c0d183b50b0e0f0c1af906316762a9c33585ab0dd644c444c86db8efa1b1e1c48ce08d1b1a0423185308d0336d419d8e1e8cf7341419d8d268a6337d419d8dac89d330645fa837117d90f2668d8d330cf61ccc3a38d3300061b6c39381a30e920f1c1da85870b2a1a0429886370c66142c17183c91b2a36943468bf11b1213a42388ba8879316542c3850b03461b1c371870b1a92355c6a0847107911b8e2ca85870a1636f437183c88e171c2c1668e191ba638d423882c88e172c94590833b1bb611c470f46c783462fd45f48a5324ee3052298c7470e921a0436d81a3078e0ed41de86c10a624cf4363875b05c61c2c4938d628e173bdc6c2453180221d1c3a485308d03004415186808dc736d46d5847117e91b6e0d183b507861b6a33dcd1b000634cc0d183b5078619ec36dc72706c119ee6998d1b0cf61ccc0358727076a161c2ca86e30c6e010c21e86db0a1d1b8e2cc85870d8e1b34251467b9a66000c371871b0cf51b8e3998d328db707948c98815013d1a360d18d851a760cec6d2467b802216542c78543246a0ef411d83b50826068c3a483c70e8e1b0436386cd0d0a1a2c33f8d7105c6478430d8c6b003a043c770867b12ae363233dc9171dee357a335c1a30cd634f46ab833d194519ae8a3833b067e32aa32bc1a312ba34ec61a82d11b39183e5668bad284a2f221bbc06d05324772090c66305324782046c1a31ab20ce466340659886203c0904003800625fc68d4003811a34040328d330e561c7c39b831d000611ec3718e211ade2fe43268e1d0faa30f2001cd33011a34040d1897f00ca01fc15380030d8a0f1c1de830d16620ddc335445180b253c21bbc3b5062a2c94365860e80cb0234680800312fe34cc0328bf903461cac38f831d06ee195c2288c5d1b0624946ac445197f20c741e383bd061a068c326867510d21144880870b1a6d114632683c7076a068c170806f063a2fe44348867220204341bc86cb12ba114433d9301226e315400091b68cf7090c0d18d551aae0bd434686db1292217a32bc06f187e0e8c47b4451834633a46a881eb260223dc6284377863a0f1c1de830d03462fb41538c1918223054121865118721b6c33a892d10d2217c365868d18190196680808d000634cc032872b0e6e0c742288d7f1d9e068c1bb8d450cea21a48809301093231021bbcd7f00863b3c0d185990b1e161c2ca84631a9235bc33a886910ce44040869301186e3ab450a82ed00d219ea07ac1a31a920b347578d7e80cb3404046800312fe34cc76781a30b1e0ef42ca872b0e3e1cdc18e853f01ea21a44339101021a44ec0328c191b0635647108df923f630dc98091fd19320bb462e8cf3026a378406340658b2a163c29f83770b2a) (ReplayFast.packedGroup 6 0x230c45248bb87ca1ab4a5441b99802003c01089111192064c49d800f0042300446481930c16186438289831222302444f88bf1176058c11381b8930724446048c0111624e3c0078021032624ea488cc010c16003c0108619031a23243828b83130624440b1890382be240a488cf1b0de626da451c8b1114622fc0af89ac919330249c788c89177003c0108c01181a15b40c98569117622c460589109177005c30890d30c16003c21e893b117e027c45d8163099a2d62605c7590b92302a606d37d114a20263ac8808981716c49ca4c098c16003c6008c050ada10f401081930c321c140888017013e23844cf88f3810223ca4cfc2491cda391c7338e7709de25da470c00f0042064c30586190e0a23844ba899f02c626b2602c759180713342f94b8398022e0c4734c0197ea25025fec7ab20f24fbc8478f6297f30e245f44bf587462cc25f8c3a3074224ca5f6c38716612fa66d193d297c31ab42544bdd966224c2461c8c3114616ac1fd94d097b74e449394bd7813e0a9a490c551181506e649086f3038a005c01081b9033a3c2a5d5c7a920ea37625c1c8d9119a23744e4c6f3139123ee0b0816311f52d7e2e1819f0fc12d665ac8b5f1e4e11b47914b5f88b611847924b599c96392422a8e4c96a702048de4b4f8a3e3eac7e485231e752cee16588f896631a2ca104b258f1241c258fc3d928452b86007801d250a03a2559d0f10a8923e64a688d302be23e2529c2d1059e3d82151c00f002e027c1514a15919a02fc4694a07871251724e4c389283926a64d48e5f1e9a074c78449a9935239340e68f20935307240e38e8a93470c441e1830a933b0c4499e83269327461411649918b7e16942af8e3892ff0a448f0495d8b4e1fda4abc5c90c35252e1fb83191b9a1f5a25fc5c1098a110425f49499b521ea24a3c4c90bb125160cf8555215124d620180ff046d24be04081e2925b1e6c09649278aaa17521e4d07d24720f22492c5bb0c39245e27081b50a85240600d80150b1122f62aa8a169153130c220847e9127480c00692cc90d70f549c1840e90c30f4c05f908729991dd63ba8c3289eb153426b85d3241213d242fc39d03f9212e3d59079280920ce2878cef0a151e9e0f187a70819203e83a905e8fc30fdc3e6cd7504591e563d5907924e6424c3a745298b5205a441942dd833e14a216cc2d905ba0f2a385c0c7046a141424581088dc718f48ab84908d4b00bc2368c248d470b3c0614045815a0114008468da0fa1a061d682228ce30d94336c81d14dd19ae18d8d652781195e02a8c5e8c9b01d48794649a3f6456c3b246479f7e3bcc08d8e788c77129c6078f688c3b16842ea4007a4e6001c456461b8b5e4e522ccc5bf28f2174a2cbc46126610046008907e8b2b00446d94589802252521b3c01106cd093e008824e8b0f0044a1b45398022362a29bc0111b3d14d60088ddc8a6300449c6451d8022386a274c011289110d6008944a882b0044425432780220c9a209c0111b010af600882bc878b00441e243c98022300a1e1c01128250ed60088794872b004435243838022325a1b0c01119590c7600893dc85ef004486c42c980221a8a154c01121b5032e00880ca850b004455942678022459a12cc0110c350096008802483e311b461d40f5a1e614ec29b8490818b04d4708408d8c4214d49294061824a4bfa029c0410a71000e001806100a634cc67d8d0506e21c746964061879219cc00181a3011a0ab40308b50811b018406283c921ce19cc0368259011a03d40f8917b05ed096603680610792439c33980f503e223dc6878d230966344a0f8c6711a010236036809b050901860d1800300a634cc39480610792023487381f0811b34cc1e480530e520c7438e86c50d96023433a88692202068c6808cf729d2347a0f8cd0f08be344a062c01100a634cc39483c921ce1d243a381f1018a099c8ae82591a010a0626b826b8b4e4e4a133c3c91a66014c38e808d00060ed4394831d03460f0c1b0867510d2431c13383951676349c68586f31fce24045f442679a66000c1de83b503460f0c029872906c20f1c133866b0a02013421e86031ae1099e1e4826b1675031600883bd03e20f0c0298d330e52092c1e3859500da477490a8311018a483c021815523a60282062c3b500da014c8ee80030cd6068c1e183611a660f24873867304ce1b2c06242678b0e0f2433985990da2455425542598ce6068c1e383b50d7a1b14171864704ce24d459241f1802234cc00183c900a609f43a38749049609fc30d871d01ea02341e383bd062207c40d183c3076a1ca41b0806100220f2487387470e92092c30d86730da218f4062c0c5175907c633981a3055a1ca418e83b50b0e04d48ea866b20c61b2c33a8647193621a40219101230e195c12a8cf681eb439c9938d330d8a343c68984b518d10236326864b1c75014e15490e700a5018633d8cf680a70044164828101ea0aa412583c90006068c3a485990e8e163c2c38595011a48bc32781f104b20e0c336861b10c21874335918f009a219c89d91fd17ba111c6668be900a60184900814b03ca31b419390e0870716542cc81a30b1e161c91781f10a7e2f2a12cc2a9059202342ca85990346163c2c3922f03e2000c1e4828101ea19cc1da83c304b21c1c29f8bab1fc61d0212cc2a9011a068c001828101ea))) (q (ReplayFast.packedGroup 6 0x1f045f8ccc317db1b247e84be980ce069608691b702671b0c7ea40ad80ce3f3431281a5026639e40168c1d12c202b47df41339f9a069432d81231f7e30ac09941a59f9a196c128827508ce117c22c84631cf23efc7d28fc9026e04cc02183b3260201a43e08ef3021a0822099cfcd1d8602b422c84991f4902b676186250cb6019c6948be91cf200b4438810d10c6166c77982ed026602b408480711e8636840d2808890e318944384be98c4a4964414c10d259647ec77941238cb612d477981231f9a189463c8c2b10ce4b2c7614123896a3bcc03481231d864b2c09887c1101a30ec7d284a1251a3f44150862b19860b347cc803704aa3c7419d84cb8a123f5a091c4b31faa048c1658be90f8a1f8c414832309961d5c3608fda97d300cc180ccc30d763f4209bc65b026e04d47618ef3059600cc1804be7896612e47df81351de520864108f1d07824a9c7eb872d1f912086229881b1042220a5c1d1e917ba01ac96680a1013e3f2415081e517063e625eecbd70542468c7e485218a8a14825ebcf4317ab0dbc7cc4b83a54e3c725acc06f04a209d48f48fcd0142027c312889b054a07ac0318f42967711448ad93f8965f44ec4414ae1a3fa3d0a032c06517ee3b0c0228f1c954707540e78f1d008a3d0a52cc68527c11a0639f80270e8913de11c82370b021a0224ac43d092a123427b859c942b00bc23891da936f0104968441b88360a6c63d49af96822ab45ae8b5b14be2206440927c935b4a6c25349a582ae538c44b41cb87a61ffc40090750f56417c0e58218933f41e4898498397ce3b2a4b3c4d112cd0df61e7837c91c3131c47042d983460b62281c3cf0a0519ee33d8a588ffb0f8c3fe497b8c3e474230bc46b0c2d25e602c91f48c97192c85649178b96245a480c00d120118e614a8db6878b0ee41e240538c72014a353c6a71a2909de1218276893f0fe424f437587f20dd24bbd2391b3525d62d98bf286fb0e241be497187b2423a4b5c3b7296125961e793e48c6718cc9f1496180664caa4adc56f12c925661ce9364878b0f1c1e2494d856a33aa46bc31711ad24e6872881d136524ce76a85d4920f0fdc59748cd8ebe49b245dc0df214106e64b088bb12c20934124894d295241b41f681b9120e24cc4ac88cc920f092406f82e4837306e44838249127125665f88b30929b1ab44b0469f8d3e200249cc3d317f1036e1f680da813b0e6c04e490388ce485c7da48fb80662f5489b48f980c646dc1bc8fd491e70fdc9f38cdc91db0f4c6ea412b898e04aa470c31701e23aca46bc7d701da3812469c54d215106e60dc8970917b1d5c4cc48818f56214445e41b9910206e4483897b11ae1d5c1e98ce11002201c41885b3109625d44bc88d18aa6285a440c8d1120e220446988e112ed239e40088c691c30fcc1e988d7081a16f443c48d7870e2f72469c8d307120f4c67083d304922ff440048d3a84a16941e9820504920e1c1f98ce1064a321ca6387ff0fea0b1c5f4895891a31d5c440c1b9120e25ec4e489ae83732344202888103711206040848091a32cc44a0488187362502352c3f326d6332a308c3f7071a2342305c5a30bb910de3ac8bee85470e240c6c3d519fe1d3a083c69b289900865fa824b001e005c124801d0f4e041c15180e90736234c010800f031a09247b88f8d1e3e2cec76241078f4e092c00780210492044446b818d0c163dc47be8f8d1e3e23e4083803705960b342728ec51fa612742508fc11f4e18c43528881086e39ec7cd880d054204c40868fcf23f63bd2305c7a711ae0084007818d0c16239c476868b0c22041c21e88e11e323c442378f168c23184400b84d10b6641ec8698cb7134923b639b87332841239e393872b28411e9e3d388d787362cc23d3c7a71199234e39a8bd6919f168c45f47a78f4e22c40dc897b11da0e3c4ad88f311ce0c9447d890312d60fcc6708cfd06b91e9e47985a30f4e25344698939289a22643be88cf17da1032467c3f707ea235c467494d871e0fcc64689611273092406e88d994a63ae41668eba8f4f23cc46c868b04960924a1082a7070e01fc4ba83f30abe1e9c0ab893a91af23ec46b49318b7e449a48ec315081124461e992b32549240e4ad831512d523ee125824d0806227a479c3cf07a22532473c97b11da0fcc48e83cf11a306742e28992919b092c0078017049223263458bd6842b02fc10a461d8ab61872461c3eb29a922fe40388310bb9041e45f810711cd22fe47d890312ed22c64a088a5873e2cc23ebc5bf0fad228e2af94d6913f03fc1854619849202dc268813f0daa4c6c8d582cb1f0a3e2422f8f828327135c294410791b205a4466409d837230040078021013a041c2d89247271e064a083c1b9013a1d748ba8c010c32041c46846198eba15b49b341078042003c0c6860b0c321c1449c8931154626b204ec8b103723004305800f002e008430c88bf07ce063404e856d0e0a027c470843d133e041c04088a2820f003c00e80e90042063446c889f119a285475b88e6813b06e43ae809d0b922fba04ec017180206e43ae88b1001e007445f83e701d2029c1cf809d118622940838e3c918706e43ae85af269522fe0dc875d11623004305800f002e008430c809f180615b42b48705032610f447081bf133e2b843b990c111e62292458c8bb0371229660088b1113e) (q (ReplayFast.packedGroup 6 0x12d424c8fbe8337066c73c8233034b0a4403690c5034908ce0cd8e7901063f347bd91fb0f9e04343c7886701ea3ecc25a8fbf092e12647e88ec3022a02a435140f581063f34322804f1a5634b42a3844f00de199c7ea823304a6192c07a8fd084a73e647bd824386de3d0a119c06f05364ac4137827129064954133834f26b5066e322804f01063f3478e8d2b1a5a04640cd81d3038e07547cc8f431f9208cc7bd91fb0fa61e146d894ef1f7e119c24a8fb30a5e4cda119c28f25ee01dc0d2c8851f6619a4058419b8c923dec08c90e71f66204425a8fd1028b125c7df40839e3a020c7798f8b028a3ecc8f48e79005604649738f7b000a3dbc02790fd25ea01e42728f43038e051c1b78c631f321e0414e879d240e4fea0a2c0831de605140918fbe828b020c66941238d8602c625c8fd481073c74041807100d201d40398f431cf23ecc7bd802b033606947e440839e3a094c7b792ed1ef643f47d980b100ce3f2497a84ff1fae3e2c091829f053a39e47cc802b063e0cf40418fbf028a165a041c31f09323b0c08f8083028b1e0c3f9873307223f6a091c2531ede013c0588fc91f164bb47bd90fd1f66019c95682c102463f5420f8fbf0932031476190071cf1048e7c5804f0d8248fc39c8fdb01463e640538e79063e101c52a40b1a1fa3ecc7c582531ede0a2473c8d2b25da3dec78e81d5005601642a58d291a5a066c40c84651e86145c28d851901121dfc08693f91faa048c02c80890efe043461b82ed23be08d411986bb05de108c121804f01d6130425780b1053a080c0df8bb7028a050c3b380b709261dac4bb859f0ff502c60868c3705da4ab49fd83e9064247246f080b086430fa40a180f705ae14e2144c54b009e0a7c05180531c224bd41ce91e91f662f9c7ea86c10e021cfa129cf1d05e63dec7c582531f7e12649708ec31f660a247e483211cf20a6402180c486430b2c01b811f03aa016c64a80831fae1e048808c470e5e3e62144c2cb006e164473c811f00b64a7414b8f99063e3832129cf1d05e63dec7c580370c6e0c841918fc90b2239e4092929d052e3e6418f8339076613fc21e80491d860b2c12987c50f921e443c2828887673c747cc83391cf209447eb8365192a274c02d81f9239a3eca191cf1d05e63dec1908f8b064639e414c928c8647152c03f812508ee07544ff89d5052e080a190c3211f923e2c1918e79053247a4891841f1f650c8e08884c1006e01fc23b81d50286022c25087811fa244046614321822213047c585911cf2050c25092e71fa23ecc31582cd0bf904de09b8f98863f07640e98fc923b23c72179c0051f1502b62b3864c800b00147d980ad1cf247a47e682f31de64c6c7ea82f5063e044409883211d850c7e1918fa5015a39e40028fb305e63bcc98d8fd508a23efc8f48fcd008601bc128827507662d6423a8fc885e702b473c80051f660c8c7d291e91f9a11447df82f323f6239408e87d11d861f8c250831f0b370b347e84451815a39e40028fb323d23f34328862508a239947794451815a39e40028fb306463e948f4804300de094413a80c5026a182415243238646166c7df432386463bcc0028fb308a24c6c7ea445186463bcc0568e790caa11446a38ec3007a04c49418b831f9911460028fb3015a39e4037846b08a1166e1918ef3007602b473c80051f664b8490c8fcd1faa166c42b87c12202043443488f923ee3d0c23792c31f91166e16682cb1fa212747614323815a39e401d80051f6601bc1918fbf18e6114687e8fcc864702b473c83231d86017c0028fb324323f548db87cf2202330c24e8fd08647017c0568e79000a3ecc99987c1021a46dc099d2191fa902b61918fcd015a3e9401680051f6604cc21fd2e11de504ce08c8132864702b47d28631005a01643288473130e226c60e8fd11faa0a8635f8fbe815b01640028fb3015a3f3415091b723f63f5498d8ef2854300b43e7910104f74c0466182579d8612847e840ad805a016405682571de60bcc32b87810efe44040868cc304f63f442fb84a125923b0a12bc00504134b847d940ad84123f2423b80ad1f7d08260028fb30cc243ec7a181a586de1ce47cc413385e604cc6618fd1034a3f3435d86c91faa3efc2368b3a834b1944239859b021a21c209bc7391f9104ce02c87c10f9204343c291b723f6195c7ea8fcd08da048e3618fbe815b00147d992e11de647a424c8e3d1d860b2c38b8132800b02b409180051cf200b4230845b08ca3efc7d28fc9093247647618f1d023e1ce473c8f9903a61b0c8768fd4800b048c056865b00ce00147d2803b08aa115c7df8fc9026e468c7cc81a50f9e07d688092df03d71cb47eb41a584f608241b782ed1de63d0c034920b2599001609180ad0cb6010c31b843d09ca069408881371f7e11747e491af23b23f5c78e803703ea1f043e2810d0f221f8c1048ef3026201a476182cb018600143cf81c501460a847cc838d0645069605686370246010c21e84e5034a3efc22e8fc9259a468c8d791d91e863e647eb8f1d006e051c0e4879e834b02b403381a4824702b403384511cf2048c7df81eb1f4a069624b84991fa23b0c12b81a50f8107ae05684511cf2048c7df8137087e2f744108f99054207ac052445188a22fa47df4451805a02b425981251faa11443c0910106012fa601680ad17d2) (ReplayFast.packedGroup 6 0x11b4046c14113fd01c60158ef30067048c0cd402ba55e39e40148fa500e6448c9768f8b1faa3dbc0158fbf25c21b247d98fd108b6016c32985e9227a111a015d1231faa12cc0cd4029805239e40198fcd005604847bd402b9f1600ac0198fcd005239e403885151e8600147b7808ba5d62f52038c0331f9a00a473c802d853e020a014c0331f9a022c7a1802925c63eca014c02b00663f340168f6f25d63e64695804d01163d0c63a8f7b029647647e481d9049234b40468ef300e201140088ec3016600a440c8517038608d428392f4811b00b47b780331f9a00ac0458f4318ea3dec8ec8fc908ca4bac7cc81d91f16218c08c93290fa5022e01580331f9a47647e4802d1ede4bac7cc81d900fe0664100808b0a8a147c1b78f7b0526296a045c02b00663f340168f6f25d63e64973836f1ef500b60198fcd005a3ecc9738060805b00ac0198fcd23b23f24232805b005a022c7a181cf01121e043bf9101227647f43298fd506023e2a045c2f31ef600ac0198fcd23b23f2488b8f99099618bc0168c8506764c22033cf43008a3bca027c0451d8500ce015804d0a123f5c310804f00ce00cc73c808b1ede00b496f910110d202349c28fd10c963f5409a918f022904d6233811598ae3eca046c08b1ede013c01585091fae00cc73c802d25be440443487c710fa0cec2728501011a11ec7e4408b8056142402783870ce64bd428087408067019c015804d00da00cc7b7864525ea0a441388183014500ce0458fc900ce013c01585091fae188408a802b0a123f5c19d92df04aa00cc76184a10b363e2a08ad10110d221fc0cd408b805614247eb804f0c42013428092f5270a3e2c7b78fd1059a0cec12a87c5220221dc4348cbd0d41019e7bd802b00ce140497a808385e63dba033c04f070e19cc01585090e81013e01585091fae18847cc80671ede092497a804f09ca140414d828f1f923e2c73c8f7b08f6016498a889b10ce21b44378fd5021a43d43c291fb12f23bcc761931b008a2a8c28f856080cf3e6401585091fae1884026806701060bcc7bd82951f1639e4016808b0a024e147e88cc3059a1f14880887710d21a842fc86768117019c14a8e79005a3e2c041802b1f92022c7a18057039e4c9436c82568117092c026814b1846079c03b81bf004a172c04584fb01eb439c29f408b809a31bc895408380ce018414a8e7908ce066a033c2f31ef6019c73c802b0a123f5c026808b010614049c28fd10e6e02b63a58fda810700ac0268fc901063d0c8628c23260a01dc30191c3087a172c27d8f5c8117071432c90c51f65020e23d81cf14ad019e015863900c30bcc7bd404f8c8a0d52015c02b1f1500de8738f7a805701847d980831f9a03d47e4846300ce145c01580371ede19140278f1d25ea022c272841b1f32075c0568561052220f45978f7a81eb019c28b80611f6603d4779802b00d200dc7b78645009e020c7e691af2286159c7eb80a30c4204d41488fbf1ef6117c63c91b91105019e0308fb3005600dc7b7804f01ea3bcc0418fcd00ce04d47df845f022904d6062813505360a449668252822b020c7e6802b00ce46bc7eb862100c23ecc3278677006e3dbc322802b00ce450c27280f51de601a40278f1d10d2219c3ce811504e2028c050920f066607140988f431d86051c018816a822b020c7e6802b00ce46bc7eb80371ede19148a184e500c23ecc32780f51de63c746958d2d05360a447cc8f7b067a0dbc4148f431d8607b42ff81bd1fa208d4371406780c23ecc0418fcd1f92118c327802b006e3dbc322804f049203d47798f1d1a5234ac69692f509ca16cc045850f08361bac7cc81d70eda3d0c05682911ef6019c4468fd5022a303c83587430eaa05141198a6914e628f417782f107b20cd4448423380d2026c38541458dee0e0a08ad10f25e902b68878270811700dc7b792f509ca01847d980831f9a3f2423180f51de600ac0348645009e13e47eb86210e820a6c958827101463d0c19981c50bf5018601580371ede191407a8ef301063f3478e8d2b1a5a4c6c2a38fd500c23efc0458fc908ea48dc7e484e50a2e136420d8f9903ae43dc889408b8c8a113c3378f7b0a8e01a402780ad0c9a028c299829b17ad0186322854700d2013c0628135091a0a6c04f9237015a07f429d84d90a0a47aa015c0371ede03d477980831f9a3c746958d2d1cf200ac03081151f66022c23c847b25ea3efc7e484fd091a14b4326408b9ef639e47e691a10116199c7ea41159cf201847bd805901063f3478e802b08ce04547df812525f904560418fcd1e3a00ac24b8fd11022047c08a408b8ca2016417a889b1842187c12b406181063f3478e802b00c23f440458fb31022049408f8fbf022b1264761408b81ea4bcc7794061806e3dbc07a8ef301063f3478e808b1faa448c1478f9903a61afc7df847900c1022e0418fcd01161e144378497261e3efa045c0831f9a00dc7b78f1d028a11e409284b301163ecc0e992f71f3100de07a8ef301063c7401b80051ef63f3413d910110d24bcc1198fb281eb03d47b780051ef63c7401b81151fa2330c880886901063f340cd82338c4a193c33a411581ea3dbc0418fcd0c4a1284761811501520b2c47d41a58012438a0cdd0e71f6503d60418fcd1e3a066c018802b1d8639e40d28f7b23f6043443380f51f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c2b4843680b322f44e2405785a23da202ac5a326ba30ca029c3250f11013e2e4803b899a24da01cc5b5055241ea01bd0c526f500ce36a86930dad00ae3458029855601041524005828e01743b0400180563f340148fa5000211647d980330c461f540158fcd00523e9400084731cf211647d980051ede3e2c90c846f1f9200dc2998f4311f23dec337897e806f00ac7e680291f4a00042398e7908b248dc7d9400580723e6400080291f4a00ac7e684591f6611bc7e484731cf200140f68f4306de00da002c00100523e940158fcd08d63efc22c8fb308e639e403788f71d863e2c0158fcd00523e9400084731cf211647d992191faa188c002403980563f340148fa5000211cc73c846b1f7e11647d992191faa01bc2378fc90c4607dc47b8f8b1d864cec7b78005a592001416587c51ef61f8c3378c4f23423bca017c5e5047500060148fa5000239e4017802b1f9a30bc0148fa500563f34311918f0cf23ecc019c02b1f9a194401b4001807200047bd806d0076477478e8f8b00663ecc0158fcd00523e946818869218e309c7eb87310e523e6498e8fda807700cc7d980011ef60a447b7802b1f9a00a47d2853d1a0500e60158fcd00663ecc32780011ef600a47d28fc900720a4414a8f6f1f324a9c6818f1d10d2219c229913b15c100e67e4802b1f9a00cc7d9864f00523e942908515225a3c72019c037000300cc7e8802b1f9a00a47d286231f1600047d98c131faa0a840158fcd0ca200a47d2862318f2219c91488291d8500067c5803900023bca01cc0291f4a00ac7e6862300be226c09940019f1600ac7e6865100523e94311931b1faa226c000928080670bcc7b78041049200ac7e6865100523e94311867710d2219c863810d17ca3b0c0198fb300720a6c7c58f9923f60dbc7798f43026201149668f1d10163f2201cc02b1f9a00a47d29483187e04c47df8f8b18e63bca019c0291f4a00ac7e686510c4619dc43490c717ca3b0c43388291f1500b60f68892805700ac7bd8083005a3f2439c803b1cf200b47e492c51e86013c78e814700523e9401c80331f32072469c81ea809f00ec73c802d1f924b147a1802b01163dea016c02b1ef600ec73c91e91f66196c0298333006600a47d2802d00d63d0c8fe881b0f3a475c0458f1c805b00ec73c8053182e0104019802d00523e9405080a3050a4da44d9839d1f163e645538b43169a101c2754033805a00ec73c80291f4a00cc7e4845723d23eca016c03b1cf200ac0168f7a806700ec73c80331ede01040278fb300de1984a6480a2809f00ec73c80331ede01040148fa508aa3efc36180c5009d00ee01d8f9900523e940158f7b00aa015c78e81d500b22854046405780763e640158f7b25d6020a02ac137007700ac7bd805900523e9401780331ede015401d87cf0fa6431c3c28c8901123f240e281d3039a3c747a1814b0f963f5c316843280ab00a47d2802b1ef6116c2388fb31f924734121403b80563dec02c80291f4a00bc01d880d102e44ec3c38c890112021c7e481c5039a044402a8f43239a3ecc4418517176d015677981191f1500ee0158f7b00763f4435d8fd527f23e2a01dc0291f4a00bc314843280670184015c0291f4a00ac14c8293052e39e47b78f8b1f3200bc019845b08e23ecc7e491cd25c23d0c77981cd0eca07d43c0403380663c740148fa500560a4c7b78631053239e401782971f323e2c125803b1f66016c4b08ec300ae1e048808cc300aa3f447df86bb083d015e0148fa5005e195c6cc806680ab00a47d2802b05263dbc7c582991cf200bc5f8403b80560a4c7b7803b0f02431c880811500560a4c7b782991cf201947df403b80523e9401582991cf200bc7c58657087d00ce0148fa500560a6473c802f052e3e647c582931ede074c4e587c90f0a1d94779820908b6197a015cf8b00763dbc01992af1cf200a47d2802b1e3a046477992e11f66116c02d8bf7078202347cc403b80664abc73c8f8b02323d54779403380664abc73c80291f4a00ac78e80391f1635a4779803b102e1e1c3b2403b80762fb49578e791ad23bcc02a803300563c740148fa50c524a8c7e4872d1fae309c64a845b1ede3ecc03d92ec80774abc73c80291f4a00ac78e8fbf08da015c01d8f99090e3dbc7aa8fbf255e015c73c802901663e9202bcfbf1cf204947c5403ba55e39e488b8f4300ae00a47d2846d006600ac78e8039010a1e048638c27011900ce9578e7900563c740e981c71f32445c7a1402b8cc600ac8f08e78805700cc7df80291f4a01fc017846d00563d0c02b803b1ede4bac97693031f3201cc7eb81cd0c8e18b4042927f0f0100ee0158f4300663efc038803b1f3101c60148fa508da36643c090c700cb00a40f88fa4805700ac28b866300ee01948698fb280cb01dc9768f6f222e3e640148fa500663efc236824b00b601940388ef2809f02c4779403380663f243968fd70d923f4439980ac8067048473c80291f4a00ac28b91891f66116c3648fd10496147c88b80771f324bb401981d91ede3bcc640804e824300ac28b8377246a3f2428a851e822b00a47d286c91f1617a47e8408d8e5e3f5a01dc0291f4a11b401d91171e861cd439c8fdb0e5e3f242e78fd7039e158a038cfbf023603ac0148fa508da01fc046402b80523e949578e79005601c47df86470167) (ReplayFast.packedGroup 6 0x24ca027c1b10ad605ec42f4019803226fc484820925f2261402789c7022a266c3ab83890b7a08ca08acc1b11ea093449185cb0229093602789c70b46109c21282070b7e15fc3df9126841326e410486f3130a0a144cd875b009e271c2d1824c850b0fac94488f5050a205446542a189c206d40b99242850b013c4e38757119e013c4e38757118d093602789c7084e10943f383971a22232c20b896f1246081c2df867d0fad08264dc804f138e168c210842709e220bc4168823112a3c044cd82090fce232c02789c70842108c9b088f524f6269a104c04f138e168c3aa94cf20d6258a00cc019121106e614b84f6803306e402785b7003228643f380dd211624ec846816d028a093448f85c1136225f41038208849b055c12689150eae0a120a2c223075a0a5c11b868d035e051404e429781f603dc00e4285884e246c1358912849b16ec10385a3049a0b2200cc1b903ea16ec00c8c1b050a168c14b88b7049b1d5c1264297840e109421385a30fee214460d82310ba613244c542858032437c60d81f50b760a5c1478915121e0f54142428f82fa0a3a14bc17d114e0a3e110908d054100660fa828f00322304453928911660a5c3aa875724da22da00cc01913710a162d18427084a1d5c18d92710752447a00cc1f50b7616dc8359289211a00642d18421050a08243798d0710ba3492142c421084e25cc923815709e6131ca6c40198b46109c212875704620a14938885b129e0ea43be8018851f0a3c0fa42cb9d92213a147c2070b76168c14742c9931e08244b942a986360fdc7988ffe85431f7c1d780d112aa027400e83ad0ade0a767fd82368533100c0438236852f169c142405f8636017a104c421084e10942d386f3041106e60dc88f4849b109c212820724e106e60d081b88467168c1ea8427084a24cc1d49270837307d40dc890904661d54126926d124509360fa8423084e16ec293877710a608c44cd423383ea108c21385bb0a4e1ddc42985a30ba908c62d187570ba906e62dd82070b4606e20fac04f138d05162c6814480b303ec02c411587ce100408a404f80b626fc0fa8233009e10944d38909049a0f9c40a88cb01de08c20fac05b137e0a5c14c85c3034e07d42d4820503710a660fa854f134d0a5e02781f50532246414b8551229a238a14cc1f50a9e248c14bc233009e07d42118425183e0a5c3b94233809e1d74260804f03ea016c2d785f10b9226fc491823322ee23d214bc19901d61e4a147c1a703710a260d0852683eb07d4027c04f133507d60fa828912120a3c8a688f4851f08144d3805b137e155c9a185b90b92248c2d5819f03710a268a688e900b6268414781f5120a16ac10289ab034217040dc41f5851226e43ae8c1b07ce16c41098423084a15b42f785f3049a23d44d385b90982155c0fa883b0ef212f4079934912dd0a2602d89be82471d640914259899a17c212ad2730b564982121c5b1275106e621384230371016607b80591275019e033801d08761432027c04f2716013c12188f504aa16bc26793b7137e269c144892284ab17242d784cf22e209642a58255121109662b685ec84874e3c2d884d301ba24ec3ac93bb0c35013e2d7804f180a15a4602854b0ae2090c45088a704b22312121c9a7098a090a149c5c9086d095612a89b8851f0a3c2ae855713550a3e474854f11d50a262ab82588487248c1fb8242850b10842138c330de6451213dd19f0a821c3c8d0424381de090a12fc04300de027a12cc5c303ea1074a31425787a60e3c9028c4a84ab108421382538b52058470b92a4837306e441b8526849b248c4668908849716bc02742498b9216c42f84243884610942e290e9045d08ce2e18207084e10942a8895d046509061038427084a15fc3df822c846720dc0fa4209a69a210a0fac4270846067c29341f184be1a1c15641eb810e08fa0f3cd1d03120fac99682d706bd07660ec903108b640fa0ecc47308ce40920eac25b239d06e621284270fed066e2ad8c3304d6225c2bc88310c3905ae03a90aa828b043493180b4826f3b4c4c141358c42364a099c3d507ee0e341ba8ce4824b1ab485e41238ae2337a090c121024628f40b48a808247057c0b18aca82432af4539816117510466374858326fd00e614889b6801f003c01c4045801e011208ac00f07910436007824081b7003c1744011801e0042065c00f0b29031600783668167003c2c340b1801e14da056c00f0a6902860078530813b003c28e408d801e13a2045c00f086902260078414810f003c1934085801e0e52041c00f070501ee007836080e7003c18e4067801e0bda032c00f0591016600782a8804b003c0654021801e096200ec00f0049005e16c826e801f250400e8065001e2294126824901b6173402c80211331003e4a0824b001e005c1248bf5119101964a0801d00ca019a038c6c905c5019e452899517ea016483587a6803b22c4033801d128206e4160802080cf25040328058803b30044a0801d11ba01944ca88fd049222ec4a9806714a626242af80710eaa1a2c30c40718b4a466c4dd889680cf23f403289950b4a237445687ab10a2019c4c4855f1bbd019e45e8994803b2504032899511fa003c00e88b500ce03a416080590371019e124806712a6236445e8d7c80cf09248504065813a2cc2030c3eb1029017e1e788f280b7)) (q (ReplayFast.packedGroup 6 0x4f2a0bec17d17a60ddc56883c107aa182c428885b0efa0fcc20693ef17650f061f483c089ef2d8418c8b7087db07d408b8a3709ee0fb418d817d82fa2f0a1f6c11709ee2dfc0bcc403056a0fb40bc802f0532021c04e927520f900be0d5816d005d13de0fa8a37083b10745e244f387b2086a278c69b21210a4e2b8829283eb07d408b84ed8ae230120c0c18103f907d65e981f5146e0fcc276417987da05e2276c75707aa233c20744eb87423baa274c3e70919132e1f2848d874245921a7c34f091912f62db90c3211a491c068816d013a0a6225cc5a305b7177414ec7b5262505f62d1840306ee4f5c26385dd10a241e416d8b712792533c56286eb25122e8c6198bbd0ade05f43ef919d09ba0a7216dd0790f56100c4a686ad087e2b146d190af174649cc84182db075e50940ab86eb177a15bc537895523d610e421d808709b6020c86b44b58f5641ca259d369022d111e8a993ce83eb045c097d3691789049e356875925a5045e544804707aa0d8451b8117096604bc0938b7f063607d4223412f8eaa2dfc266831b04922b445e58ccb017e0204262812e8967045c02384b516fe28dc18d81271ffe12cc3ff44b584960d8208bc361022e1d5426686ad0dae1a2c5ad44b3a0ea111e69a8b1a822f28dc023811720d612cc5688447118d12ce023811707e641ac21f8ad10b562c7c5d944478b560fcc58f87ff100241d49898e2d160104ce0409114824f0fdc58d4117808e28dc1b084b3099a045c125810b088d045e51b8319022e03c458d8b7f056204ca08bca370632133408b875504922dfc56880f1024d045e68c88010f5617242668759063a092408b8ad08967011c51b8361099a12cc08584b5088f2bdc0778b95037a111a25ac4b3146e0c640788b1b224a1eec3cc8019179512ce2598b9e89271a8443b8492896741ac2e48a3706322b44078831d179e2f2c9528797003302048a5400580320012003c019000d09de00c8276896300643b444af80321dc224fc0190ec1124e00c8844891b0064423448780321802229c0190ec50d3e00c876e85ef22bc05241f5a0ea1ffc65a4047951207d45e283610ebe011c266844f05ee28dc5688d11069e1ea483a931326822b6a1a7c5ab1896332c5b5428782d61b52023c361008e2b42093c12701022f2a023c2f7146e16ac023828708a61edc3d58c4b19962fec9398b6b16f6055c380831d0ada162c8f54047899a0bdc3af85af008d0a1e57b8b1315d60d3c0788081024d045e6658bfb16f5011e08583e50d5a1b4c36b81bd0cba1a2c35c844b050e029434b85db00fa045c17180e501a6011c97a92550039114e8928b9e88a3169c379943e889f34441ff83e50d5a0ad4092941927fe1b5a223c19d098a3b7221fc403041a1ab41f482b5193a4ae46ae8fef01ca020c258899c886f0fec0ce842782c2534a0fac361146e109c5e281f502162c6c07781bd086b067476c4433a66a04a214fc29f0dad109e1b088cd178910562d58c4a86c32f4c54483610eae105451b442587e644821b0c3611789108e04393568843039c850441f904e182a20ec319173d106e345910e882f22fc68c44159e6a182a1b0c36117a50f0685788510c150d8654483c106c2270451b84c715a234445d985a30b7a38e42af8bca8793157c5ca43c186c20f04200941916b50f063ad926d146e2e7c56888e116fd0c4e445831286c30d845e943bd871a353a1d4c5bd098e1d5c2d18f350bad0d861d485a306c20ddc51b83b390f62c6a1d4c36117890e563ab88cf1a310e4607683191bd10e0e18d89fc86ef1d5c5e2436197a62c6c51b836115123a5c1bb875b26dd0dde2df8b7f15a226f46654375a15e21421b0ca3716360d845448b1b0b462e7c56887d70f6e1eac625934f17650d9e0ce859886c30d845ad83e722e60ee4675436195122e7c51b87d7037a0d9c51b836101da042c76d436781da081c1cf8b7f07be0c5c158819d093e3d1a1b0c31716510d3e575831715ed0ce68e78740866b1edc3dc87890fe2511a193c68b03aa1d0a191c389064a0f4c10283f3062a0ac45924321a352449a18fc5b102450c762b6843685ef16bc2668968829f053c17b430187ea448217bc077037d0ba6041831084ab16ac3d4888f1fee466a0fac75f19cd0066174801903ea16941028427084a16f412a92710a960bda12ac1f50b7a26e4174801903ea16941028427084a09543fc9271111e13b484142f780320f8417481f50b4a081421384250ff209543d4884f111e055c45685d721061d4405b84c10dd61a6c8a842f584b64e62179c75b282d0bc604d813c85d30ba4178839f12850bc63f682e993361d5c0fa42d98e1e1c34010425580320814213842504a90b5e1e981a70b86264a022c4010b960114288429da11a0344071809d05390b262e58073047d090634f842a803307d400c890881c70344071801c844308841d693d08033006412088f50abe269a120c24100310a161ce8364848309044dc8559134d090660d899b04420f340be85a30a96109c2128757050a081c2df83f704821fe40cc87ff1d7e07f2142c221075a0a149e88922850b26fc2a989a6828b24ec06e85b7211a05b40a2424d82f64adc9d1810d0366023c0fd42338986175a057c5cb09b216d4105823920fa1a3403983bd015d0826268813c808b011411d411587e6) (q (ReplayFast.packedGroup 6 0x161e01b85410d5a28141cd825b1bfa1a2ca0d87e50559106e1cd841a88933f0c7d08c7d1f5504268cf84df036215142c386ad073a042439f87430dfe19fc87e802100121a9c21e86c30bb504260d885450b0e467c17084df0d5a4adc2f68603089210f428e810901a642422f6c39d234217b489483b70e990b861f4826501ca05fc17045ed8d5a008487886a700121b14312411d9f1a34c464e86d31f821ad435b811d08260c2477a45218e06148203cc4d90a7e01e48da450781061ab482986a72572008424c867f0da10de601b85cb041a159438084d923d616cc829884d0006141c29883788a8315042d285dd10a2216c3be83d3006e0fa41f9840d0b530e1c25ac6ad0969167637588ae8a8300dc83585410b3a0fa435682b505c6096c2d1887b151916762d185dd10f616745484541806e41ac21f85a30bba216c3be85408b3b216c3be8d188a83346455d451987f6166a27ec5a501850f061f98b1e8187049c2ee4037a0d600dc2d180c3144e287c4ef84c30b7a175c42887ab27b628a41ec83c0818741ac01b84fd0a3214242d185410b7a15fc28a83f705821ffc40090750f56417c11794ab20c20174054816502b6130c06188b9093e1e322bfc4c313e1150601b84fd0a1241ac2a088010a29150628485190f5649f42e5820d098617b44ea84d9036216cc297c531041d146626189e08a13130c51044fd806e28942d185bd067f049c2eb4037867e41ac01b8509174e2b2430583db09f914262848a9d07aa182c27ec851078316cc425433f898e41ac01b833f0ad6187c2b585a310f6180219fd06b006e0b041e0833f0d5a18642d485a30c1e156443d8b16867f3edc19f8fb70c1e52f4345841d24f2485c65b433f8d5a18643078559067d0f06835803705821ab41e0861f0b52168c2fe887b0bf50f060c886291f6d0de624582fb80e6083e2b2819528a900de01b84d90aca172c106820f080641f428c853f0b6614c40ca420f8aca13642e5820d000616cc298859d0916352c1d683b9032a5154039843b01ca514c28641958aca1c3c297406d97822e9c9ed8ac8806f131c1bc906b006e18642b586ad0b9601b415a840309f241f4a0d80e50a32029417292f50c1e17a433f86c31ae101b62a585d910b61df42b584fc806f41ac1bc80370c32083c0368194841f06c435685cb080644a413d911b0bee03940f54195878252f42bf900a80db183c0d886ad0b96000c362819509c217dc07281eb00d906560d885cb233e1504387871f267243c4a3681fe80db168c05b848f01a6039424d820f003a06542fc85590bb2214442a885b0f561e643be94ab0c1207fc03f806d012604a417d8aa08bf30fcc2d18bb1159e0e24a63403786f21ab483582c1006e29e42d4cfcb02433f1436686c51f863f1c4bd887510d2192a01bc191006e3f2c0908f1e861b156454240378d5a172c36285a9056a100c27c823b061a506c07280370bef426c17245a98b46177442d877d09f90de6835861920d60de42b585f70e6e14f47c94379a0d617e49ea85e720d6183c0d8862b0ab217647ab885b0efa18241bc88ab0b5118ae356833e8bf306442fc86299e2a04862fe812084f706c42e5827a8c4b10f42ed45f783223f042fb8f1e8c47214442d877d0765187e5dd8a7f174e2b242af88128c371edc83a87ff076518665e08ba7284a2b2219fc60f0992168c5d88b9d159e0c641fa88ed25b20cf419f94c71ed202dca5345ef8bde28d2304c387074615fc2084601962e2c140cd8a4e8bff3ea47dc845908ce3e7c0218e708bfb15642af8a848bf72c442ad8a488bf3064478b8fb70bef132409045ef93ca509451245ed93c228bca128a208bd317a42f6845911b517b67d684731cdd17a67ce8fa308ce39b2107c20f226517967e18fab08ce39ca28ec51d01a600722dcc86513c6275c0af8a228b533fa41b7901886f33d5c2a2904b06f2439c7f4459f81e64f12025c2e705ca012c133459b8b7e51fa2cbc25b20d916561c489328b2316f449945878b064af228ec51d0039161635c86ce8aff0c6459b456381e22e422b0c92d0bb11576394873706c50d2e0d1834a8a8f4ef430b8f6d203d0b8617083bf292e0dca29ec38d071229da27ec3f309fa10ac68c8b86839f413475281cf1eb513f627e8a768a77157c2ad8bc88a6f1c1433f873a83d7100c0f5419b82c6066a0ecc1d91cf914d630187048a631a54353452f89b2028416c85218872414a28ec2672461146e2c280b48a33439c98d90b28a2b0f3c36341ad836606b2284c5a310f50b2e2df82cb0bad14162ad8fca89ff0e3449944fd94e22a1418c840a89f7156c49944f98b96100c83e823b036a021a0c6c3890de6063227bc4d90b66256a0d6c1ad003912ce2b5885e87071d5c516414f829e0c2a0fac5a510f505f68c98f0e824f216c1e786da822f07d408b8a3702fa049c8a68383096615c43ac868b07460c4c8d987450dfe020c26686d489672ca418d8b4686271a2c1d191b30e8a0c4c3a14383870613da093c17d16b61334093441d84fa024ca1e425d8d160e8c12e43ed8d3624a21e0c3a30d161d0c19387452366507c8e7417d896605f21d9c3d527de37420becbd3146e0f040be85a30eae0eca1e0c17d146e2f0c58585a306ee0b6a0bec1f5022e28dc1f6841d02fa0f0418d8b7e87832f0c5b88ac506ee) (ReplayFast.packedGroup 6 0x2dba34bcaef0bfa2bea27fc3f309fd1a561df83b106c51a4e2aa94108d1b03fc343d319126919f65c88b0f0bbf0ff44a242558ffe09547ff43bd87ee0ef20e5c3d30b4a16fc1fb81cb0baa24cc2ef90a88cb7196c3d446798abe19de3ab8bba8ceb0984156466f8eae29fa331c757159119863ab8b748cbf1adc98f465ba0ea24c2141c283061d075e07c80fd003907463ab8b0e83970f4c0eb81cb1ba21ea40e8880e8cb30f541de41d7a0c20f4c0e581d71ba1194e2df86528c3306741fd86188caf157c56646559d6a18a2329c55b1d0919462af85d285bf0b7c368464f8abe2e5a325ca450abe2bca324ca4f0abe2c52323c6ab1aa509a6381818b04d1191604b813c85c30b842af855b17250c3629d830d150518fe8928a9c8bbf07242ef406d80e201b21a1c4c90685113e3ad844e85af0fec16b40178c7e005a0e5c5a5039513d62dd84f4823b0f6408e434b86b20d2a321c54d1249079e1df81e6894b15442524639806e045a318c3e1109513d62d084f48c5f0fdc4c9462d87c221e2315c403133918a62d285d28c4b0fd41fb8afa87db0e6c12d83ec8b0b168c2c2461f8b4a0f4c49945fb871a17ea30cc15f29a512de13b82ff85fe12dc17e460f8b7a174a304c3d122fd167634d859c8c030fa425a45fd87ea0c547ff45fb87a633822fbc073047502be2da85cb015e0354346421d8abe2eea0c2c5cb0542061406a80c9052e01cc11c41b98de60e2c19281630af906162e582a1030a06e403982970a3506161f58185043917d6a5c8b908a3741f41dc851b0d1917b692886ff0041176e1ed8b668b0f0f8410d45458e3e1cdc2a2458587aa24ca24dc2a50556010404f406d943a03cc4fa4037806e126c03691751409150e4ec85418abe28ca29ac4b510a1141e2838a1c8a63156c1b3452d8a6a1cf2283d12513e9046e77e811b1d05141688c94ac89bf168ca6b42178b4a085a259c5812375099e1df815504cd12062ec879b02510d0e2af848084e34c9c15540d389b2063c069809e831f010c01f850c81a701ac037936c80db00dc24d936f00da15ac2b2849b068600dc0538397073e1cc40528a5f01a61ab40c88b51031e0204729874b1ca1034e0c88b51031e020472a406d806e126c03680a680e303bc0788afa80db00dc1d0839f072e126c1f280a504e21a1433f872301a61064036810b07724fec038916e81a70f9410685cb0802034c259854284e30e7c1cb83e504e21c3c39d86ad0bea4b02138c6ad0d9e1ae430282b905ce0b8c072827081430b64050873e83ab1d0c0ea874489674b8c29f449b8eb600da0e0c1c11c8e39ac0eb8e72891f1edc83a83bb8f5641e4427883e86f31b843728740851b487c146854486ab1b5401986b8868700dc3ad80a7006e1d6c1cf936f0d5a3824675842106aa0ae497586030b090c9e2df8e2f0fad0b86535855914d1075632182d881a7137ca168e23004101b600491a5156500de0368383006d01b635680370b9a01b40698701115e207a069c06d24a2034c2de84c7006e1d542e68bc120d62b241f0804b14fe0e742b581b303aa1504a5a85fa83ab15ac3aa839d087e0c9c40f406d81a6131c2d180370eaa17345d383db00da13642b2906b159208141708b0f1776264453f81d5064a0fec3db87bd07561eac15788ad24e602dc0ab91eb0dfa1bdc1a1854102150d0e2b284d921aa10ec91881ad03fa0bde1d1881e85c32b242b285b309b208342e58531041e06c44198a7f0dd6312c85c811c80db034c263906b00d904ce2d285591ee901b65d38ac90b5601b45e094b50f561bcc29488510af2174a08ec32502be0d0a084c47b08de3a42069c757006d012e2d28ec0806f17dc09980d3009600dc1f486ad0b6634cc1708109023a429c24c84d90aca49aa170c3790267034c01b92510b0e04ca0ead313161d04ce0258a2d0d5a00dc069804b0212172c0ea856b14fe2eec259813283ab00dc069804b178207541ce8327169507562828a7e8213042c2ed8ef481a7042401b8c9d01a6136492887010aca141a069c04b01a628b2090c559144d034e0258037021210fc9df906b0d5a3fbc15a82f7257232741f492510106168c353916b00420edc1dd867f0da2131c21e849b091e175c42887ab01a60b84296855d0bd2055ca7340d38096042401b8c9d24a2020c35384c705b21ab495c80d3056a41b417b8597058204840d6900929061512090ca79024104262f6803709ee012c51680370bda15ac1ce804b296a075408485fa83ab1c6c0ea8b4a8bef012c51645ed806e17dc02586ad0e0217b22fbc04b0bee28b22fdc10b0bb63bb22fcc61d104e2fea2fbc6ad006e012c1608a791776132409087290bdb22bc5a5412182423eda2edc0ef01e22bc22c3cc9d0a83020c35686a70d9e19fc01042f787d24252025c04b006e327483585410b46494404186ad087e1a9c95c94a3004202dc33f92790982175c42887ab29562792025c2f70096152c2a085a30ad6161c08585db1de9161e35680370a82172c50284b3a1a2165c1dc8de085ef1ab40258541006e1ca42f642e18ad61ca417b404b8a8200dc2c3839d00960c9c50241b38dfe1a143a2404b806e161c2a0804b073a4adc170810b0a3a06cc10080931409012e356839d256e0fa40d893d50966515c0bf801d01a6012a2f6c8af1409176e4e694d713e9)))) (q (q (ReplayFast.packedGroup 6 0x2ec06783f5094e2b0453b8bb320d616ec2aa85a307aa2dbc18a911e894f0fd45608a770f0a168c1ea85bd176214f427d43a98eae02ec1d484a707a616941fa85bd14ee2ecc27f855510a2215449987ab20f2208c10d90611e02110c05b815703a61bac34d8a6f175a10c445443a981760ea4253c5bd14ee17e45d843a98b4a16cc26c8a770aca1c3c473439581be1ab4a5388ba85b31eac83c8394817702ec06782d9075203241ce83d30b4a046426880d50eae129c46f88510f56086c83080b702ae4ecc09f814301ee03ec04a801d049e02749908155075a489a253c4a70a9a2e72253cb990ab22e5216cc0cf01760b641d4c06115750b6605d83a907e61d5c1e984a705b2237a253c3c914da154c53443c98aaa0f220a8d25502ee05448f543a98eae02ec25388df0752055c3cf82e0894f0fcc1e982d990b61df416c43a987e60f4c83087ab10020b66206838d14e10b4e12d88ba850b130c5e5426587a20c5416940bb8eae02ea129c3e901af1ab4268935b121a1b5c15c867f0d7102ee05d80cf01ae046606f83e90d5a099206bc0bb07ea033c129906b147e035c20b8ad081af0e34646869b24a2037c1f4935b0c8e0efc15c82b705b2008408c866701ad094e05d8253019d035e2e583e905ce035c1dc8284841f172c3808565041e13640ca873b036e43f429f425381be0fa435684d126b643442538e2b01ae191c1df83b905720adc21881190d721994333865d0dae0a142ae83a914be094c2a4455d852e04f4901823e84a7156c2fc857904a5152620b8bce87531c0426e81770aba47aa142c2c900e6152427082968233037c26886ad121a49e433f871b0e4e046401041f981ee03ec3a683650752036c09881ab03f107ee268946a81771d5c05d40d5873a26cc872856f2102026c40e40c98ad607ea05dc0cf01760a14058d08b2746035406480b0850b033c05d82850b7a2ad42d184d10dba08c442887ab165a1de4a5546dd8a9607ec5bf869d8aa62de20fdc77f02fe07ea142c0cf01760f541fa83150bfa20043d582850b7a168c25bd12109862b32142c5a511da52ac0ab80b725b221ac375869b050a0ea626893b326a107ee3bf81b1012a07ea05dc0cf00c20f5405d8149956a0fd418a8a3f0b4616f432b911e81770f5405d8a65017616f41fa8eb50e0902ee1fa8315056217f447687ff029217f41fa831511da169440087ab295602ec01887ff0fb20ac410292d910d616f43fa86270dba1a7425b9120829308140a487f4872b3fdc22140e196fa332c56740cf81c20ea45c38757072a0e7406784b58c720fa41ce8abb096a21444688b96872b1d5c50e8395022e16ec5b2928915764f342a98b96872b168c02783f316ca218455d40e1872a18e40708a2506320fd484284c91759038607083a9072a0e7406783e90c7210141c189e50f9228d429a86428f93439412d8a048f8f154c51947c5873a15bc38089590e7e1d1419693c681c30e543e28638819f05ec9d18ca101c2033c2c0809d04724e740fc47c587ea0c642639084872b0e543ab840529360fd42d183d50b7a44843e0c4c314651efe3078825097d1ed60ab8e088f3f1c0495f46a384b61082307c4c70c1d105e2dd83f307aa1d5c2d1838d0d450ea61d48a710eae168c46388071062177450e43a98f3e0ea43ab85a3082e27621d4c5cd0eae168c4638807106213fc1b08801071a0fcc1d485dd13ca244451a85b30c611e9e2af8946875317343ab85a3118e201c41884ff06c20fcc1c692f9075251dc2de85848f3f14f41ea875719c2201c41887570b461774512479d89a2037c35689ad11751e5e26881408f2b134406e813e84af16ac12b479389a203749d947918b560954643940b298d019e2d980668d1b10043ad841907621a323c7c4d1232d1e3616287888f0f1a6c6f8421f82ae087a3c2c059015d1e06084878088d30ebc0aa410988d20424238446988d211d423b8e948f073a8ca4484631d311e067498ea08297052c8af40d781ae3482133c6650041099617282e704ca0ee415b809d047608dc2c580fb0e9a099a3bfd3d5256e0a5a058c09d0b06160411d8239076e03ec14b80b102a91de605b93b286af0d5c28642c387ae1fa416187888ee70c5459a476d81b61db23b8c325167d15de2bb85268edf1e842bb944284db303c13684aa8edb129c254843b091600723b5c7dd23191da62a8893c8ecf0e3c84c86e28ecb09ec9ea4763877e0cb44d14025856a00923b0c16f03f1009649a840301fe06ac0d7868d004a1d723afc08f00391d7604d81388e9b05bc0bf801c85670664906427787c20c940ad86ef067a1bc43c4837b056609da123c3891769091612282470fe917062e093b08e631a1404145f78b9617da38bd17514bd1aae34286ab0dad14a637985288e1f0f843ca46e18e1e112a1aec3f507120c941ae86e088e340a482384711d451c3e326866721ce0c3a0a3c3db00a5001e0a380068e170e2c36dc6db18951c161c685848e0716f411844438b4651321a7c443088a0d3a372c2bb00391b8e1c783cf08111b861e883f512391b6e0af8cd48db3068408b46c9815a0892363c441160d1b0e0de8f3a89ff16ec49341eb8b76155427f418782ae061c0ba81df033207aa35fc0f327f91aee59b85fd16591a9e312842a8c13182457746a38aaa24ca34fc3d1079e) (ReplayFast.packedGroup 6 0x55c3cf8bc1253229fc1ce856b103e1a2c1da874484e309c436a414987761d5c0a4421d8b4214c20a4d2f90b6e0fac3308bc1032e173c2ad8a7f0c3a05ec0a48382832f449483a884f0b4616fc29585d28293089405b88d68047121c10e82d305c2008c27b83950b460f542df91251b5e1edc83a83150f5641e44278ab5032e2df2011c63f090e087417082d307fa02ec32580230f3e055c0a488ed062a3ad20a4c3d5029118fe10e82d305c2167e2d1859e890f0eec16a85b725f20fac10e82d305c2168c2cf854b00464adc1ce861d02f6089406880e3035a07fc04989f91b5d008e2d1859f1b5e0c5401143bba5f20e5210ec2e105a618fc10e84f717820eec1cac63909a20e521ddc5bf224a2dd456487b720ea0f7c1dd421d94fe0874243463f85c24be42d18bc10d7e15645dd40d787d2035c31c44878b461afa169c0bb03a20b8405d8487022e2c2c16983f50b460f542de912109862c4a243c0bb090e1e7c0ab92f909ee2c3c32485bd0b46175442887ab20c22a72292cae90ab22b9a1cac3950c71121e05d82e1161e121c29284d10d2e2c5c3ff90750b7a18b431f4697872a1a5a292c5a3006e1492243c061090d19c626883948ccf48b456c4487961e168c01b89eb1082201c41885bd162e27d42438b1485a70c5456d82d315d5192e1f4863926b6037c26882b7027e4d7c0a14197832e1d3a292c9f5153a41a457742b3911e225c83a877b045a0acc93944af8b7a23fa170cb87049b0b849b4824c890f156426485d282bb153426b815d0dda0d3c25785250e12121a25ac1a70b31093617083c9049a12d417a8b36896b12d40bd8e088a6b0fa429a8230849b0b84333824d21ca15bc4d9881d08361964338424d8cce0b845c886a3049a2e745cf83f70b46192a126c56b049a2e745b283f707aa16fc1038abb0c5a408412a840f20ea1aec268905f045e026c1b680eb027a1fd405b82c51b851a8e33386719722168c43d8a1c8ccf02ec57d466588361966686809b24024fb2325c54d290d18762b5824c80bb08bc003c05d000e08622bcc74d04050b865c3934f01761874170875714cd0f263ab8b9085c31d5c57885bf0b46067449883fb0f6e1eac1708ab729a62fec0ab8b8b0f3e0f242bc42e195e20fec0ce85a310b20b842bcc5790b31187653880bb0cb218745788a910c960fcc1c685bd0c3d187630e86598b7e19941fb86588ccb168ca6b855f171118765788417118e2bdc403883125f216f430e8af48c8f130c2cc41bb8b4606ea2bcc4c31711158641393ce81ab130c2eb863110a102ee06a80bb12a22e1a05dc0d501762e420bac05902ea08dc901813a8a9301342fb43318dce0cc2284c2ab00524b32224c4491ed513c6220903489070a940148b1881ab02ec06a8ba709060e7c5a0448381aa02ec8c08ba688fb1c849fa857287c7131c28440e7849e4c82070c8ad233602dc27840d58176038407392cf01a907e699386d081ab0f8c23e87550a5603245e2811901aa2f042a685a527ae0e7441c85d10dd6214483c919b0d3607e40fd8b4a88fb0324268839d09061be423e8b4b076b343496983b50da9120e23e873d0c261b5223ec68b16950f8e0588ac881cf254405d80e101ce11f401b83e90c72120c3aa87c51782153451685a50c1e21443d583e289070fa4516839d0b4a14d42ee447d81ce28b44708b7484a7130c2a985d081cf25449448ac881c302ec07080e712a2018456440e781c202ec07387550ffa094a1b0c4c701e224b43074253817629fc05d80e101ce0e0c5648361022e15542d185630c1e21543cc8b4b0d4617d412943618b460e0c01b92f90bea2f042b1855b0c1e21543cc825281cf254453f89510b9a28b456480e706c218e497c85f51782156c2b184c70ac202045dd40e7945a11f435680e721a22d2a23ec5a309fe21543cc85f50ac6094e00c8bba808b16dc92380450445038605d80e109061d543fe8a7f0eaa1ff4129866107c21d543fe84d108fa14ae2618bba88fb16f43aa85a508fa0ddc1078ec11781083e2e5820d041e1d24244910888fb16f43aa85a50aaa174c427885110aa20d43d5882317f6533410c8bc1016e055c3808bbb088227ec218847d08fe19cc0e38b4b0a560e6c8c5448381c202ec2bc8951090512a62d986311771120e2de85f917821c0410e84d10b660f842de85a50baa213c428885521921eac83c8631104622b49398751178a02dc0ab869b177612a453784c30882120c218847d097619cc70a40e1817603842a48951070515262a4857992a229fa2a4c4c711c203843aa85bd0a9218a42aa855f0c722de22a4c8510f561ff45ba83e3915a1ab486e8b4a81c30384516840107c60e5e8b98a04872715042ea40e18b7a169447085dd10a21eac83c8393072e18e435689510aaa2d2c85280e0872f16945ba83e10bf222b493987510e9e10041f1839716fa02dc0ab869b0dd645cc338439394ca29fc356913f0726297a070ca1710a21eac1098bfb0a9203845e083930c0115263e18b568927153454243a98aaa154c54140cf8c4e124a05dc0cf01762e1a01fc03f0285033e3ab80cf0752051405d8ac10176033c1d484fb09a2152418a8b210abb026c9cc81fb287a4ecc34582dfa64e0b7a2a4c5bd0b4a0fd4a5d853f89862eb227dc4d101be4ecc3ce44a78ae61d121d4c7570752)) (q (ReplayFast.packedGroup 6 0x16cc201826300260c0c07483bf0762369c99092ef103a00449c084aa885315942ce84f886a74ebc428434789862d4200bc5b3068e0d4c00b881d167a144a1e3c34706a6005c336435b8b6610ec0c5826306b34d8c289434d96a22d6c2a98f03208e41245548ed10152188447d43058b3e007215ec3b1060909a62d9843b031609a436982bd0a26136c4d143078aca16740db43059b1e18d41f68d8686071b94043823189ba05dc11842c98e02100c10685cb0aca054400180870bbe442215ec43b0316458c53742618e3e336211ec97f027907061d883bf06c61b4c15d83c708060aac2d4827d28a2007208dc27f0d060aaa01ac5730e7500a62018263046d0056199805d0806173400a80ff09a200a4345839b0cbe19d40db8573006a1d143a083ed0e2210f4196811b08521af4299411b8cea01841d88363225624d201ac6ff0df20f1404184288053005403084d10666017407f843f080600a408d803523ce0efc1d882c9256224d208dc11b01464ddca4692948237134406c813e813f118481d40358dfe1be4395872f01061b52014c33300ba005407f8796802b0ccc02e8403006a1a2c001801505aa00a49b9809e80530b541cd8403041a333c15682ab04fe09f40a5811a802b0ccc02e8035073617340e08029022e15cc370823d0d76027c00a806b053108f61cd868b06661bfc37c80831af2126c04f827f12fe098c02187110a3e1122014c39b0d16100c2e5925109f241f401486bb060e0c0c13f85ed00ca1a620e0c33300ba34442e68003006a0e6c3458403041a333c15682ab04c24bd413f90e709f217a408b8573146616ec0a587410e220cb426385cd0ae6168c2eb8a8310a2216c0e0877d06b21b320a5c6f906b60af208dc90108461622062c43f0e3a1ca40628087060e138c03286d0818b100c11b907d00260d340df80e90762138c4d18e2a806b046c06285cd006a15cc7e5411b818a0ccc02e843f1a220a840528f8d1cf6526430f85d910a21eac11e86510102537418d8a54818b052c1f5833300ba10fc06286850cfe1cd4360872712d6363a062c14b0a721cdc39580a50666017415085cd006a2814199805d05aa16dc15083eb087e179406885ff0236040c35c80c50d52068c18286d082372c8c08d8e448bff12643708ad516a117961f582251c7e05cc0434539866601740a585e505aa10fc05682a10b9a00d429c8a048bcb0fac66045398ae6335a299c4b320f908f64fb8a0113b63ebc4e7414b8666017421f8403029619fc39a86c10e4e1b746b8414b814a0ccc02e814b0b9a00d45028d11087e08f4299873719ae3e1c8c386971cd114ce199805d0296173401a8a051a2210fc3259187171a15cc34b423d822e16ec2d185cd006a175442887ab0666017468885730dc2187c32886970bfd052e199805d080649440a586850cfe1b041e28d7082970ccc02e8d110806172c11d84f9087e052c39b80a50c3e52642ec8e731f6e214436587ab1f8a194429994dd103a012446c414b814a0ccc02e8d110b9608f4201823b09f210fc30f94990bb221443d586510a7214cc40e814b06e60d946b8872921de1792299c5e90a6639cc7e184731f4114e636293eb0bfd0c16201820d0202040c18285388dcf1cb41b246e588064c6411b464b880641f411b85cb26320ec432542c980824f0a0dbc0ff08064b6c0db81b50592167e06d859e8ceb025c33a40e787da363c1df832d194a0c42056c3eb0202040c05680e68dbb0efc1d886348da70efc1d892248d9b2ffc4638ac28c6b18d46c746c78986151a35dc261237d1ae608081030b1203141cd826e869b053c7f88362857b0d3415e428b8dca0a2a141c6b705051a8e1df93108d2f130436685d90dc202947e188511f5639cc23387ab0ca11a4e1ee85a50431194652b8b43169a4a94553464b84c64dd40a7c3bf029d187e2e684c7246627fa2efc48b059116a608181010806083415682ab0606098429c459f857648c22cec4d919a10a8620182a105aa021c9ab82c887db181c6584231a9160d920cbc58b031610ec289405da69e177c3ab802305c2065c2ef823107da16ec02e885909270fa41ea8cdd034e28fc3db85a90c5d01761708023032e177c11883ed10b2168c4788a6500ba28fa1f6c4930b3d08c60cb80bb0bbe008c2dd82e10b3a292c38082310aa62922118c3d50b460fd4118911f10a20c5483c8a4114860fb4a26459d87aa168c1fa85bb0c861534428911f20f20c54a2691311482167452145df94fe065e01182e10176177c3ab819685bb27443dc87a50f6e20ac16e41978c3e15540cb42dd85ba1c1c28b85cd0d264ed41c386eb0c7f15cc39f461f8bbe145c0de81a10c3e2c2442c8701152a3d043a58f3f160e1ab457288e1098627bc2688f388c3f06842d185550b76187c2e984c3160d187e26b85550b76213c41a86c70a4d177e20b8b0f0b46177a29accdd148d14c63f3811680474d3c011448f8d161d12243c6d30daa0eee33f806485eb16cc3188dfe80bb1d5c1e985bf07ea17f412a88010c5a41d43d5805d20bd0b4e17a8ade8293187c1c3853480470b841698023178a1d5c0a443b5898619420a4c5a307fa03cc142859a81af0f84247402385a60b8401187570292035a1cac68b04e1035e3aa85a324a2173406b8ac9224a19841f087b711c21eac1c1821909a2) (q (ReplayFast.packedGroup 6 0x4c1ce80e904f2046c0f4844d01aa3f647cd8e7b1e3e3ed434581351f9d03560f490b501a9046e3b0829881ab09e41ce8403035607a4043869501aa41f2074c01301f20e7437f86f901d21cb403d811b00c903e60098403073a16f42d180f9040608040b7817f035e021c14540f98a9600d42ea40c58a9a0312074c7010dfe100c106872702360ab40d1814a81ab0ba42c594be80830d94020826f255a0fb43a0403590a21eac5028035165902d650080b50bb903165178acb1bca2dda05ac8510f56281401a8b26815b093c0aa4035a79e2ab2009c01100260fa4199805d056a4d6a008c01100fa00d2008c011002618e403e80ad10b22a14321884f20ea337452740ad80fa004c199805d002218e41f48d11015a293c2dd8492815b14d451d90af0f6d01f605685cd002601f4199805d056a1ab42cb881e815b01f43aa801306664dbc02e4035866600d402e4013866601740098d110cde02b400980b507522a2205ac013002202d442c85a30b66293c51f8a830b7e035205ac30d015b0ccc02e8d11002619bc00985a3066601746888011149e081c2df83fb0baa42a4428907914fe29941ea81bb0b0a110c1b6878c80270ccc02e807d0026157c688867681131d5c5e0401380fa02243ab833300ba00446888859250e055c3aa81d100262f041bb85a307f60b72009d2510eae16fc68887550b9a2f041fd819d1262004c3e687b909820e1c3d2881f03ba1a2c03f84870dae0aac66783c281130ccc02e8d1100fa168c04485bf015a02d406240e78992005a062c377033e19dc1fd8646816b1e7c331866102ae19dc2d286930986536a056c33300ba01f40448d110cc21d5c68886631782196c7d7408980220ccc02e8d1103a201f6044807d07aa02b42df83bc815b0044324408980fa009c044885914f10226013807d0aaa157c0088b0712621edc53c84a9158501f626f80270022168c4858b0e80ef1344243402d953a27d49e08aee80530fcc2c84015857603e424580cd0169004e1fd821c80230ccc02e843f066601740098701005203fc18380110736197c1b4844b00590046009833300ba00a4008807712690046008875500260ccc02e80291a2219bc18385bd09a2216433180ff0e02100c134801505160a0c03e823f015a022424340ad8e0209a41f085a50c0e09bc1b2815704321eac42883b50ced02263808ca500ca079c39f407d829e0af498c40359a2219ba014c0110eaa004c199805d1a220e0c3378661041e16f426381170aaa005c42c8662802f158431440138666017400980110eaa17342688159006a005c1cd8028802f0ccc02e8011002603fc20186870b9a1d5403084d102b200d449a82632256005c6b040358dfe1be4041848680270ccc02e801302060224008801301d6009c3378661070616f4263866307c23acc025831b1781009e1998d1100b9004e0088755066601742018dfb0b9a004c1cd881e802f4ab413783ed0069004e00887550666017420185cd00260fac1508017004e00a634584a6804f039c31f40178eaa37ec2e686ff0df2020c18883c50cbe207a009c0110eaa0ccc02e84031bf608dc83e83830b96098c00980e9226a38f2008c33300ba10fc00840158b6608c2008c33300ba00542d9870108060834008839b004e044407f830709a20d6c00b807724aa08fc145858b0b1e0a0c03e850f005214841a48351078a4fd43918261094204f47708347069901f639b87250e721b5c37d806480ef08342018701073603fc183835b09a2005c98c8d6104221e5a014c5b320a6416c05684a2804f004400a85b3066601743808403041a009c014808724aa13740bb8151046a144c39b8739000610e424a84910dad00a62d9843b031643342898263244d009e199805d080608dc199805d002a1c04008839b004e100c98c82bb252e00a403b81891b92358203bc0e91c7a2812014c33300ba005438080110736009c16492970dc2100c98c82bb041a0bb439b8739005206246b0881d03b100a60748f8d1dea3f3c1e38ec511ca3dc2013c5b30876062c866802880230ccc02e80150e0200441b482c9004e03fc370802d805a4954182809104fa01f2016c0ff0d161c04201814f005a0c2c03b81bf02ee0d941488796805b1c041d883630422065a013c33300ba0054380801106d20b2434585b3041a009c0808103010e162492a84dd02ee054411a90b50a2600b42848003092a046c0628270804f0ccc02e8403046e0ccc02e80150e0200441b482c90d16100c009814f1b8a03a483e858b004e05448f59203032f221c15540278666017420180150e02053c83e858b0d1600b42848ccf038238f403b83111466020ca148e7b12063f3a008c33300ba00542d987010806004407f830709a2065c11f858b060614844958da70dc20c448f38083065a4fd41a3832b0d82009c0e78a5686572d44a44855316b50c0e199805d0b9a005400880ff08061c04134819724aa0a2c141823f0b16134418386e103ce1aa49d080650ec60d946d3942908fa14048f381d983b22d420f3c58d0966530c88241978666017400a801108061c0407f830709a2053c98c83b10dba369c195836301ce207480092030d8e2d42056c4db00c900462d98701080600440c482d503ce02b41b29319103a0d62008c5b30e02100c214801124aa08ec0cb82988023) (ReplayFast.packedGroup 6 0x2b4456493d107e24f5407d81b1015202ec2d0856b051a34340bd8aaf01aa05da0bdc0a90176168455d831502ef1bcc96c416f815202ec0b3c5e30c8504862638054820f153408b40d78a9a0a0206ac315153d02a604a893501fe06bc0d580a8815b1a5405640a981b60822002c5a301aa054408380a90666004c002802301760934090854b01ae15340b741218b76059c2ea40d58666001405d80a902a2041c00980230b76093409081670baa190c2a9816f21ca347412880b701aa2c1a0b7c5531621059e42d877d0bfa2c3a090c333000a02ec05480230242154c58a41218b76175442887ab0059041e0548333000a02ec57740a9802602a4713816702a20ccc00980a902f60014011824d0242154c0b7893b020d05be8728d1d04a202dc06a8bba820f153451a8ded20ea1ffc2fe810682cf02a41998013000a008c09085530a9a27745bb40a98b4602a206bc665127102a61998005049a008c06b815102ce152c009839d0a2e02ec0e2816f03061c0484081fd00d602a20b7c1670a9a041c56783d5020e17f484f800682cf0ff4a4340d78666001401185bb049a004c0a88b7507aa252c0b7856f1272106c06b85530cb2283206bc333000a008c2dd85170baa059c06b416f87fa145c0bb4151a6d2004a090c333000a1afc12640d58bfa38cc1324035888e37b2003c5a307ee16fc12a880f20ea081c1178245000d00160098005127215bc380839d030600d427b841d03fa02a60a881c2800b004c002817b127600d405485a301aa04840b781170b76062c32185d7098e27ca0c5c85b0efa046c4fa416f802600d400280a9073a0354090856b02de168c2ee89f482df0fcc202885b0efa3ffc0bf89e6824300d40548aee81ab00d4054801301a34da458740a9802600140bd893b000a004c71380d501a2045c09080a881ab004c9b480d482430fdc66e81a720ea42a43ff854d023628d2083c3fb034e234c5e040d18b46004c0028121020e15ac1ce92b702f60fac0684107802605ec2b592510b7e1a2c85a808302de1edc83a9079109e175c26081070da105be009839d07ee16fc0bd83eb20be062c1174121802600149b48e2701ab05bc09083fb01a904860908a2881ab004c0028e2701a9062e0758199032e07fa0b7c01326d205bc51640a98b4606ec08b818b07ee521c43d80a882ef069c0bb90a88317004c9b485a3031506ee0dd8b2c81a30b542db9321044a0edc1df80d101c606b494a81fe837700142d19251002615ac0bd936903160fdc2df868b216a020c0dd80eb290208bc26087b70da241e408341bb802600140bd90b5073a168c1f5865f032e0f140ff82e903320edc82f8c530f6e1bac4cf4197a16a197c1e2808305d20c3c1db897f06bd062e16d8a0a831321ec509417fa56e05ec1f582d50b6e089406880e3035a024c0ff417796fa15345bf416787ee004c1ce85bf109e214483a87ab045a42ec83040d78b7e17544278ebd15a1001601a80d715de035c55a80d716fa0ccc00981c50b46035c0b380050ab22de20b3c013273e2dd207cc689199d02a65078559141900161fb83e10b7e081c2ea93c5215221443d590791ab6086410d80070e9e1d440b380a90c4e139c002895d10e6121435040d7806a03e454e80d70b4605dc38183dd10a2216c3d590790efa53343a882cf197505de009939f01f200d458740f981ae168c00982070b7e1754427885120ea41e40bb83df0ea24e7c07c8ac882ef035c2d18013273e0e741ee85bf0baa21443d590790ea23fdc8ca94cd058e213c83a820707f6337485487f5178a0db42b58ff281f30fdc8ca858502ee417a06bc0d7006a2c5c2ac8b1481af035c56780d70ab22b3206bc0f90b7e081c2d180d703120fdc12a907520be08bc12a83dd0666004c0e289b5000e1eac3d9880111323ffc0bf840c831334445e040d780260e741ee85bf040e152c2ac80d70c5a062c0cb83f704aa417c7ff840d03120acc04d94bc832f34445dd418b8b7e18b406b8d1100260e741ee8207144e0fdc12a905f1ffe10340cc8189134a07f20c4c3dd02ff466c0bbc2c5258d05be2df829d0ba9053e66e811681f312e407c414b8b4604d643d8ac882370c6c1f98ffe81f3046c07c803527962a642ac8a96823700d429280f9806a03e45478d11152a0c6c1f984ae81f303e4081c5bd279903e601a8aee81d30c6c54f40d5898e0b2a062c1a70c5d02d6375949c806b00d405a8013126a06bc0d580ff01b61d7205ac013006a02541ce8935035e06ac20180ff016a080c0bf828a816b004c01a8095073a24d420180ff03d24c641d880b4812b24d40d781ab01fe100c04a809b051502d698c86a30271010608081030af100d600992890806004c1ce80d5006a03140fe81ab0082026404e8087057602b685a830b05d20a4437c83648083004c06a80c5006a100c9e88117073a24e42d18041015a3f2c2a680b4818b05bc0bf80e8815b0ccc009840327a2045c49c803501aa1bac37f87270f1602b4062816f01d3079414c40c58666004c20193d1022e0e7406a803512721bac39386ff0f1602b437c808303fa0dcc0d5862a815b010c91b84490aa6031201ac0d50026100c2de854b03e607b42d182370476175408081030b1600d404c80ad053103560098403073a083407c80d5040608040bf809d05760d2c9cb40d581f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6e62d9876c831b52dc2fa41098a9604220c4c79d0f1d049e1fb8126808b0f9c022417785c22e120b6c2c1000d01f60e2807c80bb0ccc02e40238666008a0a9c1530661053e1fc833482970f6c0dc40a18aca0282012c0250175030e1ee87ab20f253345298750811f0f642d0816900a1001e9b4800680a316fc1a985d4800f030c5ba800701860014028808f145a182c4289079109e41d45878ba70b4630cca678bc10dd637dc0a740c38186182c0a540c3909e41d40a580c300a23804002885b0efa05da0a5c08f1426030e06182a9011e052c08b8007000a28942d1816d146a37dc37582a282db168c002808f031a28920a5c0c3011e0fdc2d18a330986154c25a40c3811e030c2d1831b07a2046e2de84c70849030e02880050b7a27b42d1857f067d023e0038a19011e01442de8815076224ec0b6908d01ba00142688793018603ac0eb8ba715ae2f04619888f20ea241c117410f902a0ec449d816d211a03740eb814a811f001c40a83b1127605b484680dd143216dc028811b07ee168c0a580eb03ae166c2608143011e4e1c087414ba4620074047813882370144003879315bd030e918875f0275001e00380c30236052c07585a50a5614620bdcbc1284a2e9a0a5c0c300a216f408d85a5000a2bf457281d907b2134458384c30bae21443d59079299a1d444b880b70d3618ea093c3fd1721046e56480c3800e03ac061811b0b7e0fdc117907504aa030c08d85bf000e03ac1fb822f20ea1ffc0fa8127000a1454504411b824e030c2d28051023627a445f817b0237049c06185a500a2046c40088070f5620c49e085bd0afe175a08dc051024e001428a811b13d9049e0618007024e16fc07583f7045e1edc2d290750ffe52040a583b3000a130c5b4414b87ee0f4c2df80eb045e41d43ff840f02961eda093c127018505ee028800502ef14545714127824e01442de85a50a2a201c41885d50a9620043d594ab016e41840ab85d709a200142e6817b2476303c9cc86668297169416c412780a205da061c007037e03ac2df83f7045e41d43ff80050a2a2b02003c051024e001c0618a2d27962dd2061c9df02962a52003c051024e07942d280070312001457180c313d1001e0f281e7024e00140f481c5000e07d42df85a50c461f042eb400789ca16fc1e985a507c6175c413800683d307d400285ee83cf07949e58051024e27d20f2cab503ca0aa409389e483cb014454e41d995ca4f2c4f7418b972206ec5dd4127824e07645ba84d100a24efc29585a50bae21443d5818a83b3049c56441cf95762b340e0c5a3037505de0028b04824f070409385a50b7e13440bb87ab10a2175c4008005098614545d6412783822b342d185bf000a2b0409382328387130c27841c189a2014400285bd037e16940bb87ab100221442eb84c30a2a2bfa0dfc051000a2a4c2de8a970986168c19f41bb87fa03cc261859a818b0e2406241afa0ea1ffc28a4197800a2b020c5d00d299905eea128b1682ef169480694aa81ab424486a40558ace1364201827b2251014602a80d500a2041c08b412f83162b0206ac055051e04bc263936902ee16942dd812f0bae2154411885120f21eac427820501aa01542d980050ade176c2c38219016e02e405e919b0e9e1c3c34d862709aa42443fc84310d1e1a844398b6f02b61bbc4af8b79093e0d3c2a98f7308fd05de55a80d5a6d2035205ac5a30b76154c34080b50ba1035609784c7025e16ec9e480d5159104be9b48051000a2794512812f02e32344519412f90b61df428a8a2c82430a640b881fc820f159c083406782b22eca028c067028a001402a8051017604842b78107025e2b441918b7e824316ec02a800500a202ec033812126d208142dd85a3064a0fe40bb8b75288221441298bba82ef0fe410285bb07120d7434e85848243001402a805101760f6c2d18145156a0fe49b48ac9062a12da033c00500aa014405d83db028a2aec5b28325040a4da45c883f302ed01462d9842f126a03fc04a801500ce16340d781ab013a07a406d843b00a21d74136410789b21d92033c42f126a00542c581af0356019a06ac31b1ec9015608380d5024202ec02a8b7d173a168c1ed83170b7a131c27583011781041e02a81071469048606a802fa11a00bc0d58423013900be2018299047605b4017858b08d1015608380d50b6e015460393d503624f442f3856b28720eb411180e328ae01d41d185451ebd015600281170b7a15340bd81210b7a045c2a680bb09ae16dc02a826b098e055c9238a2c824312f45168121174d05ee08b854d0b7a16840bd8055098e1f020bdc0050d3e28945b7831b2921041e0a280d4803f0c6400f40d582f6041c06a93cb16f9035608380d5146905ee567810781aa041c0cb800502f61eac4288643284a2e9c6038bb2832f041c06a800502f61eac40085150317001451293cb16dd05ee9ed8a2517be2dba083c18b02f602ec2d080d50b7a2b2460381070ee9062e0bd818b01760f3c20285a101aa16f44f28ab1003d062e1fa8aba8307131c4f2417b8b42179c2de80d5020e17544289079000a30cc560417787121e4206ac0d502ee05ec9b480bb178208145ce835d16f905ee06a8ace82ef0354002809501fe16f456785a51762050409c84c1016e175c0b7c82709e5035605480d5284a02ea06ad36902de) (ReplayFast.packedGroup 6 0xee45cb82e7045e02dc0b740e7806a2bec1008b6528de4f3a01ac20101ce168c01a8a9d1bda41d44278234806b168c3aa8231047a00d410c8b16847b08645be40e78402039c54e8ded20ea213c2d18235845e2b32073c2010eaa1694073823187ca505435683b905ce02dc27987a90f5641d442887d7045e2c52073c3d90b4a08142b78517074208043aa80e715de37b41fe87b70f721eac83c87f109e64f7c05e80b9034e09dc59687530d161a6c36786130e8508be2a9860e81cf16ec01a8b150aa6039a100c02307060804200822f07ce0e5a117c201045e08940ff8023070610044f285a3037e045c2e591910e1508061009075109e08bc11281ff045616f42d185d283ff157c0ff422f80461bd41c1422d804628d2115c4c303fd089601189d88403008c28341ff804628ca0f3c4c703cd07a63eb80ed07fa1daa0f3c5550b763f820ecc447262506ce1ec833304a24a6ca6f81d6834b154c3df419788964d64306852c826f0fec0d385a30b3103661e79354819b168c193402788024c8a011c0232306009a03bca3f150601dc54240a792622c12013c02326d2004c5a080270b9e04da013c0230eaa029c1c3802726d21f9c5568a5f24fa1eb43d2815f0b46134436d81e300fe050c06680d90196067456f4137804e008c9b487e709a2004c5568a5f02be3c540c885651f6e157c5a8402780464da40138a890fce2b440098bb324fa1ea483a8197004e008c9b48013026e1d540f484d1027606945994197a98a449c58d413785da1d54013802326d2004c0f484d1034a2d6a03bc4c30265008e3ab8137043a004c0138377026e087492880230eaa15ac1ce81b3010601da09bc1970046009c1bb8663026e19bc268927d0f5241d401f893103a206dc07f80d90c89075601981d483af4de49ef41978046009c1bb81d7032e087430e866e83af008c06180270eaa0ddc0e881e70cde134401f868b25a61b54354808d0ca6020c04485650dee1cea01fc5cd103d008e3ab8b91004e008c10e8137007e075c3aa8027004607a433786610cc60f6c19282b1040a1ec493e403f83ae1d540138023026e07a4337821d0cc200fc0e882071262043e10087b6807f043c09b80dd09a21e1491e8c6f102a0eb401f85f6821f0ddc013c1d926d2009c3aa81e909a2043c11581d9044a04ec0df85a50aaa2c140cf83fb0a7e16620dfc5a50aaa07fa087c22b021e0764112813b153a067c2aa893107f61ee43bb81bf159908ae0ec936914ee089409d8a4f021e28fc3aa83fb19ba069ca3883250f722a143f88a5f073e1a2c9a492d30daa0ebc3548483010609d41c293f4844b07649b4810f0eaa069452f85550b462ab40ff8b40834b0e7c34592d30daa120c33492dd090618cc0d2827280eb43cc99b8075046d076609b801303b208763ab8ba683b316ec0878663026e19bc2aa81d91fc108662a681fa841f154c33b41378b9a1d5409b881e8413519c3db41ff83421c2a0fdc4d70a5104de268809b03f60e8c1ca410f821e07fc3f3866f0aaa134428b8677026e04fc0e88127033e27443dc8777037d0806a338b90837f16ec26184410aee166209bc10f03fe01743f384d10a2e17342b986770a2e1d5409b81be83ff4da40f3c5cd0f26207a0ecc4c30ced04de22593590c1a180c29b410f826e1d54673810f0cdd065e3aa8ce702eb01f45d341378eae1554061875519ce07440cf85a307f614ac2cc40d7871e0fd42c2403d807a04dc06b807d02ea1f9c0cb8ba682eb00f409b80d70aaa16ec2d185d510a241e43d5884f20ea01f42688517032e2e9c5608b050eb617e41f088ad2106466c11581e9176202dc375869b01d62dbc4ba813d05a205d20cbc5550b76168c2ea884f20ea01f4a318b0481af04dc05d803d0b4615542dd85d510a21eac07f84d10c2a04dc05d80c301ae065a0bacc0f1dc104de1ed803d094a168c199855509a216ec28b85d510a2216c83c877d0ea21a6c0ec80dd0fce05d40f3894d03fe2dd4295813683ff2534281860883cf15542dd85d510b61df4353867c826f04dc31d417589a20094061813f02ea10ac1fa8b9c83b30f6c2d1803d0aaa16ec2ea885120f21d4434d84d103b21d6c7e59015014d076601e8881082e2b220bac7e709a200945e0813f902a0eb449d80dd02e904ee8c1868c807b079c0128013007a29da082c55314e500f60128a7f007a0f3c01285bb018a293a06bc0ff0806134421682b501be22ec35b823d061500f626880d70079030e07f8794807b009400984d10a2e04ec07f842f028204fc2c0858d007a02dc06f8a65147e04142d28ee10186370c40082cd14fe14f4208413b804a16ec51f85a503b20ea42ea40d7902a0eb449d815701ba145c01280d703fe08dc108813a83ff016454241e989a2037c35688bb0f3a0a7c0a141e78eb6432c05340f381e651ea0ecca7114fe076451f418981f649140358140804b001c0c481e9000e009411380df0d5a13440f391111a1a0bc424591ec83f30b84a128b9c83d319c400341e78b66037c356879d2222164c4ad41898d5a037c26881891a1a1a2c0fc82f083cb0fcc0e141d987ea070a012c1d9000e0ccc01282d283b313ec00341d787f22e420e1c3d910a233e442d4149960a05242dd802282932c3c58286250291062635688bb0312037c95c41bf8aa6070a0bfc39902fd)) (q (ReplayFast.packedGroup 6 0x12e3ad8f1e808300440fc8aba807f16942d08ace805b004401640358b7a153426b815d088a06a4293402da1be001a011c8cf0821005e008906b000d004601a802d043a008c008839d007e074405d8403070610fc01786610cc616f49e780bf098e1ebc00b87990a96012c08b912901d65004020403f80aa131c01f4055806a008c044866100aa18e2044c03f006a00b410e80230022015408b84f7011202842ac8676814300d4016821d0b9a008c008856b0b7e005c331817f103d015609b804b806a083a01fc03500460e0a01ac151005a1d5401a86f514ee028401f820d017610044e08ac1098e16f40258b6f0bc20494a0c8055016e085c5d8404b805a1bd453b80a1007e02ec2de8035098e270456085a500461d549e783dd0f562144307804b0aaa2ec45a0810f022d028601a802d0dea29dc01182270b7e02845b78639014e15540cf8bad0f7241d426480810f4a213c31481dd0f6a2b02050c227006a00b437a8a770eaa028417080a70f6e1eac9e78ce715810286160802d006a1d5418b82b10fae0ff407681e90f761abc3ed82fd04ea2d041cf868b0906422201fc02d160900d60168023144900b601a803f011200b4337855b0b42008c1c1860f10a61e94337816300460e0c33b838b16a500b601a803f011200b433b80a101aa00bc0e840d580460e0c33b85590b420a7430740a180460e0c26486630b7a04ca01fc75522ea00fa03bc0ef08664c4a01fc02d006a1d549b4803f07ce49b492f8077070e297c2d184c70b7a14ec5ab81630ba62d4442987a516a501de0118225045a194c4fa403fa6d200d455685bd004601dc29d861f1fc100d601180350b6a02841c1803f0cde19dc040855f01aa045c26c856501ce172c0698e7281cf19bc33b855f00460e0c04081d101de39cc776818f29e90356050803f0cde19dc2af8023070602042dd844107160684036876f03c100fe01a802d129a00d401680230eaa035408b8c671bee190437b8083007e1a2c84484970da903562b783330eaa145c189803f807e02860168eab006901b62aa8505045d00d601180350c7201b41c186630b4602840f3866e814315bc0118383005a18e401b86ad0cee131c3708553088208bc7fe885110aa1eac41184f327be02dc08f815708fe10c406a406da85600b202ac3e507fe0ad409286ad0b66113c07284991fde4b041e58153029a144a01ac023006a0e0c33185a30cc24f3c3d5885100aa19bc33c860e80ab00d4016802300da045c33183830cc24f3c3d4907500aa4c4c0e8406d806a198c01183830cc24f3c3d588510b4601b201ac02d00461d5401a81170142039c0a5c10f1559039e0a580e70f521eac83a8851030616f42638654821f15941cf810e830700b40a585650b4a16cc01181830b96034c0df860f0b4a0c942af838b285e2d441288f3c837f1d542b28a5f2196043e345810e830716f42638017262619220a5c2250b7a07fc1158fe08143008c08b802d0eaa159c1ff848d07420ec408786850d1619fc05086b51ae1043e3a2874323661bf4046807a806b4da4016810f006a28fc56685550b76168c01181830ba62154411885120f2213c41a87ef21921d5422083430ce6052c35784bb0af60a220a5cab507ae1b3c34d87530dd62ab41cf896d0e7a09d4383838b070100d62d280e7006a079c541410f804627940df89d8805b1d5c016406d845e19da016c02d004601b431c86ad0b46173410087550ac619dc0d286af2112207a036c02d00da0f2206cc38901b101b60168661005a01b43378201062e168c01682010cee0336040855f06c101b63ab802d0b46080418b806d00460334587828f0112131c379810f016e52d40b7410f8b6e088c91e83ad02ae4f4427a8116819b08040168207024e043c3eb406d840200b433088e10cc500d6413822e805b08043aa802d07ce01b401a80cd22e649b49b083f115f629c45cb84c90abe168c1b340cd80da00d459b406da0d600b201ac02d04021d549369361006a2bbc75a84c7019900d6016814b04021d541cf926d062e01b401a41ada39e4b743a1873d0c1a180ca224035805a0f9c0a582010eaa45cc1f8936124da293c103803480db008c085806d07163be20a5c02d0eaa49b40a5416f82561e6c307414b965a080456f820707fa00d610487d6805b05bc55d802d004600d408b8c0702de28fc31c8201155a0e7c1fc838b156a2b342d183170562157c0a58ff30aca2b3a0b7c02d004600d408b8c070c72080407387ad0f4a05bc5cb8a7102be02042af8d0882df301c07387ad0f4a1ea41ec820502de057c4708eb516f20e2c497416f82de299201ac0350eaa45d455640358dea1d548ba81bf14bd00b610080230eaa00b48ba80350c722cdc55680e70f5241d43eb8ade81cf16949e0927d14c900d63aa9175166e1d548ba8aad0eaa169401a8dbb0e2d00d60df8a4e805b080401183a1006a045c31c802d15f62aec0ec8b64805b08040168a9d040e0ff43eb83250f6e510455a402d840200b41ec85a5040a039c3d490750fae2bbc0b7c2b1268d039e9e093db16f900b61ec85a5040a008c0738aef005a0ac4a1840e789b216cc1ec85a5040a15ac100802307fa1f5c3db87bd0f5613cc9ef80b702ae0c9428683ab08760abc0859231035a07f201ac035157600d407385a504021d541f294150d5a) (q (ReplayFast.packedGroup 6 0x1f40088a2516de16f4263801b174e1a7c18d85a30849006e4e08003002e01f45828003002e01f400d801f8abe2eb200dc0170022137a001c00d002e009c02580c30046007c1e7820b0022168c02081170b9615940019109005a1224400819520f201e400d91308083168c1e7801103d5009e01380170b7a004400f83cf071e07142d186490229008e0068017129a007c02a80c3071e0044020819b00462df2020c0110081015601380170022066c58b404b82024d5a011c31b004501060cd8a34805b00448bf4027802e00442df801f079e0ef200fc00d1d2e0f6c00880170336168c2db81c5001a2f0400f8a2d0716009c023860b109e2144429907520f21e94989874f161e1bac2e5907b1776157c0c34027802e0e2c006801f145a168c0d0806d1775007e2d1801101862c3c4518bba802f005c009801f001a004453b85a307b6009c4a68a650636046a013c017004e028452740278112007e008801f004a004c06e800d002a29dc0138a8909a200b437586f3150a003c07e813d0122297a016c011003e00942d187e714fe004c1518a76804f004401e801f802e2762006c04b003e00b40e2800d00aa02ec1998011014e2e7c55d8041004e15940af85b309b20ca437588328097007c02a840107ce00348b98b36803f007c016800d00aa02ec0088b91157616941e0401f809600b40068055017600445c88b9f071e007c3c285a30c7228742ee818d2965012e008803d005a003402a80bb172228741e7838f098e2634428885b0fd21df42158411074e063421083411c1100b6006802d14e201160088007004a18e2016c00d005a4da4538402d805a004402a803d001a02ec5c88abb09fa2872016c00d008a00b45384045801a015405d801102ce2e7200fc00d00aa02ec008819b1739006e375800e80331e1409f400d80aa02ec0088059001a044400f801b0802011431c8019083e49f200cc0110c162ad442a80f1062e1e6400c40458022168c44084ff10aa03c43cc8045156a0c5c00cc019159901160088517038a0ccc075401f801a01542d180590022006c022906b218614c405b8555098e03c40b78481062e02045bc401b801a044402a80bb07b6168c02c801b0c72063400f85a3019a2eea00dc00d00aa02ec1ed85a300b200442dd855509fe035c427885110aa265c2b190c920f21e6441184c70e9e1d445dd86ef0de202040668441097e49ec09491e30d620172006c05501760f6c00880590b4602bc073804b01a200f4268818901b649f43d587b310a222643a8869b0372006c00680cb0b7a0a142eb40db83122b440138511036a0a5c06d8143012e2ab2068c5a3002216f44f2927d0f5621441c9404b8022015405d81c506660644068804a81cf02bc02a80bb002201642d180e707ea2c7c2de865701ad039e2d180110b7a2b2493e87ab0a563b32057c05501760f6c2d18059002202bc02287e720d614c450984ff0562213c3ad8d2f268d02be02c81c500aa02ec07380af002228b42de854101ad039e0088055017601640cd85a3038a28d45e083f50482205449d8c6f0d3600f41d689670a922f3a068c16302be2b3a057c78509a204fa02cc01100b202bc51f80e713b2034431c93cb14c903460578059147e039c4ec80110b76034453283a92799034628b80af00b2034402a8a7f080202ec199801101d71734a0c89ae81cf015405d8011284a2a142d985a3007a035654485bd0c6221441198a8281a302bc02a80bb0022016451f9425150a16cc1fa81c301a22a241d48a1681a3015405d83db0666004431888010a7a1032057d36900aa02ec02c80af07ea03441ed85a3003d03460088025000e18e44f281c302e102be02a80bb00220094003863902ce16ec0b683db0b4601645648a2d132e2f04102856f0b66158c2ee885120f21c3c3a7875109aa1bbc37887f70d1e2eec35081a500bb21cc359845280b3015405d80110b460f6c02e802d01a2035401e8059015e2a2206ac5a3003e2762068c01114fe41ac3f390c314ca276405b83170bba1e6c09540a1938229fa02ec0550176004400b8a8502ce30cc5448899008a1df453f85fd20d6299200fc5bd07ea004400f405581422bec050801100aa009402e8a4f160a16f42d180d1153a49f43d588510c921752068c0a10b7a004402a802500ba2c1452787e7161e192406b40b5802200f2050c0a105c2004402a802514e2168c1ed80b51576057c3278050816b028400882e100aa009453885bf0fce049c5c8838f0c9e1612050c5a300220154012805d0142034405a80e68143004402a80d1039e00442d1802500ba035405080e783762eb2050c3fd0b7e00441ed80a081ab1f9c008818a81a3168c008802503762a0a05ac94924f902861c780f280ab028402a8afa8143015405a80a100ba2a7400889f5149e2c1493e87ab10a21e9c58a40a18022001c31c80b500aa27d454e83e101a22c5c2b780d5161e0e843ad80a1162903563128319210a132458a40d18022001c31c80550c8615340b3885102922c141d08600816b02d402a80d1149e41ac57783170b46033458a40d180aa03440168b1681a300440038639016a0154321885b0efa346406840b580aa27d2053c2e100222aec4408a708143132405a405580aa2874044c011097101562df80550fae41d442780111d1d015600881c11465) (ReplayFast.packedGroup 6 0xc54d40d580062c0a068c003161903360018a7c8197000c5b640c5800629d2061c003175d02ee0018ba4816b000c54540af80062bb2055c00316e5029e0018a5c8143000c59f408f80062cd2044c003165501f60018adc80f3000c563407180062b4a036c003157d01a60018b5480cf000c555405f80062ae202ec003171d01660018ba080af020c1e2831080431d1c3a4802080ab000c5698bb513922f42029c06f21a501462d88ca0808b0e8c6e0404180064e2c5ae84d10ab900be0018bb4805b000c51c8011800a045c2b5802d00062f1c00281170ad600b400281170ad641ac02093d504424f442f39439075a00bc2db822301c6515c1d18010808341ac0019469006e008c5f5803f8ffe00f683a8030806f000c12340358f02042401a847108da40b201ac479204d00c60018030805f00bc0018d6c80634c4c58e402f800628ac50883151435004640f8003174200445da402d8b8e090a013c0031799006e0018b48800b000c00293ad0156000c00293ad147100162768003176a0014274801a804b000c5ae402380062e0200dc003000a004c006801b004600bc58e40238006017c5c0401b8006006c3aa8013000a05e41f98b1d048e069c192837f19ba1c1c3dc881f0fe20e8c345837b0e8609d42848f328037000c002802f163a006c009401f80062c7200dc3db0b860312003c3a3091d001600393ad000a2e1c9b480070b624eb40028ba70246001c00293ad144a0e445824017800602aa003d289000d004e0018bc6800f000c5da8005800a0c7c0018ba100060014003828f17a1001e0018005000e003483586f3211a169c272831907ea13ac1ed83330a2e091c5c088d5064a03c4158881f0eaa0e8c3458197179a153c220857d1dfe405c0ab943910ba48f4477806901c500462058bd0800f000c00284eb178d00162768003163a00142b78c05002500160028011002615c41c8810b173a2e5c03880068027000c00283f70022004c1998e0120ea1ffc8358b63289e2faa009c00507220046276800d800628e2002c4ed0009001e2a78eec800b4da40018b0d1456000c5c783fd01da081c1ed906b16e60ac402987b719e9000e0038003001a004421f80048007001c008800d000a0ad41f480030d5a42bc2cb87b715be001c0098cdd0089000e2d1800700260044012800d273e000c4f281351539001e0068007004604ec00f83e1001a001c00880230036134401e85a5004a005c53b8b0517662dbc2df85f9176216cc5d6855f09861754028883910a2055c37587ab20f24334456919b181e015a011c007001a008c008803d002e019a011c011000e007c012801700222e9c53b81cb1609006e06f8124800f001c00b8003002204ba003c023000e005c31c801f007e006c0824023800e000c00b8011144a2b045d38a770b4a177442d877d0bf5001e0068011000e132c00f85a5001a00440038037008a005c5128ba703ea2c1426385dd109e214442a87ab20f2208ca559061016e00c405c81570d5a429c84183af0dd6008c5d8895514de2eb437084310876154c220847f010e044c08f8efa8047004483c919b2106189c41a80171302169410280450b821a3c01a401f8006005c560401b8c72155401f40178036004400f80170a96008c2d9803d004a0034013855f24fa057c5e587a90652136483a86eb20f6142c02681b712621922013c0110b6600f42d2802501a9008e011853b002d008e008801b003e50940128a84803f005c0018657003600440128003147d006e00d80170022007c01183a90c724f2c75a4023802e006c2a1401f8006195c51f401b8022001c00684cb003e006c2d28017008a154c0068011000e0ad42a580230b662eec0fa8b150806177442887ab20f21c3c07084dd09b610ec21c808705d1008e00f801b0b4a005c022854d00222f040f285dc803f005c3e380448037005c022855300062b3200bc0110036007c00b8003001a004454e81590045006e2d2801b002e007c0088025001a293c01e81591511008e01e8ad0803f16fc0088017004a000c00f85a507b2023c02885d502be214454280b50b6618c4544401f8022137c51f401b913a49f200bc0170082004400d80230b4a00fc00f82f5022d008e0208003001a28fc4f2838b0046045c3ad814a8047168c00181a100da2b3200dc017008200441ed80230b4a015431c8117003613642b2853d004e16cc387866b100200b453240558022220450b81e514fd008e00183db147e2b241c785a30045010602085a50022011450b88510f564f7c83c93ef12e2420c37583370ade3e547b583a30365010602285bb0022001c001800d0b46175442d877d0a2a132c564403f801a004401f86388053060409040278b4a00441e089d8803f00442dd888113b24f3453240178052005c0148011008a010400f817a802f005c2de8026808300a40068011000e011401fc3e506ea285a014c00300222b3c0cd8167008a28fa013c639008a000c00885a50baa21443d5927d27be4f6c2dc93cd14c1008e0088028803f0f3c001803f002216ec1f98594802f004444080168037000c0088ac9145a040c5ba401784322a12001c01700fa000c00f801b001a030c00b807d0006008c58283f70046000c00b807d038a0044582853d0b7e1612011c01b0fce000c0ba80168037005c006894d0006)))) (q (q (ReplayFast.packedGroup 6 0xfb40e1407587464da43458111027200442f3800507de0c4c065875500ea1d0437580711bca008a03ac3a30d16179c20183ed0e2619ec0aa8a7b005201d40e1c43d0325055608083a30806083404e945f21d600aa002c5e7022204e4201811726d215bc03a81c3000a044c0e281ef0e4a07dc0008e570a4639ba002c1110bce045c002856f080601d40e1936902721a2c1d181c502b203147378fa903da07cc04c823704760a6479b858b02aa0ebc19781cb0b0216340e784ab214e46bc97a80cb1f620cec7b341cf8d5a120c13f8064839712748c382b506de0b8c1488f76838b03147c841c3804a0e8c0cdc07f0d160ab497a81c31f46066c7d641c38366009c7ce4009801210f209bd2370c9a0502096c08102b204b2079c13701e5070604080a681171d143a181c10da90216045925b0109008635a802083831b7c133419383823eb47e181931f4507060e081a9037e3e720e0cfab032e3e8206bce0101ad009e2398026837f11bc01341bb88da009a0dcc46b004d06de2ab8026836b153c01341b388ce009a0d4c463004d06962308026833f117c013419b88b6009a0cbc459004d064e22b802683231154013418f88f6009a0c6c479004d062e23a802683130f640eb40ffa1de03fa058c3f729a5013e058804e830f1014016401994320062008c1110021060e31b914283030f3c3b340218042104a0bfd0ff14a9028e1c680a28237046c0444175a5ea04fa040c081004d0566262802682a304fc98d86d4806b00d401341499cea00e601c8364827718f48a140ffa31247e418540c58882009a056c263226902a60ba80a681470e24062409f813e009a04ac1250879015e09d80a9012a056407f893504c61e5c1088056812b01049a280b5268a004c0ac8935038a098c9a2809501fe0e3401781510f2a01c204ac0a301fe02543cb40a382b2052449a4095870e4d1420180ff20fa160449a819902b2025403f839b052a084444f83b120c601ae038802f27e602d202bc0ff080601ac1cd865f216a015c37c80ac80d724d403580950145052607f80a904c64ac43cb413f8292009a09ac3eb0d9104ce2d985ab07c21eac83c870f0436466c2c9878680a31d6409f402780a2016c013412b874a39aa08fc6ad0255014608f8acd00a204cc42c8bac8267009c08f8acd00a215b40998809162904ce0bf8a83179604cc5dd85030eaa009c09f8050826705fc5418bcb033e089c0de838b1e660e7c5a84051823e2b340bf8a831796009c5e48135177601445d684a502661d540c08b1480a32f2c0bf8a83023e2b345e4813517760fac1ea8551004e16c40d0838d00a22c54831815703be1e944018ce10eaa0606266824880a30e340d080270b8601443f04135979605fc541811f159a154401385b11382491c58a81570b861c549a98bac823f047c5dd8b512682009a08fc17f15062f2c08f8a3307c204d45e481a1071a1da209ac0270ada04d40c0411f82fe2a0c5e5802703061d54269811f12ae2c5208fc5ab004e0fdc2e1819f023e5344a698bc9175a055c2d6856d02fa2f620c1c0270b5e133c0c18dcf233605844478bc920ea15b4a3191711629060e01384cf0d361d649698b5082ff05fc125802682ff05fc5dd8bcb004e4e2c0138571000a28cc5668181962a060401387590b5e2fbc2c68e010f6e1eac4568ccb016e2f845bc4181899a009a0bfd14d004d05f62c185ea80cf0284033819300d105d600d838f014100fe0bd83f7044e05d401f86e282eb05d40bdc017005d05e618c805882eb0c6c0118e010f6e1eac20a906b00e10116006801700e202d49b48013006e0fcc02a86a50046011402c82f7001a1d5420180170026015440f856f0d16001c51891b30dfa021403d404580e20034009856f040a0f6c192831901b21ffc400880521921fbc3fa87ab0f3249cc0ab8107022e009c07884c5097e04b417c807f06f601148cc417187b22f6a055c3d507be02aa09cc017001901b609c80bb07a601b209cc3cf07b201e2077c10b1dca03ae07780f101d5043606880bb00f251c407140cb81760c6c065407381f6172c11c81b5021a146c09c809700e503ee2e580fb22c10476a1a811c82a30714109815f02f904de09b80ca829b0fec10387f5055e500a05fc15f017e3c3490d8eba8297005c0a9409f8296053404f81511d35013e002804f022d05be00983f500b105b6a0c80a082cf05dc18c80ba82bb0c5c0444153817601e4a1280e282a3053422f8ea6829b052c04f847508ba3a7204fc47908ee027a0a5c783291211ec2329036829305242a38617095905262a3814908da115474e41499d2a1184811413d8b562c7a099c551026504de09b8023156a04f4602854b0ad215b457581fb15d104f63ac813d027f15b4601413d956a057c19981c5032204fc5bb819d07163c1c0de93b9027904fe5d593da827b283c0409212826f092c01141358b920c72099c38f02c62d7a097c5af04b104ae26686d682530f94763412787d624fa092c6370c7a1b5a091c05d129249ca090c1a700f901460ab8050823f170c0cf84268007000c3b8411b80061dca08ac0031499044e0019464821f000ca34410980065162082c003289d040e001914e81fb000c69f40f38006298a075c00315f1039e00189c281c7000c5df40e180062e6a06fc00317a1036e0018bd281af) (q (ReplayFast.packedGroup 6 0x1a94009408b8dd602140bd838b02be1d6c04081e30a96022c0124047810a05ec20a87ad0f4a0e2c0af820d0222011c01485b3010203040ed81170332172c26c852e808f1ab4042817b082a1eb43d285ab07160c940af818904a24e9c3d483e1040a0444202812905ca030415782b7056a0ae40728047268e0bec07040c1810206dc0f140a7864200ba00ec27d0039022e1cf848e809301240a140338066022a041d36909a204e4006820707f634d43db87ab0106030415783b9028e05b2041c4d1001a0fec69a87b700460f7c268800d014e02041fd81390b8a081c26087ab01060f9c071878914060c5c00180fd07fe45ca07ec32502ed038e05384d1001a0f7c3d5808307ce0ac43ad934900b1030635683e519d60b9c5438070814f1d6c8ba80a6815317140ce9249224d021e1fd810f01a1020e03880c104290186038825702f5015606f8911016901469448071040a0fcc26883d5073a014400f802300ae095402c87d9062a0ac47bf8f850fea0dac17f40518232007a014c139005e00a4009805107e6037c192800d13921bcc038808502c606044a6802080a30fcc006832502f2037c04286f302c60602014c13900a200340088071010600bc03080e3064a4e9c08980550052045a041c139005e04e4006801100da01c403080e302964f6c0b486f3064a1d543d693a70fd60e1c08983450d16015412881ad022d018609c8087001901560da81fa80a304e4028805500250146009800d0022007c006803f00a100b608a86c28037092c00d80610271006e12589c1005a02a407e906b0036020a07ec24b005a03f44e083a481fb2704125800d001600b40548f7e805b27040a2802c8037015c08d89c100350306060807081df39b40dc8e7481db393c0cf8e4a81d33c5478c818d1c8d035e07480d7037606e474640e9a01e3a2c013901a81ab39ac06a8f9281af3a1c0c6901081ab06ec7c740cf83763e8a065cf5903763d42063c7390dcd01a60348e70813b02740638fa303223eb2063c1b9033e3e72061c11b003503060af817a816706dc04081e0814b3434051d0e7013d0286051803b019902767d48f9f032e3ee204cd0832336332c0674085810a02d40288a4f0b9204ba042c7590169016e0288a4f016a1d644ab405180b6014405a405b950a02d42e2805b1512135c0d38cdd0f721ddc0da80c50a4d020e1d28f7e80f30f54204403b81460e2c05d402b821603ac771402180260c6c011400b80f2021401581110016070409c812a80170214266916f00164c6c3ac805b050d002e028811100b6045c042802113f213348b787590106002c03c8093010a45bc3a387590d36030408889f900f200ac1d2832d0df200ec36a813f057e0c242508d5d06a2230c1e68099168a29544908aa481330c6c5ab80e91242294201dc7390e4605f4374400b810a1334088916f0eb21b5c125800b007612cc028949e80430214266916f00f200ac01083a50eb2016c08f816b012500863ac802081273e447c981a51cd500862668889023e1974042916f00561aac52f808101262f8c01040938222016c08b81b701020214266916f00f202640d08e590e723982010c309004101e6015809314fe021403c802b022202742b48117010200ec2e481bd0342395a041c4870e62020a01dc5af0075027660280788133016c12580c6812700ac52f840700f2021404087591cf5023e0bf838d02fe0e2c59c408382a21b540928082810b044401580a480f300dc081402b806e00ac602405f82ba023a01bd369000b00dc07e83a3022204e401b8167010a001401580fd00be055c0088079064a017406880ed07fa042403681fd033208a40a787b70f724fbc3c487f10d161d5417783850e850216002803701fa0c640888139020a0e8c077405f806e03f4088813902ce00440158005010a0c6402f8105064a16ac0b881890dd6094434583a3067102160888139002203440918078806f004c0888085022e001409c80110056024c01b807105ae007a049c755003e4664017868b07464fc450340858056004c18d809301321d548cc8023000e1a2c1d186fd0dee021403d4099822204e4008800502f602640d780d6813300140bd801f0c364c4a049c1110272021e008805480574da4015407589420542015c571005501a67dc80271f3d019e8c48174805701a4033802b074650f42b5856f03e21a2c12e9189087a066c7368e75032e39ba034c0050222019c09c80110056032c1d1943d0ad615bc8c48117033601d473540678ae2044409c80110a9615ac2b7811700ce01a437980a080cf044409c8066805715c4015811103ee07b400280870ad6045a043c1110272044c0908f3280eb0e24086402b822215ac08b809321e603142b88111027200440fb81ed03e600147898f371f2215ac2b7811700ea3e740158fb5080e01e40718169017501d68d78fb1067a069c06a402b827207dc0f9856f0e523c4c7c88fb1067a13bc061400585264da400283190025001602c84ed000900a620181b1225215ac53d827b09c2021a002c025022204e49b48011000a179c201820d0d1610741d1802920fa08dc32f858f033206ac175875500ea0fbc065837907960aec04e802b013209d4059896502a501d620e825d0a3900a61d1868b0bce044408b80050806040403a82b504ba03fc04e8029169e) (ReplayFast.packedGroup 6 0x43568019080e007c0078023016a1edc18a802500b2000c00684d10eaa1a2c36a86b720f21714103869b000e0194002802f014e0c9422887070586037c0ab93f5075e24fa002c0150b6e03740938135073605cc0488004802f004c00b838d01690066000801307aa007c30880b4802f0f540038d43001f000400f8dd90169002e051856f00cd001e0008086800b0aac33a801c8003001c00580050001002e007856f001500164a880048003003c272800b000a0ccc001800d09a21c0400c80170e3a000400d8fbd1f7218848d6401b801e002c00c80170e6e00143808003001a134402b801b0042487c04e8fad0a0206940a440218016005c39b8f970e3a00041b88f78803700940058019002e1cdc002800f0e021594001800d09a2015c0c6819f00360aac91b800b0032005c39b871d00023e441b88f768037487c04e8e6f0a0200e200bc00f0006003426880570dae005c7c686ad018500660078755103e005e001800d09a21b5400287010016159402b839b0c261cf2007c00b000a000c0068007001e01c40c2804f0ae5003e002934f001e004c001800d000a03242688227026e027400880950eaa0142007c005269e003c0058003001a0f84002854b09a202d406f87a302c2009403f80e90736035407c91c08023010c024400b801600941cd800480170014001800d09a2015c00380250cea002c90f809f0122472c87186030836070a005c025000e000c006800520de0aac04d800b001f000c0068013071a016a005c0250006003400382ab01360014152825b20de13440078185001601c4001800d0156015c0b784d10026103402a81331001003e06d8003001a00148378025000e0a9412d82ab0136015c001800d0026016402d8023036e51d2005c75503a9001e3458024800b0094001800d0d16134400380050282050c15582df055900160038003001a001407d802523061a2c268809b012e02847cb8f93031606e40cf8f951f1e3e442b293852555001e001800d000a172c01283870746001c03f800b047201cc0cc806a8017000c0068025000a001c04b80f7026217dc1d688150015001e34584d10282050c003807525a5001e0a0871f0e6e245c01a8007052d0016001800d004a460c34584d1000a0044050800e8023000c020800c801f3e5c7c9818d033e39ac91b8f90800b0014001800d004a460c02b816f0d1613441c38137013a001c21e801900e216ac00580b709421b5c3aa94c70025002e001800d00e216ac1028025230601b41d184d100ae050c14d88bb01e6002c02e80bb056250cc066400b840a000c0068057005e0d7402c4007812e0122002c003001a009434584d100ae180c30280050c6645f2002c0250c06000c006868b09a2015c002873706a90016001800d004a1814301868b09a2015c002863d22f900160c980530069000e002800305e6005c003803702f6003c0014007800a00449b4800a800700149b4801100fa001c042817b00e2001400184150f5241d41f2875b08320fc469a40038022001c0388017010a05ec1ec80050016017c1ff84150f520e2c03e8003029900468c180048017001c042801702f601c408880bf0111001e00289c1000e03ac088810b26d2460c042800b010645bc90e8434801700148c189c100f9001e74b80058026001400b83f30016044c1ea84090ffe41d400382270061001e0bd800500160fcc0888007003e006c0308044800f05ec002800b07aa0fcc00b81130812200483c87ab0ffe1fbc088802901ce007c00d807100c2081493988ad1996466c8418085020e051c0b280b90c4e1bbc08b869100421c2404c40058026001c3aa801100e20fcc0028085027a05ea002c0070eaa0044038801307e616ac4308205002e01b43458111005200142b783a3081e21ac96c87ff1002189c37587ef048a1eac3a088ad0e0e02f405c802f00431eac939820502b6051c1be88490d22018c35088770961004600980170222061c042803f003e05ec0888013002e061c0074007800e004400b800f02f50046088800702720214014803b0022159408b8115016600f43d040118222001c34580290042181437e873b032a0042010c111005216cc0038139010a00ec34580210e761bac37b802b0d361ab4055802d00661d4c2ba8047007e007a023c08101a205640ce83fb00ee4b9405b821e8067223c44c90750efa00cc98980d0806700fc1f98079063602ba016c08500e205ec2d5811c80570214345811100f6042c0758eed1dde044404081bf0352390c773825f1dd100863458011011a1c3403d802a802302140888117036e00b2003c68b022200a42b783a3000e1d0c52c86eb0e020044038806d00421a6c2d58753112e1dec939815704064ce40c984970065008608880290ade0e8c52c80208057044408580eb1dde3bb40d4818f1dd24ce47214021822200a42b7868b074646cc03d8005005615bc34583a323661d0c36781071949003e023807113820214009800f00b20c6407880d9100a1e64096400f93820214088800f022e06840888117010a253404080c50dc200847a480ad1d01003e00d8111138200a42da868b041a172c2b284d9129a012c06980c101160a9c13e800e818313640d18c0f22120d5c82d408b855a0a9c38c80f4808f02140bd815f082a0c941c581710f5a1e94023808b0046))) (q (ReplayFast.packedGroup 4 0x40039385000a005400886d91e71005e034802501dd003e002809c801b001400b8733002a4fa4390872d001a00648c0800b001e162c259868b0776365c047801f1f25005e00c80210016009c042801b002d008600c8015246e027200dc0d7039a03bc7384019800a002400392f52302002c00c818323b2031c345808f01250066000800b0012006c021804d0032021200dc003000e025200cc019003626a40e381d3034a3d2a00dc019004226a40e48e63033e397200cc01b00323ca40d28f2a8033006c00c818d1e4d000600a800b000206f2013c44d0139005e00b80cb004e06347a7402580d2063406740239cea067c73740219d163a240cf8e8c803f3e3c0c88f90803b47cc36a4009802a001c879844b0c06002200dc0ed1c9900660d9819f1c99005e72f8e5b0372398a000c24b000100562b48000802717cc000400f8be20002006c5af0001002e2b88000800f15b40004005899a0002001c759000300940038405000600340028000800f460c00940058136001c2b58004800f134404d868b1a1a002c9cc400589a21a2c052400180060034268800100321d54969802480030064000800500e2000c00684d1002e101c00f800f016a17140ce80b10f6e10dc30c81570f56037c01788ad016e050c03f80a90f3e06dc06d4005802e) (q (ReplayFast.packedGroup 1 0x1bc00e4007801a1ce40078001800a003439b8739000e00440008009004606940c68fac8003002c0008084802304ec36b4001800a003439b87390dae) (ReplayFast.packedGroup 0 0x18005002600540008005001a1ce439b8007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36313 : (runProg 6 (evenMask 217) (s36313,get4 s36313 0) p36313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7659 u88 88),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R Z4792 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),Z6000,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6606,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z159,Z3843,Z159,Z159⟩,⟨Z972,(R Z5014 u100 100),Z972,Z972⟩,⟨Z1843,Z6138,Z1843,Z1843⟩,⟨(R u120 Z2661 120),(R Z6820 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z340,(R Z4152 u100 100),Z340,Z340⟩,⟨Z1172,Z5241,Z1172,Z1172⟩,⟨Z2177,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2177,Z2177⟩,⟨(R u124 Z2988 124),Z7144,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z500,(R (R Z4465 u63 63) u127 127),Z500,Z500⟩,⟨(R u27 Z1384 27),(R (R Z5502 u63 63) u127 127),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7734,(R u65 Z31 65)⟩,⟨(R Z720 u80 80),(R Z4828 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3975,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1035,(R Z5074 u20 20),Z1035,Z1035⟩,⟨(R u102 Z1969 102),Z6178,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6856,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z366,(R (R Z4250 u63 63) u127 127),Z366,Z366⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5314 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2199,(R (R Z6334 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3086 124),Z7240,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4563 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u124 Z1458 124),(R (R Z5580 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),(R Z6480 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,(R (R Z7446 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,Z7790,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4921 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1770 39),Z6068,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z6730,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z4023,Z268,Z268⟩,⟨Z1095,(R (R Z5126 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,⟨(R u120 Z2871 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4310 u20 20) u63 63) u127 127),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1328,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1328,Z1328⟩,⟨Z2237,Z6364,Z2237,Z2237⟩,⟨(R u124 Z3102 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4692 u63 63) u127 127),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1494 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6534,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3488,(R (R Z7467 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,Z4959,Z923,Z923⟩,⟨Z1825,Z6104,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6772,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,(R Z4082 u100 100),Z290,Z290⟩,⟨(R Z1142 u88 88),Z5208,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),Z6266,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z472,(R (R Z4366 u63 63) u127 127),Z472,Z472⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨(R Z2266 u60 60),Z6410,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),(R Z4758 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5968,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,Z6570,Z2469,Z2469⟩,⟨Z3546,Z7551,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7669 u88 88),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4800,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1627 u16 16),Z6008,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6614,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3861,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z985,(R (R Z5046 u63 63) u127 127),Z985,Z985⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6146,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u124 Z2669 124),Z6830,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4187 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1194,Z5261,Z1194,Z1194⟩,⟨Z2182,(R (R Z6310 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u27 Z3019 27),Z7180,(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨Z504,(R Z4514 u100 100),Z504,Z504⟩,⟨(R u27 Z1414 27),(R Z5532 u100 100),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2317 109),(R Z6456 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3361,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7742,(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4852,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6044 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1039,(R Z5081 u20 20),Z1039,Z1039⟩,⟨(R u102 Z1974 102),(R Z6188 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6868,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4256 u20 20),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z5321 u20 20),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2212,(R (R Z6341 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u124 Z3090 124),Z7259,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u27 Z532 27),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u29 Z1475 29),(R Z5610 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z6494,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z7453 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7800,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4927 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1811,Z6076,Z1811,Z1811⟩,⟨Z2575,Z6754,Z2575,Z2575⟩⟩,⟨⟨Z275,(R (R Z4046 u63 63) u127 127),Z275,Z275⟩,⟨Z1106,(R (R Z5147 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2048,(R (R Z6236 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u120 Z2878 120),(R Z6973 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4315,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,(R Z5368 u20 20),Z1336,Z1336⟩,⟨Z2241,Z6376,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7334 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,(R (R Z4708 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1498 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z6542,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R (R Z7472 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,(R Z4969 u100 100),Z929,Z929⟩,⟨Z1829,(R (R Z6112 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z4095,Z294,Z294⟩,⟨Z1146,Z5215,Z1146,Z1146⟩,⟨Z2150,Z6276,Z2150,Z2150⟩,⟨Z2942,(R (R Z7073 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z478,(R Z4382 u100 100),Z478,Z478⟩,⟨Z1359,(R Z5433 u100 100),Z1359,Z1359⟩,⟨(R u124 Z2274 124),Z6418,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3321,(R (R Z7403 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z595,Z4769,Z595,Z595⟩,⟨(R u93 Z1531 93),Z5976,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,Z6578,Z2478,Z2478⟩,⟨Z3564,Z7605,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7691,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4808,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1631 u16 16),Z6016,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2514 113),Z6622,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z3874,Z173,Z173⟩,⟨Z1018,Z5059,Z1018,Z1018⟩,⟨(R u102 Z1956 102),Z6154,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2688 49),Z6840,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨(R Z1198 u88 88),(R Z5270 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,(R (R Z6318 u16 16) u80 80),Z2186,Z2186⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7192 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z508,Z4528,Z508,Z508⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5541 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z6464 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R (R Z7435 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7758,(R u1 Z40 1)⟩,⟨Z750,(R Z4862 u100 100),Z750,Z750⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z5091,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1980 39),Z6198,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u39 Z2803 39),Z6882,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z380,(R Z4262 u20 20),Z380,Z380⟩,⟨(R Z1304 u91 91),(R (R Z5330 u20 20) u100 100),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2223,(R (R Z6346 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3094 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z545,Z4655,Z545,Z545⟩,⟨(R u93 Z1486 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6504,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,(R (R Z7458 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z7814,Z87⟩,⟨Z883,(R Z4937 u20 20),Z883,Z883⟩,⟨(R Z1815 u100 100),Z6084,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2579 49),Z6759,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4058 u20 20),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1114,(R (R Z5182 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z6246 u88 88),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7009,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z1345,Z1345⟩,⟨Z2246,Z6384,Z2246,Z2246⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7356,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨(R u29 Z1502 29),(R (R Z5846 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2456,Z6550,Z2456,Z2456⟩,⟨Z3501,(R (R Z7481 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,(R (R Z4978 u63 63) u127 127),Z933,Z933⟩,⟨Z1833,Z6120,Z1833,Z1833⟩,⟨Z2626,(R (R Z6785 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4117 u63 63) u127 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1153,Z5224,Z1153,Z1153⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨(R u62 Z2964 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z489,Z4426,Z489,Z489⟩,⟨(R u27 Z1369 27),Z5458,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u124 Z2287 124),Z6426,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3327,(R (R Z7410 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z605,(R Z4774 u100 100),Z605,Z605⟩,⟨Z1553,(R Z5984 u88 88),Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z6586,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3575,Z7629,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7705,(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z4820,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6024,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6636,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3879,Z181,Z181⟩,⟨Z1025,Z5066,Z1025,Z1025⟩,⟨(R u102 Z1963 102),Z6164,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2731,Z6848,Z2731,Z2731⟩⟩,⟨⟨Z359,(R Z4215 u100 100),Z359,Z359⟩,⟨Z1209,Z5298,Z1209,Z1209⟩,⟨Z2191,(R (R Z6326 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u124 Z3082 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z512,(R (R Z4550 u63 63) u127 127),Z512,Z512⟩,⟨Z1453,Z5566,Z1453,Z1453⟩,⟨(R u109 Z2325 109),(R Z6472 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R (R Z7442 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7775,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R (R Z4897 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1755 102),Z6060,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2552 113),Z6694,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z249,(R Z4009 u100 100),Z249,Z249⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1996 39),Z6208,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6932 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4286 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1321,(R Z5341 u20 20),Z1321,Z1321⟩,⟨Z2232,(R Z6354 u88 88),Z2232,Z2232⟩,⟨(R u124 Z3098 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4671 u63 63) u127 127),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1490 93),(R Z5711 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6516,Z2382,Z2382⟩,⟨Z3463,(R (R Z7462 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z7831,(R u1 Z91 1)⟩,⟨(R Z907 u20 20),(R Z4945 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6768,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4070,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1128,(R (R Z5198 u20 20) u100 100),Z1128,Z1128⟩,⟨(R u109 Z2110 109),Z6258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,(R (R Z7053 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z460,Z4342,Z460,Z460⟩,⟨Z1350,(R Z5403 u20 20),Z1350,Z1350⟩,⟨Z2253,Z6396,Z2253,Z2253⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7371,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z585,(R (R Z4750 u63 63) u127 127),Z585,Z585⟩,⟨(R u29 Z1506 29),Z5958,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2460 u16 16),Z6558,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3536,(R (R Z7487 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z954 27),(R Z5002 u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1837,Z6130,Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6791 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z329,Z4130,Z329,Z329⟩,⟨Z1161,Z5230,Z1161,Z1161⟩,⟨Z2170,(R (R Z6298 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z2976 124),(R Z7107 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,Z4446,Z496,Z496⟩,⟨(R u27 Z1380 27),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2302 45),Z6434,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R (R Z7417 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),(R Z4785 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5992,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u49 Z2495 49),Z6596,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3594,(R Z7651 u88 88),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7660 u88 88),(R u1 Z8 1)⟩,⟨(R Z617 u80 80),(R Z4794 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z6002,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3847,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z981,(R (R (R Z5020 u63 63) u100 100) u127 127),Z981,Z981⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨(R u124 Z2663 124),(R Z6822 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z343,Z4162,Z343,Z343⟩,⟨Z1186,Z5242,Z1186,Z1186⟩,⟨Z2178,(R (R Z6306 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2992,Z7145,Z2992,Z2992⟩⟩,⟨⟨Z501,(R (R Z4466 u63 63) u127 127),Z501,Z501⟩,⟨(R u27 Z1385 27),Z5510,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7735,(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4831,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6038,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3978,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1036 u88 88),(R Z5075 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1971 102),Z6180,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6857,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z369,(R (R Z4251 u63 63) u127 127),Z369,Z369⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5316 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2209,(R (R Z6336 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3087 124),Z7248,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4564 u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u124 Z1459 124),Z5602,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6482 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3433,(R (R Z7447 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7793,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4922,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1782 39),Z6070,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4026,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1096,(R Z5138 u100 100),Z1096,Z1096⟩,⟨(R u39 Z2035 39),Z6220,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2872 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4311 u20 20) u63 63) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1330,(R (R Z5363 u20 20) u100 100),Z1330,Z1330⟩,⟨Z2238,Z6366,Z2238,Z2238⟩,⟨(R u124 Z3103 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4705 u63 63) u127 127),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1495 93),Z5738,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,(R (R Z7468 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨Z1826,Z6106,Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6773,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4083 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1143 u88 88),Z5209,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),Z6268,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z475,(R (R Z4367 u63 63) u127 127),Z475,Z475⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨(R Z2268 u60 60),Z6412,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3318,(R (R Z7400 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),Z4761,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z6572,Z2472,Z2472⟩,⟨Z3547,(R Z7571 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7672 u88 88),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4802,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1628,Z6010,Z1628,Z1628⟩,⟨(R u113 Z2510 113),Z6616,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3866,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z986 u91 91),(R (R Z5050 u63 63) u127 127),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6148,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6831,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4188 u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1195 u88 88),Z5262,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,(R (R Z6312 u16 16) u80 80),Z2183,Z2183⟩,⟨(R (R Z3020 u60 60) u63 63),Z7185,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z505,(R Z4515 u100 100),Z505,Z505⟩,⟨(R u27 Z1416 27),Z5535,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2318 109),(R Z6458 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3366,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7747,(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4854,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6662,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z218,Z3991,Z218,Z218⟩,⟨(R Z1040 u88 88),(R Z5083 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1975 102),Z6192,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2773 120),Z6873,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4258 u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1286 93),(R Z5322 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,(R (R Z6342 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u124 Z3091 124),Z7266,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z539,Z4651,Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5611 u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6496,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3452,(R (R Z7454 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7801,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4930,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6078,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R (R Z4047 u63 63) u127 127),Z276,Z276⟩,⟨Z1107,(R Z5150 u100 100),Z1107,Z1107⟩,⟨(R (R Z2056 u38 38) u56 56),Z6238,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u120 Z2880 120),(R Z6974 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1341,Z1341⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R u62 Z3169 62),Z7344,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z569,Z4733,Z569,Z569⟩,⟨(R u93 Z1499 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6544,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,(R (R Z7473 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,Z4972,Z930,Z930⟩,⟨Z1830,Z6114,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,⟨(R Z1147 u88 88),Z5216,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨Z2946,(R (R Z7074 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z483,Z4402,Z483,Z483⟩,⟨(R u27 Z1362 27),Z5437,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u124 Z2278 124),Z6420,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3323,(R (R Z7404 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4770,Z599,Z599⟩,⟨(R u93 Z1532 93),Z5978,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2482,Z6580,Z2482,Z2482⟩,⟨Z3566,Z7611,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7697,(R u65 Z24 65)⟩,⟨Z671,(R (R Z4812 u63 63) u127 127),Z671,Z671⟩,⟨(R (R Z1653 u80 80) u88 88),Z6018,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6624,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1019,Z5060,Z1019,Z1019⟩,⟨(R u102 Z1957 102),Z6156,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2708 113),Z6841,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z4203,Z354,Z354⟩,⟨(R Z1199 u88 88),(R Z5271 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,(R (R Z6320 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3079 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z509,Z4532,Z509,Z509⟩,⟨Z1450,(R Z5544 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R Z6466 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R (R Z7436 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,Z7762,(R u1 Z41 1)⟩,⟨Z767,(R (R (R Z4867 u63 63) u100 100) u127 127),Z767,Z767⟩,⟨(R Z1735 u38 38),(R Z6054 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2549 113),Z6678,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3999,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),(R Z5092 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1983 39),Z6200,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2806 39),(R (R Z6886 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z383,(R Z4270 u20 20),Z383,Z383⟩,⟨Z1307,(R Z5334 u20 20),Z1307,Z1307⟩,⟨Z2224,(R (R Z6348 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u124 Z3095 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z547,Z4656,Z547,Z547⟩,⟨(R u93 Z1487 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6506,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3458,(R (R Z7459 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7816,Z88⟩,⟨(R Z904 u20 20),(R Z4939 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1817 u103 103),Z6086,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6761,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4062,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1116,(R (R Z5186 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u120 Z2076 120),Z6252,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7011,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1347,(R Z5397 u20 20),Z1347,Z1347⟩,⟨Z2247,Z6386,Z2247,Z2247⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7361,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z579,Z4738,Z579,Z579⟩,⟨(R u29 Z1503 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z6552,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3505,(R (R Z7482 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R Z4981 u100 100),Z934,Z934⟩,⟨Z1834,(R Z6122 u88 88),Z1834,Z1834⟩,⟨Z2628,(R (R Z6786 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4118 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1154,(R Z5225 u100 100),Z1154,Z1154⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨(R u62 Z2965 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,Z4427,Z491,Z491⟩,⟨(R u27 Z1370 27),Z5459,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R Z2290 u100 100),Z6428,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3328,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z606,Z4777,Z606,Z606⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5986,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R Z2486 u80 80),Z6588,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3585,(R Z7636 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7706,(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z4821,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6030,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6638,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1029,Z5068,Z1029,Z1029⟩,⟨(R u102 Z1965 102),Z6170,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4227,Z360,Z360⟩,⟨Z1215,(R (R Z5302 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2194,(R (R Z6328 u16 16) u80 80),Z2194,Z2194⟩,⟨(R u124 Z3083 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z513,(R (R Z4551 u63 63) u127 127),Z513,Z513⟩,⟨(R u124 Z1454 124),Z5567,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2326 109),(R Z6474 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,(R (R Z7443 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z7776,(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4910,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1756 102),Z6062,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2553 113),Z6696,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z255,(R Z4010 u100 100),Z255,Z255⟩,⟨(R u93 Z1082 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1998 39),Z6210,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2867 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4288 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R (R Z5342 u20 20) u100 100),Z1322,Z1322⟩,⟨Z2233,(R Z6356 u88 88),Z2233,Z2233⟩,⟨(R u124 Z3099 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z560,(R (R Z4672 u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1491 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R (R Z7464 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z7847,(R u1 Z92 1)⟩,⟨Z920,(R Z4946 u20 20),Z920,Z920⟩,⟨Z1822,Z6094,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6769,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,⟨Z1138,(R Z5202 u20 20),Z1138,Z1138⟩,⟨(R u109 Z2115 109),Z6260,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z7056 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,Z4350,Z465,Z465⟩,⟨Z1351,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1351,Z1351⟩,⟨Z2255,(R Z6402 u88 88),Z2255,Z2255⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7376,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4752 u20 20),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5960,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2461 u16 16),Z6560,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3540,(R (R Z7488 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z5005,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,Z6132,Z1838,Z1838⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6792 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,⟨Z1167,(R (R Z5234 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2171,(R (R Z6300 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2982,(R Z7109 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z497,Z4450,Z497,Z497⟩,⟨(R u27 Z1381 27),Z5488,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2306 45),Z6436,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R (R Z7421 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z613 u80 80),(R Z4786 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5994,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u49 Z2496 49),Z6600,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3595,(R Z7652 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7662 u88 88),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4798 u20 20) u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z6004,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z163,Z3850,Z163,Z163⟩,⟨(R Z983 u91 91),(R (R Z5041 u63 63) u127 127),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6142,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6828 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z347,Z4163,Z347,Z347⟩,⟨Z1190,(R (R Z5246 u63 63) u127 127),Z1190,Z1190⟩,⟨Z2179,(R (R Z6308 u16 16) u80 80),Z2179,Z2179⟩,⟨(R Z2997 u126 126),Z7157,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z502,(R (R Z4467 u63 63) u127 127),Z502,Z502⟩,⟨(R u27 Z1386 27),Z5516,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2315 109),(R Z6452 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7740,(R u65 Z34 65)⟩,⟨Z722,(R (R Z4837 u63 63) u127 127),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6040,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3982,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1037 u88 88),(R Z5077 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1972 102),Z6182,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u120 Z2764 120),Z6862,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z372,(R (R Z4252 u63 63) u127 127),Z372,Z372⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z5317 u20 20) u100 100),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2210,(R (R Z6337 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3088 124),Z7249,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u27 Z528 27),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1460 u91 91),Z5603,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2333 45),(R Z6484 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R (R Z7451 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7795,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4923,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1783 39),Z6072,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),Z6741,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4027,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1099,Z5142,Z1099,Z1099⟩,⟨(R u39 Z2037 39),Z6224,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2874 120),(R (R Z6945 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z406,(R (R (R Z4312 u20 20) u63 63) u127 127),Z406,Z406⟩,⟨Z1332,(R Z5366 u20 20),Z1332,Z1332⟩,⟨Z2239,Z6368,Z2239,Z2239⟩,⟨(R u124 Z3104 124),(R (R Z7306 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z565,(R (R Z4706 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1496 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6538,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3491,(R (R Z7469 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z926,(R (R Z4965 u63 63) u127 127),Z926,Z926⟩,⟨Z1827,Z6108,Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6778,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4084 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1144 u88 88),Z5211,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z476,Z4378,Z476,Z476⟩,⟨Z1357,(R (R Z5430 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u124 Z2271 124),Z6414,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3319,(R (R Z7401 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z593,(R (R Z4767 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1528 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6574,Z2473,Z2473⟩,⟨Z3550,Z7596,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7688,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4803 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),Z6012,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2512 113),Z6618,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3868,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z988 u91 91),(R Z5057 u20 20),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u102 Z1951 102),Z6150,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2682 49),Z6833,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4194,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1196 u88 88),Z5263,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,(R (R Z6314 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3028 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z506,(R Z4516 u100 100),Z506,Z506⟩,⟨(R u27 Z1419 27),Z5536,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2319 109),(R Z6460 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7748,(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R (R Z4858 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6048,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6666,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3993,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5087 u20 20) u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1976 102),Z6194,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6877,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4259 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1287 93),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R (R Z6344 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3092 124),Z7277,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z542,Z4652,Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6500,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R Z7455 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7802,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6080,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2577 49),Z6756,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4050,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1108,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1108,Z1108⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6240,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u120 Z2883 120),(R Z6975 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5375 u20 20) u100 100),Z1342,Z1342⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7345,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z573,Z4734,Z573,Z573⟩,⟨Z1500,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1500,Z1500⟩,⟨Z2435,Z6546,Z2435,Z2435⟩,⟨Z3498,(R (R Z7477 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,Z4973,Z931,Z931⟩,⟨Z1831,Z6116,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,Z4102,Z308,Z308⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨Z2152,Z6280,Z2152,Z2152⟩,⟨(R u62 Z2952 62),(R (R Z7075 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z486,(R (R Z4417 u63 63) u127 127),Z486,Z486⟩,⟨(R u27 Z1363 27),Z5438,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u124 Z2280 124),Z6422,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3324,(R (R Z7405 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z600,Z4771,Z600,Z600⟩,⟨(R u93 Z1534 93),Z5980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2483 u80 80),Z6582,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3569,Z7614,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7699,(R u65 Z25 65)⟩,⟨(R Z692 u16 16),Z4815,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1654 u88 88),Z6020,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6630,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3876,Z178,Z178⟩,⟨Z1023,Z5062,Z1023,Z1023⟩,⟨(R u102 Z1961 102),Z6158,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2719 113),Z6842,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z4211,Z356,Z356⟩,⟨Z1203,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1203,Z1203⟩,⟨Z2188,(R (R Z6322 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3080 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z510,Z4534,Z510,Z510⟩,⟨Z1451,(R Z5545 u100 100),Z1451,Z1451⟩,⟨(R u109 Z2323 109),(R Z6468 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R (R Z7437 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7769,(R u1 Z42 1)⟩,⟨Z768,(R (R Z4888 u63 63) u127 127),Z768,Z768⟩,⟨Z1736,(R Z6056 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z4006,Z244,Z244⟩,⟨(R u93 Z1070 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),Z6202,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2817 120),Z6894,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z386,(R (R Z4274 u20 20) u100 100),Z386,Z386⟩,⟨Z1310,(R Z5335 u20 20),Z1310,Z1310⟩,⟨Z2229,Z6350,Z2229,Z2229⟩,⟨(R u124 Z3096 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z551,(R (R Z4669 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1488 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6508,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R (R Z7460 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,Z7826,(R u1 Z89 1)⟩,⟨(R Z905 u20 20),(R Z4941 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1819,Z6088,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6763,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,Z4064,Z284,Z284⟩,⟨Z1119,(R Z5193 u20 20),Z1119,Z1119⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7015,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z455,(R Z4330 u100 100),Z455,Z455⟩,⟨Z1348,(R Z5398 u20 20),Z1348,Z1348⟩,⟨Z2249,Z6388,Z2249,Z2249⟩,⟨Z3264,Z7369,Z3264,Z3264⟩⟩,⟨⟨Z580,(R Z4741 u100 100),Z580,Z580⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5954,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2458 u16 16),Z6554,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3506,(R (R Z7484 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨Z1835,Z6126,Z1835,Z1835⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6787 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z321,(R (R Z4119 u63 63) u127 127),Z321,Z321⟩,⟨Z1155,Z5228,Z1155,Z1155⟩,⟨Z2159,(R (R Z6294 u16 16) u80 80),Z2159,Z2159⟩,⟨(R Z2970 u60 60),(R (R Z7081 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,(R Z4430 u100 100),Z492,Z492⟩,⟨(R u27 Z1374 27),(R (R Z5463 u63 63) u127 127),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2297 45),Z6430,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R (R Z7413 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z607,(R (R Z4783 u63 63) u127 127),Z607,Z607⟩,⟨(R u29 Z1555 29),Z5988,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2487 u80 80),Z6592,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3589,(R Z7643 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,Z7711,(R u65 Z29 65)⟩,⟨(R Z718 u80 80),(R (R Z4825 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6032,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6640,Z2522,Z2522⟩⟩,⟨⟨Z188,Z3954,Z188,Z188⟩,⟨Z1030,(R (R Z5072 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u102 Z1966 102),(R (R Z6174 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u62 Z2743 62),Z6850,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z363,Z4234,Z363,Z363⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5306 u63 63) u127 127),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2197,(R (R Z6330 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3084 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4552 u63 63) u127 127),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u124 Z1455 124),(R (R Z5571 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2328 109),(R Z6476 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R (R Z7444 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,Z7781,(R u65 Z62 65)⟩,⟨(R Z774 u80 80),(R Z4911 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u100 100),Z6064,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2554 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,(R Z4012 u100 100),Z258,Z258⟩,⟨(R u93 Z1083 93),(R Z5117 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1999 39),Z6214,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2868 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4294 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1323,(R Z5345 u20 20),Z1323,Z1323⟩,⟨Z2235,Z6360,Z2235,Z2235⟩,⟨(R u124 Z3100 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4676,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1492 93),Z5732,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6524,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3465,(R (R Z7465 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z921,(R Z4947 u20 20),Z921,Z921⟩,⟨Z1823,Z6096,Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4078,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1139,(R Z5203 u20 20),Z1139,Z1139⟩,⟨(R u109 Z2116 109),Z6262,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2902 49),Z7060,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4352,Z466,Z466⟩,⟨Z1353,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1353,Z1353⟩,⟨Z2257,Z6406,Z2257,Z2257⟩,⟨(R u124 Z3309 124),Z7382,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4755,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),Z5962,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2466,Z6562,Z2466,Z2466⟩,⟨Z3542,Z7530,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z968,Z5007,Z968,Z968⟩,⟨Z1839,Z6134,Z1839,Z1839⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6805,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,⟨Z1169,Z5236,Z1169,Z1169⟩,⟨Z2173,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2173,Z2173⟩,⟨(R u124 Z2986 124),(R Z7111 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z498,Z4451,Z498,Z498⟩,⟨(R u27 Z1382 27),(R (R Z5493 u63 63) u127 127),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2308 45),Z6438,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3339,(R (R Z7422 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z614 u80 80),(R Z4788 u20 20),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1567 29),Z5996,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6602,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,(R Z7653 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7666 u88 88),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1624,Z6006,Z1624,Z1624⟩,⟨(R u113 Z2508 113),Z6612,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3854,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z984 u91 91),Z5042,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6144,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2667 120),Z6829,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4186 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1193,(R Z5258 u100 100),Z1193,Z1193⟩,⟨Z2180,(R (R Z6309 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2999,(R (R Z7173 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z503,(R (R Z4468 u63 63) u127 127),Z503,Z503⟩,⟨Z1413,(R (R Z5520 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6454 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7741,Z35⟩,⟨Z724,(R Z4849 u100 100),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6658,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3983,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1038 u88 88),(R (R Z5078 u20 20) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1973 102),Z6184,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2770 102),Z6863,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4254 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z5320 u20 20),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2211,(R (R Z6340 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3089 124),Z7257,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1473 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6486 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3437,(R (R Z7452 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7797,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨Z2574,(R (R Z6749 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z273 u38 38),Z4032,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1105,Z5143,Z1105,Z1105⟩,⟨(R u39 Z2039 39),Z6228,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2877 120),Z6951,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5367 u20 20),Z1335,Z1335⟩,⟨Z2240,Z6374,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7332 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,(R (R Z4707 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1497 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,(R (R Z7470 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,Z4968,Z927,Z927⟩,⟨Z1828,(R (R Z6110 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4094,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1145 u88 88),(R Z5212 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2146,Z6272,Z2146,Z2146⟩,⟨(R u113 Z2939 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z477,Z4380,Z477,Z477⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨Z2272,Z6416,Z2272,Z2272⟩,⟨Z3320,(R (R Z7402 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z594,(R Z4768 u20 20),Z594,Z594⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,Z6576,Z2475,Z2475⟩,⟨Z3563,Z7604,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7689,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4806,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u16 16),Z6014,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2513 113),Z6620,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3873,Z172,Z172⟩,⟨Z1017,Z5058,Z1017,Z1017⟩,⟨(R u102 Z1954 102),Z6152,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2687 49),Z6839,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1197 u88 88),(R (R Z5267 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,(R (R Z6316 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3033 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z507,Z4527,Z507,Z507⟩,⟨Z1425,Z5537,Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z6462 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R (R Z7434 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,Z7753,(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R Z4861 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6050,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6668,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z5088,Z1042,Z1042⟩,⟨(R u39 Z1978 39),Z6196,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2787,Z6880,Z2787,Z2787⟩⟩,⟨⟨(R Z379 u16 16),(R Z4260 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1299 93),(R Z5329 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,(R (R Z6345 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3093 124),Z7291,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z543,Z4654,Z543,Z543⟩,⟨(R u93 Z1485 93),Z5633,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6502,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3455,(R (R Z7457 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z7807,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4936 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6082,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2578 49),Z6758,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z4054,Z281,Z281⟩,⟨Z1111,(R (R Z5177 u63 63) u127 127),Z1111,Z1111⟩,⟨(R u102 Z2071 102),Z6242,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7008,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4319,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5376 u20 20) u100 100),Z1344,Z1344⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7354,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z574,(R Z4735 u20 20),Z574,Z574⟩,⟨(R u29 Z1501 29),(R (R Z5842 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2452,Z6548,Z2452,Z2452⟩,⟨Z3500,(R (R Z7478 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z4974,Z932,Z932⟩,⟨Z1832,Z6118,Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4104,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1149,(R (R Z5221 u63 63) u127 127),Z1149,Z1149⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,⟨(R u62 Z2953 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z488,(R (R Z4419 u63 63) u127 127),Z488,Z488⟩,⟨(R u27 Z1368 27),(R (R Z5442 u63 63) u127 127),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u124 Z2284 124),Z6424,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3325,(R (R Z7409 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z601,Z4773,Z601,Z601⟩,⟨(R Z1552 u126 126),(R Z5982 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2484 u80 80),Z6584,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,Z7617,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7702,(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R Z4816 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1655 u80 80),Z6022,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6632,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z3878,Z179,Z179⟩,⟨Z1024,(R Z5063 u100 100),Z1024,Z1024⟩,⟨(R u102 Z1962 102),Z6162,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2720 113),Z6847,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z4212,Z357,Z357⟩,⟨Z1204,(R (R Z5297 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2189,(R (R Z6324 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3081 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z511,(R (R Z4549 u63 63) u127 127),Z511,Z511⟩,⟨(R u124 Z1452 124),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),(R Z6470 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,(R (R Z7438 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7770,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R (R Z4893 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1737 u38 38),Z6058,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2551 113),Z6692,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z4007,Z247,Z247⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1987 39),Z6204,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2820 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z392,(R (R Z4276 u20 20) u100 100),Z392,Z392⟩,⟨Z1317,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1317,Z1317⟩,⟨Z2230,Z6352,Z2230,Z2230⟩,⟨(R u124 Z3097 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z556,(R (R Z4670 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1489 93),(R Z5710 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6512,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3462,(R (R Z7461 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,Z7829,(R u1 Z90 1)⟩,⟨(R Z906 u20 20),(R (R Z4942 u20 20) u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1820,Z6090,Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4066,Z285,Z285⟩,⟨Z1127,(R Z5197 u20 20),Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z6256,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7021,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z459,(R Z4332 u100 100),Z459,Z459⟩,⟨Z1349,(R (R (R Z5402 u20 20) u63 63) u127 127),Z1349,Z1349⟩,⟨Z2251,Z6392,Z2251,Z2251⟩,⟨(R u62 Z3280 62),Z7370,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z581,Z4744,Z581,Z581⟩,⟨(R u29 Z1505 29),Z5956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2459 u16 16),Z6556,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3531,(R (R Z7486 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z953 27),(R (R Z4990 u63 63) u127 127),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1836,Z6128,Z1836,Z1836⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6790 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z328,(R (R Z4120 u63 63) u127 127),Z328,Z328⟩,⟨Z1158,Z5229,Z1158,Z1158⟩,⟨Z2164,(R (R Z6296 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 Z2975 124),Z7106,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨(R u27 Z1377 27),(R Z5466 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2298 45),Z6432,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z7414 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z611,(R Z4784 u20 20),Z611,Z611⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6594,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R Z7644 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3649,Z7733,(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4827,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6644,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3974,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1031,(R Z5073 u20 20),Z1031,Z1031⟩,⟨(R u102 Z1967 102),(R (R Z6176 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u62 Z2752 62),Z6855,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z365,Z4235,Z365,Z365⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5313 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2198,(R (R Z6332 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3085 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z519,(R Z4562 u100 100),Z519,Z519⟩,⟨(R u124 Z1457 124),(R (R Z5576 u63 63) u127 127),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2329,(R Z6478 u88 88),Z2329,Z2329⟩,⟨Z3417,(R (R Z7445 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z7786,(R u65 Z63 65)⟩,⟨Z776,(R (R Z4920 u63 63) u127 127),Z776,Z776⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z4022,Z261,Z261⟩,⟨Z1091,Z5122,Z1091,Z1091⟩,⟨(R u39 Z2002 39),Z6216,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2869 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4296 u20 20),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1327,(R Z5347 u20 20),Z1327,Z1327⟩,⟨Z2236,Z6362,Z2236,Z2236⟩,⟨(R u124 Z3101 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4691 u63 63) u127 127),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1493 93),Z5733,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6528,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,(R (R Z7466 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R (R (R Z4951 u20 20) u63 63) u127 127),Z922,Z922⟩,⟨Z1824,Z6102,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6771,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4080,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1140,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z6264,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z7067,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,(R (R Z4365 u63 63) u127 127),Z471,Z471⟩,⟨Z1354,(R Z5421 u100 100),Z1354,Z1354⟩,⟨Z2260,Z6408,Z2260,Z2260⟩,⟨(R u120 Z3310 120),Z7394,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4757,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5966,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2467,Z6564,Z2467,Z2467⟩,⟨Z3545,Z7538,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z969,(R (R Z5011 u63 63) u127 127),Z969,Z969⟩,⟨Z1840,Z6136,Z1840,Z1840⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6817,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,⟨Z1170,(R Z5237 u100 100),Z1170,Z1170⟩,⟨Z2176,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2176,Z2176⟩,⟨(R u124 Z2987 124),Z7119,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,Z4452,Z499,Z499⟩,⟨(R u27 Z1383 27),(R (R Z5498 u63 63) u127 127),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6440,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R Z4789 u20 20) u100 100),Z615,Z615⟩,⟨(R u93 Z1581 93),Z5998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),Z6604,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3614,(R Z7654 u88 88),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36313 ok36313)
