import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s34598 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 15369609413) (lf 1008900880974069804) (lf 15369609413) (lf 15369609413)) (node (lf 1892515) (lf 114362363281476) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (node (lf 15772000427) (lf 7896017190651223769104) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 7896161338824648720460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 127557308317776) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938927759) (lf 1008895936929988632) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025331) (lf 7822284261949826400280) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 107761535320076) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 9076770976141740277840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777027746147745798) (lf 864786796906020910) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516147) (lf 1008893184392675358) (lf 516147) (lf 516147)) (node (lf 778323) (lf 130851816718356) (lf 778323) (lf 778323)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 7084234350616960499728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564253893) (lf 7822284274044454305838) (lf 14564253893) (lf 14564253893)) (node (lf 16443580645) (lf 129756868477016) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 774698303698001936) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 9298113855443775946768) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 78074452492296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 135255903092846) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1225023080250851340) (lf 918841536971112478) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002839869819446395028) (lf 8265105198911463276568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 8707691942095406694412) (lf 65426781003799) (lf 65426781003799)) (lf 7986913369)) (node (node (lf 7895918115861830975622) (lf 954862087988478004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 8264925063722461151272) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 90170020102166) (lf 6241820749) (lf 6241820749)) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 8264852992934283558928) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077577) (lf 7822284277342989189172) (lf 15638077577) (lf 15638077577)) (node (lf 7986798631) (lf 7305739405685070168100) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167751181) (lf 954842291477438480) (lf 5167751181) (lf 5167751181)) (node (lf 131403384971431) (lf 7084306412609045069848) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432081) (lf 1114120) (lf 14027432081) (lf 14027432081)) (node (lf 16040902830) (lf 9076734934150581715000) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161207443) (lf 878297596123529256) (lf 14161207443) (lf 14161207443)) (node (lf 16577454231) (lf 7527046288075924013086) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061571270) (lf 108861181181966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436585663037500)) (node (node (lf 10330573028832560971784) (lf 963875879145463872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 1134999473396236328) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 9076734915458884042774) (lf 6510338079) (lf 6510338079)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 7822194185559232315408) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 8560181054193896308774) (lf 15638257833) (lf 15638257833))) (node (node (lf 17043571204107) (lf 783709901133471768) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308936883) (lf 7084333434206809341976) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 9002983993249698086980) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 864785697394393132) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 7822230222052832739358) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 7969930266636251168782) (lf 6510288921) (lf 6510288921)) (lf 2064576)) (node (node (lf 156136825651212) (lf 1135019267223158860) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953575609) (lf 7822230229749414133804) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 1605700) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1008923970718318659) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8265105209906579554348) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 134153572876356) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 864770298527350800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824868412175078228012) (lf 135253889826896) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 711647915559436422) (lf 1134990677303123992) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447589) (lf 918817892102406168) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 129751768203276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980596) (lf 9076870055333542608976) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671562903) (lf 107214061289518) (lf 10671562903) (lf 10671562903)) (node (lf 1564861) (lf 9298113863140357341214) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 127553281785876) (lf 1827037) (lf 1827037)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794660253730) (lf 7895891089861657165840) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638077639) (lf 7896125293534955274286) (lf 15638077639) (lf 15638077639)) (node (lf 15906676933) (lf 134155988795496) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 6346391613663047041048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 81372987424776) (lf 53331750412365) (lf 53331750412365)) (node (lf 909415) (lf 9002893914660080746552) (lf 909415) (lf 909415))) (node (node (lf 114908697059469) (lf 954852741804097566) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416606359) (lf 6420223629252828135454) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038939215151126) (lf 8781587004781436207116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986683961)) (node (node (lf 48929945346069) (lf 1008905283517022260) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 7822230227550390878248) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 114359276273686) (lf 761933) (lf 761933)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 6641584550441164013584) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476048404616) (lf 7896125296833490157620) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257863) (lf 8781713118765142343716) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 1008885487811190800) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 118756383326216) (lf 1728595) (lf 1728595)) (node (lf 7449944145) (lf 9076770962947600744504) (lf 7449944145) (lf 7449944145))) (node (node (lf 1677893651) (lf 918841537642201128) (lf 1677893651) (lf 1677893651)) (node (lf 1107989974287270038) (lf 8264916051025648255006) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061472918) (lf 90169483231246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980549869)) (node (node (lf 119307280507017) (lf 1135012670153392192) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575599) (lf 8265105207707556298792) (lf 12953575599) (lf 12953575599)) (node (lf 778319) (lf 107763145932836) (lf 778319) (lf 778319)) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 6641611572038928285712) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 954868679756595264) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 114361557975096) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 864774695835664408) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 135249057988616) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019665060905138) (lf 9076734941847163109446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136283269) (lf 94568939372588) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622761) (lf 7527136360068471586846) (lf 12416622761) (lf 12416622761)) (node (lf 119311441764505) (lf 9003056021156922195982) (lf 119311441764505) (lf 119311441764505)) (lf 3187075)) (node (node (lf 1288081174635470870) (lf 116553870327875) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 1900648) (lf 15101305041) (lf 15101305041)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1135024766928781398) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664488512300269574) (lf 7527082325669036064814) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258181) (lf 129755660517446) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 112163272884259) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532865973856059428) (lf 7822338300747308433424) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523106831) (lf 1135024762163740750) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 135254426697816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 878296495940796446) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 9298077831044803428376) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 9076843038133824847960) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 14429659287) (lf 14429659287)) (node (lf 1564843) (lf 7084324435803647606824) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 7969822183543728963604) (lf 1827019) (lf 1827019)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 6346391609265000529936) (lf 127005338443943) (lf 127005338443943)) (node (lf 15637995657) (lf 1008901980485697582) (lf 15637995657) (lf 15637995657)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020005387) (lf 864780748316999696) (lf 3020005387) (lf 3020005387)) (node (lf 1433647) (lf 7526983234382605828120) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 9002677715489687502856) (lf 53331750412305) (lf 53331750412305)) (node (lf 909359) (lf 8781541992974418231352) (lf 909359) (lf 909359))) (node (node (lf 114358941237388) (lf 1008893184392585246) (lf 114358941237388) (lf 114358941237388)) (node (lf 16577454265) (lf 756691604051656734) (lf 16577454265) (lf 16577454265)) (node (lf 122610110881943) (lf 9002983962463372509196) (lf 122610110881943) (lf 122610110881943)) (lf 7047159865)) (node (node (lf 31337759285257) (lf 1135014320561684532) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 7527136365566029725736) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 130851950936086) (lf 16980386013) (lf 16980386013)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 7895963147455695224848) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663051) (lf 963869282075787316) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 1135014318145765392) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071952929991475342) (lf 7084324427007554584600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 134149546344456) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 202317522370640) (lf 9076843020541638803512) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5704458261) (lf 1008898686447255592) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 7527055295275178770462) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 114358739402766) (lf 5973401685) (lf 5973401685)) (lf 1139544861982818492)) (node (node (lf 828746454143238280) (lf 954875276826345539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 127554355527716) (lf 15101321375) (lf 15101321375)) (lf 3457327))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 8560118005452542083208) (lf 7822203192758487072784) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871749) (lf 8265096213702441074752) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 130854232637496) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 83568118751256) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864341) (lf 7527082313574408159256) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 78074720927756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 9002983994349209714758) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230218758660702340) (lf 954870334929666092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 9298023791147809767454) (lf 12416524441) (lf 12416524441)) (node (lf 15101272277) (lf 90169885884436) (lf 15101272277) (lf 15101272277)) (lf 3260675)) (node (node (lf 122056462221454) (lf 117660831105102) (lf 122056462221454) (lf 122056462221454)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 2015350) (lf 1892581) (lf 1892581)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 6198790635077291409424) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 8264952088618760306734) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 127557308317776) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 711647910458277904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 963849490866487312) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 9298167937122211463254) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598604) (lf 135255500439656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 864780749256523806) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 1134990677303214104) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 7231952416195958210572) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 9003083094431732973676) (lf 16577880279) (lf 16577880279))) (node (node (lf 10671546503) (lf 864790095440904244) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 9297933724652820332584) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 8781587009179482718228) (lf 6510321749) (lf 6510321749)) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 7526983229984559317008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564237449) (lf 8265105211006091182126) (lf 14564237449) (lf 14564237449)) (node (lf 7047274535) (lf 129753378816036) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 918813493921603600) (lf 5167521805) (lf 5167521805)) (node (lf 11142328842320922066958) (lf 8264852997332330070040) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436448785) (lf 6789077433839769534472) (lf 5436448785) (lf 5436448785)) (node (lf 16040935654) (lf 8560226100085774745656) (lf 16040935654) (lf 16040935654))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 10134659219) (lf 10134659219)) (node (lf 12013854871) (lf 9297915704756752678942) (lf 12013854871) (lf 12013854871)) (node (lf 135804116164759) (lf 7674521152677973508110) (lf 135804116164759) (lf 135804116164759)) (lf 1693418338057388088)) (node (node (lf 10330428896601853558792) (lf 105558351306816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 9298077839840896450600) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7969822184643240591382) (lf 1826911) (lf 1826911)) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 130853024677926) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 774702701744513048) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 7895981166252251250712) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 107761266884616) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 8560181070686570725444) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704687637) (lf 783720904101576748) (lf 5704687637) (lf 5704687637)) (node (lf 31339638497305) (lf 8264925058224903012382) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401625) (lf 7969822180245194080270) (lf 5973401625) (lf 5973401625)) (lf 210014103650366)) (node (node (lf 972878684850651272) (lf 963882483530252364) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 9297942734051098345516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 114360350015526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506485))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154485291) (lf 7084360451406527102992) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 954875276826361932) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501035) (lf 118760544075846) (lf 8389501035) (lf 8389501035))) (node (node (lf 87420906365067) (lf 954870333587488792) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 82472767504396) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 8560262142076933308496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830433718291) (lf 1008913530458210348) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288604825) (lf 8265060166213724373022) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905638552) (lf 114359142055956) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3482023)) (node (node (lf 303139) (lf 138546787237955) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 127555697705016) (lf 1876131) (lf 1876131)) (lf 3162439))))) (node (node (node (node (node (lf 548875) (lf 3244363) (lf 548875) (lf 548875)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 13758931077) (lf 1135001672419491884) (lf 13758931077) (lf 13758931077)) (node (lf 1990891) (lf 118760409858116) (lf 1990891) (lf 1990891))) (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (node (lf 11745452171) (lf 8264952072126085890064) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 9298113888429124780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 129756331606096) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938911371) (lf 1008889885857701912) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 7896071238244798824472) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 114358605185036) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 9003056057440805912656) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 864786790463569966) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 1134993975838097438) (lf 516139) (lf 516139)) (node (lf 778315) (lf 134150351650836) (lf 778315) (lf 778315)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 7526956208386795044880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995717) (lf 7896071250339426730030) (lf 15637995717) (lf 15637995717)) (node (lf 15638241477) (lf 130856380121176) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 774698305241579536) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 8265105194513416765456) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 5534689829625983565832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 7305793459875714990136) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250851336) (lf 89620801503262) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857884217955877012) (lf 9298122867041077215256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 9002839847275296391180) (lf 65426780905495) (lf 65426780905495)) (lf 7986913337)) (node (node (lf 1253401) (lf 954870335466537012) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 7084360464600666636328) (lf 499765) (lf 499765)) (node (lf 8389369941) (lf 1228822) (lf 8389369941) (lf 8389369941)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 9297870661063897497616) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638143113) (lf 7896071253637961613364) (lf 15638143113) (lf 15638143113)) (node (lf 6912794663) (lf 8560118002699601379364) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 954870333050617872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 7527028270378879615000) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556881) (lf 101164197019656) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407344877742) (lf 8560262128882793775160) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 810740302842593320) (lf 14161436819) (lf 14161436819)) (node (lf 16577257623) (lf 774706002561171486) (lf 16577257623) (lf 16577257623)) (node (lf 8191327264458147414166) (lf 114358739402766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436585662906428)) (node (node (lf 84122774184073) (lf 1008911880586788928) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 7896161319033439420456) (lf 516143) (lf 516143)) (node (lf 6376054863) (lf 91270471270436) (lf 6376054863) (lf 6376054863)) (lf 3309863))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 7895981161854204739600) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 918839882334961728) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 8781587019075087368230) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204103) (lf 878297595049787416) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466515) (lf 7527055291976643887128) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 129751499767816) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 9003056050843736145988) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 7896017198347805163550) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438565912) (lf 8781587005880947834894) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 16913268928)) (node (node (lf 1279072875734794252) (lf 1135019264605519939) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953559225) (lf 7896017206044386557996) (lf 12953559225) (lf 12953559225)) (node (lf 15101321433) (lf 1622086) (lf 15101321433) (lf 15101321433)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 9298122878036193493036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 114362497499206) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7822284257551779889168) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 963886874261880910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 127557845188696) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783705509597364358) (lf 1135014318682636312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 7822338305145354944536) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 130851279847436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513849524) (lf 8707908156658962727000) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171548823) (lf 954858784151855150) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 134150351650836) (lf 1810643) (lf 1810643)) (lf 3375377))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 8264825971336519286800) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027382921) (lf 8265060175009817395246) (lf 14027382921) (lf 14027382921)) (node (lf 15906676901) (lf 130857722298476) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 810727102260609040) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1062952877763674252) (lf 6420178589958019465240) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465229) (lf 6789068426640514777096) (lf 5436465229) (lf 5436465229)) (node (lf 7449927759) (lf 7969885253729721565240) (lf 7449927759) (lf 7449927759))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577405107) (lf 6641584558137745408030) (lf 16577405107) (lf 16577405107)) (node (lf 103367511432038939215052822) (lf 8560262104693537964044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7852597337)) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 31337759301641) (lf 31337759301641)) (node (lf 1024061) (lf 7896017203845363302440) (lf 1024061) (lf 1024061)) (node (lf 1024093) (lf 118757322850326) (lf 1024093) (lf 1024093)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 7084306408210998558736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874094915720) (lf 8265060178308352278580) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458745999) (lf 9297915701458217795608) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (node (lf 7315726417) (lf 8707908139066776682552) (lf 7315726417) (lf 7315726417))) (node (node (lf 3556941843) (lf 92369916117032) (lf 3556941843) (lf 3556941843)) (node (lf 1107986675349635222) (lf 9297933719155262193694) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798001593970114710) (lf 91268994875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549821)) (node (node (lf 101715094446217) (lf 1135012667535679552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 9298122875837170237480) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 108862657576996) (lf 6375989279) (lf 6375989279)) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 828755251310133384) (lf 7084333429808762830864) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947140) (lf 963875879145553984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 118759604551736) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 918823944382414872) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 8264925054926368129048) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 7969822176946659196936) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 8560262136579375169606) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 94563235029036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 864777995108745246) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 82473304375316) (lf 15101272279) (lf 15101272279)) (lf 3195139)) (node (node (lf 1288081174635470862) (lf 116561319460942) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 581699) (lf 864785691690139692) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 1933420) (lf 15101272273) (lf 15101272273)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 1135030259721961539) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736546106338197510) (lf 810743595673223214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258149) (lf 130855172161606) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 116561319460899) (lf 10268844169) (lf 10268844169)) (node (lf 11068532857727317475340) (lf 8265060158517142978576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806735) (lf 8265105231896812109908) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 129757942218856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 878297595452440606) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 954846689524039704) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 118756651761676) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 8781713147352444665944) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1135002774548742190) (lf 10671546515) (lf 10671546515)) (node (lf 1466539) (lf 7527046293573482151976) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 8781478922788425629716) (lf 1728715) (lf 1728715)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 6420178585559972954128) (lf 15503532199) (lf 15503532199)) (node (lf 15638077637) (lf 1135002771931119662) (lf 15638077637) (lf 15638077637)) (node (lf 9003074085041038983332) (lf 101166076067876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167489035) (lf 864770297789153296) (lf 5167489035) (lf 5167489035)) (node (lf 61026049810447) (lf 711652309242986520) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465169) (lf 9076464691784659927048) (lf 5436465169) (lf 5436465169)) (node (lf 7449731119) (lf 9002902921859335503928) (lf 7449731119) (lf 7449731119))) (node (node (lf 114358941237384) (lf 1008913529518686238) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416508055) (lf 7822176178857304195102) (lf 12416508055) (lf 12416508055)) (node (lf 135804250415255) (lf 9076770938758344933388) (lf 135804250415255) (lf 135804250415255)) (lf 1693418338862825560)) (node (node (lf 48929945329673) (lf 918839882200645667) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 864783492666884136) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 135249997512726) (lf 14832804045) (lf 14832804045)) (lf 3473695))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786378440712) (lf 8264898028930557345808) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5302231115) (lf 1008905279020580916) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 118758396592166) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 734173610880778264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260750) (lf 7527046284777389129752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (node (lf 202317522337872) (lf 8781713129760258621496) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46732801155093) (lf 1008913530189774888) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542185) (lf 783713201815928862) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603545) (lf 118756785979406) (lf 48934106603545) (lf 48934106603545)) (lf 210014640652382)) (node (node (lf 972861642219094152) (lf 954875284275494988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 7822203208151649861676) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 134151425392676) (lf 14967038111) (lf 14967038111)) (lf 3522863))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 7895990169053459496976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 9298113881832055013440) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 135252279214136) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863667727) (lf 107212584894488) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 810731501045317656) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 7969633027961332547596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 8781695123058330501190) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 963864889196724268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703145) (lf 918821190637289502) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622493337) (lf 91269397528596) (lf 123709622493337) (lf 123709622493337)) (lf 3326211)) (node (node (lf 122058542669974) (lf 123151745400899) (lf 122058542669974) (lf 122058542669974)) (node (lf 1630403) (lf 918828887218683948) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 108863999754296) (lf 1925349) (lf 1925349)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 6346364587667236257808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777927) (lf 9297969756748374245422) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 129756331606096) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 1008885487811280912) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 76974940848136) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 130857722298476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 864777994370547742) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 7896161310237346398232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 7674674273965792755724) (lf 65426915254295) (lf 65426915254295)) (lf 16577781975)) (node (node (lf 118208171532423) (lf 918841538447507508) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 7084333443002902364200) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 9002947938064399990804) (lf 6510321741) (lf 6510321741)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 711647911196475408) (lf 1384489) (lf 1384489)) (node (lf 15637979273) (lf 9298122879135705120814) (lf 15637979273) (lf 15637979273)) (node (lf 7449927751) (lf 130852890460196) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217707533) (lf 918841536031588368) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 9297870665461944008728) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223377) (lf 7969669054559328321544) (lf 6510223377) (lf 6510223377)) (node (lf 131407344877742) (lf 8707800052675719594040) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 16577355943) (lf 6420241643651337650206) (lf 16577355943) (lf 16577355943)) (node (lf 135804653068487) (lf 90169483231246) (lf 135804653068487) (lf 135804653068487)) (lf 1693417238545760312)) (node (node (lf 10330573011789929414664) (lf 107215269249088) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592303) (lf 954855485617061928) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 7674737329858134196246) (lf 6510338135) (lf 6510338135)) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402149) (lf 7084324422609508073488) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 9298113875234985246772) (lf 15772246155) (lf 15772246155)) (node (lf 860263) (lf 134151559610406) (lf 860263) (lf 860263))) (node (node (lf 918828891447050372) (lf 774708756306296856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7717953587) (lf 8264916047727113371672) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 108860778528776) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103080490516530) (lf 9076689904751377694788) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 83418980840614172431630340) (lf 878297596391964716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 7084360459103108497438) (lf 3825639465) (lf 3825639465)) (node (lf 6510288981) (lf 8560117990604973473806) (lf 6510288981) (lf 6510288981)) (lf 1720439936224313406)) (node (node (lf 156134677839884) (lf 1008918477656555596) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223028284) (lf 7084360466799689891884) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 118758396592166) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (node (lf 7181033515) (lf 7527082309176361648144) (lf 7181033515) (lf 7181033515)) (node (lf 130306960629957) (lf 963882476215320652) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742797) (lf 127556637229126) (lf 7315742797) (lf 7315742797))) (node (node (lf 96216999387275) (lf 963853888912908312) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 9297969744653746339864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 91268860657676) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576181) (lf 8707836094666878156880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 1135001675037114412) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845361676440) (lf 9298077834343338311710) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778333) (lf 118757188632596) (lf 778333) (lf 778333)) (lf 3514795)) (node (node (lf 319523) (lf 138551552344142) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 9298077842039919706156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 129754720993336) (lf 1925351) (lf 1925351)) (lf 3211591))))) (node (node (node (node (node (lf 548883) (lf 3375437) (lf 548883) (lf 548883)) (node (lf 1400995) (lf 1135023665269669972) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 7896161321232462676012) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 129755526299716) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 9297969740255699828752) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 8265105227498765598796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 130855843250256) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911367) (lf 1008913529116033048) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 8265006119719660945432) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 118756651761676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 9076843033735778336848) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893331) (lf 918829992434565166) (lf 10268893331) (lf 10268893331)) (node (lf 417835) (lf 7896161313535881281566) (lf 417835) (lf 417835)) (node (lf 680011) (lf 101165002326036) (lf 680011) (lf 680011)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 684626313432203280) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 918829986730311726) (lf 13356277897) (lf 13356277897)) (node (lf 15638241445) (lf 134154915053656) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 9298122862643030704144) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644899552838074382) (lf 81372987424776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909419) (lf 7674728341350577111096) (lf 909419) (lf 909419))) (node (node (lf 1225023080250834952) (lf 86866653634590) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857885867424645268) (lf 9298167903037351002136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 7969930265536739541004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986815065)) (node (node (lf 13745439023113) (lf 963869287243235380) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 7527082322370501181480) (lf 8389107765) (lf 8389107765)) (node (lf 761941) (lf 101165136543766) (lf 761941) (lf 761941)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 6346436645261274316816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874766020804) (lf 9298023803242437673012) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040927463) (lf 7969885242734605287460) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 963849490866397200) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 756688305516773400) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 108860778528776) (lf 15101206673) (lf 15101206673)) (node (lf 7449976937) (lf 8707836081472738623544) (lf 7449976937) (lf 7449976937))) (node (node (lf 945853788350218387) (lf 864783498371137576) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 855785096216887446) (lf 7822194193255813709854) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571222) (lf 129751902421006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711436585126035516)) (node (node (lf 101715094462613) (lf 1008911876090257472) (lf 101715094462613) (lf 101715094462613)) (node (lf 516127) (lf 8265096200508301541416) (lf 516127) (lf 516127)) (node (lf 778327) (lf 1343524) (lf 778327) (lf 778327)) (lf 3326247))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 8264916043329066860560) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542568) (lf 107764488110136) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 25840603766799) (lf 810737553325326360) (lf 25840603766799) (lf 25840603766799)) (node (lf 1990835) (lf 783709903281045528) (lf 1990835) (lf 1990835)) (node (lf 64327403610181) (lf 130851011411976) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 7969930297422576746566) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 918828892922937388) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 8264952079822667284510) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509781) (lf 8560262105793049591822) (lf 123709622509781) (lf 123709622509781)) (lf 1835200)) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 8264952087519248678956) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321425) (lf 1704016) (lf 15101321425) (lf 15101321425)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1135024764781297750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 118760544075846) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 7896071233846752313360) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 1135023662652096590) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639725) (lf 129756868477016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206245908618) (lf 756694358199435294) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859493557) (lf 7896125281440327368728) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 90169349013516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 8781695132953935151192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 963865983540813870) (lf 10268893319) (lf 10268893319)) (node (lf 1548459) (lf 9298122870339612098590) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7305739396888977145876) (lf 1810635) (lf 1810635)) (lf 3408145))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 9297843639466133225488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143175) (lf 954858784151945262) (lf 15638143175) (lf 15638143175)) (node (lf 16443547845) (lf 135255768875116) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 878300893047848976) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 6641539518842936737816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 7305577260705321746440) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 8560181064089500958776) (lf 7449927727) (lf 7449927727))) (node (node (lf 936828446616682632) (lf 954870333990141982) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819308711) (lf 7084306415907579953182) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038389123694614) (lf 8707836057283482812428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7852597305)) (node (node (lf 48929945346057) (lf 1008913530995081268) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 8264952085320225423400) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 127553416003606) (lf 15101305045) (lf 15101305045)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 7527028265980833103888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766020744) (lf 9298077846437966217268) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16577847527) (lf 107763280150566) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 1134996725959720976) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780147877691534) (lf 6420241640352802766872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718215763) (lf 129751499767816) (lf 7718215763) (lf 7718215763)) (node (lf 1657385143260479568) (lf 8781695115361749106744) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1677893637) (lf 954855490918711336) (lf 1677893637) (lf 1677893637)) (node (lf 1107989974287171734) (lf 6641611579735509680158) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777753) (lf 101164599672846) (lf 1777753) (lf 1777753)) (lf 16980484317)) (node (node (lf 119309428007061) (lf 112155421147203) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564847) (lf 9298167911833444024360) (lf 1564847) (lf 1564847)) (node (lf 778271) (lf 114360215797796) (lf 778271) (lf 778271)) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468516) (lf 7527055287578597376016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 1135012667535769664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 127555697705016) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 918817891968114712) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 9297942723055982067736) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 7969930263337716285448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566579) (lf 8707836089169320017990) (lf 8389566579) (lf 8389566579))) (node (node (lf 954846693886673028) (lf 107213927071788) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526441) (lf 7822284265248361283614) (lf 12953526441) (lf 12953526441)) (node (lf 123709622509721) (lf 6789077440436839301140) (lf 123709622509721) (lf 123709622509721)) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 117653516173347) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 1949806) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 1135030264486920288) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 7822230230848925761582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 135253218738246) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342585993) (lf 684626312694005776) (lf 11342585993) (lf 11342585993)) (node (lf 11068532865973856059404) (lf 9298077826646756917264) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028197556295) (lf 9298122900026426048596) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307497500845) (lf 130857453863016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 963853888912998424) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 127552744914956) (lf 48934106587159) (lf 48934106587159)) (node (lf 974935) (lf 9076897081329353392216) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 1135002771931029550) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466222563498) (lf 7895981175048344272936) (lf 104466222563498) (lf 104466222563498)) (node (lf 122060556353738) (lf 9002839851673342902292) (lf 122060556353738) (lf 122060556353738)) (lf 3162391))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 6641539514444890226704) (lf 11745419399) (lf 11745419399)) (node (lf 14027366537) (lf 7896161322331974303790) (lf 14027366537) (lf 14027366537)) (node (lf 1892455) (lf 118758262374436) (lf 1892455) (lf 1892455))) (node (node (lf 1140957189) (lf 918813493921341456) (lf 1140957189) (lf 1140957189)) (node (lf 61026049777679) (lf 7822131139562495524888) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 82472499068936) (lf 6510223437) (lf 6510223437)) (node (lf 7449927759) (lf 9076689898154307928120) (lf 7449927759) (lf 7449927759))) (node (node (lf 114358941221000) (lf 1134996726899245086) (lf 114358941221000) (lf 114358941221000)) (node (lf 16577405095) (lf 7895963155152276619294) (lf 16577405095) (lf 16577405095)) (node (lf 135804116164807) (lf 9003056020057410568204) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338862825528)) (node (node (lf 48932092846101) (lf 918839888039215168) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091061) (lf 7822284270745919422504) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 118757322850326) (lf 16980353237) (lf 16980353237)) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786378424328) (lf 9297915697060171284496) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99740291179273090748661770) (lf 1135006070466002996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 711652308504789016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664227982) (lf 774702704026288152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 91268592222216) (lf 16309199059) (lf 16309199059)) (node (lf 202317388120144) (lf 9003083065844430651448) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 3556941829) (lf 1134999476013858856) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542169) (lf 7822203200455068467230) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 127552879132686) (lf 6510288983) (lf 6510288983)) (lf 210014640652350)) (node (node (lf 972878684850667668) (lf 963882481382768716) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047702584) (lf 7895990184446622285868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1359910) (lf 1843297) (lf 1843297)) (lf 3391797))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962452104) (lf 8264925050528321617936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 8265105220901695832128) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 127556503011396) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81604190059559036492267526) (lf 954852741401444376) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93089501971846011145191444) (lf 7822230218754297856024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 81373255860236) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564533) (lf 9003056051943247773766) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813060) (lf 1008900885470511148) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288703129) (lf 7822338308443889827870) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 1212436) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 122058542669966) (lf 123158389325902) (lf 122058542669966) (lf 122058542669966)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 114361557975096) (lf 1990885) (lf 1990885)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 6420151563962208682000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 7527136368864564609070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 130855843250256) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 756694357259911184) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 1134986279256702992) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 7969624018563054534664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 134156257230956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1224988445433233416) (lf 918823944785068062) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 8265096191712208519192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 7969822179145682452492) (lf 65426781003847) (lf 65426781003847)) (lf 135805928259798)) (node (node (lf 14429708439) (lf 98961281540148) (lf 14429708439) (lf 14429708439)) (node (lf 532541) (lf 7527055300772736909352) (lf 532541) (lf 532541)) (node (lf 8389402717) (lf 9002983966861419020308) (lf 8389402717) (lf 8389402717)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143185) (lf 7527136372163099492404) (lf 15638143185) (lf 15638143185)) (node (lf 7449927719) (lf 134151425392676) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020005381) (lf 79170072240144) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594819598) (lf 6420223625954293252120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396644407632502292496) (lf 90169080578056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407344877742) (lf 8781587028970692018232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 878296496611885096) (lf 14161191059) (lf 14161191059)) (node (lf 16577355927) (lf 6641602572536254922782) (lf 16577355927) (lf 16577355927)) (node (lf 122609976533143) (lf 91268994875406) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 10330573028832560988180) (lf 954868679756505152) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 963862685006020648) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 8560181045397803286550) (lf 6510338127) (lf 6510338127)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 7527046280379342618640) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 8265105214304626065460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 860261) (lf 135251071254566) (lf 860261) (lf 860261))) (node (node (lf 918828891648401540) (lf 774702703288090648) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482931) (lf 9297933715856727310360) (lf 1482931) (lf 1482931)) (node (lf 16309182611) (lf 114358336749576) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 7969930296323065118788) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 810742501865848876) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 7527082316872943042590) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 9002839848374808018958) (lf 53332287332377) (lf 53332287332377)) (lf 16980385985)) (node (node (lf 156136825323532) (lf 1008918473160097859) (lf 156136825323532) (lf 156136825323532)) (node (lf 175926223028280) (lf 7527082324569524437036) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 127554489745446) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803))) (node (node (node (lf 9731907719) (lf 3473789) (lf 9731907719) (lf 9731907719)) (node (lf 11745468587) (lf 810727102998806544) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 1008918473160114252) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 129755660517446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365063) (lf 963877532842246168) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 7527136356769936703512) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 1146892) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 8781623070961850581072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830433718279) (lf 1135014320024813612) (lf 47830433718279) (lf 47830433718279)) (node (lf 516157) (lf 954849988058923038) (lf 516157) (lf 516157)) (node (lf 761939) (lf 127553281785876) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 352291) (lf 963886879429279828) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 954857684640317484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 130854232637496) (lf 1990887) (lf 1990887)) (lf 3227975))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1135023662652096579) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 9298113870836938735660) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 130855037943876) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 15771984011) (lf 7527136352371890192400) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132620) (lf 9298122895628379537484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 134154378182736) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6420178585566483398790) (lf 1134996726496591896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 9298023787849274884120) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 127552744914956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 8781713142954398154832) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87421443301511) (lf 95668451000366) (lf 87421443301511) (lf 87421443301511)) (node (lf 1414164371881738282) (lf 8265096195010743402526) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1558297154291384394) (lf 118757188632596) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 10846892702916925472774) (lf 7822104113566684741648) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564335815) (lf 7822338317239982850094) (lf 14564335815) (lf 14564335815)) (node (lf 16443613413) (lf 130857453863016) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 783705504496336912) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 6198817661073102192664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 6124985639985762959368) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 8707746009480191049784) (lf 7449960495) (lf 7449960495))) (node (node (lf 79724190736521) (lf 107212987547678) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416606375) (lf 6346436652957855711262) (lf 12416606375) (lf 12416606375)) (node (lf 103366625961301253300994070) (lf 8707800028486463782924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986815033)) (node (node (lf 31337759301653) (lf 963869282075697204) (lf 31337759301653) (lf 31337759301653)) (node (lf 499757) (lf 810740297138339880) (lf 499757) (lf 499757)) (node (lf 8389369933) (lf 108861718052886) (lf 8389369933) (lf 8389369933)) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 6420223621556246741008) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882010476680) (lf 918833285265195060) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16577798375) (lf 8560181053094384680996) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 963877532305375248) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458746023) (lf 7895963151853741735960) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329734800) (lf 114358336749576) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976913) (lf 9002983986652628320312) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220629) (lf 918826693899681832) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 7895981169550786134046) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076770979996205891734) (lf 130851414065166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088509751603462204)) (node (node (lf 101715094462601) (lf 1008913531800387648) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 9298113868637915480104) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 101166076067876) (lf 6376054815) (lf 6376054815)) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 9297933711458680799248) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 7896125303430559924288) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 108863999754296) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789811215) (lf 864780748853870616) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308920467) (lf 7822203197156533583896) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 134149546344456) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 8781587036667273412678) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136316053) (lf 918841537910636588) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 9297969747952281223198) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 9002983963562884136974) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 1288081172555022350) (lf 116559171977294) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1597507) (lf 9297969755648862617644) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 1769560) (lf 15101305049) (lf 15101305049)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1135024762163740739) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 7084360467899201519662) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 127556637229126) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 11068316684945203691532) (lf 918813494055895056) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806791) (lf 1008923970718318670) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 130856380121176) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206245908614) (lf 774708756708950046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973625493) (lf 8265060162915189489688) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 101164465455116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298262528114529304756) (lf 9003056061838852423768) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118207768879239) (lf 1008901980485607470) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 6641602578033813061672) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 7674674278363839266836) (lf 1827027) (lf 1827027)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 11745435815) (lf 6198817656675055681552) (lf 11745435815) (lf 11745435815)) (node (lf 14564253833) (lf 963865983540903982) (lf 14564253833) (lf 14564253833)) (node (lf 16443547813) (lf 134156391448686) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957195) (lf 864770297587589136) (lf 1140957195) (lf 1140957195)) (node (lf 1062952877763625100) (lf 7084261376612771282968) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223439) (lf 7969660047360073564168) (lf 6510223439) (lf 6510223439)) (node (lf 909391) (lf 8707755016679445807160) (lf 909391) (lf 909391))) (node (node (lf 936828446616682632) (lf 963857187447791646) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819308695) (lf 7527028273677414498334) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 8781623033578455236620) (lf 119311441748119) (lf 119311441748119)) (lf 7852466233)) (node (node (lf 48932092846103) (lf 1135006073083625524) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 9297969753449839362088) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 129752439291926) (lf 15101305037) (lf 15101305037)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 756683907470262288) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874766004360) (lf 954862082686828596) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040911047) (lf 108862791794726) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 1134986279256612880) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 6641602569237720039448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933395) (lf 130851011411976) (lf 5704933395) (lf 5704933395)) (node (lf 202317522370664) (lf 9003056044246666379320) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 3556974613) (lf 963862690173468712) (lf 3556974613) (lf 3556974613)) (node (lf 1107989973884518550) (lf 7084333437505344225310) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287348821) (lf 108861181181966) (lf 53332287348821) (lf 53332287348821)) (lf 16980484285)) (node (node (lf 119309428007049) (lf 112163272900684) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564831) (lf 6641611587432091074604) (lf 1564831) (lf 1564831)) (node (lf 15101321431) (lf 118758262374436) (lf 15101321431) (lf 15101321431)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 783705505234534416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7896161332227578953792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 129754720993336) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750407) (lf 918841536568459288) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864357) (lf 7084360455804573614104) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 8781713103371979554824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679221) (lf 8781623065464292442182) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087250813074) (lf 954857689941966892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 7896071241543333707806) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 7969669061156398088212) (lf 14564384921) (lf 14564384921)) (lf 3227907)) (node (node (lf 104464276177038) (lf 117653516173379) (lf 104464276177038) (lf 104464276177038)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1998964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 5829855753602429288464) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 7896017207143898185774) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 118761215164496) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342651529) (lf 878285499884830736) (lf 11342651529) (lf 11342651529)) (node (lf 11068532865973856010252) (lf 954842291477528592) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 43435743043599) (lf 9298167936022699835476) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 134155988795496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 810734798842003486) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460757) (lf 1008889885857792024) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 130851279847436) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 9076897090125446414440) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8264916056523206393896) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 8560226080294565445652) (lf 1810525) (lf 1810525)) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 7084261372214724771856) (lf 15503581351) (lf 15503581351)) (node (lf 15638143173) (lf 9298113871936450363438) (lf 15638143173) (lf 15638143173)) (node (lf 7047274567) (lf 127554355527716) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020038157) (lf 918823943845543952) (lf 3020038157) (lf 3020038157)) (node (lf 11142328850567594852390) (lf 7895918115857467949080) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395921) (lf 82472499068936) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449731119) (lf 7969930289725995352120) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 1134993975838007326) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 8264898036627138740254) (lf 16577405079) (lf 16577405079)) (node (lf 118211661586583) (lf 82472901722126) (lf 118211661586583) (lf 118211661586583)) (lf 1693418338862694456)) (node (node (lf 48932092846089) (lf 918839882200670272) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091053) (lf 8265060171711282511912) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 7305739397988488773654) (lf 16980353229) (lf 16980353229)) (lf 3522847))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 6420241635954756255760) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 878288798956634136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 7822194189957278826520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 101164197019656) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 9076897063737167347768) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704425477) (lf 1135014319756378152) (lf 5704425477) (lf 5704425477)) (node (lf 4362543157) (lf 7895990176750040891422) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 130851414065166) (lf 53332287348761) (lf 53332287348761)) (lf 210014640521278)) (node (node (lf 972878684850667656) (lf 963882476215304259) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047702584) (lf 8264925065921484406828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 101166210285606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 9297942718657935556624) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 9298122889031309770816) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 129755526299716) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 954846689523949592) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 7896017195049270280216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 8707529812508821061644) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852433461) (lf 8781713137456840015942) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 101716973658265) (lf 7896125284738862252062) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272217) (lf 101165002326036) (lf 15101272217) (lf 15101272217)) (lf 3449251)) (node (node (lf 999903581552427150) (lf 138549404860494) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 118759604551736) (lf 1876163) (lf 1876163)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 6641512492847125954576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027382981) (lf 864786791201767470) (lf 14027382981) (lf 14027382981)) (node (lf 15906709733) (lf 127557845188696) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 878294295977984016) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 8265096187314162008080) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 78074452492296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 134156391448686) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389073414974177288) (lf 918821190502998046) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 9298113859841822457880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 8560117989505461846028) (lf 47834326425623) (lf 47834326425623)) (lf 7986913385)) (node (node (lf 14429642887) (lf 107214463942708) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 783718699374067752) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 9003056024455457079316) (lf 794717) (lf 794717)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 7895918111459421437968) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335753) (lf 864790089736650804) (lf 14564335753) (lf 14564335753)) (node (lf 7986798663) (lf 135250937036836) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167489029) (lf 107212048023568) (lf 5167489029) (lf 5167489029)) (node (lf 96218744414351) (lf 6641584554839210524696) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 91268592222216) (lf 15101206733) (lf 15101206733)) (node (lf 16040935598) (lf 9002947957855609290808) (lf 16040935598) (lf 16040935598))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 12013723795) (lf 12013723795)) (node (lf 16577454247) (lf 7084324430306089467934) (lf 16577454247) (lf 16577454247)) (node (lf 135804116066455) (lf 1163278) (lf 135804116066455) (lf 135804116066455)) (lf 1711436585663037532)) (node (node (lf 10330573028832560988168) (lf 963875884313002048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532543) (lf 1008898681950814248) (lf 532543) (lf 532543)) (node (lf 794719) (lf 7969930271034297679894) (lf 794719) (lf 794719)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 774698305979777040) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 9298122882434240004148) (lf 1679437) (lf 1679437)) (node (lf 860201) (lf 7305739406784581795878) (lf 860201) (lf 860201))) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 6641611576436974796824) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 118756383326216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 8781587035567761784900) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235091) (lf 878300894926897196) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 810734799580200990) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 7674737325460087685134) (lf 5973385241) (lf 5973385241)) (lf 2064608)) (node (node (lf 156136825651220) (lf 1008918479804039244) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223011896) (lf 810742496161595436) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457315920) (lf 1507384) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 3506557) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1135019264605536332) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 118761215164496) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387271) (lf 1008889885857439768) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740181) (lf 864774696573861912) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 101164465455116) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 9002983999846767853648) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 878300895061114926) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 963857187447881758) (lf 499755) (lf 499755)) (node (lf 761931) (lf 129752305074196) (lf 761931) (lf 761931)) (lf 3383707)) (node (node (lf 417827) (lf 963886874261880899) (lf 417827) (lf 417827)) (node (lf 14295867589) (lf 963864884029276204) (lf 14295867589) (lf 14295867589)) (node (lf 1892547) (lf 134152767569976) (lf 1892547) (lf 1892547)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p34598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34d277fc72b1a453ade75b8f031df21cbc75c4eb7a13e3bfc3968eb6a13f1cc43958ebea13b3a0c74286c51d01426e34b875ea1330f2480d50978d62412284ac391054d424e1f885ad0b5e102a848c88f0fbf0e1c3f787dea11f17c435d508d8e3a422e1a18542a1130f2435d50878ba217b2842c09f01a9420e26a86e8a103027c0844e7385fe05aa213c4271ce541fe102827f00491e060288780a0fb0f241f2507b802e183278ac64308270fac2094ed79dae1cb43958ec89daf3b5c3988f14a0f30fac02d8414a0ef0b741ca4ec38e461c847615075840619443065073809e01447305071828214bc26f506f84ba19440308238a0ab017482a487390e62a143788a7e90e71bcc37b8aa08f771eec40bc8730f051fe683088168f030fac20980750ff221c43c048839106221440e506d802a006c084506b84fa0b32834c4ed20cf21ec410c86f104141966f890638e3e37ba43bc6450cc91dd643b8775107e176a436c87b0e6e1dde3bb886c8e7f167439f43fb87d20fea830c8710ff1417e6e28de904823752106c1f90419417650c8363149541661d287408603189c3a4869b0ec20ebc82c829d0d7e3f747ae8fbd0e120c041ca505b87d218441fd50598ec20ebc35f8fdd1eba3ef413e870906220a9282bc6df0b29415613e80a5020d037609c816c81b3036400580dc9eeb0f3c7ba50538b660ffc2415051878203cc0f5504f8dfe1be4306504d8e2a1d4a343c3a90d0e1d12825c5dd07b61fae42288470fd541262d386811ead13a629487f70f6105d62ed84e903bd05be0b7800d02e9411e10080390c5e0c4413182208edb006c00a85d302111dae003876d0ed54116337845c883b01ac20e50438bba41063ac8e999e7a20f23cfc86f0f3d10761f9853f0ca61072739ce8b1cda1ca474c4427884e39ac3938e90884f1cc43928e72809b01446f1804d1b46046c6f2804f00920fcc6ea8657084d13fe27b84ff0b2940fe3108664a07b0b941ca503b8b66121a782c2dd068d3b067828eb71d721c947604f05a0763be43948f04a0771cc43938f00a073006c0d04427885210746f484270a7e379c3928df0a06f134c2ca50358c5211ec205503384fa0a92818c8730f7540be0538108a05b193c32b82ce8e1f0c1431786e10e1d408610980248efb1edc2ee877d10911eb681087aca0571a8c16950298ef21eca7b4c62b0d3920467b48810a04f19a435c5025a01621d2811c4bf0bd920364069021910a20f280fc15f02ca009280ec6030e11406e13e82d2a03316cc28350178ca640561f9841ca02740042ee501187e6195c20e500f8b5e12fc241500d89a614323c3c8670f0d402e442880c8f27215c3c9485390ce214a804c6dd0e0d401e2d78482a00b21cc3f94825910a2092801c7a3107d1de63bc88108f9721e43e550019ea620fa7ffc825110a21d2415c84710551fde3bb88288f7b1fdc41d87bc9ffb16dc2444ffb875e3eaa416c7f310e620b27fcc7d710de1e927fbc6b11bd93fd63588ff38d7e37b27f8c6f3074a1d0a7f7c65f041638da7f6cfdb1fd719a434d4fe990b21b427f3c64d0d713f9613e82ce9fc73f8c395872d1bed3f8e6fc872f1c3d3f8632f8fd09fbf37fc71287311c513f762fe86030d713f6e2f885f30d713f6616c82f69faf17247af4fd58ef621fa7e9c1e10e8a02b433b8faa9fa31abc7df8fcf8da62166441888510b13f360398cc09f9705a4204850e9f933e14341887d0da221763bc885c9f0b0e9c7c24fc78eae3f1679e88749f87221c7e0cf531f353efe2e486af0ea53ef61d783e49f370e8c7cd4fbb86f20f927dcc3751e613ede1cd8f2c9f6b0d3c7d9c39305ad3ec6102820707293ebe2e48fad877e1abc7d3cfa707b13eae13e82aa9f530e747964fa79e521d62796c6af1e593e9622c85949f470edc34b87509f43197c3694f9f8e421c7c70f4f9d80ca04227cdc5ab0de61d0a7ccc7790f1e04827cbc7e50f4721e43d14f959efa0f5a7c9c21107660a927c8c10503e91f5643c87d49f1f0fd41fb85949f1b154426584f09f17132c2944f559eaa1b527c4c1df0e86051c37585089f0f1a0c14a4f858b561a0c3a24f8385ba3e0613e83b307293dfe2d581de9efb3d4c3f2477f8efe20942944f7b86e2075a7bcc5ab0e853dde0b381d89eeb06240f947b98f721efe43887be9ee703cc7a24f719e520f72360c0e50d62351a35fc6bf0bf61b027b7c0e51a7d3db60738f44821f351c086c10d0026043a7b5c88f10970f5c3f6c77d0fd91f4e3be87d28ed31da442585ee9ed3217c445407f80fe06340eb4f678eb20aec7b2c88b0fa3217c3e84f638d623d862e687589ebf1abc3ac4f5d87921d827adc2bb10b21f3e44287ce9eb304e4012427189a6142210ac21504e13d5e36887451eab216c7a9c87910ed3d4602e81089e9f0ef47a6c3db1e9707ac7a4c7e31e8f22143d64f458b961abc1e287591e8707ac7a0c88d0f6b211c3da4f3f8f163cf644288829e7702b41554f3987ca3cde1c583469e6b15fc2504f3386e63cc61d683e49e5f0ecc1534f2d877e17243ac8f2b87b63ca644188850fc53c9e1c182948f530e741ed80b70fd607843bdc77b0f513c9605b81e11e470484790c7a310f21e3278fc4af07bf16f42ee43dd87be0df41ee4f1d8b3e0e740ef4f1b812e07622f0c4570901177e2f0857b0bbd) (ReplayFast.packedGroup 6 0x3eaa8bcc0cf090945de0b38270a2eb189410f517387923cca8b8c5ad22df141c8b6c58f0bd945ae27383fc853f0a7c10d47bd8c3a08343de83fca2d3192c312916784720884837821ea2cb18c41105163875e0f948b0c3910555457e318821ea2bb017c0e38098a2b700e410d448b86a20752242c4850b1a122a157c139055e347a432c2c910c945661e78348a2af13743728144a2070164881515586de0f928a9c29d0cda44da8a8c51d229f176c3b8883ea29b15842aa8b14a2971b2471d514985ba0c6a8a3c65504714516142860ca2870eb418e51418e2a2c5289fc7f9082544f63a586a0a277140c20551398bf61a6289bc0a1051144d67ed8876a2671914898c61f0cc944be314840aa25b200c3d051098c9e4052873c6e3222143562d68506a19b16bc2404e73805a39ca861c6dd22214236115904da19a10527dacfb501ed372e1e581ee9b4336846e54fe38c8e435a7efca7d06ae2a227e5c2e30289219e4338e329f6b1e243b74f91a19e1052723c5070b26120a722c5910bd9206640c87f49b9f1edc2c341f18ba207c26d0cdcf0a323682720ce471c8a1cc47204f8788b202aa69dc3cd1f69343669d81171a193c9631b84129d87433486a4e7388ca416a442cfdd222121e64438f531f0921c61e78ebc90df191481348679c6e091471848658ca208e23c9c793000d1e560d4879482eb167c0ba48639f1e442242fc655211921461d38f24860319a4180484f87523e1a426cfe31fbd211e1f890c2908b016c873434d87d60d3241dc13b1ce520e638f8ec2906f1714826420f8b663f2a0fcc1f9041d08b60fd822c844f07ec113441587d61052114c1fb04511fbe1e88f9088230fac20847b78fde1eda3d5c7ef0f551e463f787908fbb211c3ee4813908e2112405c84710251f86423880a8ee71f843b947ff90761ffa404c85f10111f2642f87c88f1f217c3c746db90de1b6a3ebc86f0fad1f1e43787c6906b21e441a477190f21dc21c3c879070d201e43c880690072214401445590ce115240cc86710311d9e43887668db7219436d483590c61b6a2f7c8510bdd20ce42785ee906321342f745879072161a417c8330b0d206e41a8586900720bc2c347dd906e161a3b8c8310b0d134640d84d088ab200c22a43878fba0e1a003c771000d1dbe3b780068ecf1d9c00347738ee6001a865c7490c4e432a895c6030d3542f62b290bca1ab016c86a50a9840242a2838c3f720e13c5602d8f14a08b0fd482250518b9641427dec3c91f7940d61f89034851308141444239840608e222ec3f508b9088e100822284430804110421d8402087210fc201043d102e1f8840a89bf0fdc26f421b8402086a7bcc3ab1ef13e8e2db8fa2a2530e4c1c88346a24f00942ff8238a24b0b2435f512389a61502890c18300490abe07c802485530aa41c682aea23f018c80a48578062215a88ec16b2237006c06951198cd21a62837c3cd1f050b1e101906f05820b1c88a47c58fc21f1288bc459090d44561938394a227182c300871ca223193438e50438b7e410a887c0990016042a886c3cf03dd207e43c881e90af0fa43088856a2173e5c1ea510387d6440a884d0570b2a050426f501180da4042883c13d0b29429628090a487fb0fa41fe422b83f608aa882c3b50729437631390dca207146420a51018cae43fa414c587105221bc41950ff80d2405287ec6550e3943ee33585948a7704dc0d481808a6b14ec29a50f98b6614223edc8850fb60e1a870c61f21c1143e01b80988a17142c2c5850ea1a3016c86850f7875e0a923fec7890ff943d631090f38c8e1992878c393059943be1c682cca1db0f1c1a2838b07c91e5601884e7026e0ff40c087f110e21e52875c31306f50bfe18582ff0729434686890cd21b143a61948394a1cf0fac1a690d5219b43343ff447388fa11cc2ca45358a6a1652872c7490ec1438e19d833f07294386334869ca1bf191435e50c9a1921a6286ec6dd21b71d243834817850a0e523f9c8170fe543660fd86410455435e36e871ca1ab07ec321822aa1a708bc35f50d187d618fc28b8414a19f40143fd50cd90761f0a361c591090114c630186c28a5f14c42978594a1971a6c864c6030e0d15263a783948a8f151c2c78548a18f15a4862c4d30a89430e36e862d0c19215e27383fc869b18fc291841486970d2c1c7834c8c7307ec31c478990ce1e223ccc009034118e631c805704550c9642b879886430c941c58320a1831d5c85fcf4103d142f62d690bb8b9e17b285cc4bf0e1542de01a80990026035a85ad0b5216e37441248df8a16f09341278dc6a16b332c661824b197942ce100803f043542c61b2836115dd345e09c816a8e23345468886c91a2d1c2e2d685710bd91a8638885f50e151a7e35085f30d3d42be25f85af09151f3642f87cc98e71bcc37b8c72a15b12e42598b08a15709e415d50a98c62088a853c343066e09b2852c4f90b29428e33486baa143027c069509f8dba1c22781c6dd0c5a1c2277fc3891d7b17440fa4d698b621d826b3c33106560e526b2c3cd068935666b28d589a3f04e40d04d1d9e06347477f8d1e9abb17c46adc5f30d7535666ac8d5b0e5635726b2cd650e621cb46b34d659aca1cbc6b44eb99d723af43628eba9df7201c43c880e9df33bf477c86c51df53c0e7818d310e5a34aa781c7310e5e)) (q (ReplayFast.packedGroup 6 0x14743b85339842209d223dc47108f6165299bc657202a174c99ac3cf03e544ee022913aa66732846aa82471a954cc66a48d4b047e3282864c62721914cbe1ff844ea65b0194088532b819e1a62994c69701a541ee00c907a8f03123c3c0532784be44c2992c15902a2287a991c6512145404e8098744a6431944813531b807e4c6a98fc19103a94c760e18098a63718ac151821ea63302dc4ac531794b2030453d47b98f72083298ac5cd03d54c4e0048110a623019c088520d8b564832987cf4907b1461e03691868f2716ac3a2415b8f26056a986c03702e5437e33490dea61729340608a44a613192c33253038c964c0a80ed01d0d354c1e53793058b3e493e78f924f10791e0631d8780a607097c332530184b6199297fc11102554bf63269026a5f7011468b52f98cd241d297bc3f107e6112a97ac217054901de0288249036e01da3f9c3fb0fe601d2956c5c125594bce3258238a5db17fc97652f18c02181c35c52ef877a0f62976c6050d71079e0bd81e6a5d7195c03691a0a5d30c4410e52e781820782972c3f707e6150a971c6290c4e1412970c66f0b294b7e102820305994b762cf91f4833706540cd8024a5b716fc2cf8770a5b3134c2b38506a5af08cc13752d585060b4a969c3f107ea1202968c59b08dd4b3e37d87010c194b360398124a57709e407492baa5970f3c2e992c9833a07ca963c5fd0be21c32962c44f088e4b0e3249014a583167c95552bf879e06240f752bd8ba6062c0f952bb87861adc7b352b9879e06640f752b78b3e4aac80185daa56b12c42de92b38b3e4aac958d0030bb91e463c88848a55f164c2c88544a55b07ac14bc7ad0bb50a4e14b837f05254aae1d380b703c14aa6335845c80f701ec09952a78996154c278527b878a49ea16ac62f04450b4616a839105a11a1e2cd92030d0d494e2e39252a54b08bc1a552a3879a4a861179129a2520b3a0c7c18f03ad4a7e3128222a42f1d5c8f19216a53b1a14934c4ab24d1485e1ab9216a5371c549355299904e3d4c8f4529791121d5a94ac7150996114c2d091e10ead0bde37983a90d061d0443d887d0fae1f3417b52939e521d5a948c5cf0ada17b2947c59d1fe14a3626d8144a5170f247dd4f61878a3d82944cf3d1ec70f047b142fb8742082c1ad82faa50f12d47f452858c56087a15bc5ab0d060adc3a247d385761f4c2505215828e4852941c3c91f714a062d38744a4ff1b8c26f486d8e2a21b47bc527d8e6e478c3ab527b9e8207b2815c0df205549e6315821c85ef082c148838505ed49de11782ce856f09e443a887d0f9e1f3442e82b7052209043675275843a18bc3158750a4e709e414a52719e7a3f5a937c5a70d0d49b61c082f888df114c237526b899615442945269877e1abc933c5c91fd1499611a8d64a4c7021409a5261877e489e2e29226a4bf1c5492ec3bf0ead496e1e39154a4b322048f4525786da0f92441c4cb0aa21c5427888830ead49562e38f3d24a70f149134fc78b8e0f1438a8fc723d1494626185af0bd949260659248a49f3cf47afc5cb078a3d7a926c2110635492e3588758a4930314012524785ba0c7a922c4c3019e1a5c90852438b22121a920c65f1cd948fe3898177069547562d1873723aa1d0a91ec68107ae48ee7be8744a473164c24347e18fc211aa91bc4c3246b033c09a523388a611aa918c453245f1abc250522d89ae0512915c23f1ca948a611a80ff0599208e3d58822a44f1c543ab5225854a488e3158220a44321ec3a146d58cbe1b5290fc3ab0b5619dc3a2521d8422486c3a482a6a437084418e521989a6150a90bc6f70e6d4856375831ea427114c25052119c8a121a907c5a70d0248361d58744a417059c18f52098cbe1cd2903c6b11fd1470e2fa91c2a40b0174088520390fe204c2eb52018b463fc27f4cfe90eb147fe2e88f74a3af0f448eb51fd8aaa177a8fdc3c51e861d5a8fcc811093947de35b8758a3eb053c0ef51f39ea63fc28f8c759102212828f7c14703bd425684a83e4a3db3f147bc51eb8b461bc43a145838b0611ba8f4c6f11ef1479e7e28742a3cb1cdc8f1c77711111d6e265875b23c31f7444651df904213b28eec3c905a5476e2c78504a3b3474c23651d782023af240ac10105a51f4e3e98814a3ab1ddc43d51d390121e9a415c82b11191f863f0887ea3a30e947f8814f10fe1dec0ef51cf88ba16528e6c87d101211ba8e5c7a30f39472615291c785021a628e2c6270e12470e3018698a3830f1c798c3671e6146fe021821aa37b0f140f68757237705dc3898348a37308bc16651b78ef2127a8dac625043946ce0e18d1ea363289450e80f3142d46be31291ad8072087a7acc0651eb14416386870705ba44128d5c81d09e53c5625984b91e2946a63bc881a90cb019c43251a785d207e2298c5fd0a61433e3f183da9e2b0fec8678f148f771eec0fc51a58ba607d28d1c62510ed4686318804722cd467e00a816a8633010c31783190441467631880470815466e1e38fb8a333028c82251978fca0f628cac6710511464e09e84dea323180c2f9870ca2d3096c8b4430f861e08828c6c2ef2319463e30e83faa31b186c0fc518b88ae19d28c4c2dd0691461e32b8238853f0c2414f47858ece1e14061518580ae08aa8c1c821105d46063178220a2ff0b741e68348a2fb16242a2517b8766) (q (ReplayFast.packedGroup 6 0x159c269949387fe4062a48c6270d35523e1028203059d499611a926500ca0b42a46c85d0d9d38ce7378e33051a343a7a1cf61078a17347a152df82124b7aa45c31b28de087aa44cfd71701499e35784b324cd521e26985670b660ffc28254858bf61a6aa41c199032600929f5c2dd27d533463958cd0a06f16cc81b54818012042a8cac0a5232951fea1280350026034aa3ecdf10e42379a649c55f192551ee3d192aaa8f320ac292547787360f6aa3ac7b128e71e7c0de49db93b6277c01251bb8b9a0f148dd547190ea47aa8ddcf471e7a46eaa37c31b0c5e0c7aa36c3cf068d1f4e1e180e90d6e172425684530fa54dfe16e937e89d3171c2a984e8a7770c7431593baa8d74eb41ca546981ca47eaa33c3c5271d519601b816ca8c722343da934aa8c33cf49b14295a7b20a52a2fc3bf07b551761b280730381516e3d08f3d1fae3002a2cc05d0131515e7be83daa8ab3df47bc54538d623d9e1e18f6685770f0c35882baa8a30f2c0fa544f8b661202a26c15124b1512e1b281bea8931dec446428fa7b20a3aa21c3cb1f7150761258e548e8f1eac3a34d4da83a0d22650cca11a9a09246a45417a82e330c6eb82471bf150361b189049e433c8409251cba39607029f3c5a5288548ae1ce93e69c63509401a940c99a7334c71b922b19c1334e6698247049a38c2a23d15d284a01841a751f18b9247c2a22c5a5073a510e0a881dea883017403082cca87f0634932543d87260c14153543ba3821d92a15c3b305fa50aa669ccd304823352953c151254d50e6205919d00820a92a1bc727037943063898177218150d605c81dca8670eac99e54318e2a47eaa17c3ab1efd13a626584e8a17f0f142e690bf1ec150261e29408a85b0b741a253df87564f7a9f0c0ad27c11d1e4408746a8570a6c1ca542983e601940fa54279baa34fc15a8deca84b00d404c54238e0e0c72430c77b10c1508604b826aa83f3cf43aa541d8caa019c11c525987563dfc3d59258a837137c2ca54198f6a22349b14cbd997a09241218dc2997b32fc11e8cbca82f505c12282431995505e6ee824f197d505641192a6a827388471186c51c3d0c0e1818394a21f017488754118782502aa04c27d059a3f9406f86a328124c52a07c061228d503600980d4a8171ac489094099e823d82a03c5c524953e2e2a98f8aa80b05dc1a754038b4e119c3a253b1828e4ec29fcc14727f1500614082a6a7ff0e741ed53fd873e1d0a9fdc71323f54fe605681daa7eb12cc9fa53f7897232129fad38f01ce1eca90ec3b524394fce9e7933ca7e3197c6f453ef8e064e329f6c0b91e451a9e13d86a705754fae1179342a7d30e7499e53e78b4a07828fbc5c923ed4f960208506a3774d8c8dd81e8a7c7162c2c98488a0573d848159314a7bf16ac9ef53e18ef64cfa752c4691d494f7e3a28fd5267d490e2c49242a73b0a041ca51218b9a4e727ccc18722413d362e38f4c8f673e643d953dd878207aa9edc2df1f014efe2d583ab27b6077a082c105277d4756378855f23a94f6e7ea8f78a7b31f343d353d787fe4b629eac1f5013e4e629e9c707063d4f463838320a79f3e5c1ed53938b664e4a9e6c3bd06c64c3c9a553cb87fe12129e4c19b03e54f1e33482a6a78b11649cc53c387260e348a253c187260e3418e53bf820600929dec2e10dd14eee18e831f0086087a4bac97512f218329dcc68317f14ede2e589f4a76b0b7c01253b38b660ffc9be8504a6af01849ab53b18dd60c8a9d7c16727194eb622b845905114eae14182d6a75338646e682411bb14e9e020844ea28b3ec48a28394a2eb00fc8ba53a5807e42829d1cf9707b94e8667e8de5022e34fa9cfc11b19f94e7607281eaa6ef4ddc191539b872a3ec4140860ca73307cc0fa806502154e5e020840a8dc71b8c3065395898e379288fc44f223e11129c9c3ff09014e460528288a71f039c2e581eaa71b0ffc2ba850aa7170bf41ca5389895a11ba9c3c4d50a094e16140918aa7073de40a386eb0a154e062e381eaa6ff0f3c1ca537d8b261202940c68125014dee2d592aaa6f33e142d58fd525554dde1c982aca6eb0824149515985ba45629b9c27d054d49162d89244a4970f0c925533780da4cda9b8c051082501ee07f807aa5a312a496852bb8b924aea0f3c5c703cd0bde1ad82f6a3f717348fd51f5874647d290dc3b3243545ae018916a89a30fbc268445587da11529b7c3a725cd4d8e2e69362a67f0eac99f518f8066463a974c62f25d146ce02f91b2853f00fc14f4ed787963af2763ced70e3e1c9c3928ec6a27718b489d515f808e457a8d7c267235d42a602390a8a6d70f147a38f3d26d54db61e592bca6d717349b181e90e2605dc2a253698b3612d42ee52e78b524b9a9b3c5a907b23e5c97353658b3e0e8c2b085db20064b729b1c3c50ead48561d585ab0f463d4c0ef92151ef14d862d181510756077a9afc3b502ce1c0c18f535d845e3592949c5c5077e1c54949934ea6b71694955533d8b524cf29acc5bf0bb54d5e02e82d0a6ab20f42ed53538b764d462cf85daa69f0d8c1ee44e989d207a29a6c39107120a9a0adc09b0056056a9a5c5c702f607a29a4c5c10bba410c41e86a31e8e426406f81eaa68f176c74c8756a3730f348dc534588a616842c3534383120f3c1a25341873e47aa99fc5ab03c14cf605c81e0a677) (ReplayFast.packedGroup 6 0x412aae9c7eb07b904f609e816cab8f0804ae355d188920fc4200860cab9f0efc82155cd9bd209346e255cb998237a41238dd48dfb0b8437e55c9873a0782ae3c205054d57161cf945eab870644a164e199c32093c66355c18c42189418e55bfab7e2c042ab8c6eab7f15742a78b02ab7b15542ad8b84ab771ddc39c543d876650f29b3c3a726cd56e61da92cf0ea14d1e2df9346ab6f38d4729823f19bd3c6e16f82e128350dde1bb81671e3556ae10095aaa987530c06d55b5819a0092ad9c62b235956c61de83daa107530c06a46fd8dfa420a0b4c16702d20262083c00b0012041a9cdc3b327353a967528ebaab5f1e8c0f055ad812a04caad5c20304d556a606d8134ab4f1e8c9b753978c524e5aad2c38f07120c8aad1c037064556861c4831aab3f1cc46834c9f993e567cad08d02ab3b1584ace55a1822a331aacfc1170232326a64fcd4319e2046c64f54bf9a7e52fc6f242978b820a5c0f44f4b877a3d2aacec5550ab62c6a9c5c3092715566e3168706ab330e4c1c68322a73f37949cf8cc0ab2f062c2b78542ab2b0194033942cab2708f46e253b59f624ed41ca4f7d9efa0f72ac8c5fd0be21c1aa11c201040e508aa2bc5610ab62ad29fec39f28ae4ff2a11c60b0bf2508aac7d341073e3e52ac6cd13051a38d2ac5c5c1077a17743d681eaab0b1584ac25589a61e07aaac3c3c1255956162ad8b00a8df155456c4d879b0a337c0d88d86a7a751bc9e955838ac21ce26c2ce6b19ae06cc6c2502b9e7a3d1c13e83cd2055560600a800902e555fe9b78f9728ed55f61df95459ed6489a939c0c10d0a49ca6fccdc7236a37e2294c5291fe15236a46888a856f1ac41d382b69ab721dc3228d5a8f270eac3d18f53267e1e4c0569544a99f1bdca67557ba4963f1494055799f8a1d12abbc7a123e955d61ca8327059955ce30f8feaa0f7552c83d860caae301940d04d4f8a32353a240d0a9044618ac240556f99fa330408a8d3ea903002ca40556d80160024084556b80720262371cf8f0dc6165283dd07b003e041aaadc5c901d2556a8cac1852329478e8f187389ecb3d9415c53c98ba64f2215ec3af07920af2ab4c64520bd44861e19120aacf40a4a8f55658ba643128ddc3cd2375558e8df94a8aac31abc600555f84163712aaec21d1b891d063418740a78b16449e247418de61d02aadc6b72a3d518e1e29463244d43061e6822f078a17349ae90c1068d423e7f58669211d4ee69dc8c890d0a30329dcc68127714b7e00e801725bd3c6e2ba8f1aaab30edc1ca55578fca54a2aaac5b307fe1222aa9c62d0e19554615286690c561a62aa7c14f02d635d2a67c3a3299d55366f58ded0d8a37a2a67d4cf29b9552e00e8017020d1ab635695498cb61b4a42ac7c510a9551e2f98708aa8b19dc15442f58746053c17a91f4a9b30eaca6c5543807a05aaaa0d52d0f4154fe1db869729963e8aa9ec22f079a5022a9dc43f04e554e61179537879a3f927d3c3bf1f4d54d626e86e8aa6709f48dc548f87a2180430386b9291d548ea918758aa63006c00680d4aa5f006c06a552d9e8e3cf4815552b8b8a1724647552987325452a93c3c724ad4fce1ce93f29f830e747e05201a9ba3f5490055238756548aa92c355221647d2a91c887111e212e178884aaa430804101826caa3f114c25684a0a99f0564a67551d8d621abc618551b806a03527ddc3cb1f7554661d79256aa2f0b8c1a451d18b564742a75d4eb0fc554561df94feaa271f8ca88cf3d244d543e259849caa1b131c681550b871a52ca16ac26d05aa09caa84c3b107c9541e1e49256aa0b16a49c446ef8dde1bd42f753d987160d22973c3cf234949ce93993d925cd540e1178d3aaa030f34117836d2a021ed444693631ec21c4c3519128aa030db41e285cd262a07a406f817723720e4c9ae5473a8e61e927e0c3bf1f821f94a7fc35707b1447601e911c85e30eac178519585c64d72161c2c323293ce611783cb1e710b5601c82d4a9fb051c78d54fb829605543b9501d8c4e40726a6d2bf031235349a154f9854a53de31594e886730ce416654f585c60e52a79c6a3106d53c613e8fab054e53be01f94ed8c4a0882a75cf47262953a601c8220a3773d1c79e91bb072640aaa73c35b17c90af613e8fd3110e1ebc81542b9857a0e0c15c54e58cca188428554e38c4219942fe8708a9c31b1c3a254dfa926164c8294f7f9f821eba178c7a31ea63dfc1788f78a9bb0e8c2d2815903bd3f4e1d585ab0f463d4c7e9502b878a40aaa6dc03702d55366a198fd52501535e2f88708a9ab1e8c0ef54d3808e459217ac7a50fae0bd2a68c0ad0909533e7fc82f8a99b003400a80988e8f16ac1d58747267d532e15582a7299300fc8c054c78856150aa62c5910905530e01f803d0635530635785c90e2a3cf43a954bf82323302a30d4610fc552f61df8fd6a7d70ddc9f554bb801205b2a5cc37d0ead34961da93bb0ea133b66b08d25022a33b2a5bc31f00860c72a5ac6c71ce141d69769074a9670b4c1678067210152c600f801101a552be2e683c503d152b61da87030b6a1d4298ac3c5262952ae1ff94a98b6612242c9850ca94f00ec24254a580be07baa51d48b00720c6aa50c5fd0cc9527e1d6907c8a5315f4294549d8b92124c3ac549b8c4a18841905499859e0b441418f50a92f1a8c06f82d0a92b)))) (q (q (ReplayFast.packedGroup 6 0xf9a275c6050bfe17dc304926f1fe20f9e4ba906f1359030e1f883f72ca5027604e80310ace15c4061409d8062588404e80c3acae282a04ec5b9013a4edc499409d833a4b92018c40f0b56013404e80310e2e103c1f8883f10861e8c7a984eb10ba50bc99f8f79241a051c05686d70dd6186433b87f1295219e44f5889307ce1bb43b486ab2a91027638b809d107e02c63d18f53267e11a4906409d881e16ac026c5df0bba16e42e085bb0b7a0fcc1fb892713e21584acb4031881e16ac70088910e2e103c2d583e707e220f441f8841201620943d18f5309d61e7c3bb942f267e3de490689d3028e00c405686d70dd6186433b93830fe21fd42a685750ace1e1c7f886ed11de27644cd81490b7601344e780b112ce030c9bb809b013a252424f84a110060d94362851d0e710136a178149267e02b40a3889107ce4dec05789670ece4ddc026817d289625228ecc0b923b1565eacb88f29c0317742dc8e008e2f103c38b964d8e7a1d7a700c3f307ee177c2ee91fd0ac217044ec88ef2b2e248238bc7170e8f17942f48f8e8e2f0fc4700467d8bfe182438e452b897e5982207c52b0cfa103cb32966a881f103c33e84a70e2e593233ec40f0e8e1c5c33e8a031db7179c2f18f8e8cfb1d1c207867d0ae2596c44389f5141617fc1f9860907e21c7438a8837091e3b6ab2bc5c313e91c5e39e85f70c1213843838716acab1e9441084ee8e2f0fc43788e088cfb15ac2b78567120a5134501440f8e8e15342d5840f0952596c41f96570ade159c4f5944d11e5103e3a385ab081e20fcb33966c881f1e8c7a984a707e2103a295c747094e16ac1f896552cd259acb26966d107e1e8c7a9840fa67e48340568677090a5962058c0b10cfa1d9c3b4817d081e1c5c295566d8a9a176cb2b85bd0ace27aab35c747094e15c4b3089d2ac9b280c4ef85b32c9959a6b2a84eb107e599eb3287470a9a16aca2696670ade24142ed85bd11e5599e3a3854d0b563814b2bd6570bb559963a384a70aee5984a2688eeacc70efc1ec4e05a402597a3a3c747094e0fc41f98445088e1cf42ff85f7004600443048665012e09a404a82671c0a50ecb2f870902d648042858a029c0b129c39e86050bee008c0088609003e58840b687070642598434c80d51c0a274c900899aacc316bcb264e05acaa3812b2fd43b135938161f8965f08ce3812b2fc3f11a011d1e25383f10b7e1d1c41f87a31ea64e0cb2d933f1ef248340568677090a1bc44e9565d812a1992b2bc5bd0b7627c23a3c5ab0bb6129c1f883f3088e1d1c2ad856111f2024cb2b565b87561e8c7a99403267d1d1e2538747094e0fcc1f884472cb6273c25b88bf0ac2024c479565b896212a445d8561012623bab2cc4af096a273a9c1c7a31ea64e0ca175657918612c44f55653aca61412b2ac46508c64f7a7eacfd5241913ae3d18f53285e13ac7bc562187e20fdc2d696212ca7141cb28c6eb028e4efab10c3f107ee5882b27c3f107ee1e8c7a9942f1ef2051c375850cac9b0fd41f892d30906592e33b93a7815a4f7a272c4e509ce4efa3a3c3f507e20fdc2d98505289e120c3758677015a1d1a88ac035274d3a4674885231b690cb61969114ac9319a433682d2ac8f17c42fd869cac8b2ea40a88abea4171c0c905564387521a0c2ce87449c2b189c3a4909e8daf185436b4db39b66369c28d8e149b67146428b8db2ac8316b42f6563f87ca58f61d8875eac7737a41258dde9f2b0eac7ca920ca63b017c98e4f2580aa124479256398e2a2ef236bc02d2c71125624a880282e353340b8430f80860c3a0fdc1fb0dae17bc3e2822ca4f7173493d50799d8641e2b1cc46907f558de2f8871cac6b12fc8ce563386664cd2b18c4b50d02404ab17c6850d062a5219cc393067158b63589042ac570ea43419012ac530ebc7e941758f463d4c40981751ef1589e2e883cb03e5532618894c8a0f3190c83c4ebf9b9a3afc6c7c2f31b1d375e6e38dd7047e330ab12d3cf1e39588e2d98488ac4316b4282561f8d5e2c628a1c2dd228558762c9858d0a09586e2e79218ac33092471c561780c208e2a5dc015297558565538ac51eda2862b09c0cf055158463428b98ac1f0774b06d0030bb1582e2b085dea7930f2c9e442718b5a15941385377876608449bb50fba5c643ec34c54eba9d60f72905c2dd06d6482ab04c3af24b5581e1cf8683247651dab02c4af0d5e3c7c368885d1085462e345918a8dff1a4437f8750a9ff0e64a7f56038baa1d92848c2792122492ab00c5bb0aaa176aaffc3a303bd57f603392f283db0f140f655fb8e2a14aaafcc3c3268d3ce61b68f38a86b16a4a1a53ef82ce4fba03bc02700ed46561b89194aa5716fca9551f7878647daa9ac62126054b761d192dc85cf0b9ca9a5349878a4d228dec5cd2379220e2e28882855f0194157479587d21e52809c59d2025485e1df9216abd70e74af555f78786244a820c5bf2082176aafad5f301b551be2b0946eabe7006c0b655f1874e0782af7c7a32b9157b6009800901b5449e1019126abd7442c0f055e999ba08fc72855e78c5a102aac3c0e52b0d57967ea926eabc70ef49a54f3ba42a4cfc1c98f3aa7bb03949ee55e180260024069539788fe4e5aaefc2870ce9412e1ce904aabbb164c2c68508abb70ed43a855d98b7e4972aebc38f07120c72aeac5bf077e) (ReplayFast.packedGroup 6 0x46bc6e686050bee1a742ff8011003e3e34332809501ae39fc68896572cbf0a3474155afab5e110cb298011003e035c9cf88bb114a0304688565d84c21d7ab2bc56111bd2446490936f1221594e1309659018556be22195af02693b6e1e186b701d247c23bac7750e89098676d8260ac9f033c24156238d621abc4c455e9abd23732725ce4b048239b2b10c3bf06c657aa163c3af058d583e08092e6abef3d84afb8758abcb0dbc7de55af8022007c06d533b8b3e410247ec38f1f71152e99d849c87ef0fcc1fb88fd0ba606742a555a792fe238aacbc5bf26c9425684a92dcaaf30ebc7dd476982021da2aa4c10103e9547eabc8f60aa2b1e8caf84f9182a233d24d1c3bd28ed259e30285f71f221a724abc96712fa1a144f2494987ea0fc4b11473f93461cfa343c93d12921a1c4ab548bab5e20faa25c3c52081503630285f70d3a52b44c842c791260b1c7de53eb82a250d2939c3a724e54d162ad85dea3e7382c70b85191b51473630285f707ea0fc4a588483090a3e462db869a9f1b17fc2fb83f307e23e442224f49877a4ffa6b7c1b11add390e2cf8932942b578c7a492ee940712bc25d88be93bf0b74a4549978062265a3f5c7eb07b1276e46892c112f9271ead3883e935b12a42ee499b812604ca4c8c99b26de257a4bfd2dd12fd25e68f9883e92eb16742cd89e492a716f42e089269267176480192dc920b00c449c48cb8956114c8e648918b4a1bdc7c646d783be1e8c3f296628a1b537441184f088df12ac23740c3912218142ff85f707ea18241f880c3138e0e740188a150a1a1b5cb2f88cb06ae0f743f287a303be076c99e8597015a02dc4ef84890d2e25d236bc0c3138e00c450a839d112218142ff85f7004600640088609003e24143f286d70f4625d40ef93770b52276a482c3dd07b60d841ab83bb077a254c4d6899127d624ca36bc0c3138e0e7444887e50f46077c0ed936f0b4a02b44ef86d71405143606189c700460044482940d07ba1f943d1850d02d60ba4b2f450d8186271c0188a15073a22441fa83f107ee4f9c0ef81db1406165c2d480ad0a1a277c3a484888187030c4bc91c11c860db42fb85ff1122254c332865f1b11390e2fb85ff00460064008816b03960de44a982210472199466940c38bfe18140618a15076225e44c891c1135a224401180110d761ac492d890502d60d746c940c3a38226b42d5897913223fc443a8f3d018525e68e09345135a254c1ad85f7002208842ff86650cbe512c7de8e43041625e2a25c65f1122008c008836f02d636229a2c3c906da58fa835c3bf289522469a289051122053c4d64891a68a051c8359383112149361d6924ca9530ed418f538387e20fdc38185b50a194d16b2f93832689512e1cc95132a293f0e38a8fc326c5502e3af93b78762496a9c1c1590aea280a9bbc3f507e21a5c0678ffca68b051c2fb860907e2597ca1d81591406142c9728708a653024c0ec52e587e20fdc969c5b50a0d268e37889a2a49b0b741b3831ea34b0b741b383c7068945ae4e981510182237a868d36f212b400c2ef506b9406054448249d393a605444774f09878641024d1c6f313453c1e19181cd06393b9ea8f900b0f41375e65e8dd69dbf226c45f905111513a6625b85dc9cc70544b074e058e2634a679e8fbe93f73a642eb49bb8f564d123a3c267044109861308e050bfe17dc1f983f11a5109863a382608e2f1a14684426193f616c400883f507e2007c13087172652120a33ec5ff0bee1992130c6050bfe27ec35c85b11c0a17dc1f9801907ea0fc41fb801f0eba1994223823b04c2165484385cf0cfa04241688e631376249c45f8989077e502a731c3f31dbe1abc7738efd1e1243447314edf896612ac45d4d29898a597422349fb8e8e18142fb83f507e200c44fd8d290b5e1c5c24190870d36033c49c8f6d11a134a601889fb0d5e0fcc1f884470c0a17fc35c8e050bee004400f869913ca12ac7838edf08d234a4b2e80d49fab12cc6b14f91812e1992748c5cf0a8139e679e94bc9c3747dc7e2934092cf1a0434189669c0b1d1c1f983f1088938067488e789417173c2a149f5879646924ecc3af2129224e1e4906a912300c450a47f5806227ea3f0c4472cba11123c3c9d30aba23ba3b4c3d103e91d9e3578e1c8e2f16bc96946ed82a235ea295cfd5285d13ae16e83b324991396af2936e881f07f40ff838687cf3cf48fb409d8b561f84906403180620f9c04e8e0514050f9e76d840f07ce131470b84eb013a008c00883e707e60fc42628447012605b438b840f0032139447c85ed210e35e42e781a9034236a2275c09d004600441f383f307e21314223809302da02542228717081e13ac27288f90bfe0fcc6bc8e0b036a06a46fa8da922620ccc70d8dd90c2a016c32185591f2245aa275c5e91c2d0f9e275852b013a0f9c4e944eb8c121cf404e85f70e0e1c5c27286f11c490f9ea6c88c2813b02742b8962081630f440f9409d8062008c00c8011003e02742c485b313b61c5c0588887006216ac30285ff0bee1824061899107ce13ac482887510fe3dd43bd893326de40ac4ba40c3a3ee27d204ec031013a593c06188870aea159c4828a0b23a21c544d6925d2382271a36bc3f507e216cc26084828d570eb433cc2dd06ce48521f3c5ab0c0a17fc2fb860909d621fc3bd936f23ea)) (q (ReplayFast.packedGroup 6 0x1d1e01c87468eeb16742df8774927b451c1a443e787ce21d249ccfc526c524ce49986830d022f72499cc4d0d0a2f9a496c61f0d35249e35786b1185d2486323871c87bf12c41ef4913a79e0782488c4d30aca1412485c15103b9241600882ab054e027c81048fd87260e3418d48f3808e457c8bd91648527082c14948ef8022031cada48e39b4a330c0d28d7691a323445608357157d23461ae83631745231e0a79644915356fc45448bf802218ac97c4799801a1e6245dc1d90652074a454cc7118ea154c58248a586d645fa44dcf1d07ba122e0a3848a902b1c5490b47f582024afa24ac7150b8a132c2cc85d7107a3cf44128753092a14922fbc0b92a19126e37885a311050fce70e83f31c150fc62b083630063167c01842618976177a061c10107a2406a026c3d1102900c6ae99358802309843b285f707e20984061849b12a6177441e8f3d009a0044018893924964d244cb40118bee0fc413080c30936254c2ee883d20163cf4008804d25da4ddc3fa89212496244c84c80df2462249a3fac5f707e20984061849b12a6177441e87f50bee0fc413080c3269201323facf3d2c4657da2ffc5231bc517de008804d04c217dc061449b8022013413080c3093617deb2c9377095e1fd224dc261018616fc1e5804d075e0f942cf85dd107a20fc79e87a32496126c1bc8373114a569a24dc01104c2030c2df859f0bba20f479e924b25da17fc2fb8665093626244a086af0cbe389a008c2610186004444d88bb0b36238c02692ed0b7e177441e8f3d2016492c454909901be48c445f489b8022226c13080c30b3e238c01888d10b6e3e3c2df85d30bba22fc46394c11079226e1308011117e030c982889a91c7098450180c2915b0df40f0467d8786481a1fbc0730245004613080c3002219f450183f704c2030c2df804d11e615842cf89332bf2267c837898887ef0984061859f04c2030c2df8a030bba0fd6694883c802322b40088261018619f44a9859f07ee15841fa85da91af0f1c48243f791ae504447140118cfa0fdc45680110e260f2c00c88ee804720f400fcf3d11bd00661b38f0480230f2c02683af00460064008801f24ae449a477c261018612ecb05883d107e3cf43d1897f11bf16fc92543f78e261c541fb48c38ac24252456c04d075e4bb41e4827d0c0a0cb41f248a587925464026489789761e1e1e1962c8cfb5824026460587923f921fac83d1e8e3cf402692ed0032007c08490991dbe0fd4493912113110fd6a3391f712250fc6130859f0185035e2df8e98809b098406183f507e2181406b859f009a20fc3d192dd0cfa22b445283a703be4f9c0a39383118519f613080c307ea0fc4302859f009a20fc3d1883d1e7a035c95592dd12be167c3c3896d12e23f5c9c1837d23dd181646f8897256a23ca06bc26101860fc406b84a70cf90fc61f882610186035c25383f50c0a167c026883d107e3cf43d188ef11be4b744af9383028e25b40ef88f986fa3f5a477c2610186167c1f880d7094e0fd4026883f0f461304302859f074e077c0a392e50a9a4dbca06909511dd013606b84a704c2013406146058b3e18142fb869b006225f448588f90f4620fcb0548f9a6de57c44f280ad1291227e357883687e3035c26083f08f0f4f9c1be83a71fae25b2234c3a727cd0fc61fa826101860fc43c38011003e036c011816d0c0a17dc34e84691afe34248b580c112e111a6234855d0d0a25c2234c68511bd0fc613080c3113e16fc1e58011003e036c30285f70d3a167c1fa80d7094e176441f87a311f20fc423488df26de23ba234c6af11f90fc6011801102da4bb41f88d0b1c0e360423489d291fb167c4e789eb12da030473148f9a5da38ac71085790ba65524b11489f84c2030c2cf83f501ae129c44f883d107e3d1c79e87a30b7e23f448883c526c607a43898177120a23e44c8490586ce462247cd2dd29ba23e247ec2610186035c25383b90792588c821489f8bba4d142e0892c90cf39bcb0c8ce28fc30f149a54687a8f620fa304c8671c9608f4a0e43f587ea4db42ff86090e3a0f2c1b78189235d19f62df87e087eb1a1c33e80d704c2030c2ff85f70cca52c41b783f5127a227c2df80b7256e567c67f43f58bfe17dc3328011043e030c85a843f094e23f4a5883f507e221343a48ffd098d1cfe1e190908d0f1a1c482867d04c2030c1dc80d7094e167c39f962d115124161bc890507c9255e7f88555240524161d8867d01ae129c13080c311fa4db43f080310b76284247ec9050b821f862cf80312562276a39fc5bf0bba20f441f8f3d0f464b04925895a8d0f59741d8928a8cfb597433e809101ae0064008801f07624a2c7dd84c111f919f69db80d70982024c4b3895704c2030c4ba86050bee1a6c008821f01ae129c304867d25ee15342ba85d70d0e1c1c41f87e11ea61cfcb218e39041626c239fc73f12f9259e13080c30b7a16ec4a9936d13e123f606d92fe8fc30eb447e8f0681af035c4b6826101864bb4257876689370f2c976810105a6372c168838d06660f921f9c49b1a85035e06b8967239a02b42ff85f707e60fc43f0854d04c2030c2cf83a703c21e8c41f935892cf0fd41f8848312ce12128d7d3d924b53e362b085da81af035cb298e812ca64bb474286c50c0a17dc34e96531d05035eb298261018656bc1f883f3088e) (q (ReplayFast.packedGroup 6 0x51c13891e9073a0f643f18f3d13ce172492e491d877e24724b7c6eb246124761a8839d13ee0f6246dc35107660c2c18682711efa236ca26896e8f2b1c240b582710f2a268450285a50dad24561ea891d06d60d442fc860b0e1246bc69e839d122a281492b83b9077a4af44944915873a24544d794dd299e1e8c1c09196922b0e7492b920107720ef495e8914a35f15b42e785ad122209c40e29219083e590248ec91d07aa15b42fc860b0e1218042fc820304025084332884c9a53421c9b58934930b1e8c91d49738b560e741ed8d2927f924764b983890406570c1ea48b7930a247407288b6a2470dc4a104f7d9efa3e123cac7951e8326849df4edf815a0a92715c369235d34a637587e51c560c82506c4c31a1927f61df839d040e08042d5925727621b5a1eac3bf0c16180438e8203040e0f541a8835706960d1c0bb8d2907120f3c4b98915134a489c7a094ae92e7081c10092b087ab0efc1ea8edf14190f561df839d07a6081c10085ab25da563c92b86d72bd627f437586f3028e02b44d2832106460dac1d9897326ce448c1ea52ed877e3b7a972c5af210d4b7e007802107fe524cb0e831702d54b3e3f18f471e7a4922958c31b02ce508a945d0012c01476eb2085ad23b5495ea2a83d894230e745085249a62a525c7b049db8ab6276a91dd42f2463051c1384e51856a394290bc203040a0f4490b5165816e076a6eec55d13b526864d08ddd11e926860a8814f134123ae1e388eaa2bb13143854f3f812a56aa475cf3f11d5380621a843f0a1525966d98e0091d723ac102820707c60e52475d23122ba19dc30085f9001e0074475897b22ca1a044b2923b0cc94596101820122c923ae475923122ba1a0c4aa95210cee003c00e868513c248ee04a843b0882034c2425231a2ba0814103839507c648c410082031bad34f669e87958de61e52918c3e32b562554341893a9c7b38f472d823f19cd485e08082cca2bb3ec48ae9211847618042fc82030402199482f515d875a17e4305915d1286255438486f31bdd45761f186072a4224b46f55113840a081c1d783949edf1a5c1db95c69e7f0ec47d84ddd82b22392694c203002e0084103946d034134362d7921093ef0efc3f18f3d1fae27da4eac5c702f634a24d4c177295d25a61d1952492bb167c4d449599e7e0492487c95d029e236a475cd0d1bbd09161228113001e00740698cfc87ab23ac4ea92931369091605b8ddd048a044c49d8f6f06d20db44ae896122260f544b492de87ab3774122893b1ede0db44b0836912ba0e644ac83bb07aa1f8c7a3890f12d34b2c8358972921f25844ac83bb12d2243a889c3cf079a243c4ac80e529d53dbe6ef8ddd8c0e18042fc860b040e0d4405b8ddd1ede0f3488989610d360d5c4ae83b512e1444e30385f907ca0ec434d4f6f816e0d4410182071ede243c96583cf22260d1a7b7c0b712b2039408981e52a9634fa6eec0b706a2044c10182071bba4d0c487915d068e0f344ac954b1edd457605b83511bba1804305871d0e26080c1039343121e06446b2946912b1377605b88db06a2003c0108207040237741ae895d075a0c6c18e81470dd605b49df94ad12f5377646d836312c1370e6f5828d1b8934f64d786f7140932f61c483448f2b1bc44d04245848a1e524b4d38f12d11e560898ddf040637541008dc50406417c11d800f002e08fc660915d08860264218843b1b46379c0e58de31bc2015c28c8d750c3a1e52122c23b0226080c0078017040e08041a88cbd01324d0c08980170402080c65e80ad003a091408980170402080c65e801d047a092c6ee84411bb2045c0848d3c9a1b080c10095931ba909166e182451ba211046e681091a19481e1e682d6a40712ac909408b8116084c13551778e0645da8e6c64921fd46be1178f0494bb58bc52e868114cd462e1be948aa2ff12ec2578a24a2f712bc25a8b0892cf0b4c4b382cca2d758a441f516584da182449d51478026002406a5145a8e650ba893d30f03d1448e2d683ff201e15c42c98506a12316a405c95eaa0ff0eecabf504f87a23af2773cee7267940861de839d1e55407e142918a9f7705ec2ab82969f330f4408081ee9f1f188480447ada8ce1eb41ef4f898aae176a24ac54f09293d6637b84f0832b136c0ca85449e0f155c9a94edf9ee2489a246c48d091e1dc444387529d33589c4f58ed69cc70e7c91d83da917f09f445f4e4b84fa406c45fc2cd1f5622fc15246d7873a1b5a715c1470f4650ba713c50925f61412703c21104fa19dc7974d438ba23af400881f29a530ef4a3a81e8942b0d8c1cf8a1498eb1e8c7a98f8897473d1c8284abf873a0d8c508d10b27cd1ee61df93468a1b16940ac850c89d305ec274404f804e08fc02787b904550a8614d82a10729280e32386e50c1927c6046808100491fce014804f0fe527ae04f803d00210d560a783552746076a4f2c39f2b61276e2cc85da82b750bc0ad933e93a7173c89149cf830a063447749b180824e5c205862d0ea1267e33580a308b900460088f58932f00449e4499180224e6a4c4c0112b7125fe00893b492fb0044a41497580223e62082c011020925c6008914492db00449e1496780224be20cdc0110335257e008901e92b70044967495380224922157c011055d2526008907e92830044827460d80221832012c0110049) (ReplayFast.packedGroup 6 0x3c47590f7075e281405695c70cee25ec49483cb13ee422483d94271325003e15a8207048a0a3410283d5001e239447a400f940a003c010820111ca05ac6ba890f002e370caf588b112b9005e3a7801691cb0ed400bc0171f6122c61ce83d90fca1e8caf581db0b3e053c48043d5840e0a341028762856b081c122828d040a270c2cf88e7040615842df934726ca176c38a8999107a26fc1b492cb247e2462102c3d511ca22c415a88e7121a22c415a89c9040a08049958f932c963cba486ca1113912396472890d13ee0ecc4da490d9392181c2fc820112c21a6c3418dc327bd2396502890c87ab003c010820107aa005c6e28fb10e960ed46f7816b1aea26841798271134a4a4c472493b898a04d2175c5b113cd0a3610382030402448a122c28d11d60914175490d91d60914458800f00423cfc1b8836911ce553c4cc489d829e35d2175c3bf11620f141e18919242e2602146c207077e0a341e283c31232523c4c0428d87725462103c94b128a081c44e82b512aa0efc1464207929625144869217127e0eec1ce828d12aa281449d907f04f251dc4a387e30fca3cf43ed87a3040e167c2d28951129a130c85e9227129d081e1008a051b8a24ec10381e103be370c0a382eb0e9e1d241918942851b252c4a282010e7a16ac1ea935912a224eca3b8dc5261e1f941469514929724341e5897a921b24344c28944921b24341ce83bd04060f6c3f18f471e7a492449f8f7312954d661cf820107b61e4c3f250f7840a080487b88ea9eaf1a0c257859d1ead4d16079934384f20aea794cf2913454cae1ea896111624de44e4523f9e7a3d1c2e6923f03d14c8e25d962aa63b1c546f85319a68221d479e9260a3cf479c929530f8b3a398a91fd23f26c54c1626985650a894bfe1e89558a5f716dc3a850bb8ad642ea97cc715244e15648f1516780c200e43179166a5ef01ac80a4fb580a6026c7da52f1807e4212864c74921914a36171928ca2d3180c34e47bb80da45a203bc61b004e01dc17782490f754b7e12b830ea59f0b2499152b18b22163c82993f92925497e2d2815909e148ee25f944ea4630c448c0520b826e069c0c0432786660c9c0a252078aae4102900d2dd20063c1a8d7c3bf0b7e548a725c3cd04fa0b3411a83b71c9653d44a94e4b876e0f3413e903d1c95465e04981d68a2b14543b84d918b3e0ef42e085610bb60a5c41f87a31b220e743f54d91834e3c72675cd91034a33aa8bbd65f1a21444e2e295fa856f0f0c15b509f8ad245da485c5a512153df62df925e912305644484339871e0ce2501c20714053dc601b931c93a715944e941958ba6065200cc3c7003124462d689109edf0ed490546ff8b6e1bfa7a0c621213d07b62e681ec92db0e444b6499f88ea267a3a3c6250e8d3bfe34793849dbf00d4a234741879a55d2374c3a10e810b9617286e89b2b0c641544d3da3761f8a694c4bb23fa33ee92a883c99e3135c28347eb8fd6176a5d1cba310790f9e1f38f9a93274f7c4c94a05840a081c5024a11a3a22662502c3b7002e0e524fed2cf25dd27de30385f9040a0804152932b2b8d279e2e88577130f13142f64017879e005a00ec4ab1c39005e1e686070c021ae41018017003a0444a1386070c021ae44c38dec93c318743f949b59332003c010954f11cd26be2d495ea930f1abc4c34985878e25ee88988ea92e73dc47b148b78b82448425d877c856b22dc15a8764926b167c1ce95d492530f248894923873a589248ec3a3267907367508e711d3e1c840e68e8e922b0ed49bf490789724fb49f448f586c60d5c47248db879a0d3a45bc8db12290ad647a88db0eba005c00e811302124bc445b8205040209141db82ad0d2e19dc15a48b78406081490342b5802e00740898109056a33c405c890713690ad69788113040622dc05c8cfb1a160ad44c3926913012456102820107620a944754907877e0e741ed87e31e8e3cf4a5e89232242261a47ac8db02264bc4102801704020074a47810b1dfe0a941018cfd284e4c6246dc113001e00740698f6f01a9234e1ce85a903bd23362d890868f2b52347b043d5801e00841ea89150f2a15940b688cd1342159469e85f90c161c1c6c148cd919a24541ea87950aca23d42fc860b0e0e0084007816d040e080446d8322919b24541ea87950aca23d41a88907077e24a23cac795119a234c10083bf12e523d62fc800f0042182c100816d27a1234e466891507aa17e400780210c161c240b582711a7a3d02466c795122a0f541038201120e0efc1b188f511a6508c18d85ad09a6051c466839d040a08041ec87e50f463b7c0ed48cd877e173c1ce897b07b24d9c3f187e513c21e8c0ed80b7119a130c69448d387aa24543ca890706c623d41d988d312f523d648385f9001e0084305870902d626bc138814f1a7a3652469c915120e0d8c1ea83bf0b9e4d9c50889e1140a16bc26992df0b291e561a8891507aa17e400780210c161e541ea891506a20e744f3891d120e234c1de92ef2b1e495c3f288f50dd62612494ca11140924761df83d5123a0e741a883d90fc6279c38985cf1252134c9b5893513fa0c2c186827092530e741ec87e31e8e284448a85f90406003c010860b040e08040b6870712520c8ca5783892809279e96583d4923b0f5448e83bf06a20e741ec92570fca1bac3d18f53285e))))) (q (q (q (ReplayFast.packedGroup 6 0x1744385962702ee16ac41388ab13a1209e38583eb0b5e27ac85d854d13fe444c2e2895d104d229e2d5812d07de0fb4417892b23d221d440185c9124920be09683ef07da1c2c85e85b9125e24943ee8715111a3efa256c81b139626e42e4849f07d20fbc1f685ab1006201441789b7095a229a417c5ab025a246c2e885af0bda1c2c2a6882f137923762e483eb07da1abca8748ab87d20fb425c809c90371d7440d89b8914f02e4236481b825a1d7448d85d107de0fac1f685c90d5e12cc24e877911163efc3898715103627042d2856b033a373a24fc12d094e12fc235875d07d60fb44db89b90b921abc6a1849c88d70fa41f583ed093e272c4db846b1371127e1f783eb07da229c24f89e30b921abc24e85ab2351127e1f483eb07da22ac76b80df0b5202e423688052016172424f48ab87d20fac1f6893708d7169c34086af0b9211ac77d849c914f0fa41f689f9013a2732451c18b1381149e1f483ed27d216a48ec412d93121d7429388a31166261c4db8e4b130a26e43578f5f1e8a42fc44380df02ee1e8c45388e90126491409681d312c602b40a383a703b5229e4c4875d1146392c2d8946321762702451c8a30a4e392c4c489870b62261485d89cd117a27bc92292531e5225aa296c3ef07d61c5429648a387da1abc1f585cd1ebe222c3bc84a501e6223c3f685271346237445388a32a5241bc45548dd931216c472590bb0d5e3d7c44787ed13460fb41f585cd11161de425280df130e26144cd888f0fda22343da83c5133249149a788dc8a4f0f141f6852701ce1abc25991f08a4f398c72589890eba17342d889b9217627bc293906b24a623c44ce888727de25742d289e89cc7261c7b689cc9c9726243ae89870b9a12fc26289cd1eda26d24fbc6af23e126feaf092c4933323b49a589d6930f26fc2e789890eba266422f85cd0b6226144c389b4937f27dc2e689ef24a626fc44349f78b9a0fac1f68e4a936b0fac1f688bd116627dc4da94bc9c9712ac7af89b58d5e47e24ccc11308be17341f583ed13ee26d44cc849f1a87203c4dfc5a912b926664c48999078a4fca4dac3c51312039c3ae93f3137126663ae89b8932f0fbc1f689be931326244cc89970a4e283a4cbc999136a265c4fc49b5933227e44da8597217526662e68d428a4f0fac2ac89990a4d350e6a189889c8f221c9134dcfa18a26f26a1c98507de0fb42d588030ee21e843d7942f295e0fa41f581a9034a380c70684251991149e1f783ed0b8e15643b888270a4d28462d386811cc5281637893fc939316ac8f049a191f6154447b4989931226842e683ef07da16ac401877110ea221c4e48f7893fb27441d589f093ef27dc25584b3117127de4e684b9117927c61f783ed0b46200ca3849eb8b5e408a4e7c09303a5272639093629343262448489f913420f142e78a0f132e494c44687b5271e233c04989c901be04ca4e4d25311161de42e583eb07da1abc25249a19342283c4cb870b0aa2281a4dfcdcf03d126864c289bf140e26844da49bfa17a265e2628f6d119d26264c48997141e26144df49b58b960fbc1f689b4938747847eb49bf8b9e0fa41f58e0d1c06107c4fc85ed1c2e16bc25589e28f6f0fbc1f685870f6e1eac0f5811703c1265e4c489970b9a26fc25384bf098a16ac1f783ed0b0e206c3d5877913862734a1988bc93870fac1f686af093926fe1f783ed217a27bc2d589b58fba22347af4997936a26fc25384bf098a265c1f783eb07da27444f488c10b4e172c07391b7103526fe1f783ed132e42ec2cb85af0b9a1f744e8887f241d26d64ff89978b9a265a04ec681013926961f483ef0de2168c83493409343165c2d0902313c526664c9895493031dc44c049858a9a15ac2bb8985131223ea4cbc5a3105d26262e383ef07d61c544c98524930b15ac2b88989103e26142a685c70a4e264e3fb888924a526164ff85a5130926262b8856b0a9a209c4c4857b0a4e16944ff49898ae215ac4c485cb0b8e27ba4c4c8270a9a0fbc1f6852713fe460c4c2c54d07d20fbc0a884ee905f0fa41f783ed0de2477c417452787de0fac0bd85269303209c4a9497d80e60d640e0497b875a41da4bac299271525862b08afe928b0b74a54457f928a15fc76d495f9282400c48e40d78b4e035a4aec3ed07de1dc24adceb721863b024aac57d0af6254e38a852492a3442c0ed494f8756404a4a6c5b3277e3de40a3887f27c2391a345c68b040d252e35b91f090b31b4c42c8f60928f16c43a84667807a54bc0b643d78ba2095630381f284a70e6c1eb41fb879a0db495041238cbe01cc1b286d50da606fc091825504a61cec39c86670d52014c30d81fa928b0f0c25889438d6e410a4a0c59b01ad24fe28d85171b6d24a61c78fb29233384c28b8e22921f0404168490d9fae12cc7e74905824e5092007c00f1c95240600789ea91eb003c4f848ef801e273a475c00f1a85239e0078e9891cb003c48248b1801e23ba008c00f0021211e00789968dc7003c4c4460d801e5742305c00f0dc5181e007897c8c03003c4ba4105801e04120cdc00f033517e6007895e87ab003c4ad42b5801e254a157c00f055d0a360078846848b003c4a04207801e1832012c00f00490816150821e8407015c86c4201808e48c2007d211001d00861cd89fc802f130409a400f8c0e18042fc82030c16) (ReplayFast.packedGroup 6 0x14b42a6817701260dbc0eb481d813a203e2d58a13013a0ec4096925b120504b604e812d13ba16a427987a123ea262a1f5c367293d04b604e89f307d604b450487150ab23efc484882b12a904b604e83e9140216cc096814727ad04b604e89f30b920fa45008723142604b41d183a71356209c4bb472387de0fb445e412d8e4602744f9880f025a284a407c09d13e61abc39185c907d228041f583ed1fae222c4468779093a129c3bd85b311811c8e235809d078a0f0c498960f131d11ae04e83e91402232423585a913ba2074481943b13560e8c0a7835d13e6237439186af101e1de41c087d511160be441b86eb290e282240ec09d103a28249b68931078a262240ec09d0e2a27cc46e88111f7d11ae04e846b12ba203c46e89f288d702744c243e9813a11ac48181510b4a0fa41f784f3103a157c27744f3813a0fbc1f6898688d70f1c04e846b1f7226aa235c5a5013a1bdc0ac84f308d62074498892526da28224dec96f03e926de1de95ea936b0eec9f944f387d20fbc0ac84f288d70fa41f7846b235526962e9819b03ed268e69e947693430ffc2608981ac3a120a46ac8d50b7e1d5c38989812ac9266e2aa8a0e91ef158447b492b8ab624aa4ccc5551331208e1f783ed23c2208a4ccc55b13fd208e1e28822932f09e47b348f78ab623da4bcc9790bb5265625489ee931b1de444591f6931747044d54989813a1c8c4f94987900626162e489f2930306740c888d492df25ac07c802492d703f495c49638b3a4a2c7f8494d8dd63e8a414c715105124961f783ed0b8a200a414c35d0e6d14b61f783ed0b8a20a4296490987de0fac1f685c5130111ae1f783ed08d5233e7b088cd89264c5245ed42f0b5644b2096c5ab025922e626190bc91473d4c3d1942f12de3de244ac5cf260920be2fc80250812141a413c7031f45208e4cb851b26c513b61f783ed105d11ae2e68802831712ac24e412d87de0fb42e489c2813b062c262809d07a6129409685d10e1613b44ff846b0b62279c84388fb0a9a209a235c09d07a6062c26284a509da04b423589ee89db02741e987610316131409685d10e1602741e984a50b62279c27688228a4f0e747d744a59ad242ea235c18b0ba21da41f583ed0b9211ac4ca91f70d6e222c3bc84a501be21c2235c18b098a174438587692596172404e83bf07de0fb423589c9244d11ae4c68e1b13fd062e0c584bf013a0f4c23588bd0b9226d2235c18b097e129c04e846b0a4e2732235c09d077e1c8a0c5c18b025b02741ce812d08d5062e44a818b025a22e445148c5880e4b6245cc895119a22e2460c3ff27ae521c0a3874929a2076a45cc09d112a062c45c92e513c522e605c85a92c4247fc4844823877e208a451c899119a233a44ac09d0a9a15ac2b88577077e208c4ff882711f5143637b850c904f0fa41f785a502a25954a22482387de0fac41147438e2a51e4913418b813a0fbc1f5818b0a9a15ac2b883bf0e8627fc411c715244e1714a3c4743813a15344d247239fae204446e446b9e5a24920c5c18b08d513b62ac89a089170ffc4a686eb2766587433b93a720a5062e0c585ad210e122c04e812d125e16ac411448ba17a062e2d584ed013a0efc09688230e4617243a1818b23fe23ea0c5c09d13d223c492c958f0316122a3a1c3bf140a24aa391c09d077e0e7c1f783ed10061dc43f18875110e0f643a1872324b9208e1df83ef07da171440dc7711c8d13b6276809d077e0e7c1b1954489db02741df84ed06c64244ac78f950b5658844eb89ff0cee02b49e544ed813a13b42d5944d07de0fb49a787e3100617244f444ed8b5602741b183bf073e1b5c4b7925688d704b444c85d108d61c2c460446b8b5602741f783ed268221d440185c911790276276875d08d6208c46783e907da206c25384bf013a22e240dc4ed10361d742358823119e174438588c112c615442af88c526da2252411c81b0ba213b4262870b104e208c2e485c513d227bc2af936d11e1208e276881b0eba3b5c06f85d10ed2209c2a689eb098a228c1d5882291470fb44b548279036174427684c50e161da476b80df2c4e05dc3ae83ed104e15ac4f588a312d726544fc89e30d6e22ae1e188a7895647c2451c4ed10361d74b1381770ba21da4262870b104e228c2e4896313d1228e1d584ed098a206c2e8856b13d61d74411c70b10460fbc1f6880313fa21d4940482790460fbc1f6882712c6262c4f4882fa3ee17248f0482787de0fac1f688a6904716ac2d28a06903704b440d89370b5613b42358899098a0fa41f7882f12561bc48f4896310f615342af882111aa13cc049814702b207641ba891690371d74276c46b11661314096891b0ba21c2c4de91d713060fbc1f685a509da272c2d890bb138217148f0940689db11ac45984c5025a246c2e8870b137a16941f483ef103623a42bb80930de247a443d882109e6051c27681d30aa2228a40dc46b11661314096891b0ba21c2c4de81510b4a0fa41f7855f23d2419c27744ad90464f9a24fc7a3286511ae24f812d103612b441389372c4e17440bb870b140e1694235812d126e17441f783eb07da16bc4f590bb0a9a229e50785c51052444a235c81b093e12b4413812d13c612e423548278756229c2e8882712d627ac4f885c9115627324b5c54d12c716ac1f483ef23d21bc48344827914e)) (q (ReplayFast.packedGroup 6 0x48a427c58105660efcae293f30fc639e463d47df90a61f7a091cf2d191500060008122906700047da415b8002056a377c0010ddd20c600094fa8edf00043b740078002001a3b9c0010ee51f7e00088308ed7000441945ef800217ba2c1c0010ed516063af82b311ba2c0c2c0858315b202dc7c2887510fa3cf43e6884f07061d567eb8b148b07160c15e8ab68b0709f41d783c9130a589a2c0c8dd05661d7c5818ae90b0616043ef8ab68b03174476b80df0d620f0c4f590b90a9a2c6c8f486f110ea21ec79e87cf1042492c3aa82b90b021c4c112925f00322bda2c1cae905662c342d586810972160c55b8ed701be25522c1c0b90b05237646e892e9257446c0d048eba8ce2ffa46ec75f11ba24ac47582b326f225dc4748b4692ef0af41f591d116c523ae2e882b3097e27ac85c89770a9a589c0bb8ed702060f249bc84b313164efc6bc91450dd623ac0b7804306a2450a4c5c14f02a2315c8378c0493130f241d7898784fa26168748fbc92ef513464548e99eda23a2495c8dd05661d7c4bb810d0d7e249c49b892b289a2e124bbc5d107963b5cb1393990016029435f892712f6345c6c0814f02a242e462b48dd85662374a6c937923a22fdc8378c4891bb0acc3af8983282225dc2e883cb1dae4f5435f89272732342c05280b912f623724c1d4d9185125dea6c8b7692bb053c0a88c5692ab1ac434084b920921b441bf837d1eb524be3af82b3125e319ca268c6f126f12fc2b8848a92633c8c99f492f8b5650cc05c86810f4e20249c48c6a9257351c492c0e501ce30ba3d9c7b32629247e7b68c6a92371114329911e8f1b17ac701458381ca04843c5878d1e8e201c2c193dc8d6b16ac8fa463f8d6a1d4c31f849c922f14b46284909a0de310a481c3bf0f5123ee4c6955a91ef16f458a48f187523d5a476cf53243d23a69bc8bfe91bb474462448d5874a58c2466c5bf0bba20fc3d1878725ba305a45ec4bb117923265ff8bbd0416314245ec78717a915fe258857e8b0f16742c348b38fc63d1c9c78c90913715849aa48998ac24ada411cfd3107d207661d8f73192103de1b380f6901f1a8c30247dfa8222ba23dbc367237620f23cbc2dd1a991e261e783d7013e3af23c2c5cb0d6603cc828902924050fa60a98f5885670acc2e48a9885670fa41598a2887d30fa451f878523fe2a8a159c78515460acc3ae8a8d073a0d8c7d386af153113b61df8f2b24950ace55284ed151a0eac15944ed954a1e1455183e9147e17447ba91c109d91e162cf83e9147e2a6478f86af0a5a12bc41e884320862a3479e885d07863efc53987131e723e84528472389521adcae7458787565752296c4af0d5e573a279c4af2c5511ae3d18f5308d513b651491d115010fa61f48a731ee62a62235c001075616aca1781e1250204dc015878481ef0eb416e921501ed0fbe16e836921810fa61f48a81074611ac2768aa307de1d7455243ef857a0fba276c59f249e2a62235c2b315190fbe5318f8510ea3cf47af8a9887db271c9b443e987d62a341ce82b39e5a2a6207bc7af110e4d8c04ed4af000b1c4c0bb88d68007100c9624001813a167c002800300020fbc1f685bf25b60fa48a788870f5e20fc2ee846b09da068c279852d0b0e3d8441183c5262a52bc9b1849302ee1c4c3918181078e0dbc7b783490f2e269c16c878907461f7c3db82b301ed1c8e1f783ed013a4b6c44385870f5e3d842df859f107e177498a849309e614b42da84ed08d6453c2a683e90f56427c4ce95ff028e0dbc98f458789e614b42da84ed08d602742cf83ef07da16fc8a7854d07d21eac96d883f0b0e4db484f89172bfe051c9eb836f2652247c4a088988b0f14b427984ed013a16fc2cf83ef07da4b6c41f85dd094e453c2a683e90f565804497899513ae4fbc7ba89a707464ac2296c4f309da11ac04e85bf0b3e0fbc1f692db107e1774253914f0a9a1f7443f83e90f5614b42c3936d13360eac391933f1ef21d14a018147015a1bac33b95dd207658044eb458789e613b404e85bf0b3e0fbc1f692db107e17743ee887f07d21eac49b83ab0e464cfc7bc9403028e1bac9c6891e8a5b02742df859f07de0fb496d883f0bba1f7443f87af110e453c7b0931526c6124c4fc87211ef113ce276846b013a16fc2cf83ef07da4b6c41f85dd229e1ebc443899926da24ac7b093150926276c4f444ed89da02742cf83ef07da16fc8a7854d07d21eac96d883f11ee580447d84d309e60df40ef8147292623c44d688ec89e713b404e859f07de0fb42df914f25b620fcb0088fb11ee17742a687af110e1d6446a88cd11e113b604e85bf0b3e0fbc1f68561229d11ae04e85bf0b3e0fbc1f6914f08d613b42b088e888d711ac276809d0b7e167c1f783ed25b620fc2ee87af110e246c7b09315092626e2235c09d0b3e0fbc1f685bf229e15341f487ab25b61f940c484f31f32226c04e859f08d513ce04e859f07de0fb496d883f09da22cc1ef89b889db02742df859f07de0fb496d914f0fca221c1ce83bf2bb21ca41ec446b930613b44dc43e9813a167c1f783ed0b7e161a096c2830c0d027604e812d138a0e7479689f2825b027440783ed07de0274096890308d64db449885cd0fba2234279887507d228042b4836f263e059c4d58f9b14260ec483e924b131d11ae235881d013a282409689031212) (q (ReplayFast.packedGroup 6 0xaaa504c3bd29fd281e15582a900862522502c0e501ce30b2500c66f13ff029c22e49fd833e065c01249f998e631143788c4093e7158451149f18ab62a5c7b98a7093df1abc90149e994ee278e7b98a9c93bb162c8be49d78ab628f24e8c55b0ac2289a4e6c2dd069d1a563dc95f914d51a3e34a868f040d0a36146844a937326e401249cba9da534c22544f18de213c24e0c9492ab11e462ef8791024926e64a48f869283006c26d91ce914b064445249358ac2156c589492f85c65562492cf6d18c5240e2968b5e91bb0e44a14894891b712bc51d418f8ade009447a818e917b0a94154861f238d213e47d8afe87031adc7b291f686ab160409183b124b60acc09185810eba22f44278c09016e0e9c590943b18ba053c0ed87a10f4e3cf43c787cd06aa2e2c1c08f6117924b34363829286ab24d41aa8c8f259a3efc5e487131e7122f62c08123276e0acc091884f0b3e233456c88bd28de12ec3c3960b1186210c4208be30f1e1f2442e879f0eee00048b98b94919b12ec4dc484f8b02048c3ae88cd11b6213caf28b20909f048c2c0875d11b6233413e8fbd056650ec1b68bc92a7e197c039884f1bca37a42208cc091b7048c46695e50566048c2c0875d119a470413e8fbd06da54fc42782b111b5233609185810eba0acc4668ff518712336b0491c10976233246dc941108621043c787c910ba1e7c3bb88db15ee257c58648db918615840008baa919b167c466878715d11f2e1088f9305521d249e047178bea45a224fc6030bf61c721c0cb8b2a020e020b8c03702e10e0661c941117150dfeace8c9316410d5625d89c085f308dc46d412385f21c5c2c082b306aa0efc1bf849f073a24bc05b890307b61ea409183811e5a1f8c3f287e90af63d1c79e88dd0f461f240f581e924ba1a8c0ed80df02ee1c4c80f8147079a34eca818237044a58e4122865f06c254b41288393071a082419188c886ff0efc7d1839d07b63cb43f187e516fe3d1c79e88dd0f4652bc98a93630d46249c0bb80df0e26407c69d823707aa091462894dd02450d5617c82b30e2e1d942c089cd073a249449780b7073a0efc79683db0fca1e8c3e581db028e47fc58a835506fe3142492c39d1f461a5c3818f2d18a2272c1ce892506a9240e2d28902939b0e740918f2d1392272e8ff8b1493930d8c4e3d3a3288924be7968bfe923f12fc1ff8571088d21863d1922a86ff0ed4a5682dd06fd1f6637b873a87032dfc7db8b4686ff19dc3a4892e85f31c5c3b285810566247c63586af096647fc58185d106fe308c1e887d917de02dc1d389c718de0ffc2b888611886053c1ae81db0f421e9c3d28f3d10ba1f5c7eb8fbf0da60e0438f82f890c31c0ca56850b0cee051c368886103b5271e05b86af096605442d2890b0abe21443d087a70f4a037c79e885d0f3e07dc7df86d302ee50da3eccb03076e3e8c34b827d072a1bac83782d918860e8c0a7835d05f2533c3ec8c6f0ef6076c492c0ad07fe42ba1bfc6af0b9212cc0748edb23ee19f47b38451110e19dc1bf87a3097e4f9c49247178e2e0acc4e38fa918f5271e1df93f28fa708d469d47178566319c38b8b6f18d6172e07385cb28ce1abcab347178566319c25c8c6b0d5e1c5c5f7868526de218436847178fa631ac3b282b318ce1724357906f18860e8c38b8ee68fa7308c1598c670d6231ac2e480e90fa60dfc7734935926a3022489c39d1225271677f8206928325042ef85611619270e171834e926b323c95d8c38901b12ec49a4325901a480a0c0c181000f0c9400349c18966323a1f4c55f07d126e62df92b2923f247c5b749998d6642aa4c1c6930d1a081a474c43d2a751ece35992028eab22141674581930623a43d98c0b0b020acc05b91ff171a0f143aa498391d21ecc60582b31932167c4c192c08f6716043d995e5133126aea7891312266192c302499991d20acc2c0875f187647fca088b8c8f671d7c4748581056631dc8ff87b293170e8c0f049838f4620fc1ef8c9091d326643b0898307921d7c2c082b313563ee44c5857313720de44dc88e91f3621fc3bd94fd285d23a64748b62937323a45a38b3505ee2d8a4d6c5f5225526ae3b089832bca16024d3d1472101267633b93e29307260c24fc2b3021a1afc24f89271aad260e2c0875f130617444cdc57713d5260e1598999130612e4614941116ed26663af91ff0b01260e1d589992822260a4cccb57212e2dda4cacfc51ebd263e2b99640931b4454842498b8d4237bc4c3c6f30de2315a4c2c361175525de201848492ab16742ee900124dd24de3d18f3a924b4e4c63748b38cbe0d6c39d449f924a2d5c0748b7e81af035c24f883e8efb17043be9120909f12ec9fb481d8d021a0c5fb47b3971a0efc45993fe8e2f037c82745818b020acc3af8717192212cc25f8de48eab4fd464847178b022c8c159871718ee321c05c85a92c411c5e2c08c8705662c8c3aa8b8d103a16a405c84b90f66302c06c869f0e2d1ece3d980df079209f484c952d0d461e2c3d090bf024a06940ee481d903a2e323aac581190e1d7c15983cb1dae589c06f85a90972214460583af0eaa261c61d475591f632422c0c84f0b020efcae287e31e7a1d52497d375064523ae4758b4691bb3cf43ac8f610b922dfa429c5c91f4d213e2c083bf0ebe213c2c0839f07b61f943d19445126e) (ReplayFast.packedGroup 6 0x1c8a88dd36f15a9444e9b78a5ea1ef0f0c55547238e464b2c87b85610d7e166c6f691c10f0e1abc84a8c12a21719cc1ca48c58b6a231287bc59b21ed2d4e3578b52a1ef1e1c5558d55a49e2b924d0c5b31341278611f89e0840b18ac1024a298952355218ac4bb14510c0e18a830289e716f4279497b878e25ea1ebc3cf07ad43661b083dca18b09648b350c187fe48ea84fc0c906a9241602e89049c570f3471547919f7a09f41e483af0f2112362e4848ca12f0ef489348c78346231a7e7c0df1ecd1c8e39183f11f9d1c8e8bd8722a11315848204fcf8e463c7625784b518c53c3e2548afe899f133c3b847238b3e144439190891f9e0ef478e85c10bba20f441f88491e8e1e8c3f68f0f03d13c761de85c115c623842cd85dd2b1620f441f88491e8e1e8c3f681e91e3a57241ee813700a6482c01580b3000d3f3e844872325962d447e78aaaa1131c8c9658c1d169e166c9278c1e9e1f0e7478e81a725dd1c8e2cf90891e1e1c8a844d2cb0f0e166c5b48f7318c5250e9b78bea8e47250c96587230f0e166c83fcf7316111c8e558859b0e462aca83dc1371065409613f828108b9408e2ee883f1ea6483a585c65f176516662cd8599161540060608a5a9f9f166c787c5bf0bba0d8cae94eff82a231024a1caff15c22bf42cd83c312853bee01b812a9d174a046cad025240528061e186b713f61d62263c6b114dd063e22d95de8193580c06483eb2c06032413e818f0baa1d7c7de836d2a7e131a4f9c567218922fe7ee8a01233222fa49bcf53126d27c653b928f14d1211e35b8a7c8c833b1c78741658d421902064d60301924db40c7810d108e167c84f836f02c9211e0c7960301924db44f88d94851b461c19a83330a8d034601d840a81933a2c0c79603075e1754064875f051a443c7e789f5006a00e42cf82a901a21a5c4f9428d9d1603242ea96030ebe1afc0c79187108e159c6f383c7259627ccb1f8fa31dfe0ccc14648478baa1d7c0c789d11bce3bec0c796030b6e167c068884713e903462df80d09b2b16fc2cf80d18bb6008c83d40c99d16063c86c80c901a2159c2ea875f031e580c1d795cb1df61bfc84d94950cca52b46ca803d1a2e400277dc5d5098d27ce51489f30b3641fa064c18f1d1643644e880c901a3443c84b40c9831e580c2ea95cb1bce408c21b8de51452426c242859f01a2032477d9088898f131c5148de49f0f3e1c86050d9948e2864861c3c30d62158499d50c19f2a026249bd21f126d324e2cd8c92a113063cb0189f5211142ae3588f08a13f28a483f5097ac06063c4fa859f21131afca13907a8c8328fc0b78640a1070ebca934d859b0a1af2507c2071306283a83fc78720f728cc9278a6e8c8321cc6c1404f8c82013a834c27d0659419e3258448a093354c08c8cdea077100c2244fb59e064b626e7c7190e36373a6c7d0010cc935562de92129a9725241524d499a9235541208d4a9b0b0a049e349b9878e40f2177c2ef1b1d063eb01818f04fa17544dc8fbd23820db4a9f875e9373580c0c78fbd06da470496585d5098e26e4ab690851b09394e13e83af1ca51d363a6868d239d26e684c82c7297d1df637b8b88831f580cb04877c82cb52540b2815f031e004c4dc4c5781d22cc23bec77d259604323c8d38b05491df67da85d5098e129c7459603075e27d41e391c107ca1afc3af877d1dfe1a5c7d1953f0726315c81d9187066a54d42a3854d087e55bc05694c92b9a1e4281dc34f0e321c6c87a82070c5e417a62bc19f18ae0344ab7956b055140a63578ae49b9f0cac6e75023887e10f4ae5428d8a8e195487a828c8efb167c3be501389a64b4a800c4170c8e151a361c5890d853f3e030925b01313ed625d8de49c37505c8c3844c8efb12ec3be4d958d2e36547d147ad889a111c31188768efb1eb43be8e1a8f5b2e7c3d68b289f67006c0b54e8bac060ebc74583c707c93d962b38f649f6305bc8ab4a078b6a134c96c850502721d245034f95807600dc2834f8780be018c90c4f65848a105c330844a9eb716d44c187510cea09127acc719040d0b9626c82e49eaf111c22680410cc6102a79fc19725190b9638c82e49e7725244724f2f8cc20912745c36d2c05394e7fd92f1054d38d671a8e5304823a2a794c1d92276112a6c3c03b2bcd211ea4083cb0ba607cc42380a70a5d361613e83af244a3fea654cd871b0a06dc0da8ca89e4737dc66482431bb537d62f891389bb337d466382431bb132de66f81af196d3bee423810c9d830e4c13f90829d330f2413e83af1ff6380cb2486989cf347241544e6384224f047c94e4b81d22df2723c0e501d22aca70dc7871651380e155862b0549377681e868e9b9f4e741034d438b3e4f9c2ae960c9a7b12bc3c34d0b95fe3db45574175875605d2649c4b50f0d05d644381751119323e6ee900326c12e8e5d18f1e990f16d484f4c77898e385a546cc77151a2daa63bc0e701d22d3a639c58b26f9315e0cf819713712ef602e956a9757059ca4a49f193e2275a5cac6530c8e11325c5c16129252e162db86e28fd70efc3f54b1b828e5252552c7a32aad2a8ea43965129292a665b694dd16b52a360728c1e950309f497f4a738f0e29c2531c4d90d1d29460eb930d03a926e64dc80c9004928fe9928a27029e29fa514c4af096a2a3a509c44d088e188c2054a0f8502)))) (q (q (ReplayFast.packedGroup 6 0x227c25b86791ca2155c2df859b0bb620fc3d191e11ca219e45f787870b3616fc2ab85db107e1e8c1d885570b7e390c9b78a5906ce0b749bf846114c21c0ca56831d0cda3da2230c81f0f46155c2cd84cb02a2242c96d846109dd12de44f86791ca2155c2df859b0bb620fc35584b70f46596c9b78a668d57227c72885bf0aae19e435587878b3616fc2ab90950bb51aae2cd85db107e1e8c868920b0d56299a33cc4b51ca219e44f8859b0f0e16fc2ab859b0bae20f48058f3d107e0fac721854b14f91e1e2df85570bae20f479e883f0f46390c3c38a6906ce230c9f381df14e625160a38703128919e625a8e510cf227c62df85570b3642542eb46798b7e155c2cd85d7107e0ebc33c83eb204519e62df85570b36175c41e8f3d107e3d4c78e867913e1425641e8f3d107e1e8c48450239c863f4c5424f1da80e29da4f8d40713e1394605d835497df02ec1aa859b0b7e155c2ed883f0f4620f48058f3d1f7644b425a87870a962fbc1f5909497df166c2df85db107e1e8c51991210172242c5aa4909a67a230e1be9226913f2424461889f0b3616ec2ab85db107e3d4c41e900b1e7a3c7446f854b183e471c08083ed001e2faa2a5c4530d5e152c7df489f8b3616ec2ab85db107e1e8c41e8f3d07da47d45f78f992382262444f8bde97df166c2dd85db107a3cf446f91c116df227c6094b57866e4c72484c59b017616fc5ab84b507da17743c38bef107e308c3d191f512112d5e46180bb0b7e166c25a878726d220fc3d1859b07da47d45ab8f99238226245f14b57a382305a461c0bb0b7e166c4618f1d0bba20f441f8f3d20161e8c9b78b571f762cfc5b588df20461abc5a78b7123b2480a5abcb6f1ebe31aa461c8c30b7e155c2cd8fbb096a175c41e900b1e7a470472884531f7e1abc8a8849c918744b41d880bb0ac216fc2cd85db16ae20f441f907d0f46470425a917d11862d8a8bed02b22f92d5e2df85db107a3cf449390411ec22d5a8bec59b23ea4dbc1b38be29f770f147dd4b5787862d5a8abc7152bf11c8e7968b088bbf1abc85f40bbac06177c05d85bf0e4603245118ad3113712ec95947b79eda2c22391c5df0e46583c2cf80bb1562493c58445df8e46177c05d87b70b3e583c06483150b7e12ec2ee883f0f4620f479e960f01923efc38992b30d0e45f23dbc0bb0e46177cb0785bf26ca484453d42518cbe09422efc7230176177c8ab921f0ac216fc2cf93650bb61edc62345df8e4602ec2ea875f0bbe48945b9960b0b3e1abc41f889b20861e8c5a0837d08d2077c5ba9259828e1c0c92645df8ac2177c41e8f471e7a52bc9b1817724b21c4c46b52599ebe495e4618c46a43f167c1e285612112124c956489b8b7e487c44d523fa3ea29ea91dd1f516b90a461058290a44b230c5ae521f8b7e0fac815936516b9485e57f8ad514531a1451452138992200a908d2e7033a25ec15f91a4a41747d452c40bba59602ea88dc66b0d3928a61cd957f07061762192c095026902ee88d832501762abc2cd89558a5a2aca05dd11b064a25540648a17155202ec342920a92ab0c9488d872312aa28a4192911b15521a14060920b956612d42df859b0d5e4b4440288071e7a20fc42d8fbf0bae1c943664a2984fa0ec425a85bf0792166c51485d70a9a515c7de84d30b6a482c7fd82a70ea20db4a64520b8b6a1d2428485052ab2101c41d4a29801e0fac06f8a2923571abc55949558e460c9488d8abb0b7e46ac2cd85dd12aa20fcb148aa8a36f082c71c511ba4160c948db883d107e1e8c79e8f5f2235482e19291b7107a40ac39151b78b82166c8bd85dca2270efca3b45f7a97a297a192d1b7064a03242fb80d9017233f22fbc5f7064a03245188a3b0d0a166cb0245f7a22612dc19280c90baa03642fb5113907e1e8c41e8f3d064a03247af9112a0ef0f3483b51f9818228c28f0c4a9096e444a8efc0fb01fe00928ecc0df001d471e9078c6ca36f16fc9b44325864a580a514c83d107e402c3d18a2921294626468835921613e3625a86850da90c968db87231f1a16fc1e4859b064a47641d885610bb620f441f88411e7a1e8c3bb936f238e0d9c8c48e2b0e263efc5a1518985ba158459383650cbe560c39d87130dd64624692831f296e065c2da816ca3b30fb45a543258792166c1d7827d07d6476400780df01fe556481e82e3043208dc30286a30ac24d942ed832516bd47669b28b669f1b1c8c1e4859b1f1a20f441f8f471e7a54b43d194af26c609f48fa936f02ee1c4c46b859b2393493c5ef4f8d8b823e328e3d1f526de2cf27c6c59b1f1946de39e912c91e31acc47851ab89522aca8d4c5bf13f61d4a2ecd36f01820a522dec5bd0bb146663d18468a30751345fa517da3ea2f72801d00308d11a1e0ce88d6862b0c545478bf30d0e582a3b5c7ff0ed5459e5b9857f1471455e2578b728e471c8c8ab8ae3184a12bcb05883d1e7a3d7c9658b50a2af167c1e191570d6e410c844917aa2af0f0c584914f8d6242228a2d1f5182144e62b0855b15ad44b62ea875ea12b2d7c96e8ab29ca32d7c84a8ab29aa33a147288d50a217442c22e512b9aea06946d151278d021a1456e51238d021a145a55121876244845559095169a0f1ca56870306ce0b74150831c84330ad44c182ab05520a044a48219040d44862cd85bf0f0e0fb459d4723896a) (ReplayFast.packedGroup 6 0x3fa436784a70cbe04bc04a8ac88a3f16a428f47ef8202003a391c2dd06450eee3b2801d83ba1d7400e83bb15fa2b4434285a926de03043d3880908de2bfa34acaa91f6e2aca1ddcb051f52485a0c0d4af262a04dc077818084b737b46ad8de882871b3c2338fa0803b050c00e8ae315fa0eec1ce83db0fc63cf47b1940715624b2c586401d8286096c570801d109e288200ecae10d62131435f801d15fd096e12d86951f5226d4512425b898a1afc12d8ff715c9096e25587668463342c510414382862bf41ce8722828707740a1823113ca3792118c1430b6217ac11884410c42096c332930910ee191c6f8827d076e0b447f28ac307a258544d38f231f561c8439487491bfd096e330825b0d1a1ae4a9c425b876e0f3412d42318bd616c4118827d076e2b0c7dd8fd88463179413e83b7117e413c3f783d1020655640f9813f11ca04143a6808f04261b9c1378231130522fe2f58143076e22fc3a4953925fa23466f88f9f1c4a1c9471448bf84fa3eac4d391b8828716c426281430c423b0498488772a6d050e26284a50b623df42f1857104fa3b047ec8749076e2b0c45f842f026604d407f9011015a032c98d81432b96575c1dc8ac111a226ba45fc27d1c063b047ec8449011201f41e6814384fa0edcaac88bf203603ec3a68143004922fe7ee88bf0b2a050c26f4fd984fa0edc3a8907729953df6262827d076e16c47608ac31efa380c7c48fbb8e9221327c4c3b70ea252b4a654f7d888a447c1e6902c9d83025403d8e53826a24bc15a425b84fa4dcc7d5803f04b6394a74cd43d2995394e84282cc8c430edc34986210ea1380e1db94391362380a5f7c5cd09d92b0e83b837a925f09f41e6892e93df35d42738de693cb12ac25c8a2491c32c040ac8aee91b3113c32484468faf23441ad90b08d2b2b841df8ae127e628720eec1dd0ebd147e060936f0f4e20242378b1683bb27940ee851f0d3e1a5456986831bd51a564f281dd0a3e1a7c3eb86810d291f5e340920f09ca4f7c05f887510fe3d1c79e877b285e1f5c56691f715a91f5e46c81130562475c55487b7a95e4c547af907a8d2b036468480b90182286a28fc1dd0a3e1a544f787b715623b5c51183af1ca63ef47e990ad0cee216c36a88e08f6f1edc511469583ba147c3eb86951586536450b83ab2c4e55ec2e2819d05652b0ea6c8a1c8faf1a543eb81dc91571ac481447d7a9b21f5a34ac1dd0a3e22ac7de827d07921a041d794d927be285c05696271ff61a5415248ab857a0772153d2df054d147e0ee851f115627be7fa8ae291c30db456148aba3ae0af4558451f83ba147c455920f10ea3cf480588e1280e47dc5598b15033a589a470caab1dae2b9406f85c913dd22ae0ee851f02261f5e2e686810756483c9ef957b10ea21fc05f88e11e8e3cf43bd94af262a3d7c83d942e8a3f1a041d783c904fa475c7de8351057a0eac90793df10f602b43eb8ffb0f220a94556820905421bcc7ec41dd9622077434f91271bd5077658881dd145a147c55d8ed701be12e458c961f0b92114c8f8837d1dcd147e5888f7d1459077658881dd1576475c76b8b192c3e2bb406f84e388a622aa0eecb1117de2c4476081dc858f0b1c84c41dd879209f4a9688050f420ebc83e85cd162216a458c961f08a63d7c7a290bf110e222c06f87710ef2426474c849d1fb63f74056851f12ce07744c5846d16460a9c57d83f909c60c444888b1e9efb172c58c4ec189562c6263dc65b08292fbe57687851631056e09b815a96a33db458c4b0595a63edc58449e593ca2c445838b25077e0e749f98a2d2afe2b745828abb23ae4b2c5768c6716452c161df85cd09da2bb481590ce93cb27945828b5115f92c161cf8bef0e4527964f28b0515fa483c272887515a23cf463d8aaf23ae4b2c5709407160531ee79e902b1ec62b824f2c3bf073e2fbc58785ab2c0e2b4c4f28ab123ae4b2c5718b0d18cf171427649e5873e17342768ae320561f8c4f24bef877e28425cec17711292d46a6c8a2094e705ec3bfcbef23e90c562be877e800b0c5400283f10b3e29cc41e8f3d0e2a3df47df8c62862b00141f880bb18ce167c63d400596a20014896859f07e23e242ab83b114e620f442188411e7a1e3c3e4885d0f3e1ddc46f8fbb26fe2e7438a8fbf06292e761b383b107e20fac7608a6d0f9612ec0008b9c9f7729cc41e8f3d107e1e8c91f871509763efc92b4f898b3e0ec4539883d107e3cf43d188df2382451483e8b571f312d4605d83f10b3e16fc2b093650bb6312441e8f3d11be0fac614400587e200142cf8fbb14e620f441f8f3d0f46237c91d83eb16a100161f885bf0176167c0024f83895e1abc7b4c715235131ee2968c7a9e3b16fc3d087a30f563cf441f88811ec253842ee4e439c861e82002cb77078a15849b29347052e00146244e51807a57d2721c8251f152fbe0a7947294e716ec7c449f186d250b2484c369248d227e1b391488f0f095c91146ab86ba29e234ac329054111861419076825b04b49bf43f187e2118233cc52d17bd12de2968c5488c312dc2cd80bb113e118409185570b7e176c41e883f1e7a1e8c484936f14b512de05d889f08c2048c2cd85bf0aae176c41e8f3d107e1e8c25b89090aae47d41e7871514f23e0c34a44b78b3616fc09185570bb620fc3d1883d1e7a3eec4848a3688c3)) (q (ReplayFast.packedGroup 6 0x14a217ac5b3105d07761d085a903ba0e1417a4b79a16642c25acc1852a2d09561e78254934f019481c932c927b35ec6b581ad19491f6600593128527022403e802482870a4c0a18ff90ec90d1649e8344828750ec14981430fde1d940a183c9052609f415883b7001e03fc497903d043208dc3ec940920ed1f667b582930eca050c1e4827d001e03fcaac82d9076e24bc15a82a5041240f410c823728122de41ae85a905e91d6e6f88d7b0e4a35f2271c1a321a1050e3b283c705263dac1db89a725960f94a93835109c60f0c0a18c5d11822eb2271cc39174230c438a85590cbe1f620a1c2930eca269c96583b72a4e0f1c1f28f6b07860d440a18bb7118232120a1cf6b2a56492c1d188870f46053c2d481e3015a54ac925888b10ba1ac40a18f6b0eca54ac92588890eee0f0c1a881a31792138c5df87150ab21d6c06f8737178a372ca28813102561bac2da858f087e389a4d3cb5918322d941e189a696b32d646158b791ee631f25accf6b0b5247d43d08f3d21ee2d641e19488a1ef3dac2d491f50f423cf4a8e8f60a1e300240b55025a04a1652189c1d70626074a83ac18d030a0ad27b5c76520ea3daa84ac3112c7d41d61498ff98d2e033c1548fa322c63e2682380169ed70a4c3b283b724b600724d3cc4b134e314a3b7c5b51f1111560a885a528290336066813483a311543b7409183a20244a5144e9878a1c542744f458cde41d2692d5ed01b617e49f24cbd871632f2604c2e302be48b22ecc3a70bb12a96a3083dc8fb72a94a6e4315829e35da0f7c3cf12d607bc3ed8130837b053c0de83150efd2fc6859915b02552f5e89a8333121d138ea8e8ba1176e138c5df401986ce0b74ae086652612191c00c47f5898256b23ecd1e31f7d1e5e2af87d8867302447bd4293a12a0a4c19c8bf107620f2c6008bd706de1fd4a9386af0d7e1e5c6fe94e7172d2f5e19c8293212a2fc41d88bd720fa583c7cc8b5718112f5e19c8293212a2fc456d8bd707860ec4965952718122e045cb4339a8760ce414990f117f304047cc8199032622c48904b8186ca230632f92f886730a4c3b283cb076243c483e876902023e642c483390666549c40b890f1e8a49d4ab486b8862b0c543cd47db832622c2149c293276e1d9217dc6f702b253747fc82fa8e03082c1ad865f1bf10a4e1498b490e0242548e08bf08e032b6c5f2870117f255847b083a3029e221c44687a30f6a076c98a80ad01be4482380cadb17ca0f142d4945b23e90a4e3b2829321ee3dac3ed85b715720b741b388c1166e34941b2865f0e0239b498490f5003123061b382dd157238ac117935d0e262e044608fbf170e46644434f6b85262d943b283b10fb616dc7b587650762549a87bd43b0eca0a4c5ac8b6524e62de42db83b12a4e3dae59b92752abd23061b382dd07621c0ca56924d296e4bf409c92651ed60b42149c76523821d94878950121ee0a4c1e39501175a451462585b728c6317432f83a7078a45f462986af1fae216444384a70f4623028bec16f18b245460a88d74a28b0e9c342936f0bb21e8413b952c9e8b2edc4048bbe8527540487b83b1052616dc93a955f07420f140a78bbf1fae3d1444380df0f46076c893c0ad224313040984293aa0243dc1d8889d0b6a49d4aaf8292913b05bc44e429385262eda87bc01d15f22b2410583b121ee1bfcaae50f795f205bc58e81591ae943c635f951d1bd943462ac837e8fb71f6c5bc42938d0a4dbc06088090f4e2efc3e68292a19f1c0ca434fe7850a3f9a858d0a924f21222856c4c10aea0ffc9624387877e0e1a6c4d1b51b112e163488b84a12b0f4c3b2507796b241dc5b25029a1e20d3a811c5a912d1406e38a91e5280d3ffe1c7839305c2259a7fbc0f9012205740e84fe984f21ac47e7cf75257e16e47e74e3b841638ea7ecc0df257d3eee3a493ba922716a44894f938b9a0e741df83dd1f4e1f94357840f0b9a0e742d483bf07ba57ac84b86d70fc602fc09b8f47106607aa7bed2c7207d022e11791952a660dc40454f6b81f60092791c07900493b062559232811703fc07d808b004905760ae81630049398e2da83a3076e57fc0f08147015a14243a48faa8fb72d244048b808287197c0a141ff8996154428641fd83fa07fc3ed48ed91da221a723ce4715ca039c5554e298b8a1c549358fff23d538961e290f68eb7114c35b875a90233efc40892029c071abca8f4dff8b8a1c5494c926a8eb7168438a875a9a1717142e48b1493cb16a44f24c75813e0442278c4cb09e1085e10b8024914f114c35788a6961f13147424ac186d20c724f2c0c108dd26d6358951e935f168414749a78d62114c25580f323e1260e38a8ae8917f1c54591484f8b9a484c9b548318b5a142240dc3ab18e9147ea5b816c877708447c98e632ca223f20c0d40703010e1ea899476851f132c40d41dd81820a3c9b740ef9ed6497200ec01d01de28ac58784b9272903be0ee801d161e03bc58b880915b61fbc58b86af1fe503be00e81dd07760ec45878ab90a3e2b6c07783c91f7a09f4196940881df147c56d83c50b9a0ec45758f63110e222c446885d0f6a4c5406f80ef01d62bac1c391c115f120262d4868501824dbc8e9846e8a3f1a1428f43878f461ac42d488ff074657fc4c58831015a202433b867f0cf6119c15586ad04ee17bc16d83869013) (q (ReplayFast.packedGroup 6 0x167c85595bd0ac21c0c9d78ab6802f005c649809c804704cc09880791161005eb018023002e027407983750b3e42ac2a686b1217e05dc8cb40f3802e0274079859f116e2e8c54740f3813a005c011855b1756167c07985c1116e05d44f1455b802e008c04e8c870b3e1e4c2ad80f3916e2e8c54b4023802e027405d80f30b3a008c2a68f73126a134c2d988df1036221a3cacf1d03bd008e2ce85c10046176a079c0bb01e63dac3ca8945904e2512079c94b01e63dac3ca854d0176237c4a2888709a61c0c2cf87a321f2051c0ef83a71fee2b524a5c3c10b8207ac3da888d11bd1e562b08794928b3dcc49a47938782561c95680f3098e512a00bd603013a032400b8792912f02147914017912e005c2df85d511be223440989db16ea321c3af401786ea3dac2a680168d0f1adc2579042802f1a1c2608093002e04cc46dc90103ad225e8b38bab0b3e42ac44b89d68f27027406488db128a167c8618ab315522aec35984af1e3e20fc421879310ba08447d08aa687770dcc1dd494591b6167c05d894b128a265c5518b82932f0e9c78f896b907e1e8c58d81de92972acc2798aba928b25145c1944d16f925162798f1f20062e2246dc0bb219e515c7b548c387e22ada423c00516191e567b98b1888d704c4902813482eb05d47b143a98d621e5214bc683075226d2075c59f0782170414b92ad0bb6014c075883f1ea611aa417c005160511ae7c2846a8aff12ec46d409d8b3e0274064857f1699005e04980168d9f33ecb0046878ade4ca20adc05302b6077a04ec09d2336580a04ec09d01922d342cf857fa49e304a258c9fb24a502760649603013a2aac14dc59f1aa90276002829b0b82158404e429b8baa1d7c2cf85610b7e176c41f87a305362d544138703167649341d391ee8537167c9f3837d16a6422204ed351078a170441e8f471e7a02743ab4261951a29aa0c3c29b05321212064c82f030e0324130896b181e4db460b87150aaa304c35784af0b3e46a2130c187105e032483b8c0f2c1220bc0c380c920ee303c9b68c1714d22f3c2cf92c10f4620fc2aa84b1182503260c380c904c22b7c60984af2c1620f479e81870192098460986af106e4b2c60b426184c2580c2ea875f07963ccc2bf8ae5157a12bc32f8fd10e261a1c4c1457f87961754786857f07963ccc1d694ad05ba0d9c7dd457f8d7e0f2c79983ad0baa1584965857905ba0d9c00c8fbb282503260c380c915be29a425d960b107a3cf42b085bf256e2f3c5b7909e8193580c0c380c904c302ec0028ae315d2166c25a85550e2a22ac8d440c9819228742df84bb0b3e4acc2ee8acd107a427c79e88ab106d03261d680c918fa15fc84f82610b3e3c1c2de883f05ba0d9c1be87a3242a4f9c53b882714e1098663e8261213e175436788270ebd1b3e41f87a3107a3cf438a922706fa4f9c7df8c2c8aff15fc06483ad14ae0acc2cf8f07074e20fc16e83670f46485423481df14ee4964538457f81920eb4130883d107e3cf43d1857f0b3e4b045ea82dd06ce489c90a837d17b225140ef457f907a20fc79e87a325822f4c5ea88c327cd03261d680c90ba60f2c2b0857f14ae167c2df83a70bb60b7441f946b0f4640dc9f38a708aff174c1e5857f278a40da2bfc561019216fc2cf92b70bb62f4c41e84bb0d0e350c79e8713297109e62fe94d6830f580c42386cf030e58249b6857f0d6e30e435b82788aff0f0c5ef8c85188d061e3679603108e0f0c9b6857f079617540c383af2af2033c1f283510ebe426c7d196130dd6411ca69812b026a3ff406f84a708a2252c62885552035061e367857f2c06211c4cb85bf26da47dc44587d1095e167c50081870aaa2f8a0c3c3cb0baa4d0c06f8dcb0306061c458963f038e04aa4cbcfe917bd09e613c8fce908f1b3c2df899701760014578917b15ee2bcc2cd8846932f580c367857f132e0ebc1e583e50baa033c3af909b1f463e24b094997932e34f47b349978b7e27d406f899723ee1adc445888d0fa212bc9a18f351fb315845674f6787862bcc62886b10b3e481a4cbcbdf0d62265a423c555140115fe36788470afe20bc53c96091ecd15fe7b388470d9e20bc2bf83cb075e45522bfc57f187d3d9e36790b1108e20bc53c936d056616ec52c82790d623f647b350b1a1621b3c423936d06aa12ec2dd92b30afe2f7a868c0b9016e2f72858c6cf105e2f6c95d8c3e979313cc53e4847908e353484f48478d9e211a44cc5bd15ed211e44c8a1f0b3e0f0c423908891332f242df857f11322f7a84ac60922b6505a5e4cbc9143d267699f920d015a267283cd07909451b3e3679077a886580a6a6c59f1a9940f624685249ff3167c44b4f359026202c79a85d69e1b3e8c34b90952c251b3e69e882f225a430c57f83b50baa0f2c79986bf0d62237c562888b0cbe2174367867725960064a568579229a3c327fbc3c3229d34f62cf8d3c9ed70f0c2cf86b120813bee2aa8f6898732f8c5ee85550e2a166c61c4d4d8aaa455a4d0c0ad134132162df86b10d0a4a1a63ec5610aaa2ba261cc4a9235125ae1e782dd257e0dac0c48d4d12d63fda618c4c1091525de26080fd12de22c44bb48f78b7623da615c5d3033a27ca5e4c57f15e52f1601a90a0905f0f4cb0145bdac02544441e44b1896216f2294cd17007a3bea1d0c6f30e6e21a443588251ea6) (ReplayFast.packedGroup 6 0x2bc425a8a29159e030c35195ce87db040479a800509522bf441785bb11aa0fb4583800f15a112a679a80bb000a12a42eb89b5108d175e79a84a9000a2c1479a859f01760014b00883f0f464dbc2eb44a99e6a030c35187ef09511b660028f350db22bf46498ae08ed302ec0028ae91926211a36ccf350b3e001460c88ab2b9d175e8358ad88953167c00295cf0bae12a48d78b108baf46bc58c45998a962aca24acf35017600141dd8af515ee125457944d18baa1d7c2688f9902020ba479a8005183202ec47b83cb0b3217541d887ef2b3a15e4b1f85d7107a549c1998f3d17e22f5c4878e350d4620dc56344d19e6a001460c85990176567426886d88a4317543af87691e6a02ec00283bb0a422bda3b4c5d50ebe0ba479a80050ed216247cc8101079202ec2ea83b1001e58fca93927517ae148456c8fef158d14867cc8f35000a30642cf83c90baa58fc08083b10a521da42c4858f0e820ccc141890f0c0e1a8c20385070a9a3da21f3cf35000a30641f3859f000a306405d83b10db21ac429088df111621747d09527158d14862cf85208db302ec0028ae90a772b944c18bd48933017c09943e78b3e02ec00288f70932148458a83e7164514862aa84d1878602ec00288f70bae20f479e8a0122821d5a24cc0bb000a2bb44ab8ae881e3005c0648aac80f307540eb80790bf103b613e83cd001e556407d80ff0bf222ea05fc3a3107e212c424405381da20ca003c59f0b7a0e742df83572a5257ac36b90972b121fac3f180b3017e052c029853b03fa001a076c49901e203b440187730a421b642684ffd873e48f240ac55110292a3e1b58a8e9fef08ec84a482f817620ba3cbc35d0f2d3fa61e6912880330eb400c4e9987263a62278c5a309e10fc61f8801c908f02ec4234fcf8b4a4a9a7adc5c5253530668bd801c82eb032c0ba45998b320072503c09d1831005e1748016800b068c00245678ace281a70dc23b1c35373e1988dce9a9b0edc7ad4cfb8726438a31fc5c90c7d2436357890c933b12d425846cf8b3e1b3a475c4a70bba20fc3d18f5313390f7e1ef85c10b3e353425d85dd107a20fc7a387a311d625ae58d95fe87bf167c1dd8b3d14622d0c5a383a312d60f7a2bac0930aea0ffc67d8447239a113a4cec99d10353f168bb8dcc9f77226c5194fb9a1524ba493c90b32ac53e2637f83ff0982236646c8665089d3dee9918c5a896317042aa84b09ed71abc54b4b538d622d4a746d58d1d19236e46d81d89ecf024c46d93289e6b44b49db96029e471c545d58b5e9e1b189c3844f09a4ce318a774d1bb10e93b960c88f7a8fd716fc3f54e7fa4aa1f8a723c3892a153706879834e93ef0f144fb4dbf877a07ac7a387e327fd35be2578bde981306146044d55812642b2491c5c1073a13b41de859f12460f6c0aa814b0fc61f9456f95ee9a9b493c52f48cf9e8e3cf44674d43967a2d742728b66826f17042cf85db215602f641e8f47295e20fc3d1859f074e1cfcaf880bd026e2b7e7a383c503fa2b7a69ed24f187d33ee04983ff0982525422384190bf1339e3d087a31e8e3cf441f88cf0bb932ee88381729287250c6314c91a0a612143a4961c990b41ac52d4c7d8d5e3bea61cc5551f052e8e25d8ba2981f370478085191dd12f66342846e898f1abc2634bd58aaa2eaa5e9c15906ae1b5a1b8c37125492f3e1ad9208975712bc35791a8974712bc53e4b8b86de58fa0b1c163011a076250eca2314392e167e291e896ef288c01180ff1162498c0124b758b3e0f042de481d903a302a5b7c2dd26b92b7e92794af10664c5255ec0b9016e2d02551c39d212d2a3e16e943f08c2057253bce5b19ce091c74b4a6b879a08d44e647958b3a0eac3ca46958d2a2aba14ac3a7052a57c2534c4d71715288e14180fb08b2031c0554a1d89820a4c099813501fe22c24fdcdf1110a388a4fac0df27f527b62f885f31709278e2f086b893b741b4ab849d79cce336c1278e7a93a30ffc2608444936b28a456c49a1a05a43fa4cbd0491cfd252e2c59238928b2414a5349378072568a478c2d1059a19144b648c38d5e31a245bc28505a50c766df85231dc9096612c831c8f27018404c473f874e167c0ef464f8cc2198c10342d9a0220b6416843f1896a12ec51143bb8baa1d941b382e9293e005a16cc2cd1fba3f6c327896c82eb09f41d992f481e7274489c92b5126903ae72391b0812335bc65d4017802e353404e4017813a0324b0180170122466c07985c102ea03ac22f83f1164612d4340894e81d705d407988470b3e2e8c84f8113118632444f680ea82eb03cc0ba845f07e21e1458a4175908e2514493859f1e11024604e8c9301920274b01801701e605d4048859f077502461ba83ad0b3e22dc15983a70b3e170435888df0e7e42fc44382d902ee1e8c8f7809082eb032404e9603002e03cc423859f02ea0eec461859f17461e4a461c5810baa15341bf84c10916158459147938b3e17042ed883f1ea6590c64841758b3e05d41ddcba317fd05d61aa859f0baa237c85588870a9a0dfc3d18703134257c2079c0f316ee166c46184b506ea3ee41c785bf11be221c4468f531026483c2eb8b8d26be56f2079c3ad06aa03cc5c68175168e033c1dd8375126e221c46f43bb87762adc59a836506ce2cd432f855b875a0064736417581e62e344788b7e81e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c178859f0b7e176c41f87a3107a3cf400f81ef256e2f840cd8bde83df29642348a7e83bf316c62a819b91f24f9a0cac2b3256e2f8a05ec01f002e0ac405e8a5882973cd42cf85bf0bb620f48058f3d107e007c57d85d70976226c4068acf15de427c2e083c115e1007e00f912c81e716fc2a680f30b66167c1ff88eb091503ce288859f0b7e005c2ea880d097622a405dd16b0bb902768848444803f007c2b0801f013a001c05d801701e6052c2db84c107fe521c04a8f650536407a0a5c09d002e001c0a580f3003e02ec1d883c90a9a1bfc5119495290e3e2437c8293027204ec4b88d8f082e2742079c09d000e3cd400f84c1002e15542cf81ef156e493c58a40bb8b3e3cd400b959d2c1e515c9278934813b3cd40a580170792007c2aa909f01e615842df909f03be134c05d85b70b3e153400b809d0ba616548bf845708b2177441f87a32bfe051c8098509081209144d28105033606543299218813b16fc2cf809d213e02ec8bf92b307bd027604e8a1683bf0acc44d946e8177001405d83f105664acc56c41558aae0f9a0a5c1550296001c00b83ed003e3cd408980170aaa077cb07859f077e25a429689231565077e2cf83bf12d23cd456c8fb7162905560a5801f0b3e158479a8555002e2c0cb078aaf249e25820a5cf350b3e16fc00f814b077e25a42cf917f2095052e2aa812325961554091909f2b0a20bc1d1859f0b7e2584a4a83df028e4ad40ef8ce7146d007e00f8007002e0ac408985bf0b3e0e8c2ed883d107e1e8c4c594dd2bfe05540a58053028e4b7479e8bf9000e3cd455a854b292a2ada2a5c7151f7e2aca029cf3d1e8e0f1498a94af1ec24d8c0fe805281e3033c7fd40318af235ea00fc01f00623cd40784353802e427c1d7882326a503c62cf80f10b3e005c1e685bf0bb620f441f8f3d0f464b744c58a2d015a02dc05c8add1622427c36c8837046e203a078c5bf12f102fe1d790691f7900c600b801f0b7e3cd42cf85db107e1e8c96e80f1077e00c43dc80bf20820d441a987130d464a8c56540f18b3e16fc2ed883f0f464b747a9801f1fe22c1a00fc5bf01e23cd4b01859f0746176c41f87a325ba262caff802b028e052c00f895f0b7e4adc2cf85db107a3cf42a58ad30afe525456c457f8e2a3efc56a454b8b3e005c84f82f107e23bec3578b08803f16fc2ed883d201616d400b82b115be285c00f82b309a6174c973859522fe2894268c0df08a248ba178c3b10afd03c6268859f002e16fc2ed883f10921e8c3f683a325ba262caff94dd015a3cd40788a3f0eea0bc49bd867707ba2b5c7fd88e089a316fc268909f1e6a167c2ed883f0f464b74aff94dd147e4adc56b44d1a0d616fc2a58f35240213445138b01256e2b5c2e0c3b1002e15fe13e95272a7d152e79a8005017617542bc83f118ed14862968a7c895f3db462a44a996a22aea1fac52d15e50f062a58af2853719a42f0409da49e289200fc715144a45fc1fa91fc802f16fc04e801f05363cd400b83b3a5962ba214dc01f1e6a167c25440c98d5e307a00fc01f0b7e027600b93650191007e7fc8f35003e02742df88df110e22343d188130b3e005c00380c90bba176c253854d131657fc056814729bd02761e1859f144a1adc8bf9042803f005c0648f35003e1afc04e40f1a9ba2c7a04ec2e902de03c43588e1d1b0212bc290401f8746167c1748a3f03be007c3d040179e6a005c14d809d2b2e2aaa14dd0c3002e0f0c79a859f0d0e2aca00bc017013a17049b280171e6a0a6a00bc3b30afe005c2cf83c1229d005e5ba8f730b3e3cd400b8007162a237c57988870f4625aa2bfcf35002e3dcc2cf8833108e15fc6274847a5ba4a243d0483391be2bcc589944929b915fe2ae90aa876716fc419909f0afe0ecc7fc8fbb167520ce2bf83b30976167c5a98efa8aff16fc1d98a33249622344098f35142e15fcb0543b38b3e211c84f83b3097620cc2e085dd107e1e8c79a809d25ba226c56648479a520eca419d41107673fd4983421787660dac2308a8f05ba4524a1f82168b33166451e40bb9e6a02ea279c3bb17c613cc62847ef895e31523f5ca5917922a123b4c36d045e39a44748e6a8db309f41d78ddd1ff51b3e67d89288baf0eec50f45bb81722fa22cdca8914b6202454345999c962d5229dc05f034114860a78159162514361ae81bc89a3132c2aa850c896b053c77f44b18d2e45e21f3cf3507ce0eec2cf8c3915e50f9e4b183e68953144429d43ed819e1a5c1db8faa87cf15541f6859f07cd0fb62aa8f3520d62bfc2cf8f8287cf3cd4078871507ce2eac58c43e78e2a0ec42dd80071e6a549c0f788ab17561d4c56288890cbe0d6cadd41ef820207ba078c4c1000f001c1f680f10b823cd405d800507ce211c2cd9369096a20f442193491e8e3cf442e8ad924923e341178ac687db3cd43b484a901e23cd400283ec895303c42cd899c87cf1b3c078400787ce001479a800707762bc405d906b161912569278af2800f166c07883c51e6a0eec05d8005113203c41e2800687db41fc57143e781e23cd40028afd0b3620bc78784b081e33cd400280f1156202ec55b85bb26d220fc41e900b1e7a12d42cd859881e30fb479a800501e2148460c84d1092903c679a800501e20f9c1f6cf35000a167c1f68955155d0fb679a859f0776001436c83ed15de) (ReplayFast.packedGroup 6 0x130c38986a302ee037c6458d3b119e008a0a6c57307ba1fa43e487e3154a3d1c98a80df295e05dc1cd85cd1f4e1a8c389828b067234ec11280f32c72232412841499e7a249c7b040ed9f6e314203fc00500fe050c3b1407fa3fe41ac007839b01da0efc913957d11120d843fb8b2b00fe2d847ad81770aee0ce203fc39b2afa0d8459583510ae601fc5af929d1aaa2d72076c3bd1cfe51da045c069221102162d7964e801f003c3b04023a0220fca007c023000a02140a185b1011615cc92289e701da2d8c6288c490f0a003c60b40ed800a050c0458573248a003c35f85c5073a03b42768c1281db0efc91388870b8a1abc0768b4d182242fc2d484530a2a388a076c6af077e489c44687b520a22d742558b0e811700140a185b113ce05245b1839d0b9a13b460b80ed011626120a4c005028616c44f3814907da1c541df8155029a2d7a0aad1d923f505362e28b61252a2d720a4c3bf244e22243fb85c50e2a052460a8c13169a132c2a885a5051e47ec24b852482930e74633400f800a050c2b98c09001d02160a4839906ae41ac04285cd029a03b61ee902b0fc502161ab83991f5e2dfa007c00f23be0214076414d924e3e9a0a4c00505d6050a011c14917c600140a183bf0e2a17149138889111a1fdc0118be1099615442d287dd17be40f42298bdd098615dc70b4023800a0efc913888d0f6a222c3bc88870b8a050c2d8857317be1abc0a68bdd0986421c59e931501be3024011414d800a050c5ef85a90956114c3b8849d098a144c70b4149829205543ed814c82ab00140a184c30ae659042dc839906ae41ac7d68bfe82970ffc9c987490a09052600281430b62279c0a48005028615cc2d884c50bda163c0498133026a027c692414982962d1c2e28148829717340a6814b0b422f4a0a6d06b1809052e40a8bf682932d1c40a8b44826f04dc5b086f116cd04de379877c820304043208ec71d9e1ca478b41018dd620e47638f110e5e3b42079cfd7111e1fb412940f199ae39a408d8d0e81af035c5e386f31751035e37886f7175d03262068542818743e4285858f08ee17b205fc6af1c7502f61df89a281771c5c26f40538b861acc07484b313321ecc36882b91f421b4c35384a30d5a183c344805b10aa08aa00fc6b10191005e414886910d63cf43ea926d0ead00161dd8004800f24bc10b4005802e001402980bb017e583c05e801f000e13ca05fc9891f31001e05e83ab003e001402980170176583c2cf800702aa1dd433b868301e2035a05dc053000a005c05d960f0b3e007c07940bb817a0eac05d8053000a005c0aa8f070eea20f43418f3d017e53cc06140bd800a014c00b960f0b3e007c05e8c5f0fde31f462a40bd802e001402980bd1f32583c080859f000e007c1f683b120fa035c1d381371e3e20fc3d1912703c104de00f8b5718a1035e5ef8d6f18fa2f8a05ec59f003e02f425b8c44817b014c00280172c1e02f42cf801f01ae155c079c9171885035e2df8017000a001c1f680bf0b3e007c2ed88490fda444c61f8c39188502fe2cf801f0cf22f6a05ec053000a3cd400f801707ce583c57b4053800a001c00f8017017a16fc05f805301ae2d9c1d58c8f16c203cc4a78775094e153424540f38cee1a0c0788b3c81af007c02980bf002e00142cf800707da2cf41d380d716be3c7c41f87a30e7e4f9c0a3949516c1035e00f859f16c6155c7914053817e02f400b80d7057a16fc64783ab0b3e00140038113003e005c15887951e3a051c0a68149267e014c056883d10ea176c2ee96430a9a129ca6f8be081af02fc2b080d70b3e0014089801f026e472206bc59f249e0014003801f002e0fb462a40bf9e6a007c5568f35003e167c24a40bd803e167c05d80bd12062d6a05ec59f003e364469e40bb803e3cd42cf83f515dd001605f8005032a035c2df859d0176007c25d93790bba253c05e8bdc817f00140ca80d71e6a02fc00f909f06a6052c0798af0832b3cd405f80050e7a007c2eb87eb0297427c2ab8352817f00142ce80bb003e3cd42df83ab0296066c46681df213e03cc2ed8775017b20fc33b87a31ea650bc99f8f79028e02b437594aa800b007c00b859f2c063cd42df8005150a2bec25d889b0bba2f9c421909f26921e3c2ab8b67017e31544498bab01be1c4c1fb8f39175d00162df8f35003e02f4002819511363f620cacf352c060ec405e80050b7e167c00f801705624adc2ed8acf1086210425d878f0f9221743cf87770002541c5c74005817a580c1d885bf1e6a167c00b909f000a1a5c2aa87151f56176c9a380ad231500162cf801f000a5804578883f017207ba05ed603017616d42df8f350b3e007c00b85d7000a15842ed82f1107a02f48058a350536065426992e70ba616545d184d114f90a6e00f8715175629f20f7c7a3115a16f20efc80d17b5066e002880d15dd052e2cf801f0a4229e205dc01f002e16fc0a5873d0b3a07bc0ef8a7f03363dec25d80bb17c107be0a5859d0b7e007c2ed883f0f4650bc0f783531e6a28fc95b8be1191e2b3a0f7c14b0b3a16fc2ed883f1ea63de400f8ba303de1cf440689f883df052c00f858714f1052e2df801f0296077c53f889b17c2155484f41df803e15742a78f35213e175c44d8ace833729fc4068c408297167c2df801f002e176c41e883f1e7a1e8c0a580052c06)) (q (ReplayFast.packedGroup 6 0x48622b1c1510a15139e27385628d171a4434548bb81720f02192c4c1064913ae1b484ea915b16ac060882e907f024c49d41eb875620fc0f548a992e63e4a0f5c5cd0b521a041d58e0303d5226e75c889b1da61b2c766489b9d72226c3648eca91371b1c75c48998d5e1ac45cf486d8cde121a025c04b10d7124489f85f890d3107498e408589860212431cdb313a9215e7118ccf035a36c242ace231bfa06dc667484b9b62388c0d78dfc909314248978946908f162c8b64843965a2e6c7b98bb2908324fc75a41a59b6206946c0461b8c36374c30c8dc88c37187430d8e08907f1734abd440ba33a0c8c314840a907b3a9c75d84651a4120e649e8839034a06cc6d54839999206a465a4833884601ac962482f8d02232c907482da30e57f4226482b8d621abc61241f192de07c2414c5ab2a3d16362c68e449027277494847e98b5e5314928477f939200723a1c36101dd19063f492268c031544265874281df0efc07741bd837a15ec3bf450da5260aca241d2cb05650ece2ac886c8743156428642b786ba0e820f1c1430ebd060e9138c6a82a735a42f640fd8796060c7998ed701f2037c3ae962703c6475c2e892cb1eea064c1eb836d2a4e021c1d786bf098a208c07e813502de007434f803f0c8209d449986590d620f0c409835d02a64be4645418383c61d741d986010306589c0c98ed701f20f5c07e801d01be131441191d70d7e0a4c40982b70d620f2c2418289026a4704473815307c643a20a9c69f0c8224cc1ae81531b25120e2f985fb0cca43fc407844881fb3b5c07c8293098a03f43ae85af12ee22c420186d9090643fc22b892d089118061d991d70d7e208c2628ed701be1d740f1936d217615ac2d7801d0c02204e1e188a723ee221c4458f530fa24d0c5fa91e917f5180615b855f0d623a3a0c1c4c51dae03e407e96270306180444b8577258a203e0208134856f2eec5fe82b719190ece76b80f92c4e0ecc0c982928fdf44c488f43b3898a3b5c07e9627026a064c15a41e3904620a48eb88131dae037c40781e307661fbc35785c9259630a46ca91e89053475c3f792cb18690ece8eb882883c720ac0f18813101e589c0bb91ff23ae05441d9482b898616bc8eb87ef217630d2414c7ef259630ba1d9cdff0765078e40783ab0b46204c8f4887f0ef6078c05684c31dae03e4b138193052604d2407c8130eba475c3f792cb18751fbe41488130eba589c0bb91d70fde20a4409880f2c4d20a6409875d0b8a3b5c06f962723ae30b461b83ab0d5e064c4148e8b184d20a68eb875d186e3b5c4bb88ed106d204e8ff91d710264b2c4118ae718424a4c61a48238ba2457240ac5af098642ea409c813102a4b2c8eb91ff15d251143d08f3d297a30ba40ac815102647fc8eb929315c920562e883cf101e07ca409c5d1079e07cc96591d71846307c407c177101b1c547ad882b1f7d1fbe6ff8c3283d71a040f547eb877a3d321d0c5c50e2a15641d047e990563d6a3eacefd110a3c023e4c36916dd1ee637986f117c11ece7aa920c8f2b0d643c2cd7719861df6a6694da8eeb33dc69081b51a591d8ea4688368e7f43042c890b8822b333468481151a891c5e83885948db317c4a4246d391c632d40d88d6a81231b4c04881b7036a328a369ccb91b7206cc6b646b7839643aa359d02713c51ab68918b410d062dea353ca5d0eba161c34284948d0f167c17a92bb0b7919e62a885608c8337ec66681b11afd183e7b983988bf3124425e440b808a102a0f5c3ab241e14ac9ef887500563d1c0fe81e920f607aa2eecdf10e4238ba2b1c857105a158a2edce1f0a32383a2ebc3b526fe0f3c2e885b105ba180c2fd866d0ce61c74aed94ad0b2a218c26f8349139a00541b482388bab0e749e64005800a54720a1c00502850076002801c8b8300149dc45bf800a2ae22dec00515b516de0028a748b3f001457544bd800a12f22cec0051911161e0028a928ac700142b1457f800a2a7a2bcc005170d15860028b1c8abb00146384557800a325a2aac00516c9153e0028a408a9700145f2452d800a312a290c005150514560028af88a17001462c44f3800a3172268c00518c112ee00288fe896f001459044a3800a2c9224ac00514c911de0028c0c88d300145a44409800a30021fbc00515910fd60028bac87e300145d043ed800a2e5a1f3c005166d0f7e0028bcc878300145db43bb800a294a1cdc005177d0e660028a9a86a7001451542f5800a2c5a178c00518a50bae1d3916485730f142e688a3110e1ebc9b181e90e262e7214dcb5902e5030e2d68573141a17e4061428f82ce1c0c28442538ae2142a128c06b00be1122115c57703ad07be22485eb0895066e0cd953903de0652112c0fb13fa221210bcfdd032244420cdc19b03df0ebc3b041df813e049ca8d419baa7254cc117827d079a066c07f94f50569066e04f91472a624214a8d88e50426446430f826e832b09f4aa88faa82eb002c0048175022105562b585cf13d505364b682d28293187c88c40f3816e02e45c940ed8c4a4c0203fc38922c101e60028df7198636940eb81ad0039008e2618c09131e01e42c7818d05e9003e002807f001e050c62e8fc11931003e8ff807f001e0efc0768357004603cc5bf402386ae0e6c1ee93670fc61f947a387a329ba05240a68c810b9a2a947d394af262a) (q (ReplayFast.packedGroup 6 0x89684e8e970d923a7a0f3c81503c507760f184c30b5e01341e49527071a49dc85d88848337078c1e4875d009a47040ee822f06da549c0cd90ed071a46e493b841d044a2214043853304d61314854844683bb01341e481e7075e09f47de8335059e07747ed8dce83cf030c37981e323ae013438981e706b6239482c88751e7a0bda0f3c1e3009a1c4c8eb80c303ce0bde9b18fbf05ed079e37983a5110e22247a9877725021ba49048b9283bb0f2416789b92221030e8e081dd03c6475c061836f155a0d441e4875d16ce0134389836d16560cac19a83e303ce2cf47f28fdb1fba19344b841e78cbe0eac8ea8b611f0a1a0c43d87b30eee129c39c90bd0ab22d8a0eec04d01860dbc0f1875d0e2647040ee9363110e3d4c0f38f8515f5079e02687132382078c3ae80c306da07749b188871ea63cf41d383511f0a11dc10d8bae83bb030c1b781e30eba47040ee827d159e0f7c18a41dd809a030c19a83c913ea0b32061c1e307921d748eb804d0e2647047de83e507160e5c1c688d503ba079c10b850917ce4d8c4438f5325023de49068bdd0dd61ee433b8a2301851426389936310f2142210bd35d042e49da284c713175e197c62a8fd1094e13462bb883f0126128e7b3813283bb47040f18fbd0eba475c026871303ba079e5b38b3d1f0a21d479e8fbf16bd07768e081e31f7a1d74026871303ce2bec0ee8ace83cf47040f183c907ca0e341cb8fbd0eba079c1ef952d08ef1e8443a936f27ce3e1462688b918b50f7e5f382b9289a2f820f3d1c11f7a079c18ad46317c5079e8e081e307920f941c6875d009a1c4ca0c831503ce037c44282d2862b317c341831485f758ec6e341dd92723e12095c12b06ba0d6c1fb412b87ea0d9428a404d8256050cb26804d06de128c1b683df23820f240ee850908ed07761ef84d106a20a2c10582fb03ba155c2ce8fb92abd165e38a8c5e825704ac3ae91d7009a0dbc1b691c1098a1ad45658b39175e518c5e5856b2176173c423936b0b2e55da35ac04d23ae1d7409584c506de0db48e086b503da1c8210dc21b18bd1c9610d8c0a8e431c942b590bb0b9e42f442389dd0d4215041998df111a2379c39084311c791c96392887d0e7e2e3243ed46318be557c605472595f62b7445f87248e7f2d9c5a587150e4b082c71f42918d3e2d9c1488b4a8d6b01341e4836d238214261d790691fca44d47ed905f29d2572a24cc6a102de04dc6cf4405829e054462d412b898a4704026836d06de1ad443e91d11be20f243ae812b22ba15c4618858f080a23448e284990e7e3fec39289331c4110162b885ad29c6476c7138509080e101441d9309069d1cfe6f38de90e42538c6f7473b9d261b1c74a4499898a15c41f1915d0b9e163c39f85ad06da470424c92c50266534c020809f26e6036a24ccf95024e0b1c39d80da825703fc24c812a90fb007426190bd0b560eac8eb887d155a2bdc92988870e8b3d4c3a288ad8cee1cfa43ec01d098642f42d583ab23ae21f44568b15078a3e6c9388874915b1bcc8f3487da17a4c7455b47418b62050a35ac73d0d6a1d7a39dc2830e811ad602684c50a53475c8e0873d0d420dbc0b785ab06da0d44294873b238221f443a887f1e7a1dec45686b516c122b635a8f5f189d21f67cd8f8516c20af45f0473ba3ae2ad457a8ff1132a2c4a294d1d70de247a443a887b1e7a1ddc294801d0b5e21f432f873b0a9a15442f685cf156e3d7c58a487d954e3d7c56245298de205446c542918d5a46da10dc3c5118107b610d90b3007204d2095c23501fe2332026c529025641f41c691dd01be0f341c5834902ee01341d883971f7a07ec8e088e105223dfc0f6429185220bde59882f716850a46357829107ce11a471d868324f23a6a148c6af05222c9c32f86f306b63b34a718ed485231abc3418f85115a21d443e8f3d0f9a3f5c1c18291165e130c2d7883721762cd2470c8970d5e170459c835b1ce1225e6018701178114a6095907d071a477406f83cd07160d240bb804d076247042948b670b823152294d1c1025641f41c6804d1f7a3fa411b81fb0a522cac59e8b5f0d5e197c3418e9522623a6a294d1c1025641f41c691dd01be0f341c5834902ee3ef42948bdf0b8349ec7af4529825641f41c691dd01be0f341c58f8510ea3d1c79e91bc862b3ba4906412b879a470483e838b07620ebc1a38349045e08dc1648bf10b82288c470812b0a52225c471831509a2152c3418deb1b8a55ccb1d431586b20c52471c5152abe16f244bc3df07ea47441fb412b91de2d6444b812a91c3130c2d781331fba3f6c89a86b30e1210e408045c1a3820f3483e838b068e0b241d7822f17e20ec41cb86a30d3e170447188e9226a2382474d07d07160ec41d783cd0b82475c1a486ad0d4605dc85f48e3879a0d1c11788e311cf2394b088bb891cb1a0c3408b9291c7475c1e68347045e238c5cc8829164d238e8eb83cd068e08bc4718b39165e22b459848e39ec2221c4038f53241a233e5dc89e5178117061e6907d07160d1c11783af0762170446748e19cde38e41258e928b8347041e6907d07160d1c16483af045e0ec434f8bf10b82219c737809306ca007246fd63b1b8923561e69228919f0f7c1f684e5078123361e690288b7702dc2dd48cb92220114138431b86e60c6a464c6c71bd91a462b289d3067a) (ReplayFast.packedGroup 6 0x32a489d816b0ea2005409d82a3053a0444aac82c504d5003e00781348427084c0e6d0330fb1003e0658133001e24bc8ef400f826609bc1db82991f46032c3a08143108e212448087510d2642ec14e89b1018a421c3ae811100d211342798167001e0ce400f86bf06a243cc0e644f38d7e051c1a8801d107655641988857003e249c4318b5285331d041db87511f46050c2f18135018a26c427a874c84df1d041db826f09fa48d44d8813484df1d041db8135019e26c489d84f70e061be4137907503a509be2a5837b0a5a1134137825705320ad403584f285333f2c171832f053109be1db826f25ae01b419382188a971d740a142998a5a09bc14c95588a5b0edc132864f0d1a5002279c0cf0a15047608e8e6888cf339411f8e58834f069c0d781ab195d0e662338ea4870337ac6f686c71bc90bc63658de4823b1b2473840538b6250ea000c05300021d941e1943b04160e62029d43b05e2152c05b800106fa1d9425983c507861abc2aa8a07259613cc2ac8715106e3f44443888b0cbe1e8c3c783f503b604940d88768800350ec08e82f10b9212cc7eb86af11161f443bc885d000203a41c08fa100a641e2000d43b0eca0bc47eb888b10ba1e3c44487770f8e1e7c25987250aaa4b2c27985590002082c1fa411da876068c08e8a072876536429686b105e212cc7eb80e924ce24c48f888870cee02b422887a32aaa0564a17411da8761d9408e83af1fa6221c7eb82f0823b50ec2a5937b0f4e1e3c3d08f3d016e1cd41fa8073259a0474a4e82f08e6b50ec2a5937b0f423cf43b282f10b921d643ab86a30e2607ea392d43b1eda0bc2390c14f02a22f82380c71505651ba68fa814f23951b4647982a88d6b20f468c84631a35183e2e287150ab249f22dbce4327cd16766f286c91bd9161e1d1814f002f0d742ac87150b8a005a2bfc4911c2515a605c95048ac754c4aa145618e2a048a2abc5cd078a3d1c79e94af0eae494c0bb8713112a048a2a7c68509721b42299d0d1262d14a655e91f91471148605c80b717e9142e41c801c82b3142c28a81590ac1142e0a785628a1332b46518ca7108a32ca251c5c50e2a0d8c077449987060a5224ac45d0cde22da1ddd1d703c50e661fa8a0727e20d4e1d789aa844b128c09a41e78eca126428485b7238214841cc82b30a9e1d7ca8083bb0cbe079c1a9814f044a1254aaf91bf1b11079e29095010776197c1ad875f06de46ec3d094dd0afe134c2b481e704fa1dbc731909b0b52161a0f3c3bb03ce14821ccc54f078e07fc2bf875f2a02494c38a9463076216d41dd8889111a47ec1a9835b0cbe1ddc3da80df06de1ce439a94af0a321bac0bb83990ea1079e0f38494873314441cc82d90d5e210497e8eb08a131264307854e893312643b244d1875a227a24cc3cb09322e2c1a94499a38214841ae847707323efc444877725960acc2ac87390cbe082c1dd44778e2a120a1efc4c509a10ea62d5882e85ef02a41ca429199821df46ba425b86da0dbc08992cb06aa1c546f88337066a030c6e590f32b962ef482f42258eba068c1d8865f04b608943a882910b6a05bc8a8850a844b1a4c32f825b05ee1d740a18693044a153c33b8de9075244cc98486050b6d0bde32f8073198237a46f7844321e651f2148c3b103461d442da889c84b71d740a183b10e92068c095825b1d32532c0398391198237a46ef904721ea3b7c154425b8776197ca65827d0b6e1ac412d422582860edca9383bb078e0f94290835d25960d5438a88c11be20f0c1958a810b6d085e0a780b71aea447467e420bac7a549a0f6c36d26b902ae14192d501560b347ed8fdd1e8907764d082d8833738b40cacea10d8e3a22094c43b0201030e2fa9636817f452c71b404d84f2435a011c0c303c60f243ae91d7009a1c4c8e0819b0252130c0ee8023066a0cac18a80df07be18140f6819523f62ce405f8b82832b47ec5a54023825207740f184c31446066c061875d23ae013438991c11f7a225c7df88871112207c3bb819516962e6432f835b179e1ce437b854d180e42f4011872515b90656380820b032a2b2a105c4c30b5e2ddc9488c09179622445e341298792078c09483e5071a0e2c7de819b01861d748eb804d0e26065400e821704162ce44738b9926c6221c40388ce841747041e481e30eba030c0cd81291f7a013438991d7032a00741f2838b071a085c32f835b03ce2d2c5fd85cd078a4d8c2d488871112222c3bb877910ba1ce42a688970d5e114c25588a70ee2127436680df09921034289881d059a173c84541e7841637e20cac35d1bbd04a60cd80c303c61d748eb804d0e260db41b7801d02522ce45dc83a3029e16a40f3412983360dbc00e804d066a0db406183c903c61d7438991c10746053c094936303ce221c8fd94090b521e8c06f869f17f6076c5f88dc28253197c1b681e30eba475c8e081290d3e0a4435691b51d2504a61b7804d066a0db40f183c90eba475c8e083af1fca224c0ca8885226a04a485e849883cf4d8ca6a88868337030c37981e30eba01348e0819b098607740f3833506560f7c302847705ee191c13c86d9044911de0f180c30de6066c0f384c3217a14a21efc3c90c9a3f6c7ee83e312e10c561668fe705a1079e1e481e307ca0e347de81dd09861d7402681e7110a0b3c11b82f7a1ae1c742fa89ad0cca)))) (q (q (ReplayFast.packedGroup 6 0x1d822aac093039e071c29a81cb0aaa0d441ce85751ed6214c54b4575839e071c29a8537039607122b3c5a71ff915562d692d90a6f173c21a84250a6d152e046808103963cfc4a481c7039e16c41db92911ace14f621585468a6f211c2a1453586de1d92296c5db1b5901b62a8806c823b047473645098ada204a283c5d72875140626187e889fb0efc30044f78b9e1a4218dc3ad063513d608c85f889e70efc32044f183464622147c5b5051d05d62da817489bb049c5e240ed8c9603b2029c0530dc503f607e81e28963014caed415b8756056a24dc3b70acd11f62d5881a88e317144d740038012000a22ec4c10ae910862b8884729250e3e00a90f0864b1e6468b43239aa6353c69b43038fb203e40b642b59cd239bc3658e6c854709f41d783c907290a86885859484eb112c22684bf2275095e12b8c571651095e07280e7173d089632f890c80db126c27886f10b460df44109220808f0b9438c9057255e11644fe4011802209d420f8425008e04cc0f340478c62011c036841f0cae057c80a4197a13a0a8c39d415fa12642ea008d2eb045e00448ce827525d6095c02386570c62065c0af822508e2440429a82a10ba645642ca8a6304450a860088225021a4e5c97583252339089631892eb04ea00448ce819702be107c210865721fe195c112894b2486121c2a284571eb10896036809f266e04420afc5af08fa057a0cbc657044a065c87f4225808e00448ce8275083e4bac32b806d004a027c112911721fe14dc29e847a844b16bc0afc32503cd004613a8047083e109415a832309f2057c1c7801082bf0c8c27c82b5008e0ffc13a841f08424bac12b8631084a1eec22e82c9058a0afc18182230542057c112801c854301b401291df014e079c14e8594844b04ec15082251135117603682b5064613e413a841f084210941c7810b0222421c0f1438f813e029c2ca829d026a079a191d2eb04ae109421083ff034d0ad61ff842125d6095c2128501034d09d620f842504ea4e7a157ccdd19c21b2467242758226011c32b806d0c6209d404f8025055e4e9415a84730eda405215ac4db09ba022c4e242af82264212151d09d0d921b2c74d429d8cae01b42e7901484eb109420f94be83a70d8c35541cd97622cb42e58bb2801f050c262800e837f017c43881a0834f0764654801c812302440d386d2834b074c285404f834a333a007c00f0126050c00783b7009e152c0df827504fa1dbc5618749039a476c21d884c839b073402742758286013c2b881430d7e06fc2a5804f217a003c3a09087108e0a6421d86210cca4c24323850723b646cc35b834a813b1afc14c404f82861d741db809d037e013c13e8ac30e820a6431086652612191c7f4404f813a050c14e87410bda173c8438275003a003c0378ded00f2013a0dfc095001d027600780950286003c13a8fdb01a20a743a085ed0b9e44d40df94bb013906fe0a18275003a1d0484385ed0b9e06fa14ec143001e0edc2b5809508860a6444286bf1be209f45618de90e4e377a14cc59d1bd10a0615a8d4a84eb003c0a19245087212c2109c0a7026106fe0a18741108e141c0df41c593de37820dfc0cb27e22f0ca318b328197157c376404f803e249c5a995e30f621e7c2ac8363037d003e0a18741001e013c10980cb22dd02460488ceb035206b465540cb801e013c3a0844f0c42236406582130a5a05d637c93868197003c02781c503ae09d41098741089e18841db81750502180c2fd8a0f258a032c8cf4281889e0a0479785048503135432741758e8252b4381821124361a3428286e702e9089665b8219836e06ac6da41c5809e09d410c81c5044909d610990bd028508660a18741009e421c0078d1f00d6111a109c00f009e113c13a8213239a04ca109c04f02861d042e7800f089e188413a864908324a4433284b10426250479f82e30c060a040b7852d2439084e02781430e82003c22786210cca421c1db82b5043204bc10982e50e923cea13ac00f088e013e027813284df195c833404f809e03fc72941cd8ae2050a027c1430ae2013a03ccb5302f6249a027c00f0962050c3a083b700f203e402781cd04de1d4434685e308ba04d42ca829d2ab21b9c85d84de84df1d040078079009e0734088806908921884988932d028609bc38686dd0dc20d3a137c4490ad63f8c4e6404f809e07360628134809f01e407c87d9265a04449888069009e003c224814304de15dc37d81430e82188400784b102da13ac332856b0bf6137c0e6426f82861d0400784490c4212c438691910dbe073622e85e30b29013e3a0800f089218841c784b102860edc145875d0ea2178c09a874d054607342bb813d0646013a0e6c26b21e60d2a027c3310aee00741bd823b0ad60734284861b1be235cc0278d70839b4c744ae40f9803600540884079828603e409a80cb07ad003e007829909fa01e2007c54b001e04ca0bac64f04e9003e0078079826a1d041db80cf1361003e0a18741210e003c03c94ad0e061a340ba81cd24364ce4170864e839b01e4a56800f0e060edc09a80c526360a74aeb959512fd01e60a1800f09e61d0484383b704de534c0e68135019e007485e8ca923120abc03c41cd81960732137c143001e13cc3a09087076e09bc065821289e7236c09a426f82861d04843800f076e04d406280cf003a) (ReplayFast.packedGroup 6 0x4c423581350fb203e40099117050202548e09222852f03a400e827b0d5e3d844438f530206589c011829715ba22b490642978986033c098846b014e123213dc0e90206589c00e86af04f61d742c08297142e28b47b08fc70b560eac4438745144d0a5e07481032c4e00743ae8581075e1abc68584b31eda2aec41b888711163d4c3bc91e9241a071c33b82971fa603aa14bc4a108a2430213dca1b1eda2aa20cccadd0a962b5a081c10301d312dc07482f48207007408181990eba160407e84c3004609ea0ccc29700461d740cc42978eba16020ccc58115b22c8c57480fd0b560a5c55b4103820605dc00e91c10eba2bcc58c81991f8642e42e88ab283f7130c4d3813283332c646ff8b128207007407484bf02061afc0fd819901fa09ee06789a7026106661d783c7003a12fc2d7827b0ba23b5c843819303324f1485c9481129226e438b427b8d5e05dc4d380eb0b82358c2598a1683f7040c00e80e90eba0f1c0fd89a70d7e12fc0bb82d90b22178c1c28353091a09ea1c2c4bf0fea04cc0988385219a10ec0cb43858db211fc3f742d982060074074875d078e07ec4d386bf097e16bc0bb85ed217209ec09981310a76110c0a0819708ea165213dc6af01d63f5432741fb897e16bc07e85d1210e42e49e293d5090e26b438b410381d21abc00e8177131207ec07e85d12172193c2598ed70206007425f83c90eba0f5c13d95071e7208bc1c6875484f73a147ed808b226a3fac4a2903a83f7262407481770f32008c4ed83530046007425f875d03f612141ff86910c9d07ee1e482d9004626b4b2486d9125a409c38e860d05a207ec3c940e983c603a43af87150762079c2598fd10cbe541c1fb40e983c6079c34381e303ce167c07484b30976170c00e845f05161d7c39e8fa30dd6501c33e945307863b6c486871511120e1413d85850cba196c36d87df0d111a46406868d9eda071a327c80d144d16ce36e95528ad3146470b44a9879209f41d790990c0a52ccab68fab054a4e2c3c34215895228b2096c2dd1c5608bc09694b7011e3f8c10a4515871243ba1fac3f70a2a00742de8b792abd0f062d9898087370f041cd83f50ad22472320d51307b518c621f94c68c431b442424569a3a615a230dc5ad1f6a09c2300c6011ac10c76607831d0a36145c6dd42ed85da366a300cd5f0a3234e2204cf6d081117ee089810d297d17e6086956e8bb749fc98e45d7850609f406945d38dca1c722e5ccd11995148e6918d310e6234d2248ccb50a463312208c055092212f420845a7812e0b5a12ec25d26111676086810b00ca589a25ec7f90979156e2ad859b873a517a2bcc5570fc5156e3f18f3d297a2fca2aacdfd199e06ac6d8454b970a489a29ec39d12a1097e6618df7035a369212ec25d04be11321a9c7992bc224aa18fd15f219a4c6c80342258dfa0c7c09e93bc838f071c5b68353168a420c1124353838e2db42bc83530aa90e7e1b493c0844b089429e4353873e4de451e42258b3a2e24599865f044a2ad41b291d116c20d9c2ad4225966608945a2865f073e28f42bc875d17121a0c3d984b316f90896599865f073e28f42bc875d06a62d541e1822516f90d4e94181370d420d4c74b439f8b362e241cf8b450d06071c5b6854b00462d5435881370d423a7c8478e9c8b3b1d742bc439f801e0e7c5b6802316aa167459986b10a9604dc350865f1d2e356c74f459d801e0e7c8418b6c8b3715e43ae853c8aab1d745c4454ba38214f65b681c7873a071a1cfcb89073e071a29ac2e50d1514967618412891b12fc829447183ce173c15987150ba228dc1e28a890b721abc91388890fee11c454585350996154429285370b4a1232238c1e70ae2079c23885910b12163c25f814b0ec114de2e7853688e3079c5448a8708a6174451b83c50b9e0acc2dc87150b521abc255922708e2221c4458a8b0ee21de424e85130ae214de2f287d48a6b2a2c0f385350aee288229ac1e70b9e0acc38a85d1146e16e40bd89931f150bce2a3842b0a110b5e1b780a4839f10ac212917080ff0e44a7c807e838f3cb45be40a58a6a47fc0528535039e071c0e582f30b3a024c0aa87610a6e14440d1854b05ad0dae5968fe116d50c8e05c8b6885af14a406c8554814b024c05280a98ac237c2052c53523fe073c2cd80a906620dac19a80930b3a14d40e381cf039610d4a6988471f9623d444282d7021a029416740a986d6073c0e3859d0126048c2968535039611142f285e9110a02a47008e15064614f428c94128a7b36c43628dae864738443628e1285af4eac16b40a986620dac19a8093024602342ce80c3044202a493f906d05a20b5e29e8d3e8153024c2ce81c7039e072c7e588f50b2a029c05482d70a7a0c8a2cec535038e073c04984310882211c505812312ca030c879455599ea341468384e71a0114f6a13905f04ae291a179c2f3012614f42aa812285e7072c0e7808d012614f41798123038e3db438a8df10b36030c8798b0b0a59166e21584250862246a179c1230aaa0f14525812306a20dac53c87150cbe489c6f8888901861ddc11090f3241237441798d7c8aab0d44976453d8a6a071c0e783510aaa0554037853d094a129c21585470e26249405c895926c514f62e783dd0fc63cf49b59363108e1c4c29e4575954a292a2aac0930a6a05542aa859b0a96)) (q (ReplayFast.packedGroup 6 0xe6e808844885eb19146c242a5878e3cdc92d41438c7a123c02d822a800300040a1875e8537130409a80cf22e90a4630494f7282d085e09981350333027ca61410f9c9a08fc66c40e58076203a043c087101d00c682a89050549000600080e505ea00c47b685be81cb502c3b24001a876000401887650346044c3af81990762549c1f38073052100161748113097500063b2943b03ca068c08980050ebe06641d8952700020a4407280730cee426c1cd40e5833250ec0d181131aea0a440b780730ede09f41f84001a87600040d18113042e0a6a002c1e502260ac407286bf000a043a1d2c8850d9d0e460e1863085e715646d5427384d609cc021929e84bf2cac59c83a50de6005a10cc06f0432097a15bc96506a90a6e204846884f742649908892845712f420940a7814e027c80740d18c5203420fbc00f151631a4346822b03ee3192115c22b1602230c7d1869704f60a6c35f943d15010a6e2ae800f151631a425988c3097e387213dc16f096a464496386b91b0107de0078a8b04562c042ae85d118d2172446188fb0b5230841e8827b188247d41d187a11dce3cf406f883703ee0674637427b98d2003c54588fb184209f41db937e845747fc2ae41eb89b6282a0f3c75f03ce1d842b7819104560bcc04b940f21d9079e1b787608313432c29a41818aea28ba07ad42d234a0e443b0867507a902ce0ab80b301ea060451d40f583ce589c0bb92cb056647040c48a7d056e0072059c3ab250221d48058f3d0b52114c7af84ab0d5e17241d48fbf0c7e47dc9018803093a02cc28e805501ea1ff420a4181878a07aa0abc29b14f6120c23c8a390b9a0e7414d8a7b02ae0d8452683ef09da29b20abc47914720a6c53d85cd073a0ef41e988b503ce03bcabe92ef04f61c4c15987e30fca3d1c79e85570f462a442d293e70dae57ac00e8157013622940c08a6c85370a6c54383b30fb62a421d9c1e708f228e414d825b150d0a6e14d801d23a20ecc54a429b88f228e40f3829b05663f0c3ae8a948537079c14d83f515210a6e0f3875d152a0e941b791eb10f6208443a8f3d078e1384174847914722244159856d03224c7c0eb9363006e1c4c14d4479a5960acc24b8a7b09c600740f38479150e589c0bb875d056e2a5224bc47909074704543447983ce11e48ff801c88f34a4c241420b84160acc07b8a5b08f2286c1ce849714c2138c51885cd0fb6296427e84ed14ad13f62718a310b9a0fbc4528a450e261d0a271d1ff03cd125e10582b301ee296c23c8a1b092e321c52c95290fc63cf42fb449781ee1d8223cc0f714b60d8c2938a5e87db0e747d3425b8af254a207bc0f70766299a07bc20b0566096c9658a3101ee079c53092cb14620f142e685a307da21d479e87570e260f1c52c91d1143615b40c8836f16b229421f6cff107d9096e10582b304b64b2c51843f5a17a15940c8836f2c3610ac0eb425b8572079a105c20b14b6096c1f6d1c114b1082e1f6820b14610fb6930888d0f6a221c3d183f514ce4c641df87150b8a0fb44508a150b5607a40ad91fa87eb0fb452c85c524c2221c44687b5041628c4af18a1b1ede298426584fd0b4a50c43b8849714bd082e0f391ff04150fb6642825b83ce096c50d83b314ce3f0c8ff8a3087671d740f3425b83ce096c1f6835d07650fb60f386f304b71d74533420ba526286a0f1c0b9016e2fca0acca950182299a095c05b0a4900c63b283cf171604ac0f1876503ce00c43af83b10b6a1d443758159000206641d192cb002e0d520acc1590ec904ae3b2875f0762496c10581e303ce152ca1d8765006204ac1fa80b707da138c039825b03321e121fad43b03ce1d7c2da83b10e9219dc67e947f01b211fc23a911d08f21bfc46c83f5201a1534000819906aa0e8c0ed87a10f4e1e9479e87cd0f3e25f41f68f27244d152e10581e328761d940f3828b2c12138c0cc909b0a9633f42b18d748a971d940f181e7033250ec09588bb00e6096c3c244e3803a426c2de420b84161d9225dc1a30516085a1bfc5c5077e3cac92e40318eca0f3c5c5803082b34b2c0744031a87605bc0ac92cb0062138c33c837e896f1a9c34f8e2c85b313ec8c942a185b20a82244c0a7013e1222250c3c525f1124e2ad8be888d715dc8e6844687ef124c2478d4085ef0bdc63f868518050f5e2d28c6487331c8c1bd43858d5e1d8a03bcf131da639246778ef700ee3c6217bc6830d022fca16cc2f70b290a0641e83990d6909ee7a583dc8287050c0f34199829e0002081c16f1b3903a6074801d0b5e040cb138199156609ec56a875d16320eac2d582d9144a130c01180cf115611ac140951e85b3504414bc2bd15c909ee0cc8215052e2c647c285ab10fe1dec9558023144908564558ff2833303a40cc827b0206589c10a868307561abc16c84b31f910b664148a16842b03a413d81032c4e1d7410a427b83321abc13d8f61110e222c7a987d1268a0a5c0118f8515d90a5e3ae80e884f703a40cc81032c4e09ec3ae8aba84f73e1443a80231e7a47dc555419981d2040cb13801d0b5e09ec261819915521d7401180cf157638942358fd711da445a0ccc0e9003a09ec35784c30206589c2d78f61110e3d4c0cc8ad90eba008c0678b2308d64834140c677222d0666074875d01d2007413d83c50986040cb1385af052e06641d78023019e) (q (ReplayFast.packedGroup 6 0x15b42ba823c85df10d41c885a7011a015c206856d0aea07ac36781d50a2e23d42c9828312f632ea11ec68d0479015e04b805685db0a2c34f80d91c65089e2b682d703aa2a3ca0740578ada15d402b87230d1a089c218823d8322150a113c2270ada111404685750a4e130c068839105ae08f40ea853f05da040431791810e1e46b47ae8f8085db1afc0cb423d8ada089c18c82d71099089e2b6808d0aea149c26180d107220b5c04985b1263e079c0a995e50dfe08f435082271d6d08f68a18317151d089e2c686b102e61a8483693a110e611940ab41f985de0bb202bc42b0882015c70781a30a2215b416b8723038607e43988e0c83f33a8c7558ead09ce363202bc56d088210ac16b81d500ae0c640fc8eab0e4e3ab20fcc71903f23baa02bc7230ada015c215854707220b5c113823d1d561cac75990dd1d5e3f6c3628eb089b315b421581eb11ea151c16b81d50aea17dc2208391281e0a0c87182870c661d3c34f95e50ec10a1e18b913c847b15b421585470e460e443988fdb0b15089e21584411cf5015e2b6842b03d623d436784d90a8e1c8c220839105ae1c941438ed91dd63ab46de861d0066015c730940f067e0a0c88281f98e5e3bd202bc23d00ae07e48c282270c7a0ac435f8ef283f31f0481881f9231a0ba43868ef4850f1cd4143458b9dde1cb43628ef121ba3bb2143c56d085607ac47a86cf09b2164c2c585470aea1c8c1c882d70e36182c14386130e324374882870d01ea0f3435f46138c263a8c7558db71cbe00cc12086390e561f047599031234e1c3239ac56d085607ac47a86cf09b2151c391839105ae503c19f8283220a1c643938eaa8e331cc438c47258ada10ac22082d71c810e462ba856d0b5e134c1c886b68e471c8c21a85ae8e471c8c39247278e563aca392c42505ae37ca391c43b084a383c39885750ada109421d8eeb0bee361c38cc72d1de11c5e1db863a8e173be436486c71e151bfe06980d901461ac237cc56d0dc112f625e8de108c637aa373ce57047e338a372c819231d1b8e2598b6a8db729147db8a4e831f4b840c746d389823e922dec5bd02ae12cc63145bd897212ac544402b80561eda291c6272011142626986b683970efc5089269153903462b685bd098613040e586e50b5e034436d861f1dca23620e5c5bd0b5e034436d856d089e072c0e1850921ba1b4a232c52308ca3b8c77087311d511b4e2b6884c81a316f426084c30da61b94068856d0b5e1b4c2d390dd084d034636985a70ada07542de84c10b5e034426186e50dc61112372cdf5012e44c2371c53f02011b4e36985bd0ada1304261869f0c5216bc9cb919d0dc20ebc73c46e18aea054a369c56d03b216f426084c3089e37d436946db808a40d2369d13106f21292053c687013e04ca000c0a7000107ae0f5800084b7096c000446b88d6000229bc5370001073e0e780008da3586c000431f863e0002367ca0b0001123624680008d6f435400041fb83f600022cec59d0001186e30d8000853b0a7400044218842000213ac275000105560aa8000837f06fc00045578aae000235ad00700011ac686680008d5720c400046939196000227bc4f700010f7e1ef80008a13142400041f183e20002280c5010001057e0af80008d2348dc000468d908e00022c6c58d00011a26411800082a7054c0004687907e000233ec98f000107be0f7800084a7094c00042b98572000233cd2510001021604280008ceb266c000465d8f1a0002327c7890001129625280008c7f228c000463b928e0002306c895000117de4f580008bdb430400045eba17600022f4cd0d0001179e8ed80008bcb274c00045e3a09e00022e8c911000109c613880008b9f589c00045c1ac6a00022dfced7000116f694880008b6b3af400045b1a3fe00022d7d0bd000116b685c80008b47424c000459fa15e00022c2d087000115e638580008aef403c00045758b9e00022b9c5e3000115962b280008ae315cc000456f8ae200022b6c56d000115ae2b580008abb16b4000454d8aee00022a5c5d1000114d63ae8000898b131400044bf897e0002293c5ed000114962f580008a2f17a400044fd8bce0002271c5e50001130e2d88000898316bc0004409ac8e003c6fa43019bc637c428b8de6842b1024000801d0986085414c92fd1be20c0483182151bd112ee217808b02651026000801d098608541bfcdeb05e237a2115c71506fd0856000801d098616bc1158645042a033c35c902710d90856000840901be08ac3518215077600747a1869502aa03a2204c22b003a000426181330876104a115c001042a00740aa8a1d002a4b0c000801d02aa03a410a83bb0976102406786950986117c08984c10d521abc6f28de304562bfc58a8055073a1faa260ce1d1c46384c85f8f430a32104225dc00109820074261845f1bda12ec6f244db95b22b5c0ff8ace8983000400e84c3086e104a25ec1131b8a378466089e11ba912ee0898443085a33046f18051092f123c31d822a89070004261813502661134928844f00d2173c23f9109032d11e666d8cd508d3016c321822c882b00042d7864521be178435e4413800216bc32286b2881300042618135088610ec28043f59d2200021f8c367147d0f9e1af8a8887ab37dc6d285191be50ece0319108839b073452543b180661ef21d4c91f0001) (ReplayFast.packedGroup 6 0xc04982d7012e01b40b1867d088201dc03f84ab0a660d6c920407f875e01fc1f2407780da058c0b3800305ae14d468e804d084d01b6001809700ee01b400182d70a6a47043508d1d21e64c24152406d82ce000c04982d706aa14d4b0480fb0a420eac0368e29028e05dc309407782ce000c16b80c3012e14d404983c724b647045ac83af0d4205cc8ad869f0c66001c2208dcd03f214cc688404582ce000c16b803b08760114293867d0b46579c0618100808b10d4001c00302ce0dbc0eb804509c6113420e901105490116132836f03b2470402281d7027205cc28184f90aba0634012925b075e42a41ef93b70b620f1c369867d214a43ec06c902f083e02ac35f85f90d4e01da132c0030896059c808836f21da1074152423d8c06551a0f3c279020104562fa94a08007000c29a868d098a059c2c081152639000e0b381e7022a0f1c2d8836f276e2d641ef81d903ae063492d91c1054a0ebc076800301b21a7c003823d0a2e138c2ca82650bf240bc139c0ab0929099634f80d901ee12dc276872905d908f69cf8fc501ed000e25f83a9000605ca08ac64702ce0dbc92d81d903ae0ebc1a1823d0186199203bc11500ed08f68e0827283cf19240b381e725ee075a0f3c42902ce20cc211842906f214d413285e70b1a192489886b106ea059c18295812029045608a84c682cf059c29a81e7032208f216bc37905ad085e35088731d2d059e1b7856d0322075a0b1c571042e0dd40b183ad02ce0ddc4ef9609042d0c160d285a703a90a066fa89910d3d088e6f387311bd1085e7b78760833312fc210415995fe518c5b5412f9b4a0f5428d8431084a246c6f840fb82b202dc0ac80b917f5024622185f680f7003c8708091226a01ec1b4802680f7130c26285eb00f5021e2bd89b680f7131400790e1012244d4322812f0d721afc338808700f64b12043c0fb098a021a07dc00f098a46e407d95a8825f14d41348093207e12c41bd4091898613142f58645001e438429a80910962014c381903f0cde0254097826b033202542628153026a0a747ab4199876a003c26184c50ae604d40998f1b033104be1da84b1001e1314182821681230f7c00e800f21c2130c26280270b0a04bc3a3862501da46d41118273012104be00790e1004e0f7c00e8281025e05bc6544281812a44d2097c00f21c21914013812f034e10ec04a94e4825f003c87083df003a0d7c262853509e238cc24982810c4610ec43b812f224a09aa278c03d1f66036a1afc53509e20254869826a86b30d641af8de71886154c62046cb8ade4e5a362c0db2bda40e22d5c56b2021035e06b88c71b150bfe17f816e82b716ac1d585c70e2a0f147e18fc724a647ec443888d0f46103c3da815b03d119061df839d0c811a0651b9319147913b615484ec8b3316646f8463fa63a0d522e6c6c5124113b6746820a895703cc98541cb81b200f405380da822f16ac2d48c7e81df130c2f5400781de12e408b8007003a072c29a85bd095629f41df836325262afc2d482b3152e1b5c381814704e112ae1df902281df045c003801d039612ac5b985350b7a0d8c9498123139231e4261854b09a616541ce83bf25ce30ac4ff87130cd603bca56857b12d2311a255c117000e072c253801d0a6a518c2528354822f12ac2598156800f129c0e5854d0a6a16f42618585073a18fc2e6800702ae3d247a787e30fca045c2ab87a3245631e2003c5cd073a13b425c8a29115229bc52f80071fbd18fe51d84b916e5072e31f84ab0d96072a31fc63f0b7a055c2598c7f094e1a042a585cf079615e40bb8c79075647aca268875003a209495e8f5b0b011a060ab84b318fe2dcc9bc8bf328220af4612463f82ae12cc63f83bf2b8a1f8c3f28f3d1ea6055c2598c7f241a3de436387590b8a160431f86f118f1072e2de84ab09722a7434081ca8d9712e40598a9c8ad315a470546c589aa1b74355461799ba093474045ff8996054448585a52ca916662ff8da289cf05440e340438272010c01244a18a964cd21f3c3e7149d07e60fc8ebe83e70f3c27381f287f710143418720844b52dc11243178aba058467842b5940a1662132d4e3207e0dd418b421ba26214d46fa420d8ade15cc27e856b28350426204866480cf019c084407582a22a82013c4c50a9a15bc2b58deb004e025422180750a6a0dec3eb82b480eb131435080751d2e1b2c7434075842a035c03a8359041a03f409b83590cbe1bdc37984a1192901d606b807504290836262837b056901d632f83650ec203f409b821b0942261a013c54d0ade05bc013854d00ea0dec0d8c7d71bbd01d603a84c5026a04cc04f854d042a03f48958023265901d60138deb098a0e0489a8074804f009c6604075898a33743658ce0804f15342b7816f004e153410a84c51aea06c46ef826506fd009e11d8deb1b8a185c01384c5026615ac08983810116378c02880750f064014818820d0d0a0fec1bf84371bc118f611f8dc48c7302cc52146138a9a0752305c3cd0629162e4e6837a8a87134c09e453f8ec252b41bd42e585ca081a297c4c120323e5409c802481231e640484511877e4be20e4c1c90b2a14bc0a0850b837e25bc29d44e7879e064c4de4213933e084c95444658b8a501c9b1925d169d0e264e7850a80ff0e2403f43179eee5642177c5750ce908f61778057081a))))) (q (q (q (ReplayFast.packedGroup 6 0x16b46268c5501ee23ec1518c1a8243047c2ae800315f6317c2cb946316ce152c2e78df1009a0cdc2bc8121087a191c71384d50e3904862b7884c823f000c0b78afb080a35d2080c5351c7a04047e68872820308ec26295cb01f644d41c040fb898a086c89892350db103ce0b780d6800b000c00e81130a6a03ec5d28073000a0d9432f800319ae39b4718874701e503ee29a8003003a053c07d91d1177103ee29a8003003a044c03980050f2900c61b68bb923a247045d2400580e633043b0823b0062044c0d190b7000a5164ab685cf033a0cdc31f4005800a4e82018c23b0ec20f8407d83af0476068c0898101006224142e780f30666417a080c1a30476047c163823b022610ac21f8101051a0ccc19a82b6823f044c71893a08203110482f40fb8346044cab5803900ba018444980fb0e8e53dc1108d5d2a9903ee4ba942b2742110435f954c81e70ebc45e40c18abe3412002c4c502ae000c00e85250a2e138c29a800501e6030407d9379230503ee06c80fb1f22320a060c003003a131401b816f2976519406e813d0a1e006c2ca837322e64114415884a800b14d426281570a4a000c00e80d9000a332464d855f0a4203ec08f80c123a2069c299831109a1001629a84c502ae1a7c6f58003003a01cc47382f71eda1ab41e5853500060074799893323a200145fd40f3886a14d426281570aba040406080fb03c6094c96c86af0dd616048f688368183131406c80c101ee149429a81010006007407d91d10a6603cc0a3852b285e4efc3d086eb1e7a047c22082f71f3e3efa08fc4c51992172c2ac84330ba20d52079c003003a01bc03980f322e60dcc41586bf10a9040626280d919f903de001801d098a036406080b90a6a1a7c2928d051a1203dc0808cf5029e06d4499836719fd040626280d901721a7c68484a7028e50d43d087a71e8e1e3c08f80df0b7e1ab4a3382f681ef02e434f84c501b234242928d050006007403981b711ce0db467f40c1898a1a9c0ab820b018214d434f8d08817b131405e80f702ae29842728535154103de05e80f717ea4de429a8c8281ef536407b8535180d03de2d484a70d0a4dbc2ec88510f4e09dc06f885d0b7e153c0e38a050d46477205ec0bd18ca2fb44048c68817b03dc1ce80bd07ba1f943d1933d1e5a31e205ec39d01ee148405e84a70f4e1e8c3c787e5024256c41ed80df038e0ee42da40bd86a24cf45fa8363003a16c40e39411017a309a07bc4c502ae29845148a8a81eb368c0d68de6814f3d247cb922a814b153405282230b4e377a052c08d0006029409180a708823792053c2ef011a001a052c4411bca10ec220809708620234003854d0b1a1ac430f90f30601015e2a680030476113c0528445081a015c48d84268127070c040408d80061d842a68093098a1a1c0469115014e003c24180da811b153404984c5014e1a340998687000602342ae845d0ec2003c692408d8a9a024c26280a702660f7c3438003011a273c01e80f5062605741858069088e284c9cb92fb0ec103d6343812901ee1314049813301ea0402094c54d098a000c2a581528203153404689cf098a024c343803d02e604ecac08133014e163408081cb0d620444311854d06720f349848dc0820303dc2a684c5012602344e78687007a04cc06791cd142503de26280030949023626280030df2023207ad39708d5023604984c5026601940538185004a039423540818006024c2a68081012e169c04682ef097e048c3b080f501ee109c218896481ef405c44280c321e6213429687490e62504a07ac12f1bed023604980030a9a169c0ea809701ee0404426913b025204e407a80030126153404b808d01ee04042d381d5109a0c6421381630006439415441638dba0b6489d800301aa028c3b0871d0986194c2ca84e3088903d600180930a9a025c04680f70202169c0ea884d2276109c02b8391081a0a1c86486cf03d6164c0b98307044e1c6c07a413981b212ac67e40f59aca1afc07a4129812e15342d381d5109a0c6421386dd00061824a07865506760cfc094857507220a1c0a984d912e104a62a685a7084e025c0ea884d0632182432a80930006048c094842b07aa14b41258da08253153488f4101888210c43468da90d9e15a409140f78126001a055c4b901723c84a1a407f89be1b4a001c54d000501de2608526808b470c8e28df500ed000e0b38003012614d41aa80450b62496c8e083af01ee025c036d15b00da557c53e8a850d06197c1c2406d945e29547e18a48808b011433a960900060b5c27180930a9601b408693a12bc20f1c92d838b00fe025c1a2407f80060b5c0b3804500da470429a807f009a138c049854b021a4e8401a84c10b2212041a180ab0c8e429c7fb82571ab102ae00182d702ce01fc1a1804500da470429a804d09c6024c2a5810d274200d4260859109021c74a108115109901fe00182d700da470429a82a500fe025cb0b407f8c96079a03bc71d020101b60b383c9008a000c16b83e51f7a527c271854b0982024c29a806d09ba391c28a88850ca23f6c7ee86b30e1204a2036c167008a000c16b8fbd293e138c2c885350d6a17a480e89ad0db21c74094404582ce000c04982d706aa14d403680450a96138c00393a101be04347de94310d3e14a43568d2680db000c049960901b10116001808d008a) (ReplayFast.packedGroup 6 0x53625f803f0072117c11d80910ca208d40a2823b012221943d680ed086e371465082491cd2399c73286e509e9051622491a1216903c611d80ed2262219c6e28249296a39a2063c3cd282e375c7f482cf0c4a191c4b64015827e12fc01f80a50072117c11d86bf002a505c6ec8dd70c4a199432380f11e0a0f3c063811300e6046408688ab1aad031e01f84bf002a376435f813f014a00e422f811d018e090c0db40f19bae505c11d87d729de03c408ece6700a2053200ac03f00720ea4052823b023a4c249798015001205140d8414d9cce39a424b8e70828b05b4a4d411d8d7e04fc01f8039097e117c224814513ae014408e8711049e386408d84971d29051623f8196827f00fc66040c786ca0d8457f40918476505c8d18dd680af3d747f2403f8982029411d84bf007e0244a668057221e17ac0df910c812300fc2a580a5097e13042c2856b0112024400d82548123142c0f8406d9c3e388c3648e1680cf03ac69f403f897e015c04e843b097e110c0a2803f0886015c11d80a5087612fc0aa80390982149c34686c321e64c6c8a9806700fa085406780c711624bcc03691b30a5e04fc8658091013344c419785490db102461908347078e0d646ef406d847600e4052805702aa10ec25f841508861304293803f21e6019c06786c322621b643a48965124e17747114067a99a0d5429d8964807f110c21d803e80c70d2c6b28cbd0749015e052823b012212fc14c806314460a4c02b80a50476024403383cd00da371404c83332c75026611d805700c6288c14980a5079a058c036d4d327b6457a033c23b014a12fc0318a230526015c21c803b0122019c48282c9059617a482f94d305be0812033c067079a015c21c803912ca08ec05284bf00c6288c14983ff0226024422f806d059a09f48af8dc5275235242088e7b0482393a036c4bf05820b8c1a4868d05fe0c9a033c057080208ec05284bf00c6288c1498091098219341039027079a0b8c22b8487102e2414067851522be0cd446f406380ce015c01d823b0072029425f87930132516421c805f00c6048c305896480cf008c1e48057007608ec01c80a50f260264a2c843900be0c542a382b680af08ec0528091097e13040a6805700ce24140ae84850b9e14d44c486d90d660a62033c0570792029411d8039012212fc222856b029a019cb2485bf030a4d5c16990992ad6143ca1285350b025244acc93a100da082a0c2c0570a6a029402b814d00ce059e13d8fec80cf08ec1e484bf090a00d4a1285d72881015e0a680390476029425f8091088a15ac02b8485006a2414a12879305a2094488888cc80af053401c823b014a12fc04884450ad60ac40338185030e01740ae956b07a218240c6838d061a0b3c22f8dc500ae463c3f887bf02ce090472d88850e3e39720b3c1671cf5063601c823b014a12fc048844500ce05340c3805d2ad61824287856f031a0e620dbce4f091e39620c3c0a5047600e404884bf088a019c0c2814d0ade145416e8187013224dc0c6c62721b5061e11d80a5097e00e404884450ad6019c168818504a24444535418584760dec1484067807208ec05284bf012211142b5814d0246019c0c2823b014a02440a6806106f655ac46f418580c2143cab58173064223f431389671ffe56820b9c33506661662033c23b014a12fc0a68061284a1ad42c887930016143cab58039012211142b78067057e0b140b996330642189c8824173847602941bd87d705f5053611d80a5097e288c149808901220f34171814d040a0dfa0a6c23b014a02440a6905e82cf11a472a405780ae39d20b1c09120bd053611d80a5097e0534482823709821acc01183cd007208ec05284bf01221114169896d0ec227b43458026829b08dc01184bf090a1a2c3b04091897e10ec0b1841301220b4432583cd0299024648286b50b2202420b1c61f0d861214482816700c2058a0b3c0350132110c33c413b898e1c0475040a5814a04ea0b1c41305a105760008f50828b163435a413b807204ec2a684bf088e188c11d90f30982023400185eb015104f616883cd059e0e4c1418f9d05f104ee01c80a50a9a04e625f844c80c713042f540578482393201cc0570072018c21785f7053a417a031c03900c615ac8088cd280c7015c01c85f7053a334a02bc649047619942168423007f12fc30f86c30bed00e611d80390272109400895ca807308ec09c8057097e018c2f8841b061e00fc98d85770b26116409d844f0b4e00e404c91ad052653dc16f8145065e50aa09dc657085e572a01fc30f097e167c3588c73007e1164110821f004a0bf44ba832f0289018e11d84bf00c604e402b84c1040e18ac2cf86c3053e149c2a6842f0ad6405487f813b202204f40c38893158504f6315859f2bc212fc099413b847612fc09c8063040e08ec25f862b00c61af40cb40638982018a09cc4bf098219242118625040e018e22b85e126361ad202bc4bf047604ec02b8139019e018c70d84250a0104e62c6831e80c7015c046813b097e08ec06786210d1e195ca0b858d0271015e25f823b027a018c21280572ad504f609d84bf089e0044a0b413b885e15ac8089416827312fc18f8063084a0214ab5412f84d20dea094c4c5150a04a42578b668243047c2d781208253173c0948df1033a165a094c5cf067a152c2628a85023e)) (q (ReplayFast.packedGroup 6 0x37842628133026a027c00680110226185425e8dd50fe6189411d8876804f10dc6f580b108c63782006c00d00e2131404480cc801b03f400684fd0a9613140a9400d898a16140298027001a03f404c405380a60036006807080a747043b084c50bd6470404c80bb0b0a0eec35f80530a0e27fa05dc4c50bd64704344854b0ec212c42ca86fb09bd026604c84c5042617ac344854b01761652074c6bf1fba0f3447840cf8a861b3a062c643211902fe2ac8f00816313146f240a5811a0852029c4c5026204cc22180b1018a014c29a869f0149014e2b784c50162006c09880c5014615cc27e859509be17d42fe86030d3a009c0298760816313140988133006a036c007856f0886023400e8095016237d498d90c90132008cb0b91c102de417c06b40b1898a04cc2218196814b13140cb4099801e1d82048c00301d101fe02a886a809700f4af980d2808f01ec0a4403f8c52152c2ca847b223500e62568fce806704a40904019a21a02c403484890215004e26b86b680230b249884009802a17d411d81150012153422688d90806004466984c1053a011c8084011802a17d411d80090a9a23648af8115089a0044201941724623e8c3b040098476005408a85f50012004c00c915f29a641bc29881970d2e1d8200cc4490b562362009c0090476005408a90b506f60cd400c80130ec208d437e86030bfa1bec0298189076a0b9c808846120760092009c0190476005408a90b50c0617f411c80130ec20a241da832c803300e400a40098476005408a85fd0bea505c1bd80330ad61d8437d8fa30032112480a8009043e334a00cc23b003100ce019801504760454a0b837b0073180c2fe87610d2e014a019c0150bea08ec46c81150033457c6694015847600e4052803f0066006425f83a9088e113431184030096044c3d68665261200545ca809122be56dc03f813d021a4cc4075855f056901fe2a583cf0b16181c0c9819d00fd024626095370b0a17ea025c04b007e08ec01984bf00721eb422684470c464c24348915f1b8a119caf486c70dce11fc09a404b807e00cc01c84bf088e100c2268623003208ec02586af0f5a4c2400a8e5919ca08fc3b08dc522be48c47d14051a17e28da025c0a5144a0064544803f00720ea454b823b07ce271a00cc0a502aa00fc0198039097e111c201804b0752111c29a959b088e188c11d930901d200644e58100809700fc0198039027100ce01f80390066050c25f80a5013215bc02591c102dd012e052803f047615bc0288099019e03b426895530a6a012c43294bf0121012e04c856f01da1344aa98535007e00cc85a804b00a202942b580e9017e03c40cb803f08fe4e7a078c53507e221cc65840bf80e602fc126821681db026411d856f0802534c29a87072499033e01f80332b950266019803f2b9600542b58051024600e40b940718a9607ca028c033047600fc91a813322be04d423f823b19a621940cb404b8c2e3732019c23b0ade00fc0528437097e15ac028801506f600cc02580f1028a187c8798071139a0f3c25f8135026611d407c820c80e341c4038854b03f501c62608595133e04d2025c0a50476014400a837b261227b43b04033847612fc21b8051002a012c01f8071226a00cc19a826f2262066a019c4bf007e00e422f95e9013219dc01940999b8a1b9c363813e80e315ac2b080518476006411d803f0a6a014407d802680a308ec2b78f7d0a6a01c42b5858100a20294074804b007e00e40b7810101220ccc03984911be102462b78873147e362a038c23b097e10dc025803f1bae09bc89889d9047612fc21b803f0096375c137913110ce15ac29a80a501d215bc0b783fb1ae901462b58920809703b402586770c4a08ec21b866510ee167c25f856b0c8e45d40ca859f019e1c541aa404b821e00e422f823b02ba01c40258e7d1cae3a4c02884bf086e189443b8e83090a39dc74d94c90052125c74e86191e2901c601f80a50072117c04884bf0ad600546ec80e900e601c408e82431c9e125c72c404b84764c6c315803f014a00e4187804b043a457c10f830905fa050c89885770db214d407893ad26fe026414d81072256019a025c23b0c5615bc01f80a50d2e012c899843d21e615ac3b080e9246a1814039813a80971a3c31a823b263600fc01c845f028641cc73d8d150b82534c740942b0236125c0258e9526660b2c35f415d821e00fc01c823b0cb2091ca0b81431cae08048af94d31f460574a15410f847615bc01f8ce30c564c6c08785c122be10dc34b868f19c21c1c53b82af0c9a1c7c674415d87c21d82087c039007e336c0878143897e1122087ccd500b6117c0ae84bf19ca33749cf84968067129c224815d0476371409f810f0c3a463c01987f120c21b9c898863502c6336c66a8f150285058e11f8e4f036e4dc20aec23b226621dc6718e570c4a18f20a6d1351bd9051625f8039007e11240788415070103c625f803f0476029400a837b079a0b747c08039089203c424291752bd20ac422f8dc5021e463c3f887bf08f208fc72b86c708263962078c23b007e12fc01c84470ad6112430f90f301e204d4054413f88ce3712078c03f00720ea425f84470476029400a837b05ba0f34224861f21e60d3c83884c108ea031e2b98594802b04fc25f803f007200540a680c7046e08d4078823b0289) (q (ReplayFast.packedGroup 6 0x15d4091854b0b221d840a5801d000e026429f808304d2098c00791b3214e073c180400f801a15d4091854b23e636a41d9800f00f2387204cc00d0b1e16242c884e30ade1d840a5800700ae15d4091854b21ca14143558425236647ca02bc56f00ad024e00685750ac1015e049805709c6113c1ff800d003a001c70b8da9035a331a049c4e3001a015c2ba8123012647344b2800d0aea024c8e684470a9655b483685750b9a188c879836902d5024e006865900ae0d442ba81230a9616242c780931fc60cd42828423110a0b441ff801d000e18046a8851104c1024e049801d075216242c78423013a1412049c00d0aea048c02b85890b1e02642118505012602762c890e50bd90266006831d088e0ffc0034093800e024a04ac0e905a1024e38a80be80af00342ba8056811b05ec67c4067801a152c086806680ff135427c871d0c8e112a03ec00d02ae1c0ca56807f0cee00fc16e8a81183a0f0c784403f801a01fc33b8085003a055c5f480d90b760e9c01f8c6507ae4f9c14a87a107063cf403e407f801a01fc0ab403f801a591c2b7803f02461c542ac8d33018645a438e403f8986134c01f85d081130ed41cf937e810f1a9435486ef0bde0b6c41a4085801a055c2d8807f924a2da203ecfd718c501ee282825309ae01a604994da80b700345459293144d016600694cd0a75015e19b80a880a70fcc1fb857f1a8d013e8178594809300342ae84d31f0d011e00686db1495009604780830049002625f8008805f114c0c540278ade4cba011c4cb0aa613ba008c0871545003e1e69015202e07741c982f8801b008c00884c5198201f4006843122120a62006c01119820254013808d098a378c0068da300b2003c6f3802f1bd2187c87982151be206bc1a68ddf100244c412e87c5008d00be0078de7001a368c6f180270c6e440c40087c5005e19a497e86b91be21944023c04704063752017c659098a0a62007cde3005e004466084431bd218dc27e85730ade00346d18059098a379400782b10046009c089822d1baa01240988d3f133e01fc2ca829908be439c8649064809300446608443098a003c1648298805f004466084431bd210e46f084c51bca1f043e190050ffe39cc7928052801b378c0088cc1011201f404a84c5001e0ac40118027001a02348d981a11aea0f3417182051b8a00bc024857309fa10e422181c91bc237a4109899f0c6e117c098905b05321fc496787bf1baa417c11440499bc6003c1588de70092377c19983371baa0c0402d8643209a08b2024c00d004602340088cc1236635d40da8214801f008c006808d009e025400786bf0092110c21882151bda377c6f38057036a46cc6ba40578162008c0468ddf1bce378c6d1848f035e146458a4049898a0272007c027001e0f8402780890092011c898961720be56cca15922280931afc44c8dec801f1afc00784c500220a642218cc0801f1d84046837b076a131400784c300ae0d440118011004e003429380490e9208542dc8069108656cc1ee83990fce051c3cf81b900f20fb2038c48f1b6214647114069801a13140998c75026901260088027098a012403e8133199201c44168069196a32fc66285190189015e013804f01121d840079285008e44c4b0b905e809f004466040478bfa0054204402992362342011c4c50ad616bc0aa8027001a02340118029026601c418183888053009c0aa84090046428c262856b0d1a025414c856b0c3e10c487983f4804713142b580230dc10046013800d011a13140378133026a011c00880290c3e013c2b581550bd616bc1c484c31ca20c0c88c8056809f1314037813300f603fc0238099005213140378133004e01ec07f90df010a15bc0468215008e0034181804e8133023410a800d00f2368a042c08d042a011c07a407b805213140378133004e187c0088047026a027c006811100f64b14072847f021221bca9c80da80f71314099800d026a027c08880a5098a04d4365861f133e19a404c807b010902962b783cd0c3e0234a9b82cf07260a141a7869d0c8e43cc38e88b113e23ec2042c699010a1a6a014c011008e131403781350266027c013800d014a1134227911500d218a40af80250222405c01440a5898a01bc09a80270d9615ac22484bb053100a61e689c2802313140378135004e0044014856b0d960e6a014c4c5026a11342279115202218a40af4011808e009c046864b042a004499382188023023410a80270c3e131403781350266027c0068011008e044c365842d26064c240588de10aaa08ec01487811b4e06ac6f94047898a01bc09a8133013e009c006932d00e215ac365804704de404411791310891011e037802700e2011c26084c5026a267c046813300ca00342b581a10282031a04cc4c5026a1b2c2b584bb08261122023c4c5026a01c4365856b0266027c006932d013212ec02384488133003404683cd0f323f943624071898a04cc09a809f001a4cb4480807102aa17ac2d781a709864e5c199844f0292015c34f4071898a1a340998135013e0034996806512024b149cb802321ca1aaa013c4c51bca37ac0388de9004e0254363814c804f009c6f384c5026604d466080a501ea06cc4808d7480e337ac26282f0804f1314013837e80a733f40938d3e804f02c401388c91bd5009e2218cc10886009c05884371bd6) (ReplayFast.packedGroup 6 0x223440387710eee1de402984c9099600bc545840d014a29e403c809d07f2020203cc00d00ea1c5401580e50dd61ccc45987370cb2292c1a8809700f101d60068123032201d2064c00d01ca055c01585a914b601ac5ec409d801a00ac07281570ec216a42298ec108da19dc38b806a80eb0034015807501ca055c5448fd70a9a16a402d407587724af4038405b801a00242e486af01ca055c229805a80cf00242a6815280b7221c44587710ef21324064802e8087003403a402b808600ac07883bf01d900ae006804301ca055c074802b04164a7454b402b801a010c07480e5005600741b183d302ae016c09185a911524d3c36b81c70fc628fc97387cf122a41bc06f8277057629c2021c56f001a0394015801d0a1a00242698043082e1c6c2a0404387a61d8400484d30aba1654004800d0aba0f4c01580ef01ca134c00e836302ae0274a5680670e960914339818f01f2067c4fe88c5007a010c15680ea81f300244f98d671bbd0276269866b013a439417240f1801a03a455040ed801a0394015801d06c6159c0ab40e981d200ae2d8802a81d728a4105402b801a0e741e9807101ca055c48983db0fc61f943d188d301d63cf47a381fd005503ae006839d1e5a28ea074c0e50efd01de004807681cb00242fb80e5259603a2072c00d056615bc07480e507a612840bb84f30a9a016a074c00d01ca15342b582b3070e082c2b783d300e203a450b868106c6290c4a6860e81d30034072854d0ad60acc1e9871524c241aca189463111e287c07587ed07de436482e818081cb003407281550566039c2a6856f14422a2c2748a37094205dc4068a8881cf00242fb4051801a05dc0ce805081cb00242fb8535001a15bc00191c102c903162b780c481c7002433a40e1801216b206dc2111581017602e94a480830024006804108e60352015cf63005503361b4812c80a7202c02940c785c20892062c4bf091502fe2ae8e268177154c2ff40b18d461c2a055c4bf128902a62d3812e814b1534147409f8ade29a204ec55d25c50216001808481331b7c16c40958aca1422049c5650da1020e2a685848103157428240798a9a3ca2038c3c5001a0efc51b406d82ee1282035c00d0b7640040ab406784e217442b28407083e345c06740638012157411e84fb239d015e8e882e9080a000c0b78d74805301cc0554009801a15d40048354801f12cc3578d98801315cc2ba80090122518c006800f0aea0024048854b14761abc38a855913f5003e27185730012003c2ba809102f605dc2a587151be2221406180290ab2388c0368b5321e6280c0f6402189661d9a007c00d0012000c2ba854b001e276ca5f800d0012000c2ba854b13b601648418020805315d424f400f8ae615d400482f3012100260068009073a15d4115812280130034004854b001e15d42a681230b7216442c4858f08e22dac37187150d5e14dc3a9836b0aa2221c445888d012e071c3bc847d00a62dc45b484bf091a0ffc01489be80a716a4229802f0a261f72014c6970bd9003e006802900a6131c7b0888f0fda003a029c00d00521afc2a5810d0d820034014857502463db49299021183d00a600680530fc600a4007c47100120f142a685b907ba0d440499363111a1ed400781e880a700342ba9255024500a6006857502461904014404789963db41e28f4927e60e742d287e30fca3d3c20790211e8e200c3d180e301c23d840f4922b0d4a05fc05a81d080533db41e2802918d200342ba8123030607fc4438c3f0f4641bc9ad8bea805300342ba80091eda048c0d1802902b631b2014c00d00123db42a68f6f187e0e8c2ab87a1123a318c25f92b0801f05dc04081d68013003400785750246518c006805300ae024c014800f078a00242a585b926c608c4446888f0f6a1fb40f490d902ee011c1178a1901ce2b1202bc00d001e15d4091854b28c603aa029c00f01265064006800f078a15d49c08122808f15d40314029801a15d406f800f2862048a010c3532741003e006800f0aea048c38a854b0c822abc5b586e30ab21abc2b98536801f00342ba8123001e11c2004c5730011003e006854b2526285a004c021053a003c2ba8009005219248e6866304d2405403594bb107202540334029801a138c2a587610042003c2ba805300521094023901521fe01aca5d81a510723e8caf082311f52327c512404780a6011c01040298aea00a2029c00d09c615d409190e500a61b0c02b4053801200840078575084a18b41b485b302de1c349638fdd202a43fc03587d31072019a004c4e30ec20084007837b00a60024872837e80af003400e80070ab2385a004c2dd0012011e32988d080131d8425883b50aea447c87f842508164e5c0048fa3193e011a029c649226240fc2584021801a152c271800f0aea048c0388447089a188c01090f310ee25946f8879913b6284c02980092c71008600684e300e21134223862304ba152c2ba81230042276c19b94bf012a03a46f884c71231008600684e300e21134223862304ba152c3b0800f06a215d4091896523e622147f1800706d23e8c02b806709b61a54010823080e300342ba812316ae00342a584e30aea048c4b291f3066a221419880572932019a02bc00d0aea048c2a585591c1a376c6d5864300e205ec0958b6b077e2e02007c00d09c6015c2c4858f0ade)))) (q (q (ReplayFast.packedGroup 6 0x1e8406981db1636001a042c029008e036408180c517e501e629a8010808f004429a8011000600a4023807901da026c3d5888123d22c64274855f027205542b580811a0901e656a944d1805011e5fe80d91919004600880e300f2011c1de8029031a04cc053816d18f101e6014801101c602145f589430d0a49cc3d18187183d00460148079011a12fc0c6801d016e048c2b58d050abe02f42ae84d300a611440088c63128616a40ad87a080230ef41b1853d0352004205bc08d097e0074014818d00f215642748d050ade02f2046c079005202340c680071a05023603c815501ee048c2e380790052079406f81731b7e06840468afe80f300a404081e502aa048c0708119016e01e401a805b0036176c0ce4079810212fc08440478fc63d22014c04701f2007401483d3077a0e741b18127157e0f6463c816d0fc500a608b81e5005214d4016c01f005900a602380f9003a045c003853518c6025ca9e8bb30cbe01cc014885900f20544461816d0f15045e02380f9003a045c0c581a5079209f415e952d0f420fac8fa8c548317318c0818c6c830f000c00381e5110e1ebc42d9363295e1b54389817706e2062a07cc0f9077a000c0238187031e41bc1ce83bd02662fbc612418f8266311a0c3c3bd14120d5c3f281270f4653740c78c7881f3000c023808501f2307c13e906f079a30fcaa0812e808f039c0c3854d0ad615bc09d85c703562bfc0238b12835715ac09d856f030e13a42ea8c68830f14d40f281ab034a3d747de81871fba005415e9409045e2f020d5c003163203e414b41a784220c6a0d2c0f91866518ca268c2f057230b20d0c09b17d500be35784530b863cf480588031f7e1474017404b88b6014a015c1f717d900a6014802a801f003c0154049a7d600aa010c0210055011e023802a801300240244005800a00aa006c00d0095067e015800d0bf10066004800d0031067600486d2833700344c64195864600aa003c00d000d063e006825a831b078c015418b801a07320c4c00d0bad061e00684a8830b00342b14181801218c20bfc00d0b3905ee006911c82e700344ed417185d600aa0b6c00d0aad05ae00482a082d3003429941679eda00aa0b2c00d0a1d058e4cb802a82bf00343c9415d957a00aa0adc009109d055e006945882a70034887414d801a55b20a5c00d1c6105260069530828b33b40154143801223720a0c00d290104fe483802a827b00340b8413b801a0d52091c00d024504e60068580826b23ec0154133a7e600aa098c00d0ccd04be48e802a825b00348a3412b801a3dc2094d45d0055049e848802a824b1ea40154121801a4e9208ec00909fd046e9f4802a82330034af04115aade00aa089d39f005504460048f1a821f00340b4410d801a5332085c00d2ad50426a5f802a820f0034a8d4103a9b200aa07fc00d28fd03f6004942881f7327c01540f9a82200aa07bd3a1005503c6006800927a903be0068009273103b69ad802a81d7214401540e9a67a00aa072c009218d03669bc802a81ab00249b540d3a59a00aa064c00910bd02e600690a0816f003484040b5801215e2059c00920ad02be057802a814b02d4015409d8012151204dc0b70055025e05c802a812712e40154081801a036203cc125005501ce039802a80eb04640154071823600aa02dc00d01a5015600680d480a700242ca4051896600aa027c0090a4d010e0068009009d00b6006802b021a1afc5468d468057003401580e501660034072802b0006007401685590566157c29a8aa100864b2c5214043801a00240158535153a172435780e502ae114c2bc84a71ebe222c44687790f6a127420689a9012500b6004800d005614d40728003003a055c016856f0af2129c0218a9d08a61abc029863900a227dc2ef8e2313d203dc33b80df02ee3f6c163889304fa0ebc7de82a71071014e006802b0a6a010c54e85c90b7e037c23b807480a300340158535153a1abc072815708a618e44fb8e231c4227a406f81668087003401580e5016500b6006802b01ca02cc0158535008600b48e086a080870034015853501ca000c00e80430ad60acc8e0887300660e8c00b402d805614d40728003003a010c8e0800d005614d40018873020500ae00680e502ae16a4004800d01ca055c0158a890d5e172402d888b0ef2480c0178055081a22243bb8887103e014c00e805100f2048c3b084c314f222bc01686850cfe19ec52d83b700e22a2c26984f70bca024c1a082a080e30fa43cb84cd18f6196c3b5402d801a03940ab802b15121abc2e4805b11161de4901802f00aa2174443880700f2114c2de88af1d8211bc366802d0136184463d87fb200a160c26783fc80b70034004807902463f5c1dc92c900e10146006802b00f2048c072815701022a2c2d08a890d5e15ac9658a371ec2014402d4081801a00240158a8900f2048c072815709a616bc2b285a90ec252b438186770ba20fe420f8ec10a8238144024079801200340728053003a00ac0ab85c50e2a1d8426185a900f22a242298fbf110e223440387710f6a032426487e1204a245451b4079801a00240728157005616a4029801d0ab21c542e28a7903a629cc51b83cf03ea037c5448075801a03940ab86af1021014e3b0800d00ea00ac2a6871501ca055c2d485c500ce129c54484530d5e3efc44388891116) (ReplayFast.packedGroup 6 0xe9c00f803d02461d840ff8039187a1bac1da803f0c75001e01e81232526001c3b0801900de00f40918559034607dc0a880170046025c04980490f4a1e7c41081c11f9e1cb40148e1f026214946cb4023802200f40918761000e07dc0ff802316d1005e01e81230ec2001c0fb81ff003211040278017004730f42e2802102ee443448a906f01be09dca298c1c802f00642218007007a048c2ac8097012601d401440078ec20edc00c803d024615640d1856f002e007c003843b02ea008c0498029025a05240ef8107006a052ca9989490146198413382f51a99008e00c843b0ade00f409185590ec2130c03e8c3d015201ec38a835d1fc63b22003c7610ade00b400b8019007a048c2ac80470046344c01d812d0292077c08380a3000e047475b83cf016e4432011c761007a048c2ac8019002e15bc016828b09c2011c0d18027005e008c10483b10476052c1544047894e00a401a864e805f1d8401e81230ab200642b78017005a0edc0d180230c7652b405886eb005e024c2c38c3c805f00a46e68efd0296098c4ad40238ade130c3a4807b04a60c5c01b8022804f19740038edc802f004405280af012e0064037803d0246156400f89b3032a171438a8027187a0d740a783a10dd207040be81790afa1e6c3ce87731e7a20dc1d180170dea021a013c7610032009c01b81610045009e3b087030ade0064355825309ae00ec011c3cf05ba01744e0401f807a011a00cc03d024600642518019003e00f40918761004600bc7d180270dd600e40fb402f8046006401e81230ec200bc04b805f007a048c0178715012e156463186af13f500be3b08023005a007c01e81230ab20154049802900da00ba03ac03d024615643b081a303ee04c4376406d8ec2068c2b781f7026205442928d7880ab008c00c803d02461d8402a805f8ade07dc0ff93e7187a1e848378f3d280e307202ac03d0246008c016801f0ab21d8402a802f80be00bc03a405f807a048c2ac801f0336058a02ac0291a56327425386c9089a01540458d2e804700f40918559004602040358007005334142928d028047006400f803d0246156425f80290b4a054426593e70f421e94412882100460fe4224840d0b8a254a014c01f004e00b401e81230ab200a438a8c4106ba01b40de4027897e009a014c761076a12fc016803d122a017c5da8073198100661ce802d003e00f40918761098600a425f80890d2e02340568099089221a400c4099807a048c3b083f907fe02ec0fb408d8ec23e8c375839d06fa00f4091808503ee16940a88882811300a425f83a7073a0e8c1cb837d005a00f4091876117b62e045c8891500bf01942839137272203ea014c3a7073a0e8c1cb802d007a048c2ac87610986001c014807300be124c61e8bb104220f3c16e84eb011202640b5405f812e00b400f803d02461d840178007005a00f409183cf094216d40bb80df0042017a017c5590ade341404083cf094203c40628329150100b6008802f07460e741d38b5b005a41bc59f402f8022068c04681c701c200f409184a3002205645b485a9005e1e84074408d802200f4091855902a207fc4e48b5b0e2a00840bb808d27ce1e843d28f3d0f3e119409487c916590236008803d024607fc4e48b5b05ba1d841da81510b4a0df41d38b8111062cfc59686eb01b501d601e81230ab212fc253876103460f3c03885b502de037c6bd815100bd01c61e7891520de09fc077401f807a048c2ac801f087a379a032c0cd0f91008638a85c51f1616dc3fb837d252d007e01e81232526007c073843708260384032802118d1019600f80e101ce10dc2098065007a048c3b081a303fe048c38a80211be230fc0618fe30c8e174c87984a103260da41da851f12110196008803d0246068c0e389c90042056200fc011003e02d40e389c9009d007e03280070bc616d435f83b9003e3872032c0070346037c05a805f02a235e4098811280bf00f4091876100be4a4c632405f8b5204fc075802a80ab051403a807119e5013e00881a316d206540e380931a0605440988d78807b05543b084c3034615ac027805f094200f402a80650856106441c81150a86010a032c01103461b44067808c80ab1d84261815500be15ac250803d009e053408a8435085600dc36880c0807b15ac02780a709a61b44029842b014620e401e805480bf4b2c02f87610ad6055400884c31982379c0d9855f1aea071c269805300ca045401e80a300a9019626180650085017e3b084c30ad6013c0aa81a3086a110405e805f001204ac060c011259607140e340bd8986020408381df0146014c2698539014e234421385b5208e1d249a6405f8ad61d84261804f088210ac21a805f02aa032c42684270a721b7406480d30f961c0c03580c10179034e136862f05aa126c38640cb811e15ac3b084c3009e11040d183691a2e0cdc065874b11a101ae04b809b0ab601aa062c0c51099032e00881550ec2130c19b92cb065e0ca43ad816b02a2134c0e340c5884e32a420e8274816f0ca44e040a78022068c098808d8196071a00fc01f026620aa042c3ff097e15bc64840798e0612c4336856f07fe209c10783c1031244da023c39d0946048a008c167002100a6663852519910046023856f005201e40428c0301360e9c008800316320694a31813909a6540406a8bc10f16)) (q (ReplayFast.packedGroup 6 0x2442b580010006039c00e40018012001c0028001001615bc41c83e3066e066400b931d0275002e00280010ade32a2004c007000a000400485350b7e004c00d801919521494089864f02420054005826b045e050200cc01b000e002429a80130d424b2c1e380fd0b9e00040d1836d0666006400094d3043a46d42f8901503dd006e0038009078e173c0c985bf075e0f941948395131205040a14019820203ca005c365001500560028d770e420364202400b8d42001406b4009800e47040088009038e001c005836d002205442af8005000235ec65280730ad62cac0ff8b34801700440e38151000a35da004c351000e0f1ca8491c100220d740e38007289a047a002c0072382068c0b7800509a615740298005034605bc269855d071e002c003800101c20614021819f079209ca002c01102761564003800b0a6a051c00080052106097c03980090ade3322002c015027615640d1817b000a03d40008cde802b002c0d183248017001c29a80010346173c009816f1a2e15bc070800b00c61a4c05f813b263a107403f4013a382001a002c0010a4a044a000c0050002004c004c1a302dd0016003800906e60eb40008013011e00140d180dd00290006000856b00260062000c0110002004c0048007000a14d400d801f026e360c00880010026139a00fc3ad1211006e00380010012004c00281a32366006c0b783ad0029006e0098009000e068c1b9816e8027004c05a401585ba09648d24013802215bc22080050012001c00084350ba20db409d8559097e14d484191c1008a1ab46a1835d1d89002600380050002068c08680130ade002402c801529b6004c0028e010169005692691a500c2043a009c0110002001c0028535002600642218015026e006c32f8e968037004400380010a6a006c00a813b118e097a00cc005000e493400880070002071c2af80050a6a006200dc011000e004c00081c70abe001429a856b002a006609b81511b3900560038013000a4932009c1a3000e04f4095803702be4692002c1a3002615ac00d810d001251940d180130ad6006c0048019000a001c00a90090c5e134200dc011000a004c2b580190dba00040038373002a007c38280230036058416f809f020e069c34f80208047134c2ae80250e36012c103401f8022006400a90090002004c2918f8f0be6564435c81c70abe15aca094005800e14d40d180130ad6001c00c8005001209e436e84d3011e007c35b8f41047a1ae47868d170302065a009c01900260054026401f8a6a3c0a009c011003e15bc0038019078e1b7400081a30a6a0b74382836721fa469429d80592366006c26b8013013e069c1408041004305743568774803f001c00c86dd000a007c87e91a4803f001c00c8005075a1b74000833d23660cdc29a93d28033000400381a300320f1c00f80210a7601648d982e306da0d1c11990c509a254243504021803e001c46b8004803f006400f856f016a10ac4b2813a803f15bc00081a30a7646cc0118012803300642f2842b0169006600383c7002a3cc435040158a6a001a002c5350d41000600a8001000e173c00282e9034600540478d170b7e14d402b856f016a006421a84411c0204e400f8013238a09e42ac81050d76504a00ac1a3000e16fc0ab803b021a173c095800505d214d400a8057004215bc05a801904a63f6c2208139238a1564a0940158346001c2df81530b9e26240134005800e173c0bb85bf0a6a068c00280e10052055c0aa80ab0272054c8e08989135a00545d3880d175100a60008004804f001c29a80e70872110c25f85bf09ba121436c90270531000600385cf0b7e064c073802508720002002c005000e0f2c79980050476001c2df81df079614d40198027075e0f940818030804f001c29a869f0051001600385bf03be14d40d18157000a1a7c0138029926605a46844027800e068c2e7812b079603f408584d0800b002c00385bf000a1e440bf4005800e14d401981030009008e21a80b4804315bc2ae807b00d21c2426a86b6803f345c11e82528033025430d84250bc9005e269855d002e1834197832902d5005e198832b02d5003e38a8122801b3f5c5b94007803e001c00c806f007a048c2ac8761001a005c1ae83a3029e07fc0e0879d0f46076c0b880ad010a00aa006c007003200f409185590ec2130c0d183b5005a003c0108027001a008c25886770052014463485a512161e8479e8beb0932060a011c1a30ec2130c01e8019000e0ed401681230ab20084013800d001e1bac011802900a231a2013c761007a048c003802d0042003c7d181f70dd6008e22a890a801b00d407f800d00b6006c22c819d0142044493f84df072a02cc06382632b49008625f80791229003e3b08007015a021404d80ad0ec20ed400384bf003200f409181a3005a008c5f681510b8a00840bb83cf221a245402e80df04ee0b0ca298bd100ca05940078bea8047001c01e81230ec23e8c01181f6802f001c01e81230ec203846208017015a026c5ed8fa300471bac0468038802f004400c8017006a2d6c003806f007a048c2ac8761188212d448587a50f3e20840dd8fcf02ee1bac8868fa30171005e01e81230ab230fc0288028800f00f40918559000e02040358017012600a200bc01f000e01ac040803d0246156400b8c650ade341200bc0070926) (q (ReplayFast.packedGroup 3 0x160018011000a002425f87150246002c2a68713001a2dac5b481910b92202409a80e5013a2cfc5a7906f038e13244dd8a98801b0efc9ff8009097e0efc3f187e51e7a1e8c08d80110019002e0008009097e0072004c005000f000c252800e800b00440018005000e129c004819516d216a45b5836b101204d47df8b3f169e221c3d18807025e11bc7038b5a801312fc003c0010022000c0028067155d00160088001000a46ac008800516a60efc2cd800300221f8c79e926102461d5c2bd87e50f4600143578133073a04940f080ad16e600445a184bf000609f40688761076e0aaa002c59b077e507c3f140038002) (ReplayFast.packedGroup 2 0x10b620012000c00300020072001c4bf00061d84002800900ee15ac2b780071f46030c36e80710e1900260028077000e1304041856f0e26000c000800915aa3ea456840098006000404d800915fe2c047df944901d9002600083bf073a0f6c79687e510c22c4a003c0071be1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34598 : (runProg 6 (evenMask 217) (s34598,get4 s34598 0) p34598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s34598 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1750 100),(R Z5483 u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2514 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3879,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1077 93),Z4832,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z5796,Z1971,Z1971⟩,⟨(R u56 Z2748 56),(R (R Z7661 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,⟨Z1337,Z5005,Z1337,Z1337⟩,⟨Z2180,(R (R Z6936 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2990,Z7801,Z2990,Z2990⟩⟩,⟨⟨(R Z536 u27 27),Z4378,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1473 29),(R Z5287 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R (R Z7198 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4740,Z933,Z933⟩,⟨(R u100 Z1846 100),Z5535,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2550 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3989,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1139,Z4887,Z1139,Z1139⟩,⟨Z2001,(R (R Z6736 u24 24) u88 88),Z2001,Z2001⟩,⟨(R Z2786 u120 120),(R (R Z7683 u24 24) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4220,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1357,Z5042,Z1357,Z1357⟩,⟨Z2205,Z6987,Z2205,Z2205⟩,(R u60 Z3055 60)⟩,⟨⟨Z560,Z4442,Z560,Z560⟩,⟨(R u29 Z1505 29),Z5335,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z4779,Z993,Z993⟩,⟨(R u100 Z1863 100),Z5601,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2590 49),Z7513,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4023,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1187,Z4941,Z1187,Z1187⟩,⟨(R u100 Z2069 100),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7710,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4260,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1405 91),Z5213,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2236,(R (R Z7073 u16 16) u80 80),Z2236,Z2236⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z591 u16 16),Z4531,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5395 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z7375,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z4806,Z1025,Z1025⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R u100 Z2664 100),Z7599,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z302,Z4065,Z302,Z302⟩,⟨(R u93 Z1287 93),Z4968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z6823 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z7751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4326,Z495,Z495⟩,⟨(R u60 Z1431 60),Z5240,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2261 60),Z7145,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4614,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u128 Z1639 128),Z5436,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4675,Z883,Z883⟩,⟨Z1756,Z5494,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3883,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1091,(R Z4851 u103 103),Z1091,Z1091⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨Z2759,(R (R Z7665 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R Z348 u103 103),Z4115,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1344,(R Z5021 u103 103),Z1344,Z1344⟩,⟨Z2185,(R (R Z6941 u16 16) u80 80),Z2185,Z2185⟩,⟨(R Z2994 u124 124),Z7813,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4392 u103 103),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1484 93),Z5296,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u27 27),Z4745,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u100 Z1850 100),Z5553,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2554 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3996,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z4922,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,(R (R Z6752 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7694,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z383,Z4226,Z383,Z383⟩,⟨(R u91 Z1389 91),Z5194,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2212,Z7012,Z2212,Z2212⟩,(R u60 Z3062 60)⟩,⟨⟨Z569,Z4450,Z569,Z569⟩,⟨(R u29 Z1509 29),Z5345,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7299 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z1003,Z4786,Z1003,Z1003⟩,⟨(R u100 Z1867 100),Z5619,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2604 113),Z7557,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z4031,Z283,Z283⟩,⟨Z1193,Z4947,Z1193,Z1193⟩,⟨Z2083,(R (R Z6786 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u56 Z2846 56),Z7716,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u14 Z460 14),Z4280,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 Z1409 91),Z5217,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2240,(R (R Z7083 u24 24) u88 88),Z2240,Z2240⟩,(R u128 Z3195 128)⟩,⟨⟨Z600,Z4546,Z600,Z600⟩,⟨(R u93 Z1581 93),Z5403,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z4813,Z1035,Z1035⟩,⟨Z1943,(R Z5725 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z4079,Z310,Z310⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨Z2152,(R (R Z6827 u24 24) u88 88),Z2152,Z2152⟩,⟨(R Z2942 u125 125),Z7774,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z505,(R Z4338 u103 103),Z505,Z505⟩,⟨(R u91 Z1441 91),Z5259,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2272,Z7160,Z2272,Z2272⟩,Z3318⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4623 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 Z2475 128),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,Z4688,Z920,Z920⟩,⟨(R Z1787 u36 36),Z5512,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2525 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z184,Z3938,Z184,Z184⟩,⟨(R Z1117 u24 24),Z4869,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1984,(R Z5826 u103 103),Z1984,Z1984⟩,⟨Z2777,(R (R Z7671 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z352 u103 103),Z4196,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,Z5027,Z1348,Z1348⟩,⟨Z2189,(R (R Z6974 u24 24) u88 88),Z2189,Z2189⟩,⟨(R Z2998 u124 124),Z7821,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u91 Z548 91),Z4404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1490 93),Z5316,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z7241,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z4769,Z969,Z969⟩,⟨(R u100 Z1854 100),(R Z5561 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2558 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4006,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1148,Z4928,Z1148,Z1148⟩,⟨Z2039,Z6761,Z2039,Z2039⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7701,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4235,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1393 91),(R Z5200 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2222,Z7019,Z2222,Z2222⟩,(R u60 Z3072 60)⟩,⟨⟨Z579,Z4464,Z579,Z579⟩,⟨(R u93 Z1530 93),Z5364,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1011 u24 24),Z4793,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1871,(R Z5626 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4044,Z292,Z292⟩,⟨(R Z1197 u88 88),Z4955,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,(R (R Z6790 u16 16) u80 80),Z2107,Z2107⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7721,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z472 14),Z4294,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1413,Z5226,Z1413,Z1413⟩,⟨(R u60 Z2245 60),(R (R Z7110 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z612 u80 80),Z4595,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),Z5420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,⟨Z1039,Z4819,Z1039,Z1039⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,(R Z4091 u103 103),Z318,Z318⟩,⟨Z1323,Z4982,Z1323,Z1323⟩,⟨Z2159,(R (R Z6886 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u60 Z2958 60),Z7779,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z509,Z4344,Z509,Z509⟩,⟨(R u91 Z1447 91),Z5266,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u100 Z2279 100),(R (R Z7188 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3323⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4628 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4735,Z928,Z928⟩,⟨(R u100 Z1800 100),Z5516,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2530 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z3983,Z188,Z188⟩,⟨Z1127,(R Z4877 u103 103),Z1127,Z1127⟩,⟨Z1993,Z5855,Z1993,Z1993⟩,⟨(R Z2781 u120 120),(R (R Z7676 u24 24) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z360,Z4210,Z360,Z360⟩,⟨Z1353,(R Z5034 u103 103),Z1353,Z1353⟩,⟨Z2198,Z6982,Z2198,Z2198⟩,⟨(R u91 Z3041 91),Z7843,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z555 91),Z4426,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1501 29),Z5325,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z7268,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z4775,Z985,Z985⟩,⟨(R u100 Z1859 100),Z5572,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2579 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4015,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1171 u24 24),Z4932,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2046 56),Z6768,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7706,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1400 91),Z5206,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2231,Z7060,Z2231,Z2231⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z586 u16 16),(R Z4523 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨Z2382,Z7346,Z2382,Z2382⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨(R u109 Z1906 109),Z5633,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z7574 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),Z4061,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,Z4960,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),Z7735,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 Z478 14),Z4314,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1427,Z5230,Z1427,Z1427⟩,⟨(R u60 Z2252 60),Z7121,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z617 u80 80),Z4600,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5429,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z7415 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3569⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R u29 Z1044 29),Z4827,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R Z5789 u103 103),Z1966,Z1966⟩,⟨(R u56 Z2736 56),(R (R Z7653 u24 24) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z328,Z4096,Z328,Z328⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨Z2171,(R (R Z6917 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2978,Z7797,Z2978,Z2978⟩⟩,⟨⟨Z516,Z4352,Z516,Z516⟩,⟨Z1456,Z5280,Z1456,Z1456⟩,⟨(R Z2291 u124 124),(R (R Z7194 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1751 100),(R Z5486 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2515 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3880,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1082 93),Z4833,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨(R u56 Z2749 56),(R (R Z7662 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z340,Z4103,Z340,Z340⟩,⟨Z1341,Z5006,Z1341,Z1341⟩,⟨Z2182,(R (R Z6938 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2991,Z7805,Z2991,Z2991⟩⟩,⟨⟨Z539,Z4379,Z539,Z539⟩,⟨(R u29 Z1474 29),(R Z5290 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4742,Z934,Z934⟩,⟨(R u100 Z1847 100),Z5536,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2551 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3991,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z4889,Z1140,Z1140⟩,⟨Z2002,Z6748,Z2002,Z2002⟩,⟨Z2787,Z7688,Z2787,Z2787⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4222 u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1358,Z5045,Z1358,Z1358⟩,⟨Z2209,Z6989,Z2209,Z2209⟩,(R u60 Z3056 60)⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5341,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2335 45),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z4782,Z997,Z997⟩,⟨(R u100 Z1864 100),Z5602,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2591 49),Z7516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z4024,Z270,Z270⟩,⟨Z1190,Z4943,Z1190,Z1190⟩,⟨Z2071,(R (R Z6782 u16 16) u80 80),Z2071,Z2071⟩,⟨(R (R Z2839 u103 103) u127 127),Z7712,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4262,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u91 Z1406 91),(R Z5214 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2237,(R (R Z7074 u16 16) u80 80),Z2237,Z2237⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z593,Z4534,Z593,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5397,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2393 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z4807,Z1029,Z1029⟩,⟨Z1936,(R Z5717 u103 103),Z1936,Z1936⟩,⟨(R u100 Z2670 100),Z7608,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z305,Z4068,Z305,Z305⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4970,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2145,(R (R Z6824 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z7756,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨(R u60 Z1432 60),Z5241,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2264 u36 36),Z7148,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4615,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u128 Z1645 128),Z5437,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 Z2467 128),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,Z4676,Z894,Z894⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3884,Z181,Z181⟩,⟨Z1095,Z4852,Z1095,Z1095⟩,⟨Z1976,(R Z5817 u103 103),Z1976,Z1976⟩,⟨Z2768,(R (R Z7667 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z349 u103 103),Z4116,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1345,Z5022,Z1345,Z1345⟩,⟨Z2186,(R (R Z6942 u16 16) u80 80),Z2186,Z2186⟩,⟨(R Z2995 u124 124),Z7818,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z545,Z4395,Z545,Z545⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z960 u27 27),Z4746,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u100 Z1851 100),Z5554,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2555 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3999,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1145 u88 88),Z4923,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2033 56),Z6753,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2793 56),Z7698,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4227,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1390 91),Z5195,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2214,Z7016,Z2214,Z2214⟩,(R u60 Z3066 60)⟩,⟨⟨Z573,Z4451,Z573,Z573⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5346,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7300 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z4788,Z1004,Z1004⟩,⟨(R u100 Z1868 100),Z5620,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2605 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4032,Z285,Z285⟩,⟨Z1194,Z4950,Z1194,Z1194⟩,⟨(R u45 Z2084 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2852 56),Z7718,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4282 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u91 Z1410 91),Z5220,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2241,(R (R Z7095 u24 24) u88 88),Z2241,Z2241⟩,(R u128 Z3197 128)⟩,⟨⟨Z605,Z4547,Z605,Z605⟩,⟨(R u93 Z1582 93),Z5406,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1036 u88 88),Z4815,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1945,(R Z5726 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2713 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,Z4086,Z314,Z314⟩,⟨Z1315,Z4974,Z1315,Z1315⟩,⟨Z2156,Z6832,Z2156,Z2156⟩,⟨Z2946,Z7776,Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(R Z4339 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1442 91),(R Z5260 u103 103),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u100 Z2273 100),(R (R Z7173 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3319⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4624 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2478 128),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z921,Z4703,Z921,Z921⟩,⟨(R Z1788 u36 36),(R Z5513 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2526 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3946,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1118 u24 24),Z4871,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1987,Z5838,Z1987,Z1987⟩,⟨Z2778,(R (R Z7673 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z353,Z4200,Z353,Z353⟩,⟨Z1349,(R Z5029 u103 103),Z1349,Z1349⟩,⟨Z2191,(R (R Z6975 u24 24) u88 88),Z2191,Z2191⟩,⟨Z2999,Z7823,Z2999,Z2999⟩⟩,⟨⟨(R u91 Z550 91),Z4414,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1493 93),Z5318,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z7244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),Z4770,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u100 Z1856 100),(R Z5564 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2574,(R (R Z7501 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u14 Z256 14),Z4007,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1164,(R Z4929 u103 103),Z1164,Z1164⟩,⟨(R u56 Z2040 56),Z6762,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 Z2797 56),Z7702,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4236,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1394 91),Z5201,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2225,Z7020,Z2225,Z2225⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z580,Z4517,Z580,Z580⟩,⟨(R u93 Z1531 93),(R Z5365 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1014 u24 24),Z4794,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5627 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4054,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1198 u88 88),Z4957,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7723,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z475,Z4296,Z475,Z475⟩,⟨Z1424,(R Z5227 u103 103),Z1424,Z1424⟩,⟨Z2246,(R (R Z7111 u24 24) u88 88),Z2246,Z2246⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z613 u80 80),Z4596,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3543⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R Z1040 u88 88),Z4820,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1957,Z5736,Z1957,Z1957⟩,⟨(R u113 Z2726 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z320,(R Z4092 u103 103),Z320,Z320⟩,⟨Z1327,(R Z4983 u103 103),Z1327,Z1327⟩,⟨Z2161,Z6894,Z2161,Z2161⟩,⟨(R u60 Z2959 60),Z7783,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4346,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1450,(R Z5277 u103 103),Z1450,Z1450⟩,⟨Z2281,(R (R Z7189 u16 16) u80 80),Z2281,Z2281⟩,Z3327⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4631 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4736,Z930,Z930⟩,⟨(R u100 Z1801 100),Z5519,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2531 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3984,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R Z4878 u103 103),Z1128,Z1128⟩,⟨Z1996,(R (R Z6716 u16 16) u80 80),Z1996,Z1996⟩,⟨(R Z2782 u120 120),(R (R Z7678 u24 24) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,Z4211,Z366,Z366⟩,⟨Z1354,Z5036,Z1354,Z1354⟩,⟨Z2199,Z6984,Z2199,Z2199⟩,(R u91 Z3045 91)⟩,⟨⟨Z556,Z4436,Z556,Z556⟩,⟨(R u29 Z1502 29),Z5329,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z7269,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z4776 u103 103),Z989,Z989⟩,⟨(R u100 Z1860 100),Z5575,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2587 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z263,Z4016,Z263,Z263⟩,⟨(R Z1172 u24 24),Z4935,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2050 56),Z6772,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7707,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1401 91),Z5208,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2232,(R (R Z7068 u16 16) u80 80),Z2232,Z2232⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z587 u16 16),(R Z4524 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5390 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z7362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1019,Z4802,Z1019,Z1019⟩,⟨(R u109 Z1917 109),Z5636,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7575 u24 24) u88 88),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4062,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1261 29),Z4961,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2916 u61 61),Z7739,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z483,Z4316,Z483,Z483⟩,⟨(R u60 Z1428 60),Z5236,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2254 60),Z7122,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4602,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5432,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7416 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,⟨(R u29 Z1057 29),Z4829,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1967,(R Z5790 u103 103),Z1967,Z1967⟩,⟨(R u56 Z2737 56),(R (R Z7654 u24 24) u88 88),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z329,Z4099,Z329,Z329⟩,⟨Z1333,Z4989,Z1333,Z1333⟩,⟨Z2172,(R (R Z6933 u16 16) u80 80),Z2172,Z2172⟩,⟨Z2979,Z7798,Z2979,Z2979⟩⟩,⟨⟨Z519,Z4362,Z519,Z519⟩,⟨(R Z1465 u124 124),Z5283,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1735 u36 36),Z5479,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2511 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4666,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1752 100),Z5488,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2516 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨(R u93 Z1083 93),Z4836,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u56 Z2750 56),(R (R Z7663 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,⟨Z1342,Z5007,Z1342,Z1342⟩,⟨Z2183,(R (R Z6939 u16 16) u80 80),Z2183,Z2183⟩,⟨Z2992,Z7806,Z2992,Z2992⟩⟩,⟨⟨(R u91 Z541 91),Z4386,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1477 29),Z5292,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z4743 u103 103),Z936,Z936⟩,⟨(R u100 Z1848 100),(R Z5551 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2552 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),Z4892,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2003,(R (R Z6749 u16 16) u80 80),Z2003,Z2003⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7689,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4223 u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1359,Z5049,Z1359,Z1359⟩,⟨Z2210,Z7009,Z2210,Z2210⟩,(R u60 Z3060 60)⟩,⟨⟨Z567,Z4446,Z567,Z567⟩,⟨(R u29 Z1507 29),Z5343,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z4784,Z998,Z998⟩,⟨(R u100 Z1865 100),Z5606,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2602 113),Z7532,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4027,Z276,Z276⟩,⟨Z1191,(R Z4944 u103 103),Z1191,Z1191⟩,⟨(R u100 Z2074 100),(R (R Z6784 u16 16) u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u56 Z2841 56),Z7713,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4270,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1407 91),Z5215,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2238,(R (R Z7077 u16 16) u80 80),Z2238,Z2238⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z594,Z4535,Z594,Z594⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5398,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,Z4808,Z1030,Z1030⟩,⟨Z1937,Z5718,Z1937,Z1937⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7633 u24 24) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z308,Z4070,Z308,Z308⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z4971 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2150,(R (R Z6825 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z7769,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,Z4334,Z500,Z500⟩,⟨(R u60 Z1433 60),Z5242,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2269,Z7152,Z2269,Z2269⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),Z5438,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u128 Z2469 128),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4686,Z906,Z906⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3885,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1114,Z4853,Z1114,Z1114⟩,⟨Z1978,(R Z5821 u103 103),Z1978,Z1978⟩,⟨Z2769,(R (R Z7668 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z350 u103 103),Z4190,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1346,Z5023,Z1346,Z1346⟩,⟨Z2187,(R (R Z6947 u24 24) u88 88),Z2187,Z2187⟩,⟨(R Z2996 u124 124),Z7819,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u91 Z546 91),Z4399,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1486 93),Z5301,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7239,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z962 u27 27),Z4749,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u100 Z1852 100),(R Z5559 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2556 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4000,Z247,Z247⟩,⟨Z1146,Z4924,Z1146,Z1146⟩,⟨Z2034,Z6755,Z2034,Z2034⟩,⟨(R u56 Z2794 56),Z7699,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4228,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u91 Z1391 91),Z5197,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2215,Z7017,Z2215,Z2215⟩,(R u60 Z3067 60)⟩,⟨⟨Z574,Z4452,Z574,Z574⟩,⟨(R u93 Z1527 93),Z5347,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1005,Z4790,Z1005,Z1005⟩,⟨(R u100 Z1869 100),Z5623,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2612 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z4042,Z286,Z286⟩,⟨(R Z1195 u88 88),Z4952,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2089 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7719,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u14 Z470 14),Z4286,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u91 Z1411 91),Z5222,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2242,(R (R Z7107 u24 24) u88 88),Z2242,Z2242⟩,(R u128 Z3198 128)⟩,⟨⟨Z607,(R Z4591 u103 103),Z607,Z607⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5410,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7403 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u88 88),Z4817,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1946,(R Z5730 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2714 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z4087,Z315,Z315⟩,⟨Z1321,Z4977,Z1321,Z1321⟩,⟨Z2157,Z6856,Z2157,Z2157⟩,⟨(R u60 Z2947 60),Z7777,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4340 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1444 91),Z5261,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2275,Z7177,Z2275,Z2275⟩,Z3320⟩,⟨⟨(R Z750 u13 13),(R Z4625 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2483 u80 80),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z4704,Z923,Z923⟩,⟨(R Z1789 u36 36),Z5514,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2528 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3975,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1119 u24 24),Z4874,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1989,Z5841,Z1989,Z1989⟩,⟨Z2779,(R (R Z7674 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z354,Z4202,Z354,Z354⟩,⟨Z1350,(R Z5030 u103 103),Z1350,Z1350⟩,⟨Z2193,(R (R Z6976 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7830,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z551,Z4415,Z551,Z551⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5321,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7245,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4771,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u100 Z1857 100),Z5566,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2575,(R (R Z7505 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z258 14),Z4013,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1167,Z4930,Z1167,Z1167⟩,⟨(R u56 Z2044 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 Z2804 63),Z7703,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4246,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1395 91),Z5202,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2229,Z7024,Z2229,Z2229⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z581,Z4518,Z581,Z581⟩,⟨(R u93 Z1533 93),Z5366,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u24 24),Z4797,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1894,(R Z5630 u103 103),Z1894,Z1894⟩,⟨(R u113 Z2616 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4055,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1199 u88 88),(R Z4958 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7727,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4306,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1425,Z5228,Z1425,Z1425⟩,⟨(R u60 Z2248 60),(R (R Z7112 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z614 u80 80),Z4598,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5425,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3564⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3873,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1041 u88 88),Z4821,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1960,Z5738,Z1960,Z1960⟩,⟨(R Z2731 u125 125),(R (R Z7646 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z321,Z4094,Z321,Z321⟩,⟨Z1328,Z4984,Z1328,Z1328⟩,⟨Z2164,(R (R Z6902 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u60 Z2961 60),Z7784,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4350,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1451,Z5278,Z1451,Z1451⟩,⟨(R u100 Z2283 100),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3331⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4632 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z4737,Z931,Z931⟩,⟨(R Z1817 u103 103),Z5533,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3986,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1131,(R Z4881 u103 103),Z1131,Z1131⟩,⟨Z1998,Z6724,Z1998,Z1998⟩,⟨(R Z2783 u120 120),(R (R Z7679 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4218,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,Z5037,Z1355,Z1355⟩,⟨Z2203,Z6985,Z2203,Z2203⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u91 Z557 91),(R Z4439 u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5331,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2332 45),Z7275,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z4777,Z991,Z991⟩,⟨(R u100 Z1861 100),Z5599,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2588 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4019 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1173 u24 24),Z4938,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2052 u36 36),(R (R Z6779 u16 16) u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7708,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1402 91),Z5209,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2233,(R (R Z7069 u16 16) u80 80),Z2233,Z2233⟩,Z3158⟩,⟨⟨(R Z588 u16 16),Z4527,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5391 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z7364,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z4804,Z1023,Z1023⟩,⟨(R Z1920 u103 103),Z5638,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7576 u24 24) u88 88),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z299 u78 78),Z4063,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4964,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2128 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7741,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4318,Z488,Z488⟩,⟨(R u60 Z1429 60),Z5238,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2255,Z7125,Z2255,Z2255⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4603,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5434,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3877,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u93 Z1070 93),(R Z4830 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R Z5791 u103 103),Z1968,Z1968⟩,⟨Z2743,(R (R Z7655 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨Z331,Z4100,Z331,Z331⟩,⟨Z1335,Z5003,Z1335,Z1335⟩,⟨Z2176,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2176,Z2176⟩,⟨Z2982,Z7799,Z2982,Z2982⟩⟩,⟨⟨Z521,Z4364,Z521,Z521⟩,⟨(R u29 Z1468 29),(R Z5285 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4650,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1736 u36 36),(R Z5481 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2512 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4667,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1753 100),Z5492,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2517 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3882,Z179,Z179⟩,⟨(R u93 Z1088 93),Z4850,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1974,Z5805,Z1974,Z1974⟩,⟨Z2754,(R (R Z7664 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z347,Z4114,Z347,Z347⟩,⟨Z1343,Z5010,Z1343,Z1343⟩,⟨Z2184,(R (R Z6940 u16 16) u80 80),Z2184,Z2184⟩,⟨(R Z2993 u124 124),Z7808,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z543,(R Z4390 u103 103),Z543,Z543⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5293,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7231 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u27 27),Z4744,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u100 Z1849 100),Z5552,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2553 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3995,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),Z4921,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z6751,Z2030,Z2030⟩,⟨(R u56 Z2791 56),Z7692,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z380,(R Z4224 u103 103),Z380,Z380⟩,⟨(R u91 Z1388 91),Z5193,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2211,Z7011,Z2211,Z2211⟩,(R u60 Z3061 60)⟩,⟨⟨Z568,Z4447,Z568,Z568⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5344 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2337 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z4785,Z999,Z999⟩,⟨(R u100 Z1866 100),(R Z5617 u103 103),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2603 113),Z7533,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z4028,Z277,Z277⟩,⟨Z1192,Z4946,Z1192,Z1192⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6785 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z7715,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨(R u91 Z1408 91),Z5216,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2239,(R (R Z7078 u16 16) u80 80),Z2239,Z2239⟩,(R Z3183 u61 61)⟩,⟨⟨Z599,Z4536,Z599,Z599⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5401,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u45 Z2395 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z4811,Z1031,Z1031⟩,⟨Z1940,Z5719,Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z309,Z4078,Z309,Z309⟩,⟨(R u93 Z1299 93),Z4972,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z6826 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z7772,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z501,Z4336,Z501,Z501⟩,⟨(R u91 Z1440 91),Z5245,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u100 Z2270 100),Z7155,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3317⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4622 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u128 Z2473 128),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4687,Z907,Z907⟩,⟨Z1783,Z5510,Z1783,Z1783⟩,⟨(R u49 Z2523 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1116 u24 24),(R Z4868 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1983,(R Z5823 u103 103),Z1983,Z1983⟩,⟨Z2770,(R (R Z7669 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z351 u103 103),Z4194,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1347,Z5024,Z1347,Z1347⟩,⟨Z2188,(R (R Z6971 u24 24) u88 88),Z2188,Z2188⟩,⟨Z2997,Z7820,Z2997,Z2997⟩⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨(R u93 Z1489 93),Z5314,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z7240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z4768,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u100 Z1853 100),(R Z5560 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2557 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4005,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1147 u88 88),Z4926,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2038 56),Z6757,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7700,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4231,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1392 91),Z5199,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2219,Z7018,Z2219,Z2219⟩,(R u60 Z3068 60)⟩,⟨⟨Z575,Z4462,Z575,Z575⟩,⟨(R u93 Z1528 93),Z5350,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R Z4791 u103 103),Z1009,Z1009⟩,⟨(R u100 Z1870 100),(R Z5625 u103 103),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2613 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z4043,Z289,Z289⟩,⟨(R Z1196 u88 88),Z4953,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2090 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7720,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z471 14),Z4290,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u91 Z1412 91),Z5224,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2243,(R (R Z7109 u24 24) u88 88),Z2243,Z2243⟩,(R u128 Z3199 128)⟩,⟨⟨Z611,(R Z4592 u103 103),Z611,Z611⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5418,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2409 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1038 u88 88),(R Z4818 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,Z5732,Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z317,Z4088,Z317,Z317⟩,⟨Z1322,Z4980,Z1322,Z1322⟩,⟨Z2158,Z6874,Z2158,Z2158⟩,⟨(R u60 Z2950 60),Z7778,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4342,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1445 91),Z5262,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u100 Z2277 100),Z7181,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3321⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4627 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4734,Z926,Z926⟩,⟨(R u100 Z1799 100),Z5515,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2529 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3976,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1121 u24 24),(R Z4876 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1990,Z5845,Z1990,Z1990⟩,⟨Z2780,(R (R Z7675 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z357,Z4203,Z357,Z357⟩,⟨Z1352,(R Z5031 u103 103),Z1352,Z1352⟩,⟨Z2197,(R (R Z6978 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u60 Z3007 60),Z7840,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u91 Z554 91),Z4416,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z5322,Z1500,Z1500⟩,⟨Z2329,Z7266,Z2329,Z2329⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4773,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u100 Z1858 100),Z5570,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2578 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4014,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1170 u24 24),Z4931,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2045,(R (R Z6767 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u63 Z2807 63),Z7705,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4247,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1396 91),Z5203,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2230,(R (R Z7056 u24 24) u88 88),Z2230,Z2230⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z585,Z4519,Z585,Z585⟩,⟨(R u93 Z1535 93),Z5385,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z7344,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,Z4799,Z1017,Z1017⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,Z4056,Z296,Z296⟩,⟨Z1200,Z4959,Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7730,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z477 14),Z4308,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u60 Z1426 60),Z5229,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,(R (R Z7114 u24 24) u88 88),Z2249,Z2249⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z616 u80 80),Z4599,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5426,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7412 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1042,Z4824,Z1042,Z1042⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨Z2734,(R (R Z7647 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z323,Z4095,Z323,Z323⟩,⟨Z1329,Z4985,Z1329,Z1329⟩,⟨Z2170,Z6912,Z2170,Z2170⟩,⟨(R u60 Z2962 60),Z7787,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨Z1453,Z5279,Z1453,Z1453⟩,⟨(R u100 Z2286 100),(R (R Z7191 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3333⟩,⟨⟨(R Z776 u77 77),(R Z4642 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4738,Z932,Z932⟩,⟨(R u100 Z1845 100),(R Z5534 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2549 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3988,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z4884,Z1138,Z1138⟩,⟨Z1999,(R (R Z6733 u16 16) u80 80),Z1999,Z1999⟩,⟨(R Z2784 u120 120),(R (R Z7682 u24 24) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4219,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1356,Z5040,Z1356,Z1356⟩,⟨Z2204,Z6986,Z2204,Z2204⟩,(R u60 Z3054 60)⟩,⟨⟨(R u91 Z558 91),(R Z4440 u103 103),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1504 29),(R Z5332 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7280,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4778,Z992,Z992⟩,⟨(R u100 Z1862 100),(R Z5600 u103 103),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2589 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4020 u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1186,Z4939,Z1186,Z1186⟩,⟨(R u100 Z2067 100),(R (R Z6780 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7709,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4258,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1404 91),Z5211,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2235,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2235,Z2235⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4530,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5392 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7370,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,(R Z4805 u103 103),Z1024,Z1024⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7579,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨(R u93 Z1286 93),Z4966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z6822 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7744,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z489,Z4320,Z489,Z489⟩,⟨Z1430,(R Z5239 u103 103),Z1430,Z1430⟩,⟨(R u60 Z2258 60),Z7137,(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4604,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5435 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R Z5794 u103 103),Z1969,Z1969⟩,⟨(R u56 Z2746 56),(R (R Z7660 u24 24) u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,⟨Z1336,(R Z5004 u103 103),Z1336,Z1336⟩,⟨Z2179,(R (R Z6935 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2989,Z7800,Z2989,Z2989⟩⟩,⟨⟨Z525,Z4372,Z525,Z525⟩,⟨(R u29 Z1470 29),(R Z5286 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4651,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1749 100),(R Z5482 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2513 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34598 ok34598)
