import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s37709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 1153051256509267982) (lf 57349)) (node (lf 319523) (lf 13422362691) (lf 1153049062452035672) (lf 319523)) (node (lf 12953559213) (lf 7822284274044454305838) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1044931880975925296) (lf 2056415) (lf 2056415))) (node (node (lf 1677795335) (lf 3457353) (lf 1153040261929697302) (lf 1677795335)) (node (lf 11611234443) (lf 783709903146827800) (lf 11611234443) (lf 11611234443)) (node (lf 125908377182341) (lf 116561118134336) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 6493884492663606050824) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 3416479) (lf 129757942218856) (lf 14161207443)) (node (lf 4362477615) (lf 8264952078723155656732) (lf 4362477615) (lf 4362477615)) (node (lf 12249124496039062568972) (lf 1130494775330652172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893005) (lf 8781442887394336833544) (lf 893005) (lf 893005))) (node (node (lf 7896026205551489900678) (lf 963857187447791646) (lf 9002893910262034235440) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 1008893184392658974) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 1130538756467507222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 6789140486433576091660) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335435) (lf 3522847) (lf 130851816718356) (lf 1335435)) (node (lf 12148056197) (lf 14228414548) (lf 1153055660998295662) (lf 12148056197)) (node (lf 12953575607) (lf 123156980039726) (lf 12953575607) (lf 12953575607)) (node (lf 761933) (lf 1130538758749208632) (lf 761933) (lf 761933))) (node (node (lf 11476770955) (lf 3178841) (lf 107763280150566) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 864774696439644184) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118210990497927) (lf 1008922871206674508) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 6051198663690790535176) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 711652308504789016) (lf 7305703376888051138596) (lf 99516339626131)) (node (lf 16308936883) (lf 109961632350236) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 10403037198) (lf 14966907023) (lf 14966907023)) (node (lf 140203773485231) (lf 8707754990291166740488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122774184073) (lf 11544059948) (lf 1153052358302613552) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 95669054717996) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9076798002144061571270) (lf 15570526312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 8781532961585907662860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 1153055654958497812) (lf 10000343173)) (node (lf 100617059360903) (lf 6420169582758764707864) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187618913452080) (lf 12080218164) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101321375) (lf 1130531063107223622) (lf 15101321375) (lf 15101321375))) (node (node (lf 94568470126730) (lf 3162467) (lf 135251742343216) (lf 94568470126730)) (node (lf 8707655931444491223180) (lf 9371909843336049639448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101460469257547055112) (lf 698134917183275016) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927751) (lf 1153003977105915912) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230218758660702340) (lf 878297595318222876) (lf 8707908128071660404772) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 774706002426953758) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 1071941932995690510) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 1153051256106614792) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 900818886352986164) (lf 8560181070686570725444) (lf 253979)) (node (lf 516147) (lf 9371810775139363586092) (lf 516147) (lf 516147)) (node (lf 12691792317210438565912) (lf 1130511269615927332) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249059008) (lf 81373390077966) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 7969732112650693017622) (lf 2617368583)) (node (lf 12416491657) (lf 7822131139562495524888) (lf 12416491657) (lf 12416491657)) (node (lf 614467) (lf 1144014369366573110) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 1130534363923857512) (lf 15101305049) (lf 15101305049))) (node (node (lf 1006739465) (lf 3482023) (lf 134153572876356) (lf 1006739465)) (node (lf 131404458762415) (lf 7084324429206577840156) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 1130522262853320712) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 7305649318299359805448) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 1144003926019784732) (lf 1153040263003439142) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130533258775068692) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 7305586270103599759372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990895282651873420) (lf 13087719478) (lf 1153056757691367492) (lf 990895282651873420)) (node (lf 1400987) (lf 9371954890327439704108) (lf 1400987) (lf 1400987)) (node (lf 1008925627771322520) (lf 1130512369261789222) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 82473304375316) (lf 286739)) (node (lf 1368227) (lf 116559171977292) (lf 9076870059731589120088) (lf 1368227)) (node (lf 12684992669) (lf 9371810776238875213870) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 1130534360165761072) (lf 1728667) (lf 1728667))) (node (node (lf 10268778631) (lf 3440973) (lf 96768029491236) (lf 10268778631)) (node (lf 15771984011) (lf 95667712540696) (lf 15771984011) (lf 15771984011)) (node (lf 8412670170696942895236) (lf 9371909865326282195008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 5460875831733246869512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465171) (lf 3539325) (lf 17181769832) (lf 29139004465171)) (node (lf 4362477613) (lf 819740899189112860) (lf 4362477613) (lf 4362477613)) (node (lf 1663175) (lf 891797947766325260) (lf 1663175) (lf 1663175)) (node (lf 15906717924) (lf 7969822176946659196936) (lf 15906717924) (lf 15906717924))) (node (node (lf 31337759301653) (lf 1144003926154002462) (lf 8560181059691454447664) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 9371900839435329765406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 11812429872) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280234678) (lf 7231871351402665394188) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 14362001475) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 972885282054144068) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 129753513033766) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 105563317338136) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 1144031961552699468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 864780748853870616) (lf 8707691955289546227748) (lf 99516339658901)) (node (lf 1482805) (lf 10469605404) (lf 1482805) (lf 1482805)) (node (lf 1835208) (lf 1130494775464869902) (lf 1835208) (lf 1835208)) (node (lf 16040911023) (lf 1153030365385375752) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007063) (lf 1144021519279570988) (lf 8707746009480191049784) (lf 119309428007063)) (node (lf 12953526455) (lf 7822230229749414133804) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 15973179502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884494345342271550) (lf 9076689873965052117004) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 101165136543766) (lf 11074117765)) (node (lf 12416508069) (lf 7379400274593406222360) (lf 12416508069) (lf 12416508069)) (node (lf 141300197728441) (lf 123157382692916) (lf 141300197728441) (lf 141300197728441)) (node (lf 2089183) (lf 1130537660177088582) (lf 2089183) (lf 2089183))) (node (node (lf 3154239499) (lf 3309923) (lf 118759604551736) (lf 3154239499)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 1130485978969063432) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 900805692213452828) (lf 6789194543922755797030) (lf 30238650343447)) (node (lf 134702322573461) (lf 9371720695450234617886) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1130485979774369812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1153055654153191432) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 12080930868) (lf 1153030369411907652) (lf 1269899)) (node (lf 1564861) (lf 954857684640301100) (lf 1564861) (lf 1564861)) (node (lf 119311441764505) (lf 1062939682415673380) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248813248) (lf 1153003977508569102) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 1153012774138593302) (lf 4765048839)) (node (lf 15637881009) (lf 9371657641756916432920) (lf 15637881009) (lf 15637881009)) (node (lf 1663171) (lf 9371909859828724056118) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 140754334580840) (lf 942183) (lf 942183))) (node (node (lf 1225005487863463944) (lf 3277173) (lf 127556637229126) (lf 1225005487863463944)) (node (lf 105015105872015) (lf 9371720694350722990108) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906121) (lf 1071941932593037320) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 1153011673687425032) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782161559) (lf 774706001822973982) (lf 1153052357631524902) (lf 118209782161559)) (node (lf 65424767508519) (lf 8264961087021922041886) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 16845553686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 91268860657676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960965571011592206) (lf 900827140743299136) (lf 9002983994349209714758) (lf 10551960965571011592206)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 1130533259983028262) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 1153012773601722382) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 91269397528596) (lf 1204357)) (node (lf 10773132750418740527108) (lf 117660831105100) (lf 1153056759033544792) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 963865983540887598) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 140749300785200) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3424597) (lf 118758262374436) (lf 110511187370117)) (node (lf 59926403964965) (lf 810731500911099928) (lf 59926403964965) (lf 59926403964965)) (node (lf 47833655336967) (lf 954873077803089992) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 7305550239107557474312) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465157) (lf 3441023) (lf 17181802604) (lf 29139004465157)) (node (lf 106114751783085) (lf 7379562406379015110684) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958087) (lf 1130533258238197772) (lf 1958087) (lf 1958087)) (node (lf 130307833233580) (lf 7969876220142187741192) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 48932092846103) (lf 878297596391964716) (lf 8560262124484747264048) (lf 48932092846103)) (node (lf 9076653868811560468630) (lf 123155906297886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 13153894427) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 7305703363693911605260) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 8707655917696434176020) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 15033172035) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114325167) (lf 7896071253637961613364) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447))) (node (node (lf 5167620109) (lf 3539291) (lf 101166881374256) (lf 5167620109)) (node (lf 130304007577765) (lf 954846689524023320) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 117661971955796) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 6051207670890045292552) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 954846689523949592) (lf 8707755005684329529380) (lf 117110136316053)) (node (lf 33538930286629) (lf 9371900838335818137628) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309199059) (lf 1130511268139532302) (lf 16309199059) (lf 16309199059)) (node (lf 7449976881) (lf 9002983960264349253640) (lf 7449976881) (lf 7449976881))) (node (node (lf 119309428007049) (lf 95668450983982) (lf 9076689898154307928120) (lf 119309428007049)) (node (lf 106115288703129) (lf 7822239236948668891180) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603593) (lf 16510050422) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 9076770938758344933388) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 127553416003606) (lf 13221798021)) (node (lf 11879637129) (lf 85772107743256) (lf 11879637129) (lf 11879637129)) (node (lf 9445602264933595545776) (lf 7896071254737473241142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348696) (lf 1130533263338471512) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 96217938911371) (lf 3260777) (lf 134152767569976) (lf 96217938911371)) (node (lf 34637770711055) (lf 711654508132024348) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906183) (lf 1130494775062216712) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371463) (lf 954852741669879836) (lf 9076590809066900946982) (lf 47830836371463)) (node (lf 134702591025301) (lf 783713201681711134) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679253) (lf 7969633027961332547596) (lf 7852679253) (lf 7852679253))) (node (node (lf 10478164998020038606868) (lf 864791194952532022) (lf 9002983993249698086980) (lf 10478164998020038606868)) (node (lf 2056381) (lf 1144008871808434220) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 1130537657895387172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3285391) (lf 101164599672846) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 7969786155846221561878) (lf 13355786375)) (node (lf 1044936280432230564) (lf 7084324427007554584600) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 55531042086981) (lf 7822320312737077985344) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885))) (node (node (lf 149536802717704) (lf 3252619) (lf 135253218738246) (lf 149536802717704)) (node (lf 8781442908838841073806) (lf 7822203199355556839452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12175328511995280900106) (lf 140747891343368) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 7969822198936891752496) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1130504671606538262) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975260759) (lf 108861046964236) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 105014031999119) (lf 12885450816) (lf 1153049061244076102) (lf 105014031999119)) (node (lf 532541) (lf 7379517380278345973806) (lf 532541) (lf 532541)) (node (lf 12765570287955020955674) (lf 1130538757541249062) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408145) (lf 7969822180245194080270) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 108861583835156) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 622659) (lf 1153056760107286632) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 116559910174766) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 1130531062167699512) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3408215) (lf 135250937036836) (lf 1138699)) (node (lf 59926403915789) (lf 819738700165857304) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9002650693891923230728) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371454885892) (lf 1597475) (lf 135256305746036) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 1958031) (lf 1130538755796418572) (lf 1958031) (lf 1958031)) (node (lf 7449927727) (lf 9002893888271801679880) (lf 7449927727) (lf 7449927727))) (node (node (lf 48932092846089) (lf 94568939356204) (lf 8707908134668730171440) (lf 48932092846089)) (node (lf 35737953558553) (lf 783720898263105580) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 13288824902) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994790460) (lf 8707691942095406694412) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 1153030366190682132) (lf 2483200005)) (node (lf 12282355879) (lf 17046683715) (lf 12282355879) (lf 12282355879)) (node (lf 11806208975238779568176) (lf 7822320306140008218676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523603999) (lf 1130538759554515012) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049477) (lf 3473761) (lf 127555160834096) (lf 95118293049477)) (node (lf 130304812884133) (lf 1143997876692156440) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745221) (lf 139652204838996) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 7969669054559328321544) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283269) (lf 1143997876692082712) (lf 8707836070477622345764) (lf 117110136283269)) (node (lf 64325524299813) (lf 123155772080156) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929188018558074372242) (lf 1044920335231418382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 202317522337840) (lf 9076842994153359736840) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 7969822186296669536392) (lf 13087653934) (lf 9076770962947600744504) (lf 7969822186296669536392)) (node (lf 516157) (lf 7822284272944942678060) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099197104318) (lf 1153049057351761932) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 135249997512726) (lf 1543577607)) (node (lf 15637733513) (lf 6641539518842936737816) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620096901296) (lf 7896107283534492270646) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 193520556818520) (lf 140751985139800) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 10671480967) (lf 3285391) (lf 118760409858116) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 9371657643955939688476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012101) (lf 882790748243132424) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 135249057988616) (lf 16577781959) (lf 16577781959))) (node (node (lf 87421443301523) (lf 1008913529384468508) (lf 1153029267886997542) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 1130511268542185492) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564533) (lf 7305577262904345001996) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572181645) (lf 100066497495094) (lf 9003074065242245660740) (lf 121506572181645)) (node (lf 2056383) (lf 8265105209906579554348) (lf 2056383) (lf 2056383)) (node (lf 8265118743802991411352) (lf 1130504672680280102) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3416479) (lf 127552879132686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 9076626829067826954262) (lf 13355901063)) (node (lf 1044936280432214152) (lf 94568200896536) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681115943859833552900) (lf 12885524544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3187075) (lf 130856380121176) (lf 10134659219)) (node (lf 1450033) (lf 9371729701549977747484) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 7305703361494888349704) (lf 7315742797) (lf 7315742797))) (node (node (lf 6715326495144419672198) (lf 900806791725080606) (lf 7969876242132420296752) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 9371810767442782191646) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 1130531059885998102) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 130851279847436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999903581552459918) (lf 1144021520621748288) (lf 9076897071433748742214) (lf 999903581552459918)) (node (lf 4094009373) (lf 8264961095818015064110) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 1130511270421233712) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 8707836058382994440206) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 1153052356020912142) (lf 155653)) (node (lf 352291) (lf 13423370312) (lf 8781713147352444665944) (lf 352291)) (node (lf 12953559197) (lf 7896071250339426730030) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 1130531061630828592) (lf 1826971) (lf 1826971))) (node (node (lf 4899020807) (lf 3244363) (lf 1153052356557783062) (lf 4899020807)) (node (lf 15772000427) (lf 7822203197156533583896) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276696404162) (lf 9371900858127027437632) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925283) (lf 7231754255613330292744) (lf 1925283) (lf 1925283))) (node (node (lf 14161436819) (lf 3441021) (lf 130857453863016) (lf 14161436819)) (node (lf 4362477615) (lf 98966515908636) (lf 4362477615) (lf 4362477615)) (node (lf 12249124504285601153036) (lf 792718755963994124) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 892973) (lf 9002803816279254106120) (lf 892973) (lf 892973))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 9076680886557006659632) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 10603823134) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 11007123492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310192311) (lf 7305649320498383061004) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597579) (lf 3178789) (lf 134150351650836) (lf 1597579)) (node (lf 15369412773) (lf 14227767363) (lf 1153056760509939822) (lf 15369412773)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 140754334187576) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624254603) (lf 3211609) (lf 108862791794726) (lf 13624254603)) (node (lf 97318390292645) (lf 7822284261949826400280) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503909063) (lf 14227767372) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 6124985639985762959368) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 774708756306296856) (lf 7969786163542802956324) (lf 117108525670547)) (node (lf 12282388627) (lf 954848888547278876) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 16845488142) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 8781541966586139164680) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462613) (lf 11543273516) (lf 1153055656837546032) (lf 101715094462613)) (node (lf 106115288719541) (lf 9371729710346070769708) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 16846225512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640382) (lf 7969885229540465754124) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 90170020102166) (lf 11074084997)) (node (lf 127005338427527) (lf 6641530511643681980440) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197744825) (lf 1144013269854945332) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827031) (lf 1130533262130511942) (lf 1827031) (lf 1827031))) (node (node (lf 94568470126724) (lf 3195235) (lf 17181311024) (lf 94568470126724)) (node (lf 8707709976289488486540) (lf 123155503644696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512069) (lf 698136016694919176) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 90169080578056) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957683957892) (lf 810737553593761820) (lf 1153049058962374692) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 7895981169550786134046) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9003083039456151584776) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286299) (lf 954862087988478004) (lf 8707755023276515573828) (lf 1286299)) (node (lf 516139) (lf 900814488574951468) (lf 516139) (lf 516139)) (node (lf 12691760790363645214744) (lf 891802896575283236) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304291655872) (lf 82472901722126) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 9076536757075279380502) (lf 4764852231)) (node (lf 15637880997) (lf 7895918115857467949080) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 1130537662458789992) (lf 17248821469) (lf 17248821469))) (node (node (lf 3288457229) (lf 3539313) (lf 135253084520516) (lf 3288457229)) (node (lf 96218744414351) (lf 774704902915325980) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638143177) (lf 1130531058946473992) (lf 15638143177) (lf 15638143177)) (node (lf 1621353597059760200) (lf 7969732104954111623176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171548823) (lf 1144000075715338268) (lf 8707908129171172032550) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 9371756724247253647390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 1130534358286712852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416615636) (lf 7969669056758351577100) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8117414155484147122316) (lf 1144014371850010678) (lf 8560262136579375169606) (lf 8117414155484147122316)) (node (lf 2056363) (lf 139649520484396) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 1130522264866586662) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 17181032462) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 6493929535256949604372) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 116553870311491) (lf 1153052360986968152) (lf 1400995)) (node (lf 1564735) (lf 900815588086579246) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130537658700693552) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3457357) (lf 101166076067876) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 9371729699350954491928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276495052932) (lf 123158187999296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 5534662808028219293704) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3359103) (lf 130857722298476) (lf 29139004497941)) (node (lf 401453) (lf 8264961085922410414108) (lf 401453) (lf 401453)) (node (lf 1958091) (lf 1044920335097200652) (lf 1958091) (lf 1958091)) (node (lf 130307833233580) (lf 8707691939896383438856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 48929945346069) (lf 1144001175226966046) (lf 8707755012281399296048) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 8265105202209998159902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 16845766704) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 7969741114352389636108) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1089541) (lf 3326245) (lf 7231916391796985692180) (lf 1089541)) (node (lf 8412526040113556504708) (lf 14362894422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1130522266879852612) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3440987) (lf 130853024677926) (lf 1155085)) (node (lf 130303739125901) (lf 9371810764144247308312) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 15033172044) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 8781316786604770230280) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 83567984533528) (lf 8781532974780047196196) (lf 117108525703317)) (node (lf 31339638579237) (lf 1144000075715411996) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1130500273023090702) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 8560262102494514708488) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094446217) (lf 819750800632234030) (lf 1153029269094957112) (lf 101715094446217)) (node (lf 106115288719513) (lf 98967589650476) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 16846274670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 8560262104693537964044) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 107762206408726) (lf 13221601413)) (node (lf 11208532105) (lf 702645109854011416) (lf 11208532105) (lf 11208532105)) (node (lf 141300197728433) (lf 9371954894725486215220) (lf 141300197728433) (lf 141300197728433)) (node (lf 1826975) (lf 1130538759688732742) (lf 1826975) (lf 1826975))) (node (node (lf 2080497671) (lf 3342691) (lf 127555697705016) (lf 2080497671)) (node (lf 26941189316623) (lf 6420178592157042720796) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270279) (lf 10402988040) (lf 14564270279) (lf 14564270279)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 900827138327379996) (lf 7231916401692590342182) (lf 47830836387863)) (node (lf 103916265447573) (lf 6641611579735509680158) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 10403086356) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 1153056753664835592) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 12080144436) (lf 8560262135479863541828) (lf 1286173)) (node (lf 1548467) (lf 963864884029259820) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 1130533259848810532) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 90169483231246) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 6789194535126662774806) (lf 9597689991)) (node (lf 15637815433) (lf 6420241640352802766872) (lf 15637815433) (lf 15637815433)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1071986464089030764) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 149534520999944) (lf 3342709) (lf 129755660517446) (lf 149534520999944)) (node (lf 131403384938639) (lf 6715398554930970476572) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 1130534357481406472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 6494001586253917896712) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488019) (lf 878296495940796446) (lf 1153055656166457382) (lf 100615985488019)) (node (lf 65424767508503) (lf 100066161770526) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1130493676490096662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 96766418878476) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399830) (lf 105564055633984) (lf 9076770970644182138950) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1071947981182058534) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 7231916388498450808846) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 96766955749396) (lf 1335429)) (node (lf 10773348927599370608674) (lf 123156241842252) (lf 8781713156148537688168) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 1008901980485681198) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1130511270958104632) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004101) (lf 3473749) (lf 129753378816036) (lf 13490004101)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 963880277192048712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 7969633025762309292040) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3473791) (lf 134156391448686) (lf 46732801187861)) (node (lf 12953460911) (lf 864776895462899740) (lf 12953460911) (lf 12953460911)) (node (lf 1630351) (lf 1071941932861472780) (lf 1630351) (lf 1630351)) (node (lf 15906668716) (lf 8560172030501967134728) (lf 15906668716) (lf 15906668716))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 8707836077074692112432) (lf 31337759285257)) (node (lf 1515577) (lf 9371954882630858309662) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 13154607172) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 7969786150348663422988) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 1153018271562596372) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 15033983072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325151) (lf 8265006135112823734324) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 1071964473856475204) (lf 6510338079) (lf 6510338079))) (node (node (lf 5167751181) (lf 3318163) (lf 107763951239216) (lf 5167751181)) (node (lf 103915728511117) (lf 963853888912982040) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 9371909876321398472788) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 6124994647185017716744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626117) (lf 10939990040) (lf 9002902910864219226148) (lf 99516339626117)) (node (lf 31339638464533) (lf 8265105201110486532124) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 7449944113) (lf 9076770936559321677832) (lf 7449944113) (lf 7449944113))) (node (node (lf 828746454143238280) (lf 107214061273134) (lf 1153030368606601272) (lf 828746454143238280)) (node (lf 12416622745) (lf 8264961094718503436332) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 16846340214) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310388927) (lf 1153040261258608652) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 129752439291926) (lf 7231862348606289805445)) (node (lf 15637815463) (lf 9371648634557661675544) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 1130534362850115672) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480971) (lf 3309929) (lf 135252279214136) (lf 10671480971)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 792718755695558664) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 954848888547205148) (lf 1153018272770555942) (lf 47832447049751)) (node (lf 103915996881045) (lf 7822203200455068467230) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237829) (lf 792718756500865044) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679221) (lf 8559928838321111941132) (lf 7852679221) (lf 7852679221))) (node (node (lf 10478164998020038606860) (lf 900819991971561526) (lf 1153040265016705092) (lf 10478164998020038606860)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 123709622493337) (lf 1130538757407031332) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293443) (lf 107761669537806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 9076590800270807924758) (lf 10134610055)) (node (lf 1044931881714614408) (lf 774702703892070424) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115943860034904130) (lf 109964048269376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163))) (node (node (lf 149536802701320) (lf 3277175) (lf 17181491270) (lf 149536802701320)) (node (lf 8781505959783715651726) (lf 7895990175650529263644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 140754333794312) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 9002758780282980319240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532423) (lf 864777994168983582) (lf 8707691961886615994416) (lf 118208171532423)) (node (lf 101717107957927) (lf 7896071241543333707806) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1130511268676403222) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162455) (lf 118756651761676) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 855771350710796430) (lf 13087801408) (lf 9003074066341757288518) (lf 855771350710796430)) (node (lf 4094074925) (lf 819750794793762862) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 140754334040102) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 8707745986390446866446) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 118757188632596) (lf 1335431)) (node (lf 12148121765) (lf 1597516) (lf 9003083094431732973676) (lf 12148121765)) (node (lf 4228243487) (lf 9371900848231422787630) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1130533261190987832) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3424599) (lf 17181212708) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 8264961083723387158552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 9371954905720602493000) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 9076437670186895654920) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 1335363) (lf 17181868148) (lf 86321931657363)) (node (lf 3691421747) (lf 9371810766343270563868) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 698139315632504846) (lf 16040681671) (lf 16040681671)) (node (lf 8523735087) (lf 1153029265873731592) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330428896601853558792) (lf 107213927055404) (lf 1153049059767681072) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 7822203208151649861676) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 16845946950) (lf 135804116164759) (lf 135804116164759)) (node (lf 208914994659388) (lf 7305793435686459179020) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 1153040261795479572) (lf 4630683653)) (node (lf 11745419399) (lf 17047249022) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047702584) (lf 109963242962996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 140754334285892) (lf 15101321431) (lf 15101321431))) (node (node (lf 774704907278172292) (lf 3490145) (lf 129754184122416) (lf 774704907278172292)) (node (lf 130303739076749) (lf 116558433779736) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 8707538817509052563464) (lf 7047274567) (lf 7047274567))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 8781623046772594769956) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 9371954881531346681884) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1130531059349127182) (lf 1744981) (lf 1744981)) (node (lf 202317388120112) (lf 1153049057083326472) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 972878684850667656) (lf 819754099167117364) (lf 1153049060304551992) (lf 972878684850667656)) (node (lf 499763) (lf 7896071249239915102252) (lf 499763) (lf 499763)) (node (lf 53332287332377) (lf 792723704772952100) (lf 53332287332377) (lf 53332287332377)) (node (lf 9408965512754617893054) (lf 8781713105571002810380) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 17181098006) (lf 2617319431)) (node (lf 12416589989) (lf 6715326495137909162008) (lf 12416589989) (lf 12416589989)) (node (lf 1597507) (lf 109963377180726) (lf 1597507) (lf 1597507)) (node (lf 193520556802136) (lf 140754334449752) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 11745222791) (lf 3375473) (lf 127556503011396) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 6420241642551826022428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490495625) (lf 1130511267736879112) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 17180983304) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834835) (lf 10940022812) (lf 7969885243834116915238) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 9371729702649489375262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 1130512368053829652) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 7969660049559096819724) (lf 7852433461) (lf 7852433461))) (node (node (lf 846763051944411276) (lf 963877534855512118) (lf 1153051260133146692) (lf 846763051944411276)) (node (lf 1466539) (lf 117659287601196) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638552) (lf 882796796832153638) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3449251) (lf 129751902421006) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 9002902903167637831702) (lf 13356032135)) (node (lf 1400875) (lf 9371720692151699734552) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 1144019866924712000) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1130538762775740532) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3219847) (lf 134154915053656) (lf 12013707411)) (node (lf 35737416622125) (lf 7084360458003596869660) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 10403020812) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 7969786148149640167432) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7895918115861830975622) (lf 89620801486878) (lf 8560172052492199690288) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1130533258909286422) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 134149814779916) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140077751713934) (lf 109964249628744) (lf 1153055658313941062) (lf 8191210140077751713934)) (node (lf 499757) (lf 100067235512366) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 891809493645049904) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 1153040261392826382) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286727) (lf 3424537) (lf 1153055654555844622) (lf 286727)) (node (lf 417827) (lf 1144024264971190339) (lf 9003074076237361938520) (lf 417827)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1062946279485440048) (lf 1728715) (lf 1728715))) (node (node (lf 4899151881) (lf 3375437) (lf 9076897045045469675542) (lf 4899151881)) (node (lf 11745452171) (lf 7895990173451506008088) (lf 11745452171) (lf 11745452171)) (node (lf 954873085387358340) (lf 8265105220901695832128) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990851) (lf 8707493781512778776584) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 134155988795496) (lf 7748434236364146507923)) (node (lf 401455) (lf 9371756723147742019612) (lf 401455) (lf 401455)) (node (lf 100344827939107644646129676) (lf 882790748511567884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 9076590792574226530312) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 10603749406) (lf 1153029268558086192) (lf 1253401)) (node (lf 135801968320663) (lf 1144001175227039774) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 16845668388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144050111280365782) (lf 7969732107153134878732) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1335443) (lf 3195173) (lf 135249863294996) (lf 1335443)) (node (lf 99517413499013) (lf 14228676692) (lf 1153056760912593012) (lf 99517413499013)) (node (lf 12953575583) (lf 7379517383576880857140) (lf 12953575583) (lf 12953575583)) (node (lf 761885) (lf 891820488761327684) (lf 761885) (lf 761885))) (node (node (lf 11476787339) (lf 3277145) (lf 118758396592166) (lf 11476787339)) (node (lf 97318390292621) (lf 7896071238244798824472) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430036103) (lf 1144030862041055308) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 6493920521460625080328) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 810737553325326360) (lf 1153018272636338212) (lf 117110136283283)) (node (lf 16308953267) (lf 963856087936237596) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 1130493675953225742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 9002902895471056437256) (lf 17114718439) (lf 17114718439))) (node (node (lf 119307280507029) (lf 13087637548) (lf 1153056756349190192) (lf 119307280507029)) (node (lf 12416639157) (lf 7084360466799689891884) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 15838961772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563509310) (lf 8560181039900245147660) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 91269531746326) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 6715317487938654404632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 116560312827956) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587351) (lf 1071965573368102982) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3228003) (lf 107764488110136) (lf 1171471)) (node (lf 8707709974640019669132) (lf 9371954879332323426328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 1130481580922486792) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 91268592222216) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309060) (lf 810733699330375708) (lf 1153051257985663012) (lf 7822230220957885309060)) (node (lf 134702591025331) (lf 8264916051025648255006) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 1130537656418992142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 9076870015751124008968) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 963869287243235380) (lf 8781541999571487998020) (lf 1302683)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 1130512369127571492) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304291655872) (lf 7231799294908138962958) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 6494001593950499291158) (lf 2617434119)) (node (lf 15637717129) (lf 8264852997332330070040) (lf 15637717129) (lf 15637717129)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 1130538761970434152) (lf 17248821465) (lf 17248821465))) (node (node (lf 3288457225) (lf 3539315) (lf 17181474884) (lf 3288457225)) (node (lf 131403384971431) (lf 7895981168451274506268) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564270217) (lf 1062934733338279944) (lf 14564270217) (lf 14564270217)) (node (lf 15638257865) (lf 8707601867903835865096) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615582834823) (lf 1144021518205829148) (lf 9003074048749571244070) (lf 100615582834823)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1130537656821645332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615604) (lf 9076473701182937939980) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302559) (lf 1144014369366499382) (lf 8707836089169320017990) (lf 1302559)) (node (lf 2056347) (lf 6715425586424339398702) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 1130531060959739942) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 7231862345302922264590) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1153003977911222292) (lf 1106053)) (node (lf 1466531) (lf 116561319460940) (lf 9076897081329353392216) (lf 1466531)) (node (lf 4362592311) (lf 109962840309806) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1130538758212337712) (lf 1663131) (lf 1663131))) (node (node (lf 13490004103) (lf 3490125) (lf 107763145932836) (lf 13490004103)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3383707) (lf 134156257230956) (lf 46731190542357)) (node (lf 532529) (lf 100066027552796) (lf 532529) (lf 532529)) (node (lf 1663119) (lf 1130531059214909452) (lf 1663119) (lf 1663119)) (node (lf 130307833233580) (lf 1153022668803866632) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 31337759301641) (lf 1144021518340046878) (lf 9002902917461288992816) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 117658348077086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 12349300792) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050110474928310) (lf 8560036924712169029644) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 872488965) (lf 3162407) (lf 7305703368091958116372) (lf 872488965)) (node (lf 1368103) (lf 1144031961552699459) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 9371765743541136310324) (lf 17114325175) (lf 17114325175)) (node (lf 123160135106716) (lf 1044942876092203076) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 3020005381) (lf 3473755) (lf 135251071254566) (lf 3020005381)) (node (lf 103915728511141) (lf 7822320290746845429784) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 1144037459110920268) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1153002877594271752) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 107212584878104) (lf 1153029267752779812) (lf 99516071190661)) (node (lf 64325255864371) (lf 8265096193911231774748) (lf 64325255864371) (lf 64325255864371)) (node (lf 7718232147) (lf 1130504671069667342) (lf 7718232147) (lf 7718232147)) (node (lf 1144045712696983726) (lf 8707836055084459556872) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 119307280490633) (lf 864786796906020910) (lf 7969885253729721565240) (lf 119307280490633)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 16846323828) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 8707836057283482812428) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 108861718052886) (lf 11074183301)) (node (lf 15637733541) (lf 7895909108658213191704) (lf 15637733541) (lf 15637733541)) (node (lf 141300197695665) (lf 139650057355316) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587295) (lf 140754334302278) (lf 17114587295) (lf 17114587295))) (node (node (lf 3154370575) (lf 3178857) (lf 129754720993336) (lf 3154370575)) (node (lf 61026184060967) (lf 6641539521041959993372) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 16845438984) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 85767007789084) (lf 8707655927592038826022) (lf 47832447000599)) (node (lf 134702859493557) (lf 6715398556030482104350) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530389) (lf 16845537300) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 78074720927756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 13087703092) (lf 8707836088069808390212) (lf 10478020865789331144716)) (node (lf 1548459) (lf 1008900880974053420) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 1071946881670430756) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 91268994875406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 7231916392896497319958) (lf 10134560903)) (node (lf 15637880969) (lf 6641602569237720039448) (lf 15637880969) (lf 15637880969)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581))) (node (node (lf 1225005487863463944) (lf 3162487) (lf 130855172161606) (lf 1225005487863463944)) (node (lf 7010555477762724118670) (lf 7084333436405832597532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 1130537656016338952) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7305658325498614562824) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 7231952435987167510576) (lf 118208171532435)) (node (lf 65424633159703) (lf 9371765731446508404766) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 1130494776001740822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705476960436) (lf 101164465455116) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10551960982613777399822) (lf 105558217089088) (lf 1153040265150922822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 98967723868206) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 1130534359494672422) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 8707655914397899292686) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 101165002326036) (lf 1597573)) (node (lf 10773348923200854310916) (lf 123158389325900) (lf 9003074085033454960744) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 11677564974) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130512370469748792) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490135177) (lf 3539285) (lf 130852890460196) (lf 13490135177)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 13422395464) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 8707502788712033533960) (lf 7852630117) (lf 7852630117))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 135255903092846) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 7896071240443822080028) (lf 12953460909) (lf 12953460909)) (node (lf 1958111) (lf 1098963530625744908) (lf 1958111) (lf 1958111)) (node (lf 1957999) (lf 8707745983091911983112) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 819749701120606252) (lf 9076770958549554233392) (lf 48929945329673)) (node (lf 35737953558581) (lf 139648580960286) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 16845930564) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056427) (lf 8707655913298387664908) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 8707691946493453205524) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 17046683683) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 1130534361507938372) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3375457) (lf 108863462883376) (lf 42334217805837)) (node (lf 130304812916909) (lf 1008889885857775640) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964745) (lf 123159530176596) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 6493929528659879837704) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 10201096216) (lf 9076689887159191650340) (lf 117108525670533)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 972862741193359374) (lf 16309215443) (lf 16309215443)) (node (lf 7315726385) (lf 1153040260990173192) (lf 7315726385) (lf 7315726385))) (node (node (lf 972861642219094152) (lf 11678277678) (lf 8707836081472738623544) (lf 972861642219094152)) (node (lf 12953526425) (lf 100067101294636) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 2097307) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106334) (lf 8707908114877520871436) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3359035) (lf 130851950936086) (lf 1105927)) (node (lf 12416508041) (lf 6346391613663047041048) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151792) (lf 105565330604086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348696) (lf 1130537661385048152) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222795) (lf 3342697) (lf 17181376568) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 8264852999531353325596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 1130500272620437512) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517438318590189256710) (lf 954870333855924252) (lf 7969822193439333613606) (lf 84023517438318590189256710)) (node (lf 134702859460757) (lf 7895990176750040891422) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510599237781) (lf 1130500273425743892) (lf 121510599237781) (lf 121510599237781)) (node (lf 64329148440629) (lf 81373255860236) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 85837127663780156267462668) (lf 900819985864613942) (lf 8707908145663846449220) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 119311307448473) (lf 140754334023716) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326211) (lf 108861181181966) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 7305739397988488773654) (lf 11208351879)) (node (lf 1044936279761125512) (lf 7895981166252251250712) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681079912863791333380) (lf 954868679756578880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3342711) (lf 127557845188696) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 8264925057125391384604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 698136016963354636) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 9076626843361478115376) (lf 118209782210711)) (node (lf 101717107957911) (lf 8265006123018195828766) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1130512368188047382) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 127552744914956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999886538786652302) (lf 1144019869408149568) (lf 1153051260267364422) (lf 999886538786652302)) (node (lf 4094074909) (lf 7822239238048180518958) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 1130504673351368752) (lf 1810643) (lf 1810643)) (node (lf 3490065) (lf 1153029266276384782) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 127553281785876) (lf 1597575)) (node (lf 11611185285) (lf 139646433067075) (lf 1153052362329145452) (lf 11611185285)) (node (lf 8523341871) (lf 117659421818926) (lf 8523341871) (lf 8523341871)) (node (lf 761941) (lf 1130534360702631992) (lf 761941) (lf 761941))) (node (node (lf 5033287691) (lf 3490135) (lf 96768163708966) (lf 5033287691)) (node (lf 90673421184014633310388236) (lf 100065759117336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 139651399532616) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1152999579059339272) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 734172511369134104) (lf 17181884534) (lf 99516071190675)) (node (lf 12282405043) (lf 900805692481929244) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 1130484879860072462) (lf 13624729743) (lf 13624729743)) (node (lf 13503584176538450182190) (lf 7969885227341442498568) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10330573011789929414664) (lf 954857689941966892) (lf 9003074054247129382960) (lf 10330573011789929414664)) (node (lf 1405154423445291032) (lf 7895990184446622285868) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804653068487) (lf 14496784472) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914457788476) (lf 7969876222341210996748) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 8707908119275567382548) (lf 4630814725)) (node (lf 15503581351) (lf 5829873772398985314328) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702576) (lf 954862082686812212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 972886381565771846) (lf 1843423) (lf 1843423))) (node (node (lf 85771370446980) (lf 3514795) (lf 130853695766576) (lf 85771370446980)) (node (lf 6936768500368374268044) (lf 8265105198911463276568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 139652339056726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 8781325793804024987656) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822122132367603810436) (lf 878296495806578716) (lf 9076770951952484466724) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 139648446742556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 1062934733740933134) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 8781713103371979554824) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684850651272) (lf 864790095440904244) (lf 1153051259327840312) (lf 972878684850651272)) (node (lf 499755) (lf 8265006130714777223212) (lf 499755) (lf 499755)) (node (lf 48933972287513) (lf 1130504672546062372) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358772929) (lf 1153051256375050252) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 6789140491931134230550) (lf 4764803079)) (node (lf 11879620745) (lf 7084261376612771282968) (lf 11879620745) (lf 11879620745)) (node (lf 565315) (lf 1008906378532192310) (lf 565315) (lf 565315)) (node (lf 15101321433) (lf 1062977065811017832) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745353871) (lf 3408241) (lf 129755526299716) (lf 11745353871)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 891797947497889800) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879251) (lf 10469531676) (lf 1153030367398641702) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 7084360459103108497438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1130522263658627092) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 8707529812508821061644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990878240020267148) (lf 12215148598) (lf 1153052359644790852) (lf 990878240020267148)) (node (lf 1466523) (lf 9371909854331165917228) (lf 1466523) (lf 1466523)) (node (lf 977398781112287384) (lf 1130511269750145062) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 1153030366324899862) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 6641611576436974796824) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 7896161332227578953792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 140754334695542) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3375485) (lf 135254426697816) (lf 14161191059)) (node (lf 3288719405) (lf 7379508363183486566428) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601153092) (lf 738675560435449868) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 893029) (lf 8560081958509419560968) (lf 893029) (lf 893029))) (node (node (lf 7896026205551489900690) (lf 86866519416862) (lf 8707746005082144538672) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 954849988058906654) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1130534358420930582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 135249326424076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1335331) (lf 963880277192015939) (lf 1153056757825585222) (lf 1335331)) (node (lf 499741) (lf 9371765740242601426990) (lf 499741) (lf 499741)) (node (lf 1827027) (lf 1130512369932877872) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 8707908115977032499214) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548871) (lf 3473689) (lf 1153056754067488782) (lf 548871)) (node (lf 1351843) (lf 1144024269602144328) (lf 1153051261475323992) (lf 1351843)) (node (lf 12685058205) (lf 105564793733166) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1130533260654116912) (lf 2056403) (lf 2056403))) (node (node (lf 9740205143286557491204) (lf 3391821) (lf 1153055655092715542) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 8264925054926368129048) (lf 15772016811) (lf 15772016811)) (node (lf 1026930679425286276) (lf 117660629778496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 1152998479547695112) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3506557) (lf 135255500439656) (lf 1220629)) (node (lf 4362477613) (lf 7084369465202851627036) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285601103884) (lf 1130511268005314572) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315497005) (lf 1153018270757289992) (lf 7315497005) (lf 7315497005))) (node (node (lf 13745439023113) (lf 13087522846) (lf 7969885249331675054128) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 16845684774) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365750) (lf 8707601870102859120652) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597587) (lf 3260709) (lf 17181081620) (lf 1597587)) (node (lf 125906229502117) (lf 14362632278) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 7896026217641687826484) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1130512371275055172) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3359067) (lf 127554489745446) (lf 13624270987)) (node (lf 95119232770189) (lf 8265006119719660945432) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503777927) (lf 14362001484) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 7305577260705321746440) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 819744752580083736) (lf 7969822192339821985828) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 1008892084881031196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843401) (lf 747682759824424974) (lf 1843401) (lf 1843401)) (node (lf 140203773452463) (lf 9076689871766028861448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507017) (lf 1144008874291871788) (lf 7969876246530466807864) (lf 119307280507017)) (node (lf 101717107974297) (lf 810742496027377708) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 16846258284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884026638398) (lf 8707754992490189996044) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 96767089967126) (lf 10000375941)) (node (lf 11879637157) (lf 7084252369413516525592) (lf 11879637157) (lf 11879637157)) (node (lf 106115557171377) (lf 117659824472116) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038111) (lf 1130534361642156102) (lf 14967038111) (lf 14967038111))) (node (node (lf 2080497675) (lf 3260771) (lf 108863999754296) (lf 2080497675)) (node (lf 8707709976289488437388) (lf 139648178307096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 1130484879457419272) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 96766150443016) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 864780749122306076) (lf 1153052357497307172) (lf 1237015)) (node (lf 99517816152213) (lf 94568603549726) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1130538755930636302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 1153052355618258952) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 963869282075697204) (lf 9002902928456405270596) (lf 1269907)) (node (lf 11584834534455200006170) (lf 109962706092076) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441764553) (lf 1130522264732368932) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304291655872) (lf 7305586271203111387150) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 7305658333195195957270) (lf 4764917767)) (node (lf 12416589961) (lf 86871619387416) (lf 12416589961) (lf 12416589961)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 140753058881640) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3288440841) (lf 3195253) (lf 118760544075846) (lf 3288440841)) (node (lf 131403384971407) (lf 94568469331996) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012041) (lf 1130533257969762312) (lf 15638012041) (lf 15638012041)) (node (lf 15638241481) (lf 9002749773083725561864) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879239) (lf 774708756708950046) (lf 1153051258119880742) (lf 118207768879239)) (node (lf 31339772698647) (lf 819741998700740638) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 1130538756333289492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416484532) (lf 90169349013516) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10551816850382935736334) (lf 900825483422752832) (lf 8781623065464292442182) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 7084360467899201519662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 1062940781927301158) (lf 761931) (lf 761931)) (node (lf 3260681) (lf 1153011674090078222) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 90169885884436) (lf 1138821)) (node (lf 1351717) (lf 117653516156995) (lf 1153055659521900632) (lf 1351717)) (node (lf 4362592303) (lf 954858784151928878) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 140749299908635) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10268778629) (lf 3539277) (lf 108862657576996) (lf 10268778629)) (node (lf 24741897609229) (lf 7379508360984463310872) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 139650862661696) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 6493893499862860808200) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3408255) (lf 135255768875116) (lf 46732801155093)) (node (lf 11879702701) (lf 9371765730346996776988) (lf 11879702701) (lf 11879702701)) (node (lf 1827015) (lf 1062934733606715404) (lf 1827015) (lf 1827015)) (node (lf 15906717868) (lf 7305793433487435923464) (lf 15906717868) (lf 15906717868))) (node (node (lf 48929945346057) (lf 783720904101576748) (lf 1153030368069730352) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 9371909846634584522782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 16845832248) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372058511608756486326) (lf 6789194529629104635916) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 7969786154746709934100) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1144031966183538774) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819226783) (lf 864790089602433076) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135))) (node (node (lf 3020136461) (lf 3490139) (lf 17181229094) (lf 3020136461)) (node (lf 97318390243469) (lf 109961363914776) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 17046683724) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 954852741401444376) (lf 7969885242734605287460) (lf 117108257235077)) (node (lf 64324987412517) (lf 116558702215196) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 882790748645785614) (lf 14430150867) (lf 14430150867)) (node (lf 7449976937) (lf 8781623031379431981064) (lf 7449976937) (lf 7449976937))) (node (node (lf 119309428007061) (lf 900827139535339566) (lf 8707755016679445807160) (lf 119309428007061)) (node (lf 12953526453) (lf 819749695282135084) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 16509747227) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358887615) (lf 8781623033578455236620) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 118757322850326) (lf 13221666949)) (node (lf 12416589991) (lf 8264843990133075312664) (lf 12416589991) (lf 12416589991)) (node (lf 869299194305118384) (lf 864791189114060854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 1130531064315183192) (lf 1843297) (lf 1843297))) (node (node (lf 9961448981879698046982) (lf 3211625) (lf 130854232637496) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 7084261378811794538524) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 1130493675550572552) (lf 13490512009) (lf 13490512009)) (node (lf 15638257863) (lf 118756383326216) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 107212853313564) (lf 9002803832771928522790) (lf 47830836371475)) (node (lf 134702591025317) (lf 7084333437505344225310) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1130493676355878932) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 7231763265011608305676) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 1144013269854871604) (lf 8781623064364780814404) (lf 10478164980977407000588)) (node (lf 1548443) (lf 11543347244) (lf 1548443) (lf 1548443)) (node (lf 119311441666201) (lf 1130534359360454692) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 96766553096206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 7305703369191469744150) (lf 11208302727)) (node (lf 828759099600830600) (lf 6715389545532692463640) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 46734412161093) (lf 900825483691229248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1099008059235991579) (lf 1925349) (lf 1925349))) (node (node (lf 149536802717708) (lf 3211639) (lf 134153707094086) (lf 149536802717708)) (node (lf 8781505959783715651750) (lf 783712102170083356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 1130538755527983112) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 7969741112153366380552) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 810734798842003486) (lf 7305739412282139934768) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 864777994974527518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 9076843028238220197958) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1130537658029604902) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 1153018271159943182) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 107762072190996) (lf 1138823)) (node (lf 10773348927598900822020) (lf 1335372) (lf 1153055660595642472) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 1144009971320061998) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 1130522266074546232) (lf 794717) (lf 794717))) (node (node (lf 900803497552822404) (lf 3359063) (lf 134151425392676) (lf 900803497552822404)) (node (lf 59926672416781) (lf 7084369463003828371480) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 117661166649416) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 8781289765007005958152) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 17181818990) (lf 83418980840614172431630340)) (node (lf 105564995961004) (lf 8265006121918684200988) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826959) (lf 1130537656284774412) (lf 1826959) (lf 1826959)) (node (lf 8523735147) (lf 8781532959386884407304) (lf 8523735147) (lf 8523735147))) (node (node (lf 48932092846101) (lf 864785697394393132) (lf 1153040263674527792) (lf 48932092846101)) (node (lf 31339772813337) (lf 7084333445201925619756) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 13288128539) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994790492) (lf 1153018271025725452) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 7969885233938512265236) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 17046986878) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 9371810779537410097204) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 1130537660042870852) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3408225) (lf 118759067680816) (lf 95118293049483)) (node (lf 130304007577741) (lf 10201169944) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 9371954912317672259668) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 7305586267904576503816) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136348821) (lf 13087473688) (lf 1153030367264423972) (lf 117110136348821)) (node (lf 64325255864341) (lf 9371909845535072895004) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130522263255973902) (lf 14430134419) (lf 14430134419)) (node (lf 202317522370608) (lf 8707908112678497615880) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 972878684850667668) (lf 11677491246) (lf 8781623057767711047736) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 864785691555921964) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 2097403) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099733975230) (lf 8781695091172493295628) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 134150485868566) (lf 1006706695)) (node (lf 15637880999) (lf 6420178589958019465240) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231119024) (lf 9371810780636921724982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 193520556818524) (lf 1130538760896692312) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 96217938911367) (lf 3244399) (lf 108864805060676) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 86871887822876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564270277) (lf 1130504670667014152) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 963856087936163868) (lf 8707745999584586399782) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 1130504671472320532) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 7231790286609372577804) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386137229) (lf 900827140072210486) (lf 1153049061109858372) (lf 103914386137229)) (node (lf 1564827) (lf 9371900847131911159852) (lf 1564827) (lf 1564827)) (node (lf 123709622395033) (lf 1130500274633703462) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 118756785979406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 7969822184643240591382) (lf 11208417415)) (node (lf 1044936280432230536) (lf 8264916047727113371672) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115941660810297348) (lf 963875879145537600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3449251) (lf 129756868477016) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 698139315498287116) (lf 15772246155) (lf 15772246155)) (node (lf 893035) (lf 7231916385199915925512) (lf 893035) (lf 893035))) (node (node (lf 118209782145159) (lf 878307491057238046) (lf 7305793455477668479024) (lf 118209782145159)) (node (lf 105015777091735) (lf 105563719991326) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 1130522263792844822) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 129751768203276) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 999903581552459926) (lf 1144019866924638272) (lf 1153052359779008582) (lf 999903581552459926)) (node (lf 499765) (lf 7896026214343152943150) (lf 499765) (lf 499765)) (node (lf 1810635) (lf 882802294390292528) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 1153030365788028942) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 129752305074196) (lf 1204363)) (node (lf 15369347237) (lf 139651063988300) (lf 1153055660864077932) (lf 15369347237)) (node (lf 8523341855) (lf 9371909855430677545006) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1130537659237564472) (lf 6241820701) (lf 6241820701))) (node (node (lf 9597722763) (lf 3539287) (lf 101166210285606) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 7379562404179991855128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 963886874261880908) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 81372987424776) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 702645109250031640) (lf 6789194542823244169252) (lf 117108257235091)) (node (lf 12148170899) (lf 7822320292945868685340) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 1130485979371716622) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 8560181037701221892104) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560971784) (lf 1008900885470511148) (lf 1153051258790969392) (lf 10330573028832560971784)) (node (lf 1405158271937331224) (lf 8264925065921484406828) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116066455) (lf 16846094424) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 8560172032700990390284) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 1153049057888632852) (lf 9463472261)) (node (lf 12282290311) (lf 6346382606463792283672) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047669808) (lf 1008905279020564532) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 17114603743) (lf 1130522267014070342) (lf 17114603743) (lf 17114603743))) (node (node (lf 94567463469188) (lf 3539297) (lf 134152230699056) (lf 94567463469188)) (node (lf 8707709976289488486564) (lf 117657945423896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 139653010145376) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 9076473698983914684424) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957885309074) (lf 783715955829489692) (lf 1153040262869221412) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 6715389548831227346974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1130533258372415502) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103080490516530) (lf 9003074032256896827400) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 237595) (lf 900818892459933748) (lf 7969885260326791331908) (lf 237595)) (node (lf 499739) (lf 105564659515436) (lf 499739) (lf 499739)) (node (lf 53332287234073) (lf 882795697320525860) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249059040) (lf 1153052355886694412) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 7305649325995941199894) (lf 1543626759)) (node (lf 15637815461) (lf 711652309108768792) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 12214435894) (lf 581699) (lf 581699)) (node (lf 17248821471) (lf 1130533264412213352) (lf 17248821471) (lf 17248821471))) (node (node (lf 783713206178758790) (lf 3457393) (lf 130855037943876) (lf 783713206178758790)) (node (lf 131403519221927) (lf 6715389547731715719196) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 1130512367248523272) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 6789140484234552836104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301511) (lf 13087506460) (lf 8707836071577133973542) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 810734799445983262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1130531059751780372) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706483601589) (lf 82472767504396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 990895282651873428) (lf 12214362166) (lf 1153055658179723332) (lf 990895282651873428)) (node (lf 2056371) (lf 123156845821996) (lf 2056371) (lf 2056371)) (node (lf 1008925627905540248) (lf 891803996086911014) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 134149948997646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3424585) (lf 9002983967960930648086) (lf 1122313)) (node (lf 11745468587) (lf 6715398552731947221016) (lf 11745468587) (lf 11745468587)) (node (lf 125907571875973) (lf 8265096213702441074752) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3391869) (lf 17181638744) (lf 12013723795)) (node (lf 3288719405) (lf 810733699934355484) (lf 3288719405) (lf 3288719405)) (node (lf 12249052438445024641036) (lf 747682759690207244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315693645) (lf 8707655911099364409352) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026202252887867526) (lf 107212987531294) (lf 8781532981377116962864) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 963857187447865374) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 1130537656955863062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 17181016076) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 963880284506996808) (lf 9076843038133824847960) (lf 303139)) (node (lf 12953559221) (lf 864786791067549742) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1130522265537675312) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 9003074035555431710734) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p37709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125a9b4c45f00d212629b3c05b00d23c929b2c82711d323644745363863a0f9a9b0c2090dae1a229afd2630fc54d76080858b0a714d6e0359332904b20949acc8fb0fc94d5e93188cca6ab21c447c87e2a6a709fc17653519c3e0ccc6b2489191ee22429a7c46509be0114244534d8d121e4c3a3860e91ff23fc3ecc7d9116e19529a5c6170f2d11d622e8474a693117c249534790464d1647c8870a68707fc10a534180da025a99fc27104f208ec04b533d87ee1e6299dc6cb0dd14ce619986930072085a99bc69109721b8a99ac39d105a23e4427533384fe029406f533182c6191c0fd40c38c9a10cc3dc40c18182003c0615269885649a2992d3250ca94cbe3c886450f061eda996c1c1082e05240f55317881e4c5a995c3fb0e0e1e72994c3f10c2e18bc993c657264b10f4991c8bb117a218a2f3c1c503ed116631f84588a0f09fc18882f28a0314042f38506a6431884380925288b31e443de8145884e1ee209fc13f0022051222bc4590792115a98fc04f09094c3629b85130b454c2e05180bea5db166c307529f8cae214e3d38805a48a22d23e8c311253d157647b880485bb10c43dd40838d46120a002c05900b6017402b80830102039c976855d1faa413485a90a305ba1f4435a80048f9f1a4c10a400584a643a40028001048e093c84790c70d261f3a3e8c05504a643a410480050002093c12290c7048e0e1484790f10d261ae43e7c6e3119e23443e787d1104a214c10a839f051a10d418b455d80b2015c2ae85131f854be623392f88abb157402b8513105714447ee455d80b6015c985855d261a094c2898fd88abb4c2c040808300b6015c415930d08ce015436e92cd0a2615742548169155d20ae98592ed0106016c02b930d05ba157411c8c5a8abb130c7e9882b048e3f2a2a7c54f0aba183a171c0a505c6037a979c37d0f15001e003800125e54c7619283e6a6370c741c45319809e050298bc3f10879214697e8850a62b23e44665313a45a2ca40598ae6a62303e40bf47bb8f221eea987c8d910a54bb6976836501ce020c02d805d00ae015400280011faa42d485182dd0412091433686770d6a1b4412390e9211e1a4c37188cf0f9e209410a828d05321c3487552ed80b6015c976930d8a263f32976c05506ca4b34073805b00ba015c98692ed25a6144c2888253061e3f747ec872f1fb61aa4389530d86ca0154966808300ae4c2c16f82dd04a6091c7ee8fd910563f2a985c0e700ba015c969530988ca122a983c465040e014401453058d52120a980d3010dc54c0e284850f0b32183a6a0cd431a82183a980d2fd119d4bfe3588051090d21b6459886ca5fb23ec41252fb8e821e2a97cc593099612a297bc0fb07cd4bd607c804d06ae050295dc5910f1520ae35b8691000a000495d86e30166235410a87d78fae20aa054c1c901514bce34886e3257211da452c8d911494bc619b8c44a5bb144c28882f28fc3208432b87e1117d205e96e8816a5df1c5417952ed9fa642cc16e90a0a5d71e4412286d70db61eea974c20904894b9e07f8178a5cb03e40bc52378c5248da971c27f061e0bca970c72b01ba0bca96fc40903bd4b7648688b4a5b704d40918028a5b3047c0978028a5af09fc17941df8c56077a96ac89d0cad4b4e7e7851321694b4632581c501ba07e2967c7910c921cac3dc52cd84121b7412252bb8d6e4aea961c1c325851fee46c87faa5971d043b152c991f621aa44bc90d112d4b1e40688b6a58b240441d489da49e22da44dc8bd11391f6e3ed889aa587100c0f052c18626114295fc86d116620a295ec4012529228e2e1886b11f6228a95dc00700021a4423a86e3257321ac47d88cea56f1bb438552b586264a72959c90b0e6d4ac642388f712054abe13f82eea55b1b3437452ab8d421d9433c86e8a55319b43c352a79026241a952c0ab0dea4a52951c6d30f0d242e485890d11b5237e9408703120a1cdc3eec7dd11bd4a061fc9280a543491447e529f8802113a94ec3b5089d4a6e1d8923e87230e4494cc3db05ed4a5e105820d07cd4a5613f82c2a52705a40da5291a4f210ea947c85f101b2404406528da4f210e23fac86301de1f7e3ef87f4a517086c20282bca51304040fb528788d211ac30752858a561602928d2510e754a0e186843ca503189493fc7030f3949f618e827f080a0f9a93dc1bf0c4a074293cd24f10bd49de203927582521102939c1e103ba101c0a0527185b20f141b8526f875a06ea936c6250f3549ae09881bca4d307140b081f6a4cf1ab424452659046498e47c882ca4c302ac0774913922e10e4432c7e110c923063e688c10cd521163d3891311c2211292fc43108461f0292ec2d911b6210e4868842a4b703e40145259838a07e292bc52f0acd49561108274a4a71cdc3ce925191ba493e48088fea49b07041868411087a07b4925c85d2493243440b5247922a207e45e881ea48b2434485524387960e22920c3af247f0ffc227523d880a0afa91dc43d2473242c486885ca46f10240f05235881e0fbc0df82fb087a02bc43181d310271f7c4095233837e02bc0e9923181de48be40689010fe148b605780b1179d077e0e1812b03bd48ae33f8677038a07dc0b181610f1511060e181de887f11041dc843ea45306fc30c83ef03a1489e0e08633082207aa32dc0950379196632d85e30cb1) (ReplayFast.packedGroup 6 0x70c91b4105838e04123a6c7930e990a2e105828a8f6b1e443da47b78f221eda3dcc7910f71076e0e181da83bb070c0ee41e38386078a115c2070455121623284848de71e5437944a988ce12a2193c20d064d14e6235853883eb07140fa41fb838a07ea0f9c1c503e549b61fe926c890f1194243448388ca120a94fc649253d23be36c88eea65f10b499740c38f22030a966c07b25994bfe23292fea8ff0f6c1ea838889271aec22f93f1092551f629785a0a8f70564014546f897251baa3cc62b028108d635e820126ae08d2163c4f50c1d0b0616083cd058d4f8e01d93e2a8ef007c05d531589a6119c2c8838e905b1aec4169315275d51d63549434a4fb10a493e54738652050241bc85b106d21c62fa85a0905b080422f882d10e208d424c83650ade05faa30c6d328c116a635d85a8a8e31aec9cd546f80764cdc95c93e2a8db4dcc9abd3570dc551ae30285aaa7c7117434893e291ab016c37188d528b9516622f9458a8d303f430745518abe1542a33c20105a608ca23bc45d08ed519634786e2a8c7080411a543984021af4a1c540d840250a4169940ca6df1aec9b754618f561e129c6c07704120e149c6545f8d76125aa2ec02f032a021aa2dc0d5005151662ba8498a7db08049f654578d7a5052a2ac0a30c1d514e34793aea8571bbc30753c58dda1c2246ac8d50fd54a7e39582dc90d721ac043459d8b3a50aa47dc8370cd6216c46544d180f213422a6c54d0c1d1486290860e91df119c03c859f0951230e03293c4900318c494f40098d7e1bac3bc88ef11ea23ec42d88c3100219ac0048156a8a3064c19b933586d24cd49b948d791e2235aa27c2d317f521563518854a89b4dcc39e88eb906e1d7442d88eaa82f192494348558ab2505a3ffc90d10aa0f1a3f3c7ff11b21f9a263c6cf098d512e2028360a82b0804a0a449588be1252a24c3672831511e0d694098082025a450c87111f222842e1456d80d25024a0c45698ad217d42b6543180d250c2a22c06926e65026a048836a887100415e5441a7fa4fa2244c465091150fe31581dca87b18142ff85a0a877190c07e85a28ffb23e43fe543986ce08d2a1bc6050b4150d6232804b090d50ce1a5834307cd50c6a0393fb26e5502e02e940b010d4dce1009372a85f1d243c353cd8ade1e220fbc1f7272d1346367846709a24f32a16c45f06da4f6ca0c93fba7f621e2263c6a3098d50ae2cb860e85670acc43854298d82125aa13c16903750e0e02e940686ff0dfc1c183e6a84b23ec461866a91db23e447654238402016c9b9c6c726e5131e26386e8a84311740198476a623068c988541788ca505a9f5d3eb0e11507e4068818a6b30a1c1f3486ba6b221aaa0ec1d70285506e01993e8a82f013ca0b541984021b2411a47d98be21f64454541789ba1222a0ac2cb0465504e22f82010d9208d424c941186ca503e2b7878aa81b21e49fd8232a8171faca04c85b10f64daaa03c45f0d8a15cc24c5405886619342f3540391a61b8aa00c367066e4ffe99a93c6856723e43f18086854b0acc15283e6a7fb4b2443945a98b5220da9fdc8b310691f363e68868a7f31b4c3d5938727ef19fc39653f58d1a1b8a2c7c58f27e7162c30753f18dc64fbe9a288cca7db0b3411953eb8cfe1d8a9f4c45d0d3214f423b45a990b621ec24b45a78b4e17f42d453e78b924f9629785a4a7c714fc23b53e18bc212742ed53df8d5a155c9a7526788ca499a001c05902ae000c04353dd86da4f1a9edc6c50af612629ecd3af00ba234c9ebc0870fd322cc3f4438f8db201c4254438d871a0f4c1c753d5807e4e4a99cc1ff26714f4e3b183210e254f1e10093c6a7a305fc00880968fdb23c43f653cf8d0a19e49e6c59309514f2e008800d02f14f26006817aa78f1af40328234a78b080407a818906ce08d40ab883306c723643ff435f86c60f2c1af53c3838218c420f87a5248e07aa9e0c643093a16829dfc12b0c56159a967c431259d4ef626c93bb8d461ba29dcc3f107f62e920c0c181202a065486441818326066480d417d830200640be53b7a236426c19d9026a76b104431993248edb1db480d90c90312413a3b6c76d202a0644804476d832e062c824476781f204ea389c76d0ce21d9a387c7130cde1c3a9d9c62101664cac383829f2763241441ec8e1107921064338840a75f1aec37153ad8d6208aa2a8c5510c1d4eae376872ca7531d043b253a78e824e96356876483f30f3c1e4864103f14e8e0698028848b10ac2178244a74310a41c3539f81f205ea9c8c66d0cde1cb2422c84505b1235642d88d490774e4441d539d8d7a01a4371939b8f9a233210ac1ff006a0a6410a539981f205029cbc09f01bd4e56321860ea727027c05f478d8f221f0a3c4c7890cf21e329c8c901121d4a260e292890c1d4e160919384a71f08249c6c6db0489141e211850683ef192c0fb538b879a0f549c4c31508a9245e48b8859878e219c42c484d86e2244447b884ca70f1b4c3d5878689171194356848b0c56158422053858c5611029c1c791252d4e0615f82c7050202f2968c42f25a14dfe3c38785070a168a0f0c1c303c14df6211872ca6f7027c05e53798392070c05e48e791f6239a9bbc20b050200a29bad241076a04ea9b9c36904694dc6211844ea6df1f8c3e6c7cd10e2125a9b6c01b0d114dae364849788be)) (q (ReplayFast.packedGroup 6 0x205444a5583876a02240dd558182520d72abfc21b06b555f63ee8738aab310041889558aaf714bc2d155798e9e0d72abbc63b0b9a199aabac10706bd55ce38d92b2aae31c043cb556f8b9a12940b385a6aa8719c4aa1556d8c7a199a959d2b30f4d55ae4438502aad319049345567883e1e9492381eca563042c0e8433fa5620cfaab2c44f2ac70f5415f5561884e1ef422a555f8bd6140aaaec1370881556e42b8914aab3108c22a55578c52523aaaac7750f49554e18d87feaaa318ecaa841d582260752aa8c5c50ccd553e44588109137226c48a554d90b6241aaa5c9051116140aaa4c2bd05061c22aa3c04f2819551635387652a8719fc384523f88420e8c91f5541828e1dbc1c5553f84720bb2a9ec629258554ee31481e0aa7310841d58452aa6f07b4a9ac0ef20cf1fcc40e4eb7a0ce3adc03480671d653ade8338eed00ca3ada833c05900b60174833535580b612d4364808726aa1262a40c4d52901476635086a323b154ce01e94f7257e4fa2a98c0470286070c0ec860ea4b701cc92d552f8d9208caa96c0fb064d44f603a913caa57191c2f34005800a021aa94c0330332549e43593e8a937150ca4d54998ade0d94a4c55258d62135ca1a55238d7a1b8aa90c6bd266d547e33f8768aa3b1ffc41c829eaa171ac4a8554738d3a51caa8dc64724b11d163a28326a83b011ca0e457d913215f2a8cc04b0909525e2629496aa2f1a3ca8ac02f032623e2a89c69329d95446358805126111bc6378828aaa1f00cc043550d8b261314975550b80a21222a84c5090b1b16342c3860e822f045c10b54038fd2500aa83c2d328a154162619434aa07061c04355018ab24c7aa7fc5530a96143428b860ea9fb1a8c26c9434a4cf013c93348a79116229a290c69b29d9147628e8520a7db1b0c9f654f7866a53daa7dc6a10dd153e634e8474a9ef1a6c10b54c5863a0e2a428c8510739045ea628116a9eb14fca6a54f381f2179aa78c6c3046553be0d39340a9db00d41499342a9d700ec1998216a9d315bc24d54e780ca0d9ca3148a9912222a2a6ec03d095e537410b54c9a992233aa72c31d08520e2aa71c5f30b4953860ae8104a9bb4bf446793aea72b14bc9ca486f807a1a74a6e83330faf21bc3eb8216a9bf01a436493eca9bb14fc23b54dba94a208aa6cc333267221441d054d780860b02a6ac69d26864afc23b54d38802113c1ea82c2a9a351642ba88a0a99f1af498054cda6721a4c98054cb8c861682a64d2fd042d531e32585e6a98b1fec41354c38d7a5282a39c03d08ee085c29d947290970f1c4258370a9831f243df84430f7552fe3648069059a4f4289ec2eb0dae4ba2831d0630aea44f22aac02902d6037a2a6c5550a9951660339458a97b0eac22754bb863a0d62a5cc2870d1152de2b09308a96b19dc38451358de20284145505fa26a417aa59c42708a952c62128454a95f158c0a054ad884a4cd2a55c42d07cd0dd61ba817ea8730194a1c54a98c4e1592a53c8cd294b4d149b553f18d76125c34893f0a947193492c54a18d221b8aa4ec0f9293a15b2a4fc691046952761b2817ea9371a6423b5499a8c64fec24c54978ab21222a4ac04529271a8c2435491863a0d6aa47c4030881523621281f2a27b15ec89e5063a0c215cc831548b885607caa44c3670ad9521e18f8104a26b15d42bb9134a90b19040fa5483a11e42442ba9042a4cf1584933548180e249ca6e1cdc31b8a183a1c8c429072151b632581f4a8af01b49bf545380c2515aa28c6bd0465512636a84a8a85b4feca0c541380c64f8a9e8d3d126d550363548486a7c74dac36482cb27a14f6e3209258a7b318a40ee53d190f620dc11953b38c9610cc92c537f82f605fc21593358c964962975c6dd095149ce36784a8a46701a4a09490d8db64dfa480c07327a123e625b93d891ef070c93948f387f248ca478c6bd28d92396360940c91c3016c99a48d987f64eca465c20925d523262599452918f016ca2848c580b6505245ec069285922ee22f93da916701a4a2447cf83fe1f3a0e8c1bf03a1079e0e081e683db07040f6421383fe084a10cc1ff043108460ff8210842f07fc10b41d3837e074a0eac1bf03a907360df81cc839f06fc0e7447388ba11ca23cc45d08f107be0e081ee83d707040f541e9838207a211bc201046d08be100822e8933117c24c4233840208ca118c2010461126e22f849a90cf12e49f1482190ce208240ac86710291fde43387f690af22f442b488d917a22ea42dc8bd1119202645e88088fab216c3ea47eb90b61faa3e9c8b30fa521e6459887891172384445488191c222023f9c8e10fe521fe47b887e908f23dc42347cb92021f2a1e3c901078d221e4808886910724344414849921a2122458c8d911e513c647884f0801723e4005473f91ca1cfa335c8cb0cd522be464866a915b231c33548ab918a19aa2f8c8b10be122a645585f0914f22b42f84883914e17c242bc8af0be11f2e45485f089e3220c27843c790ae0f1a005c7cb00151f4e3e9800a8fab1f54005543f838650faa14c06328514f3e03c93cea83301a4a0c438f88ce0e3a1c1c4b5070509161048244a75b081c9d642158d2e08529aec46b26b94dae034936aa6630714998531f88ca4c7a3e8c4230fa105163c88144a60b1194982408388ca020a97cc07925f10b8e03a82e2a46f) (q (ReplayFast.packedGroup 6 0x1c341328cf48e1b07240e3962d00521a0405a870d19f607240e3962d0052119c05a8cc11b1218341f083cf0c060f5c15e824b04c227a44d78e292c2a14640718d2e93d327a428c80e31a7127a6233860d07c2180c1eb8e28935f119c1f083d713d20bbc6818d09135e12bc70249e988ce0f841eb851905da27a425780e31a6527a61e783d7135e0c0c22789e8ac5b02d41f083cf040e1a0c67a56158d52011426d848699ef33dc6c94e2985de340c2924d0f838e07242328045005133d615e870c998333d46d08e291b120f841e783d72c2a0af46878cc1049a0bbc0718d031985343e6878d88ac57364c2588d98ac530f3c1eb844eac2b1c3c05a4e6b8cee1ba271ed265046538a605a8e6b2c525852712ce25096a12c47144e259c4a12ec71e56298d3e4adab0accf51b414f8e0269614a60f15bc6ed4e6b816a0f3c1f08e5d857a1aac9e24de78e5a337628c82ec99b3144466c84bd096e379a66cccdd095e33626d4c7331b5138ce3998e329c0b1ccc7224d138e66362267acd8919961ccc7028d130a3233d2702cd8901ce332a6f5c4d70aae120a67ac0e501ce33d26f3c5111c49376e02e84989b931bb49b04dbf88ca119c2754d3d8d721b8a3e6c7cd08ed34563548d0b89ae121a682c05d19ff06640434cfd8cee1c424d9c69f09c61ba249ec1c707ae0f740e2817b030606a41c440b59b1236941e783e1058602d449e8d0f199626cc0228d93052e33fa67bcd99095e36824d9ccc1008a010c0208d3d0e6a342c4d986cb09ce53ea4d9ccf719fa34141e785fb07ba182468a83610ad626ca687c0e719f511d627d84bd08e933fe27d8bce99cb1b2c9de4ba9809e159c04149b38a860cec5d449918c6657fa49ec7311b5102d60e381c9127a33fc1038ce50052264405a82971b9102d61f081c307ae343c7358dbf05de379c16689b3016a25026dfc24d0e6639724c8cda5079e0f8416181c9038e33fc103802919ca083c49e83d71b7e0bbc4c84cff927a0f3c1f082c3038e0f5c0e48cff1a7a376c1778209134a00a26edcd3d13232644681860d038e180c0e48d09041200a423385249b931cc46894d3d9a7a58a46874d3d85260a5c6e44d099a120b3c1658dea9a13183430185fb0c12349c1668d409a0707240e280de99ff0f3c1f082c31c0a33fc681493d879e0f84161893d1c0a340c6728cff9b760a640e381c91a7a13ec6fb84650052082433a848709b613641394ce59a0638141e783e10586071c0e181c9040e4c1c0148df709f6266c057894e927b0f3c1f082c3038e0f5c0e4893d19ca1464176962b040e4c1c01484671bb633fc67a8d051a1201849f184af0962342c1328cc09bb70a5c6ed8990ac570f5c1e783e1058624f428c82ed19ca58acb164ddb9a7a13ec6ed82cb1a5d58b667f8cf519fa0b2c14a8990ac570f5c1e783e1058624f428c82ed19ca0a5c18289909c5b104421d4d3d838e07244cc899b00513396687851901c634f249ec1c7039208240148e2d1a1e24f46e4824b01ce339249ec1c30526266c058893c9c5b36fc14a8701133536fe232962b052e266c27d8dbf049a1cd4716562b99fa093439a8d0a9323071c0e48991131e00a2b14c29519f9589e0a581e8ac4b15cc4509406ac4702d40e9562184720eb413b561f8d521a9c2b140a78c56029c04f860f07a20782b0ec6192561586e0b68173005158662d385ab0a5e1782b0bc52f0b8e1592b0ac3572bd9584e14282f2ac2310ac32381750bcd583e33c866d0ed1583630c95f6ac17191c0b181f4ac13191c0b185e6ac0f1864afb92c70ca9581630c95f72c074b1c32b56018cb203bc3fb88beabff07b4150c8170ca90a7615083bd053957f62e495deabf74914924841f2b9207b438a80c50a4951ae321946b0a4957e62978643093a171c9e085a327871dbc0a393c2abef0fe405781d2abeb18c43198b788b13162430755f3885a57c632487b6abdf04a41af55e587da0becaf255ed8d5e08aaaf5c3ad047e09baaf4c643094a149217ac72b05e30bd41ea82f0abcf04aca1f55c1880e5702995c61511fe4caaaf2c27d053d578e11c838cab971e0cae555e198760e5462d55df82561592aeec23928ff51fc17755db8c5249da649cbc50e0a324a91cd2390f495766179824f05ed575e21387bd2b9d575613e82fd11b1574e213844eaba314dc08252b588464ad2ac5c6290806110421387bd0c7e562c22955cf87fe0ec422955cd91de4bac1c455a3ab46240aae5c1690715572620f86390f4d571e31f8666ab8b19140a255c389ea02a2ae0c12903b555e60839578aa3f1a9ca8f870cab7f03ec0a053f78cf24fdaadec6210f39547613e951cab7703f4adcc7470a7156de1bc807725c956d63a4952cab670ffc22952ef818a4bba41cc7ff10720a6aad8c649028955463139550ab5f1c6c3d155ad84720bbaad5c40308a556a642182d8ab4f09f417f829eab4b1884995433f8eb60cfaad1c8910a9122be12093a08fa71f4c45755a188261e92a5ec4212979567e1fb875b0f3555ae44d8580a5674acc39b85eb2ad62372acec3a9089d566e10d8358ab331c6c3d355978d521222acad2790f39564eaa684fcab1b18a4ac655918e0213f2ac7c1470369563691b8441008e02dc08d8028ab1706bc333433f87ee0cfc3cd55898d5a121aac3c629088156162998104912b) (ReplayFast.packedGroup 6 0x5aca509c6f507e20e4c186843f10be493c3cc879d0e9e18442f186210c4a18741d283b304362b0c5938393087e217492484051426285462e8ca1265a04dc5c083612c7a030c19086d30dda1e2c34486a92c2d1bf63e494cf061a1bf4b59c31721851bf618682c92186099c127826904b642bc8888edb213644249bc87030dfa499410956b1814a0a2aa67c4ab051a0c3410d90c3049e09a485791112136442437e94cf04255abe15f834107cd5ab632684330f755aae3ae88e911595aa638190baa4ff187493f56a7826e078ab52d5bd15695a8e3938688ad430c0498b569f8efa1a22b34c62b2cd15a063839680ad3b1034948569b90ca10eaaefc5d52bbd5a6631b81ecad2f2034a285695861e430ab49d68b16755a461f895a511b224241e188650879579641e95e4aabb101caae568f82a618dc0f552518e024944adec7012b795a3631295f6ad174a0431292a72bed5a263819110ad0f0f6c1625685aaf22ceab41c20f05395a06059829eacff210c42e567d8252101c0f1567b880e11029ebc4af27ad38163648e04814f070c0534cff80b633fa682c4b51a09537634e94dca93f12e4a4f53f1895e4fc2b3cc6ad0905566620e9598acef1a3c69e4dcd8d36373269cc05d1a71572e21695caabd70224af555fd8a5e57f2b13c6372c4d559e31c9566ab03101cac052b187ea4ac2002c02d000955fe202957eaa0f016ca8354d5807a53521bac0ff06e95056030941489e31184278540183125002b11c3f92c45599631c9664aaab1064aaa54f587fa53d2a7cc03d29f154be034952ea3b31a7c8ec559f8c3a567aa0dc4bb2835526e01d949aab6f068cadb555d8c565572a4bc04f292d543603c950c9177019c45d5675884a4f6ab2cc40303bd52563259658a7d71aac9f5474586921d129a3c6ad268d34be2338d2e89c31384a4a52eb80f64baa9d6c051275959c620f9249248a59c2b39c4252c1159c631c966503d61dbc0a385a4acdf185432b56238c46588ab36c6410ba6199ab35d2ff28ea0af2b34c44103c2027c96d5667826a078ab32c41f0f4955e61fe8625101a493c0e8957924d9598e30e810d07fa0742b30c2392741555631a9554acbf0fb41838436acbb187cafb565b8c72492492281eb06d61e92a28c62328a1596621780dd03f5595e36c8597095159563188654ab1b1024ac656538f924b3ab28c7c90185593e317964d8c321952a45c1752915592e0f6906701e1592631b814b03d5591e2da8658ac8b0c2c47956438c66195c40088b50e2a492428380c503d9590632a963f900a1e92a9fc4292a7d58f632684330f6d58ee9918656ac7305842158386ac4b0f6c1e5821b057d53d631281d2a9d701d49c754b7809e1544acb54518162074a9f5c049057608aa9ebc0330d2223e435d8691275e00cc46788cd25924d1423b85b31bb5091612285e6a7a300c434988f88e8b03ec3a2537980b651429b6d2c925fa51ca9a3c04f296d391603381912c49135626a94949c6700f434e84769c4b01b407c81a102fd3816a2c93fb29cd37ee0a5814d16d537de2c887889bd71a9c9f54ddf8cca1efa49ec07911de24f26e6c33b042d36ee3548dea9b13096c1ae493d8b2624f26c1c36d13b9354e1b382349a8301cc0c14bc3963a02bc5e14d359b2636742568d988faf1a7401e87d69a4f4de405a4d03812e06c413842eb85d6332c681800d007e02d268dc0691aa5239603488e48faf526c19d87d69a1300f434e934285d70bac681d3790e19336600e936c93671364a0642eb85d63622306cd3303264f5c41442eb8386003405a804b008e33646d282eb0c1a340c4d980c1051a01240158d9d1a96360ca7a8d9293673694175860d0da226ca681c6d1001a02d402589b31c4918363068da505d635040068d0301ca349a306ccd9001a02d402582eb1b4a08b402d860d1c4a35046818d091a361f8c93193ed04661b247224d1b801a02d4023802b010e039468d81951a6918361168cd91b4a18341754d538d924f42306c00d0c1a180c4d986cb0a4a340e1f083d705de340a6a0c69f2789336617586cf19b23692699c69d29d5344e3678cd98d3e133437447fd8d9e1a7c374415790461ff40ab42eb80fe369438682eb095651d46fb8da1097a336471942eb9b420bac6c4851101ca344a68dcd5301ca346a689cd130c1a180c2fd86090a263502175c70d1b760bac015937885d74de46e68049001a0a3417592fd0f9e360a175c2eb10e6517c6cc42eb8392071402e805b00ae377c69982eb01bd37360e180c09b771c346e68dfb00ba4de401586bb038601246dd80c1051a4d1a6e6c1c31c0a017435d873326f203040158049051a37349a3c7cf268e125a462c6c911893806261940c9bef380425e8df6ac6f130c97f52d5a5aa1e72b1ac4ab25fd58ce22687c0ac6315dc633562f82d206da4d7c1c7039226ba08bc69b0676045ab16c6ad1bd538a693293429b530f841e781c3039202f40608049057d34e625884969a5f071c0e4820900f600a267dc63903d933d631283fd0f393306925843a93d3063c2ba93548e1b02d46c48cfb01c6039c690806b199502d666080b509ce362467d870d01c61464690470d9b52368205ac0b5079e0f84660870d00860af4387470d838e072438689af8ce619d4014470d816a33041f081c7079e0724b1680290d02)))) (q (q (ReplayFast.packedGroup 6 0x93c13483a504ce10fc857910917f23b6c42e86930d7a016c42188490426208c931823328c632fc219864d018658f42f392590e2a1dbc0a380c524e1528e3e48db510b6101486a96f918420c74215840f07ce09ec98b885d10be210cb4280c329461c5406282d8ae670fc43cd57318f061eea57ac85f249e2174924926d15e9216e3c68db6907f216c41f572fa7464962b96c7c721a95cae098835eae531014b438358ae4f05649d14287850e5b92b91c0c32e1f193421996dd8a324962b48d6eb28a15a0e1108358ac7308841af5331816248c271ec12d06b132de1f79450995b217c92795bd195508961d98224993736dc94b4b3380ca38f256ac06b00e606d2112c3f1044a0c3456a8b33063a10a4ac0874f1936104c21e885d10be08e4922924f07121e6c3b785e30f49326e1129331061a594c5f0969119592cce56a8129080e4cc418683f11666104c21e885f258a493c5ef87030f3a5b74b914b3386520d2456a8129080e4cc4186822507e24b44b69843d10be4b14443924f2ca6326c5f08cb70e065a0a56ad70f063a4cc4186822507e208e4b309639028e05a456a8411087a217442f9249101a07ac31b8b3295ab2b545a257258f92430a56ad68b15a95c3e998830d044a0fc4b9287a108261f1421e885d10be4914406970f2aaa2ccc93a90d52cb65c82b92d331061a08941f897272e4a103421e885f101a594cb945727aca62f82b92d68b16155c8e3cc9723053932de3158cad196e1c1c059846f0a015c8e107874f2bdd5c66b329709a48e07aaaa0d6652a8207aa5ecc80d060e5c22599cbd916655c2642f843cadcf0834b71567f880a0c3cb8c5331861a5c943d087c52d2a0892977d5c925de33ea93ac16329292cee95394f492b31cacb734225ae461f1418696b3061a0fc4b928413087a217c92782252b7a304a3d1d24f101a49ec93681070e9e5bca112d723061a0fc4b928413087a217c92784050f8a0894ae0927521860abc30897092bdd0896b9284132e460c341f8843d10ba4924b60885f249e49143e28b3b194255fc11296bd16d21c6c86a967f06d21e8a112c3f1082610f442f924f19420894406820d07a60c7c4ac972724f52566209843d10ba491458589592aaa2ccc9d1933099431d3c6505725ae4632fab6ec6112db95c763ca828307cd2cee2078301080a0c741f8843d10ba217c9249245249e55e459d972b2e4a5c72b95c31d085605841c5876f0f4a178c3cd874f2afd216e237885b0a015b0631c96c0ae532f84b468b3a8fbf1f7c078571d99f62b52a3dc15f28f55c6610d971cad071e640f1874f01565a0caf74af5ae322bd2b93c1072de55c9656a80cd15e95c8e19487a1069214a2b3fc40f05b659fc98b52618fe649825ecd68d17b15c865a2968d15a95c3eb878bb2ae3f0564ac253a381b24e8ab8ec35906be58943a786f50f315c6e10d8270ae332b54b4c8b32a77f172429793beae2f18943ce5715883607b2b89d24f0f39516e06d945a81af18941fe971303a1034606b80d0844b0894096835ead33033420d9698ae274a9c9365711907a2042b87d68d16155c36151835aae174e5c0069392ae131d3c3cd5707887a217cabc8b38ae0b193493457038b6632d2b80c76306b956a613e95a92d195bf6090813300515bee3b1835eadf331ac1cc8ac2ade30f6c17756eba51e10f2b6dc161292957ce925843c994349b459c434987e25b6c6248cbf2de20c343e4834901861ec4324843d0f72217c1e983c9085a55e486196fb062d1ec6207841116ad0d263e4830d2be65bf41a483172dd50d263c887b30f621b4c18683f117f210f442f924f1b6a101494b834907ce55fc141874119410d2610d86d3061a0fc45fc843d10be2034190878b2df202542e783492bde0d7c083927b16710d261a481bcadff1bb415f56fdabe61ec43d987c9061a1e443be96fd062e0c34b75c70f2dd55bf618e86d31b6a0fc4202929707ce0a0cabf8ca11212219498b8c2099431d3cade879b0c22187494386890ec23282af9c7c9061a57cc32487b707a65acc1f88bf9087a217c20295792df7086c1ac96f902522ce2b7ccac321aa0e6463556f7919601d4a5156f584f60f9ab52c3f12d4a0e6462e56f384360d7ab78d653197d5bbe1ed83cd07c252e255ecabd02a62992b76c3db079a0d6a068c0d100513196111809504f12a6e54d8c6502962da23cfc61d0f3d5bae8cf96e98e062f7a3a6c3210e992026404886294ef2ecc1cc8a76adcf10c406e92e2adcb13cc37956e3863e00a2b70c6210c3a3282ad4d5a910155b7e1fd86252d1a4a9c3ce56dd8156078ab6ac3f12da610ec42e885f2492493c3ce85e30c4a5b54585569f8e9e0d823c0c7812d3d1f7e3ef8862adb732fc37e8c48adb35a3459c56d78f220b7430786d90e8e165c3c556d188825b440f054b9a52e52e41f356d5949e4cb456a56d3882210345b44b9f86020c1c5cf4bf9881e2fe2b68c047017d5b3e0f084412d9b011c9c956cba51e10fab64c3072d215b1e10d8272ad8b18846554bf9881a2fe296bc43125ad5b0e19083e6ad8303340f656bf82a6079ab5ecc21019a2e42b5dc6710cda1e2ab5cd68706c15ade1f3929705061a22b57c4052d5d5ad600f817ea99f499410b4b818e8e1a2250ac6490f691bf637e8c8a94271c0488846fd8dfa1f24509830d259e) (q (ReplayFast.packedGroup 6 0x31fe64584172cbe217c40696d898a74a3cbc84a65875e0d0e53283430f924b3c46c4a778a025534ad24a6586860ffc46c84310626113a1a1d7c92f9e0d0c5b48b7514ca0e64b964343af9e5f243e290d506865be4629434381ee29dc5c583432aba31fc6468399158931fe20b83fb2cb6217447e979124fe31fa1a1ca7706865a4abe8d2e508810d0e20b965b10165a341a18b16af9f23641ff84230f7e114abe6c14920a55f2e3879110af930894be487bf2b9d5f2646c842304495f1e5c596d4aaeb1d3caba57c58d4a1a841af5693ad262f825c5c30d06162ef240dc14d02922e2a33bc67f0cee1e2a2aec55d10355f0e353870a845308a41af57c18db61e2a172c7ab05c95efe14295c2af7b082c10482eeaf6b516cbda53b1a7621e6288fc6450f753e3e8b9911f05323e3abddc6ab0e151ea63ba87a8a6b31e549ac42e585ca0e22bdcc17102d600a2bdbc0c12b855ed61789613048200a2bd9d6d70a495b0e3c996c2af63011c024835eae4b0c5cb9246f1814a1bc2bd7c74125521d8abd6c5370c1d5eae20397a982665a0a53bca7717795cbe32592872e5d5e9e1f6843caefb08b41c348d998420c14bbe827d11b232aabd2d24f0fe15ace381871b1cd9550631c841f2a810a76ad293b10539550692492452a812e7e5cf96b2af470d64357835caf431dbc2d5579f88560e22bcec40702660d7c02481daaf2701e40bf4b9f973e5e4c602579b86b60f9c107827b05355e662e78528853b02cc383829caf2f206c2ae819a80df09c413c806f25d15e5683380e8af270c0417e8bbcae235c4414f5639825a58e2bc8c41308795e3e0398178af1b1b44974578ba4f210f2bc4c3172da95e1e93c926caf0b109492c57838db21e1abc0c64b24d15dfe36d8786aefb03dc5ef577b8c9a4a1aba0c6cb2e815de62ca87baaeef4a3c21d577584fe0c3c15f52b3860a107438d92b2a45f48bc079576f8c3e5dbabb9d397001a4dea0afc15f28d95dc630f83ef2edf04340e84243ab861ca4014824305ed5db6035806f05d908961128c8a915f0594457576baac61142bb4c42508a55d9e36b872caecb18e420f831d07125d4cb8cc76f028e5c62bb1c0b1039d17fe2ff975b816e02a2b53c3fd28a103de07b96a72eb6109c6455761860a430abafd3a328d95d761fe927aaeb703dc6459759875e0c543df84569d7f1dd40a68ebeaeaf42bc1b490d485b3107c16c57558a46169aba9c31d070d5a9e07b96a719155a7e1fe969eaea3062c756574f8bce01cc92c574d880a04cc05c81daae974914aaa56a7875e5a9aba4d09d1f9e0b4c85e57478f221efaba2c5f30bee1492ba1c76306b55d0636687baad4f03dcb538405089e322ab9fc03f012d5cf60668e8cae775af47f148078fe6201ab9cc6cd0f0d5c2631b841f2aaa054cb84573788360d22b93d0f721f21cbc87a5707868e0f9ab70c64b0bce5c9c92c56c580ea01dc7e156a781ee0c5464556a580da05fa3d1c3fd0f4559fe01f82bcacd7109c22955af87ce01cc99942d984fe0bb495780c50e2a0b6467d533f802205fa945c3152481491e18a8456a24b12ac371503384f209c4037938e86931c6cb6082d9a48e572207bc43501ee09fc1f884050692104c16c83930876217c927821b061e0afc37a96c49c1f15043cd42d98692104c07b83f105b2383c4848e6b90ca4a0a707c30f043609fc202967f026e5cda1a4c0f704fe0b64202822506520d24707839304360c3c15f966b061a5ce2707c22506520d2407b827f05b2101410d830f057e4a2c05c933f16171a7c3fdce6b0e1103de1f8830d01ee104c656843c823318d4acc40f785b2101410d80f7063a0e94abf8359026e0fc4b83874f2dc21e6a07bc225061a0fc45fc80f7087a217c92795bd2d4903de5fc830d07e210dc42f821b044a0ca41a482d9039610141468b0b0f922b0c70791252d4e14ec09b95af206602e401c8211104e1fec08c80f7078e09ecb9c940d057d2c2e112832906922c2c1338ac32e761f2476d573b810a3262585c22516155b16b62879cae73101415f86f507e210fc42f924f2e6e1e6431581370e9e15ac2b4852f0bbd5cde15f86f52dc21e72b9ac0b905794a162d99284ae0f242443296a118415a9e2f08c992d4e42dab7bcc992d4f16f465a55af8c565a9a650c63926590b6618682d88f6310341cc843a85b30b643d883a5063a104c20283f12e0d1ec611282d908261e843d8885d248a217c3e290c3044a086c84d924f08260a341948ca122361a6c109882325fa498c46796f704d2099c12791091db642bc9bc8ac3010a59dcad756f787e243543d18342adab1f0c861569fa4f649b4b42c1072d3d293e527817ea4e34d943ae42d9997e594c16c4b0badf21f2486a4af58c9a10ccb7b4a4f863e03e41ac47b1887e10f41f78343949e0e6458542d9844a0a34194885b0f9236d4861821b213649c43d88af50726093c13483a504ce10fc85791091db6217434986bd00b632fc4218849042619244119263268a08cca3182d906861ecc88e93dd20b605f42b7849b294714448794343a22e1cbcb6a42d9a18610143dc87b70e2a1dbc1a183e7054a09ec7bf80e105b10d0e1c9831906860dc4813818715852bd620290d52df2308418e957f0e9e4c5c18e885f15ea4cbcb4252718f920894861821b21360a3419494a30726) (ReplayFast.packedGroup 6 0x5662a59c0770b454a861fe880d249e53d4b8b80ab2fd53016acc92a12b790dce1f3837305d92e2eada83e695372a6c17c97ed17164b3c602840329652a6eaf190c29037206c54d55b3884e56caaf1d5e32be22e2c3248b8b30421ed2b6ac3f1249957c6af18b8b084e57c2af1d5e3259e2e2ab5ec6af0ec9578ebcb96d52e420ed4b5e980d2f2e578a97dc7410eca19b497d55e39916578c65583f124a157f631595fcae4303dcbf68b8b2fe25c84c10c71530191836019860c85c70b8c1bf580d99166034655572197161924bf697f10f7210b4b9090d4ae77021c4129342abc7322c5c88c210e5e0fc4af156d5af2e5b54b9d581f8c560782bf8c4032cd55b565c58649303e03dcb6a90d5076e10b4bf8581f97165e5c32498132fda070c3c88403084e0c540a282e707ce1d24229981d87520ebc1934cd986323364344581b80ee4ba2bc7c0ff07cd3506c098d40957b604cbc7481b90362af2b9ac21d2e6960663158564b02f02e409381dab02b0edc86a4381895615b207fc38101fd3f3e7b58ec701c23f3abb2c4272ec9604e00f801901bd2e069438b810c1d5e5eb918b8a99b3336401180deae3319242888144adf309c413780950dd103fe07f96f78e920c9a0eac3f50c3e0752923c3b5248d1f560ad87d49227244caaa55bfab7e1102ad9c3af2b655b760b3806b03750dbe0a4836e8abb066c2ae81e685b71004211831105b5599e31584090172599ab60c0b1245e5142b4ac425298d1ea620c87a8ac970334b254b2d883a5b023ccc10b16590a3e1f9828f066a0cac3cc4cadaf2e07aa5c5cb8b197d2e7e169915297175c646568b8b061a5a54b8c8cad01ee10d4b9084132df25b746104b8b973e03dc21a972104722e2c1f896f725a22e425cfc435173d5be65c8834918415b56b7c8c48995b5c6421a8cad061a5b52656c0f718920fac17c8cad087d60460628bbc91f7080447d8230b01f0adc18b580d87e24c8203ec173094a01f2c05c3f10f39602677d8efd09663be2c03c62b27296016532973e82bf4e8c0af8028a69b1b649a6580384fa0fcc1e354b1880652c2c00c4e5288d5ffe33686ab00dd5ff6357806eaff709f45ef4bbd8c862ef2bfbc00f003e0502bb0c0b903c55c66bb08c8aacc310a411c841f0c725984b8c8388aec35fdc18a95592ec23082bfcc4210752114abfbc70f2dd24442bfac39b2d964ac2bf9c7152fc95df62ea865aa4f71ffc40c433d867a49ea602c30d060a30121e2c06927e10c66010801b01bd0b561e283192efa0b52bf8c5190f715fbe213840127115fb659c935919555fae37a82c0aaa71054aa947818c921a243c087250f754d661fe9358afd31d2c29b8326ae43322cb908c6aafcf0c941c457e5861e08e421492aeafc7133c04b4e3d9c7a31aabf0c01f002202f2befc01f01794bbe924924525dd5f7606e8506af8f028cbe357db8f7e5562becc30501dd5676210959c8f5318d43d4569187de5a42596c10f16595f5e1fb95bcafab597c953959eafa70e6cbbb92b0ad371ffcb4d57cf840e082413857c98a3207cab6ec42b0e36445c32596dcaf8f087405e57c3807e02f2bd9c70125655e6e336872ca53b109494e427b82160e5c13d4111829a0442bb2c40108a95cc641192632a5d5c861ca8c48ae271e0c94f47f58fea10fab7ccc8b07362b0ab7bc4130c72493421e80c510ba492492281eb2cca57240a3876f0e2a0e42ab3c0c52acd5bc618984232b395b663a08786ada710b4b9856a388420ea42285693897a1b8aa3bc6cf0d115076023947728390b9611c953f05e20f6c172547f885208e418983a92d26207c48a96652b921dbc38a947ead270ea4189841f0c7208940f580c5028e2136426953eabc75a84926885f0bc65c4a0f4c1e9028e578cb3087ab2de10dbe20b884924920dbc0f3822d018a0bb2b47c2ef075a21361ed96608fff0ff43ff47d586465982378c5330a620c9a173c2e70de1044620c8775109a5552084c10902221f523ccc85912121e6216dc27f254a243c40c92ee85af0b6c1e182d6a7cf1a94160484782d2190c9f347ff901a493c93d833724d90cf619d926c84f74ac4405880f102a1ffc423890904f60cf2b2fc3f50c3e044c0e8565b8c4a044c19f54cf881a10ea952c3fd0c4a203492792a4a5df107c977433d867a1e7410786f5057d4d66b5392a72b794cfe20b968ea54b53d4952879ca5c31a843b2527f88d611942b14e3d8eea32ea6c4c72b2f6533ee1f6829a991b36241b04c7f885e4b82390c7212d45314e532933f017d2ef6292849d0a510a7e1f6829e8ddf1bbc2924b75801a04f258bc35d009a0d6a532c017001a02fa46cc2211c791bf631c841f03d50d0e20f965a844b107c67d40f791b24b4411283a506862364b298cbf044a2364214834301ee08e453283f10f8a36dc6da8b8b063a5d9437e9791168a101c42f870326b24b1488897c32f3529965ba976519191bf637e8b4516ea5c841fd8c528dfb1bf4aa083fb10162174b469791162d1bf65de8be107e2104421e954110b90d0e46c8225062648fa112cc6b14ca0ca41a194cf0dfa31fcaae82250f92178493f90fea99f236416480f706521f14be3824f04d2099c12d90af22123b6c84d93790d2600c4a67527fadee2b0a112ca65044931fe1a18a65072603dc5ef8c7f16ea5c84b69928f2cbd))) (q (ReplayFast.packedGroup 6 0xf7c1ec838918b5001e93183d907be375c6fa86bd287235bcc7988cf259263dc1c48e0d06d24dcca0c80611bfa34ac00384d389a6164c0d38900800f37fc0038df90992316a003c001008651bc00393e91aaa14ec705835703424e62c7bd2631bea50e46b7934526d637f4c7ac4cf11dd63c612e824b04ca2334c788e031bae63ce35e86e327ea1a4470396151bf163c6466826104ba092c1328cdd1b45639e3ca8793040e11943588688a9430b2c2918d3a99bb010c3ca8793040e337423394a10d621a2436a87350e66380473654a188ce1e543c9820731ce1a2435a86d5294263ae3998e34b1d31ccc73658e78d561abcc7386bd0e6a37a2c73c73528ca39c266ec3e307b2639cc748cdd31d638546ec8519282634b2c76c6bb0d7a3782c75c7950f2263ac369872cb1d71e44c7598ed1c72548472b8ddf1cf963b61b495230d2215b471358eb9bc263446ee58e980861e543c9820708ca1ac434486d331d21cd4b0a8de8b1d363a4c75873531da50c4c77d6151c8563b6b0a910eb1d7388469e868d31c563a639a98e109be121ac73d8e70e66391ac73c7330e6a39b4c6898e5ac2a38d2c71d6151c356386b0a8e50b1bf390471784b119c56376348868f1c6d636e364941524ca3422c6cc29526853e1614a8f84b1af19842c658d58d5a495ac69c70118e1634634884af275d633e20181da8daf1b2c36b8272b19b14f434c875c868f0d1ca9658cb80ce15ec24d58c9a5d6631e2849394b18b1c6c40058c3819a6032c60c4110c664c9ac5fc3fb0e0631c2c06c6330c2e6032c5dc641084a179a10cc0390d360862b9dc2952e7562e6c5c98bb1e5162f61ee83d7070d19a6334875cb177472425d91ecb17362e479a84b123a562e625684b51e3562de0358096a6d31b249b458b5807a53da9b2d365042d11e601e8478b1671b0446058b1a68a126ac57c03d04315baeb759228a473104c31a92392f2162b677b84ad1df120163198657100a5992c55c403303d61ce31d957aaed718c4c394b7580322dd295fc4012ed511e695f8478b1530ffcc388452b14f052420b82a0ad7318a40f152578c4e171492b561f880a086cb5c542bac3e1c243ca942aa83f4ac4a0f964882230c6c08857a786125e9ac52c3f106121c0caca97a6b1474c8c32c58a1872a10e248bc27d122e5662bdfd59f0eb6568abb4c41f03dd5d8e432843eae3f188cbb155df8c56577a682c0311a095afe20b96be8fab0eb43ea5639876658e2b36c4032ed1590e08f971eac3b189cb364dcd80723732afdc3f52c39035606a97be850f1c8c14343e187c20bac37a83cf058520b6034882cab9b107cb2152d58c7257ea2aac0730aa931c630b92d4954701e4ae64a9f954631c42dd8a9e954716fc2dc8aa2b13f10645f7588987de6222c4ec6311729214e31888530ca9626e2c9987c97fb104c207840d17f9626653c85b517b5625e1ad926706b162561fd879ab1270fe40e9589187920e2ac47cb652aaa2de2c46c6d90f1d622e62d8775192d6226bbb81d2a9c30474a7058878c6218cc3178b8eb10b155c1ae5821819a6082c41d2a72b4962062089648ae2b0334b8a587f8c86168abf6c5fd2fd961f603c84a8902f205c32b587b8dba1a227e7c6332c053d3645b86569cff3f3c73f8e8d01ce3d32144c2890de53cae8df8f2ab0f318c4993586587de4c9a795cf1130ca3caac3bc66d095161d630285f70acd61ceb1f865697470c041838ba2b0e30f4c1e4835aa86f50dc292586f8cb24c8c21f401f803e004405f5867840e619ac36c41310014dc61ff9370b0d714cc0c158698c62195a8f1c46b0d0a19ec3c385aaa3970fbc0e951bfa37e472c25891e2b0cf082c15f5865895e3c728dfc4b7097a46fabc8c3f12f215ec6bd89392b0c74e4c0ed58618dea0baac2fc05d27e1538629b94e08fcf1f9c0aa4aed95da2b841808ada95db0c1c17e8aecb0bb203445b8658b0b705a4ba95859a5fe120c98f86ad06bd6116c228484b0af1a8c24458558eea321ac29d22d1679614665e85af1971613e3189640b08b101c099804b03b5578e32484332bc6179abbec3b302625df2122c6db271a0912c21c2073085578e32484332d5a582493498452bc5613618e842d070d538618f94e099fb19b467e584b8ec20d6ac24c00f001a037ac23c6492d5a10cc47785e6b08b1a1c33e878aad6f1014b5b5843841209babf3c42d0efa5f9a73fc0e501c639fa05acda90169205e40b81ea854318cc15081eaa9571e4418e94aab08301946a9583f825a04749d1583daf2e2afc2d78abaafe35fc4643583b895219e429c583982c6173c2d15837abaa2e0ac1ac52f272a14242d156e3880e070c94b96e307cd5c6e1d9971ab0670b3c16590aab06349e421f582f8c66195ac16c6790cda1d8a891c207041a448abc5c3f12f165ccac15ca670b762e1aba1cb8d0b5e2e1a5a6c411081e2d32891c6870cea5d0a7c9cf930532448ac14c63308226032c13c407038619fcb5896c2b04b32042dc8c72b0472aa42dd8c80b043106c4c8496b92fe56944b54b4d881a2d32c06c7e103d95fc62d78c80abff18cc20895feafdb181429257a386ba1d04b80d7a32e015fae4468658af2f16d42dd8cb0ae430214260571786020c1c5d047df8fbe10fab5ac5b5190d57c600b96b4abc7058cb7086850cf61e2a41dd5a71076) (q (ReplayFast.packedGroup 6 0x50e472040038f261e44419883506c61fa400180870ade00cc3c78e3889a71e4c3c884d28933001c75b89db04be0f7c1ec83870f221ad44618de519a235b46f08df1096e34643f19345279a126268cc18d096e00140438d01006600bc1578ddd1aa24f8c6f79465119a4d14a9294591bc5230e35a80071d6e276c12f88c30da639946778d811c9612dca1c818d106a498c3f488cd19e7001404394651a3200bc73d82af27c6359a461c0071d6e276c12f83df07b20e1c3c886df11860d9c6648d790f1235d425b866d0d6a1e4c30086070ade168c24c887310f24b2446994651afe1d8c2ab853b1ae61a44a1048c38d6a097c00386010c0e518c419883506c61fa443c8d1f0ade168c6af8e411aea337c461818d1ab6000c25584bd19e6389a6afc007093212aca5084b71af2637c461950b0ab2357aa50c4ab000e338c66484af1186336c6638cf38ab2542a634ce4f096e33824edc3df07b20e1c00383e30c02181c13b84cf13b61ad436586cf05de16ac6348e211be238346c08e7706ce5282634ceb707b20f7c1c38cf318d235be1f183d905de37f46f094af1c8d31a61f183d905de1e446b78d6d1bda0dac2bd8bfb0e3631a26b7d37306d220d443c98cb1afa2fec1668d6e99e70f8c1ec82ef07be0e1c6fa8dd91ae2385470e836d0af663d24ffce3b096233ca4edc20707be0f641c3800704ee1a9426787950f26639c344827713b6119c1ef83d9070e138c4ff8e792c625ce66778e4b096238e2b18c9e106d20db46b84e7999a237842588ddc9baf0da44f04a0787a20f643c8844f0f8127a66ec8d711c2a22f471049db88ce0f7c1ec838713b6335c6ec8d711c2e38544f48e1293b7180430384670b56281c6b68de11bc637c42b9836b13b5281e2338c27140e36046bb94311ae9281e1b389e093d300cc4f449ff8c02181c23385ab07be0f641c3879113ae27fc50387751c4237c41b38d80984f2fc46708e3f096238aa5f8cbf119b612d47134bf1895a12ec66f44cf8f261e44b9c40078f260f643c883df049609741308007099e39e41c38c272f062fc41ef83d9070e18043c886070b461e226a1ce17096638525f8c4ab262a350cc73950b262a350c2ac93df0da663b41ef83d9070e1e443c4856f24ae2fc46eb8df51aaa230c6b74bf18f221efc5f84d4387be0f641c38d43095e35cc6ee8e1306ce37e46ee83e30f260f643c892a305de528471a4d4387be0f641c38d431bf935262ad87629a871e4c3998e4d270e391a613ce79099e001c255826104ba092c1e883d90f2263c46a18c271a923934332844f0f8935262578d94984f010c358848691d7359ca008e7a8ea763b43a98d6d1bc235446f7836b0af60cdc613475386d21d4c6bf8d491aea1a3c19b873d11d650623a9d439106622c43a9857b1c9250046ad475386d2230c61387790ea635926a1c6010c0e16ac1ef83d9070e34c46a18e3f1c2a37846ba8e4b06ce58c2c7ac2cd17ed525e3589496b1e71ccc6d558f18a22097413084cf07a20f64c784e79800e12ac02194ef000e39e4267825d31e663dc25c851131e963de6ff87330a22394ac7ad8eb1bf163ce12e83d91cf2639c36a8261099e0f44c78c44f1b161e443e08bf0a95f0da4a50c2cd17f539e600384cf1cf234ae6958d9a9cf312ac02194ee9a8f12bc6cd4d43896637fc39a98e09a6334c425784b31c5534c671f84b91c4d34ae2598d9e9a3f1e443c44cddac2a39c25f8c7331cf1133e1328da2800f09940038bf1099e39025f8c00704ca63c412594a51bc9133e003826531e2498c1308e190496379412e8e03099e35e43c987910a2634ec1658061282a08bc9b986b506ca350c73244cf80ca22cc1b393ed1c8208bca508e60800f63c49a2926304c2097412583d907be001c267838717e21af4a298cdd1a3e0194a7393ed1a5a387470b94590a46385268fc7930c021e443038d711a3e34ac6c085131aea168c034878f27da1b4c6be4d2b9aee0da4a188d3099bb514c35e8cdd1ae2347c6958d8106d25064698c2311aea0b342918d7c9a574c549b58d7499bb1af4a7393dd1c424c549b58e1489a71e1c6f844cf8496097413098f1000e337446792c9099e1ad435e84d331d9133e125825d04c263c400392630f261e442678bf128a6518c1b28d2b1a62351636c8d438b3e1e3a698d34524c64fb4a3183650f261e44698878f0da64dac7234d318ade12646cd4d2bb1e2498c9f682611a5634b470e8523294a3852695d8f124c64fb49a293731a8e39dc291936b1c952fc61258d8689a70f7c1ec824b04c263d41c4846700861e543c985f90c0e081cc7386891bba1abc1118def2936354471281a101f2164ca5744cf8496097413098f1000e337446792c924c61e54305879307ca18042fc8791040e000426784d308ce1b6498a859f269a639c3c786af06ca2fc46f18ddd27d237ba5f8d45304620b345f88d371a624fa46a24bf18a3236aa269c24b09a5133e12584cf09a7366c0348d86899f092c13084cf1b0e363c1b48db2899f0f7c1ec824b04c20e2412e98f1000e498c1f184d305da133c5f89453059a14446a14bf19a520b3c480c5111bd9133e2678bf089a7092cc78926309a608c46c344d38496361c125825d04c263c400382cd07be0f641c484d30c0e240426493c10a4638947298e3528de358a480c24b04c2) (ReplayFast.packedGroup 6 0x1adc48098ec80af000c6c7805708ea12f434885610fd2234ca91868c8ac3000c6c7805708ea12f435785610d6a37bca4d8d508d6b12f434887930f22016c11a88c306ca064c6868d5b0b2a6232357c691006612f4a10853b0006363c02b8475040e013407c868d00b6276c11a88c306ca06140a082231b361e5430583e50c0217e42339793269a164c72b468d8f261e446f086df1be111d625e869107b20f7c3b786b907121b8c46788cd2592498ca118de11bde01e4a0d949b1bc635442c980f9034a05fa02bc4bd0d2200cc3ca87930d5e1a3435c86e3119e233446992c924c61fa4a1094230a761dac110821b06ae1c446a88de9032611d40438d0100ae4e4c694468d8d5e12f434887950c161e4c1f286010bf2081c34684670d124d3435a86e3119e234c96487e92842158429d83570ed51a3625e86910f263784a9188cf2592508429d87628ac337c46b3805b0326230a158c86b284100b66c780070dc209dc45d88c713d2158400188e501f20ac4679802d0d1a1a3c2c88e70805b00b425b88f9030a066441680e100e634da2b0c8e50ac23462679c0070dc209dc67c8cf29a2f06646cf4cf9b1ce1a343478d171ce20abc67e4cf39b1e001c37082771176231c4f488e5056212dc9ce42b1896e639c6f182b1005a340415793ad27c637bc46488cd268a0e0c6f886d31bda50a4bd88d288563378c0cc8cf311f20ac434793e31bdd23964728d51005e164467948e59a1a12dcc7380511a3e00bc67c8d5d055e50c49c98d671a3a1b4c4728d629a331ac43c987629a1b06640c98d5c99e7378c6f481990d1a23e24f4c8bb118e12dc02e86b10f2627a46868cf31bdd3436c7386b5191b4e6ca3249e9918e22ecc7386b1000e1b8413b8d8f0f2627a43698cf331ce1ad41e883df1a1a32349d682b11a32346a68fc4b7281533e6016802f19f1346e73a95171ac5346625b8d190e5e39c2686c55909ae542a4f4c8bb118e12dcc7386b51b1e27a46868e7b1a33529ca324d0d8d621e4c67949e9896e5112463c8bb0d62001c37082771b1e1e4c66889e919e601a4c73800719da1a3c26b950b0a7615646638337118e513467749e9800e639c67084b3286233bc463c6d3118d22eec7380070dc209dc45d8cdf0daa231e4758cea9177363c00386e104ee639c236859111763784721805b0d1a1cbc72386d31c9623c425584bf2a1622f42ac85571ab6231c72448bbb1ce1ac423287950c160f9430085f9040e4d3436a88bb1cee1cbc88748bbb1ce1b5423688bb1cda37b4346805b11e212ac25f950b117a525c2ab8d63118e39d245dc6b108da1cbc45d94232a0a130c41a8d112a161fa401689db1ca2525c2ab8d61118e39c24edc4bf19fd1d4e3ca87910e5a0b2468d46df8b3e134e36c878480070f641ef838713b6097c0018e190dbe38843c987910b224a8c2698e1a8dbf001c0018cd71bb2016c6b889db04be38641e883df27ba20d493187e9119a1b7c3a984ab097e12f425b8e171c263854a4b93ad310a542a3a9d6771c3e4f8c6ab802f2a051b7e4ed825f000638640038cd70562386c3a984b70dbe38523a9c76f13d21b7e28884d38e5e387223ac02d0d1a11d2001c9db04be001c3ca8793040e000c3b784d30ea637946bc805b2846063441788350fd23464717845d0066021cc6f846711c20ca46868d1f043e1b7c3444d1f8d8e0804af6822b1cc61a2c355873d1cbe509437585111cc134360248d0d01c2144c69d4d1984be37940c6876f31ce1b7c9d6832911c133ce2ab87628dbf097c1578d0d01c234ec28985190dbd1d4e4ed87530e5e16446d348bb9bba58dc6f047538006276c26983df07b20e1c35c85910ea637a46b68ded0d1a346437188cd268a22ec6794d19896e33ce2888de08ea7164435c805b26e6498c46687531afa35ec9fa84b70a2235d22c8c7950b211d4e02d937324c6233441a87e90d72063447083290ea623c4043800527ea1a2c015822b05620abc6884753831a2384194805b26e620d43f488c3095612fc25b88bd0ea6144471a950b292e155c6b194011ce91d4e3b786010c0e16ac713950b0a7615642ab8752917b38fc7158e530daa639a269c25f000e338c6688cc90d7a134c4758ceb0daa337c45e857b294212cc67048eb8f2a1cbc673859185625eea269d3dd24c6233400387950f26081cc738cdb31a2337c23386890d56339c39784998a2233aa001c9db04be0f7c1ec8387000e1e4c3c8800309325e0c677449988ce1e54305879307ca18042fc8791040e12646f28d6d1be201640c686d9269a639c3c786af1bba16446f788c31bc6134c3f2449980b6126435a86d91cca3604a1c818d106a498c3f488cd118638e467984ab097e542c72b85590aae23aa461c4bd2a1d126602d84670f2a1e4c3c8820731ce1a2434586af0932230c68f878f0b22346268fcd531b0134663c986010f22181c3c385a4918712643c987911af239947178e63031a1e3c01980870b221f9472784d3a592506a24cc7930f2212647328e2f0f1e12ec2c88e4e89331e4c3c884bf097a38e471585910f1d000e4ed825f07be0f641c380070f261e4424c98e700065ce473c98df184e1e3cc76856f09a612dc25e8e2689a7001ca508cde80073adc3c9879100061e1c67740039186000c26948c38f261e443c38d8080070d9c0c680031166))))) (q (q (q (ReplayFast.packedGroup 6 0x630a6a2c6252b2633d269dd3591435341e68384650cbe198c6ca8d93250d34de083975c9a53203c44885469a3f104c21d4d1da54e33d268dc74f020e035a68cc7910c7e4a1a68ac6651b6a3436332865d0cc236dc9434b3b967633d2683c46521c9340634b973a99f346542bd907099e70da4166823099c71a6c01e93653199332602c8031031a021a646c6410ccd316685b8ecf01ca3f5a4ffc3fb0e06185c3ce49e9880659a24edc6a72751275e5c685b1170d26ce4d9904d0aee43c24d9c5750ae64162480c901202e14f481149018a8214fc87048f98aca56242b348f18d2e6362475c6ed2f361c22473c03d08ed239629d9510918f180430385a119a233bc66f8ce106d215cc62c48c387fa4a4467a48bd9c8e39dc2b98e52917737f470685731bfd21ae3c89632905b4fa495c93368e231c043818bce8df31b3434646db9ce21cbc73a46d58322534235ace510d631cbc729466b86ca15bc71245a98d7634e2017c05d005e064c043437b8f261e4436d837b0f0d16463ca879105be5d9a23ac6070bf2158c300848d0b4239c47188e5108ea443a24fc86909334d1469c44978e02369a23ac53d0ae632c21e2c6652e8d08de6d18d4708ca3652084c2010e7a0db43358837046d001e084866a8007000c00342ef80b206344614003840e000c0d286ab048e093417786b51c050bbe1038003034a1aac1e282ee88e7144473a43c58e6a21aa1a7c5111cd9001e0038d9a834b1e543c9846730f5001e0038ccd034a0bbe001824d1b45069600182470f2a1e4c35d84b7034a1194358936108ea1e549fa82ef0e661c2473642ef8f2a1c2470341a58006092412381a500ba4fc41778e37069e06140cc8193031a38ac6ac8d730ab64bd21a7c2ef1c6e000c1238df9096e1aec02e849710f61fac04380050e6a00bc6838e311ab20d5c9f542ef896e1aec02e8c8c80a31e4c3c88050834b281c71140518db61e12016d4711191000e6c38007005a1af4028800304b633540d288cd24c6514c662849906ca4d14467834f19da1a3c1e28ce10b52337c17784ab09724bfc66d42ef99da0d943888cef0e7a119c67092c904021e543c9820705de639c3448cdb0d56117429e8ce7284a1be423942ef86ca1c446778cd507c60f6436a82ef19d61644166849f18191c463c987912f0516a63c880690966501c9b493cd19dd0f16016800700a2000c35e825b19aa0694466926328a6331424c9345119e239c96483c519de4f7466485a919be01a4a748cdf00e606a41a78ced0e7a1a3c1b283d10bf21e449888cc708821c4466d963526d21dd45638b3d021604343ae4711895e526a2d4c5930a46164666a83e307b21e441778ceb059a308c3ba8c1c893308c4a0c82cd0b22337a1e2c3c506ca0df49e38cc8878b1e4c3c88df72546337ca6f8cea834b014400381a519b61ac401686bd0f2a0f149fa870919cd0f160288007034a58d466d41a5800e000c12d805119aa00b4c688cdf0e661262028c02d078a014425b805b0b5101461e29263119a20bc964802d0006096c02881a5069e1c446fc8dff2836382a388d8dd2a4612fc25e87331179114634884bd284106963c98711034a1142388c6bd224a4bfa028c02d0006096c41680511a2a1c4439a8e4310d71444c74482d80060d3c1e29263119a00b435e825b31ba5a4c6fc8e270a2263aa388cdfd0d6b381c288872f1c11134e2888e3488a31a3cb1b8e48878b000c12d802d1b160c149bc434f8f2606961a796bc805b000c1318da2800700b46d184d31b1e000c00383d10c020f641ef8607040e097c3528057078a1b3437286cb07121ad438885a1140e114436f81a5155e1d4e62d839918e506963c983d107be17240d297008e23281c3c88c5b193a325c3ba8e7c8dbf578463946b587be0f641c482070d4a015c35a950b0dbe35bc72546df896a281c02883e307a20f7c72d88550aae26cca7e835d05864eb235aca0713fe39321e2c2070d4a015c12f84d31b1e000c00387950f260f641ef98e70d120f147138de100661ad461386df0712375c72546df8f261e4435746b58f261e4435a87850f0e16540b486df1c7d1ad66f083d907be0e24725942306d220d44eb87e919fe138c71f43c5878a12c435a871107be0f641c48dd7140e37ca388ce0d1be21d4ca5f8e768d6b0f1425887930f221e143c3856f0b2a05a41b286b51bc61b7e0cc89368d6b50b49b443c58f261e446ee86c9078a38e43c287870ade16541b28c2728324fec6ed43c5878a3772269c02d1b1e000c003820719c6097c35286b531ce134a35accd119aa0f8c1ec83df0d9a1b2c1c48cef05de52bc67544d380ae337c66887950f261e4434484d319de1a3461386af8b2a1e12346c6c900d21e4c3c8878529321e1a269ccd1078b0f641ef876f06d20e244f040578f2a1e4c2339476805b363c00180070dc209dc016805719a2336c1e28cdf09a601842898cc48b23148c675456180920abc9c944d3800e0f1466f86bd0f261e4426988cd24c64dcca318cef06ca3512269c007078a337c03c86912a4233842c984d319de23c425588eb289233aa269c7930f22134a02bc02d000e1b8413b805700ba4fc425b86bb0ac211d625b805d28e1015e01680070dc209dc02b8e270a2238d439784748ac34fd423ac5911c61015e34884bd00ae4b2446786e32a46) (ReplayFast.packedGroup 6 0x24ec46e536594764d949cd871b13714e6e9b284971466185c400841d13714d96011801d2fb94d4e182841d2ae54d3666c8524804f0074011927f04fe141c18884230386100401386850f224a7c1f382e3064e589434086730e1111c62108470a6370e8c98d52c18c625662943c41d31892e7e7f78b9f234149fe2118311255d3c7e856911505a63f82712d8332e91266e0a4894e8047008c46e447187465312011c4970a52008c4cd8e250ce61a0438584032da211c48884e258c56100c01196d09bcb107cb244a25944a16bc5154d73876257ba48bc41d122d005600e80152bc528be318862f145d27364e6875b1449352647f879c9a33100ca5e4cf788464b02665c9370b76289250fc72f1c8d00de1f180369423278451d87751455283630e852b021e5efa4fdc3ab0fa127e66a4835893531194235812b1e3d263620c880092ff6174afd47cd9e361f34794497788225e9a3e6c4af1e75007600e88dd1a321e4432481c3250e1f3449dc5290c5611c23e6c6810ce61c243e691108a2b103c21e42378802558201bc003057d007601b85151276149c330866513f60074943867b0ce61ba42338236803b119c232801d19ee09ac2338465199525ae086971e927725ac33d86810e5a4b4451980370b5a1c5432c97db127525ae51980370b5a19ec340872d25a2196445b924f116a145438a861712d627e495c8a1e92d7119c234880125aa104c4bb49658c6218cc4c6493b916a22dc922924f12d657244d4492d80060f8c1e88311057d13e61888de4806f1c5427c86810cf61cb449d8d7325a2385451980370c62259448a881f111a59bc70a8a330c62119c232846b12fe107c0f5814730fe2844b24892d2bbe28343098e24806f13e4340893b1ae6287c0e186730e121c046d38515006e4a1a4b2d5c9130d24ee27c8e1514661a0433d872d25a21c5449d896526b2287a49dc6170c62200432b83b9083e22dc49d969712fd205e315927e8ae3100c22744f98a324ecc4c3872b1c2a28cc30b93531372205c20d8e15146618cc0e084672766185c232934d1faa3f4c0f68819103a1fcc50d8a2b0ae25f6427c87ca902f192439589b908363854519863308ce11ac2d18147102d4d4e395851927663f5c9a6c9b9019a261a97ac41107de4a0a95ec30d01e14ae61f895bca49762049258e2ca54f052c82d52918c320fbcc60528f861a1e44c608611282d4a3630b83f1318135662328d5921c9250669d894092ab18643098954a4f34c8c21d4895838a2252665d62b199523ce30c88f2a3c7106ca0f51c18836592a8dfc4670c8e058cb0891e2912b1e44bbd4549acbe22542a451959202406a890c6730d0a1d9283fc3510ac93e461d784569ec7119423598189e3f18ac2b54e4f87fe393a789c4332c111406ade8701120a222c2804e7da1ae15ec8714e798f8e2a6a73ac3f7251a567a739d2792b3d39c62bd907e9ccb191cc1c4e63ac4a55fa730d28f03a1393e18e83a306b93906bf589068f630fc43d84d5988ce43cc6ac84af221138e687d90c9066a4242717c1470ede169a713c8b7249e567a712c5af0ca9349e31895a093f727ec340867308d211ac38487011b4a39cc30746038c06199a00ec01d002a349a68cc1c30c523462711c311257938660598f769353287cad289a893371c04381899a9c2b149c6b94e0d9366413a67cccf9230d382e31d85a29ae735cc5014e03884a546a6f9d18b22420a647c84ded880255926f4c3b126e1379621193529ae735cc6f484b31bca12ac33d867308ca1ba486d4de988ca379423390d69bcb35cc25684b908ce35648744dd98c82375e31486669b7f0a546844d81852a636a6bfc5f3088135ee16497309ae735cc6ac90f49af315ec7b14d739af211946b942e5885a0b926bcc46721cd35d687a8d73895e43626b8c2931f5935be04283a09adb45e425891869acf46fc25a84bf097647026b1c6450c1d357e25684b31e253576233846b299534d625c8f1e9a2b436487384b11d9d341e28c8f2e929f18cc20b8816929752248694471806e125c3e487bf084e289434286730ec6125c34084710ade176c46e870912961d6c51989cd0c5e0ec494d95c12bde62fc15789a492971f3488648dd9a76257a238c6810ce61c2450d84ab08ce119438090dd21d611c42718493220100de01b88dd0c5619cc342876291bb1a0433980370e1218ac46e8a2508ca286c38090dd0a7a443246ed0f70f9b1c0450d40378f9a184469d8dbf0dc212ac340867308ce005423280230e12253c05e870121ba43ac87b8f771da600dc07390bb0e76094c46e90a9249e4daca2087968f9b34ec24b84ab0d0219cc233801508ca139c3e685190e12253c316937b0e0214ec86e90eb22023ddc8858691006e1ccc23b90bb10d209449a2936b21511f3669d84ab092e1a043398467002a11940118709129e18b405e87010a7643748758fdb22023ddc03186910d7600dc3e644978a4e341c69d8d15129618a4234846b092e18f430744978a4e341c340867313f61c2424b4d158386257a683c46708ca341c6af8d5d1a2a34d26afc4671b3612bc6ac8da29abb3574234846b0cbe198c3074d5d9a0e119c87984ad1a2a43fa6add26529ed3566255867b0ce61ba268ecd1d2eb9354631b841103d50f1ec419622840b0e9cc2d4203840608141e34d478836)) (q (ReplayFast.packedGroup 6 0x366c6c78d9f1b0e38146b441259b4626e413581248df3385c19a8e548d5f21ac6c744cf8e061c045d341259b4626e41bd8125099e338466b80030f260f441ec83df04a61abc67692e129f60d6436686cf24ce0e245f888c68d5f00546688003199e335c3ca879307a20f641ef874f066a0d6c3578cef0d9a27e461d89c90d121a8c61346af8ede0da41c48c2a899f000c6678cd707a20f7c4a0825306b633b466886af066a133c49b8cee824b368c6db837b024a11944a084351b5a22f400183df07a225041ad8d8f00620cd4a7b882718764c3c6b741259b4626e41bd8253000620946e388e1024a1be46e848e1800636e46de83e307b20f7c25d84b51b82371428985110d4627e402b8d2505ee373c1c48dd305a60da44d546f9800636e402d8dbd0c1618042fc86072a52370435188e11b8650c437c8dd291c3000c6dc8dbd07b20f7c4fc80570712374c1b489d2904b368c4dc837b04a600c44f0812513e627e450188e11cae38844128df091c300c44f989f914060f7c1ec838900060f441ad88e11c2e378c19a83691849238600183df07a20d6c6c78199137e0cd44704a039c3e39546f78e7b19fe4d7ca1149f987b20f7c4778387099d26fe6f783352a6626fc6ee86a300ad27ce6cf8d8f006227cc7248de1104b53dc4128cfe93e700c402e8d050fca1f8c97e934529ee501c6f786f91cf5049600a8da31372094c6db837b0006182c3c983d10c020f643c883df0c0e1a8497094fb0ec61f0499d83590cfa1b34367853b024a04e498d83130b4214949d18d411b36363c6cf8db31c8a35a24f0c9e11b3e12d46cd49e19b46131c6cf84bb1b29273670983351c6d26e66db837b140d21ae19a8dac866f000c4358dbd1ba20cdc6a7486ba6a20cd419d8d568f1b1a7c3854475a4ce1ab41ac876486f711d41bd886b0a2263ca346c7330e6a394c73684b931c90dee1bd8d2b07070f146db437b90d60dec1c18d9b1b0e1dbc6db87930f2201a464e868d0eea08d462d868b134a0e943b2468d8c02181c64b83c50b410e0e6d98d871b361a3439986d31b550dee12a8ccd1b6e21ac17c837b13720e0a1bdc37b07c618041ec860725d64b74966837907521694332878c870736dc1bd83c5000636146d98d9b1b3e1a4c1c193ef1a7926e625f84b7078a38fa435cd8b10d636da23ac4751b4526a6c01885e934b000c349868f1ba1261e0018ccf052a339a4afc00307c60f4415e9475006d22f60018d84917714ec389447584ae36dc3ca83e307b21e4423a86cf11760f1428993bd0f821ba4226826d0d3e362c45e895f130e12ec72987311ca1261e71a87311c61257e1ec83e305ee361c6d582cd181922f6675873119cd22ee36785230e5a1f0418982ec88eb36dc1e2879507c60f643c8826908ea1b2c6f3447580060f8c6db895f1b3609a41e887910c021e544c382bf04da181c2d08793117a1f041d792e1134a309c23a8d87192652fc45d49a58bf2181c3518ba9090d22f600183e307a20afc30386010b4238246758e53117a269425a8bc4934b000c6e782951cd9261e34f870892bf180430384cf12be0df41e285a292cb62c4411495f8f261e44366878492ab1ab40d246af8f260f643c883df07120e1c36686ae9283000c3c983d107be1a844fc92e0926f0da461549198082237603681a1012d1f4e33687848d0b03f4944867b87921102339c3ef0c323f3c0e945638a5e17142b14497821a073a235c30d264d11a6213911e88cf128ca3544658f221f0202fc0150d563722011c01127910076094959a802b005424b8a33314638bc00e96a11371007624b805f0046594a00ac015130e16b424b8a33003a11945128d3b12be04ac7b14465892e28cc31985ad00be38bc233846b0c8a168c0a39227249222d422dc6170cad053e1d394e480bf125c02f8a0300461f1c6ac405f80be125c30b8a3280bf125c5198e2f147600544b28657116a4914693876f00be35747178497146628ec00a89650cae22d49228d27249219cc913814f0aee28aa0a7c49700be008c234405f9c5e125c5198a3b002a259432b88b5248a61b400e85ad09ca173c2718673145638bc24b8a33147657fc20982a100be070469386bf00461f1c00a896508ce116c2328771029e15ec2bc8919239247c479487d90e2e1a44019809d0fa519ce00a8986826f15ec873401591ba04dc00e80150ce505862158161074e5312339c1c50ce628cc6868e148ce7192c00e926925a246fc3398955145e38bc5fe894112be0c04c324673803a125c00a91bf0046007433d86730d0a1e143e18763223a446c50889cd063a0e9cac048179122222209bd55d003a19cc34287651351007600e84971465007669d895f003a16b409b8817199504de00e85ad2242332c09b8f62912b0c34c37401d804627cc00e8d3b0c9e257c51d81c3112a0fc49478986803b24dc2098631003a185c1f89655264a22fc180830710ca26e44d287b12fca27829a6c6192caa4c8c49d4e2f804627ca68fc3eb1a3d38969249245244e38bcad04d1f873610ea50dc3f1276924ee1f78d1e912b007444a4681885a1ee2234c7c721fd0d260628e24804f15ec85a40239276009c01184971466261c51d8a1b083e0d2430a95cd1371009e49d801d0d0219ec339846708d21a1446e8649004e4d3249dc497003a4d9444ac0c3112a) (q (ReplayFast.packedGroup 6 0x10a413f82f3038610241f38323064a017c05b80b90051350e31998d29a7b357c7874d3b802e003405e4cc1998207aa698c13124ad34b618e83a706b9203e31180b1311117be30e87ca892f188c086849708de2044407888b112213fc2f785469a57104418095f32e29349e30a98c09a4b052c2da82a09a1b1c544004a2b885e28aa682c6a1259533ce395850699df108c189924099c316d432a4c93880618a4a9d8c930881337e3258cdda4b25d3c37c4cdb8c5e278266bc53702da1692668c77f0ef61a22667c5b52c9d332eb52801129dd324ec5d8a032ce931a63199714984f0fc4aca843c97b30fbc0578bd93125309631888ff8c2623fcacf4bf1893a61fa02fc27f05da4a5402f82bc978b18fc3de84270f6d2ea639592d694770fbc730893a9013041c406975c833f067c404843a8f6b19143da4a33882628be1f586252fa528ae32093db002a179a512c413309d287e31495c68a93187c089854894231c9438f8688857300c402d8e2928c50aa615482b907cd23b6a7b873d104623b43bc436b86d60d9c8a84a07a0e60da4832408b8122022c0144a03813e011c00a49f9a4b20f240f049f3860e5b2cafb49e9b01a0ee463849e18c2619524e9c63b28f9273635f8cf2937f1e2ca558784802b005492d49b9802a27a24d2c0152d6d257e00a96e692ab0054c1f4941802a5b8a49bc0152df9243600a97b882bf00540af48e7802a51ea3c0c0150f01238600a975e91bf0054bda4721802a1c82121c0150485231e00a96e091770054a2d486b802a4e8a068c01501a11f9e00a94b88ed70054b7746f9802a59a236dc0152b191ad600a961a8d63005496c46af802a4b6a2aac0150aa91a9e00a93768d1300543444029802a00a2346c45f316519a635e805b0d2600c433494630d1a021c1cb94c92a451a3634994028cd31af43499356834b01640c380f50fce06922c8c7bf153511d6347866928c90e7e1cf8ecd095a3b2a1cfc4bb096a435a1bdc55926310d3e30b86311a9104966db83c502490cde30e97be85df01142424125824a0dec001879307a20f7c23a837b069e000c1ef83d106b630ec3578d84834b00c402c8086824b0d3c19b8209024a0dec00182ef1b8e385c7158591034a0e7c3f288cf0d1a23bc6bb8cc919c20944c7b468d8006371c3498d3d1cad0e7e0018dc7007a1a4c96492fd29f2342410b839f0df116460018dc70d261e4c71f94dd275e0ca437c88cf25924bf447394f91a1214ec3b5839f8d4e1c1472842ef869e0cdc092837b05de22f46ca8d8f0d261e4c30087910c0e54cc1cf868d27ae39242c8803d0d261e4c96492fd11ce53e468482170a760ca43b586a70e0a390a346c69319be33b4a6e93af0652233c96488bb11cd0e7e1cf8d9a8b23233c69e890d1c950e7e43795330d261e4c35d94dd275e0ca446788cd25924d1447394590a7616446b2876b04a21a9c1cf45919ad2134e07c81a100824db2177c8bd066e08240d2834f024a0dec4dc825109a616446ca868b0d1a342441492fd0fd2233c99b8d3d0d6e33ac73b82ef11de35f2346c28d0e1e36ac3978da689a7384c01e85911c3a1adc397882d1c361a9c70f44738c9e1efa1cfcd610e6a35521a7c337024a0d3c6988511073e12fc25c8cdb04a21a346fc439f9a62144471584bd19c209443468dfe869f0dec092833704120d3c1cf81a50d52394428886b0873f1b8471f8c6931c21cbc39a8e530b2237fa1a7c4bf09660d3c66f96151c86287c2c887351bf90d3e25f839f08e608240d286a909a60d3c00183df07a21d3c1ad85111b9e33ac19a825112be382414a8baa89a708240d286a9097e0e7c239874f00060f7c1e8835b07c60f643978ce71b96094419a851325ba381c69f82cf17d90e7e00183e307b2385c6de8d43073e12e41288e131bea257c288851325ba638c14a8e1d1a5a0b3c5d0447390d61b6c10486b5096612e4239872f09a6231c0d298ef1a61231e35686a71c61134e66e8e3688e712e42598209118e069426986ad08e5231e00a87950f2634c47248e470d5a4d8235ac86b0db6082472a88c71a62069428886a70d69231e00a87950f261ab49b086b131c121ae10484bf096e12f472a8e3f12aa38aa36dc20919c233b425984b919be255466d4337824a1b841bd8003066e09d21cfce17097e335a1cec395299d0cde1bd8db7140e04941bd8db7066e363c1cf8919073a367c36d8d4c904b1c4c9d38564873f367c6c38d8f073e35a236dc791032e1b6ca6c439f8f2206441b3943910664c3c1cf86db886a1f021cec00307a20f7c6de8dc71b720e741ac9267123237046b58691097261021cec0031b721af46de8dc70f261b6c6b589191a9e51bc1ce46db80061e4c1b38065293e0e769d28dc0866f04941bd80030c1618042fc8607134a0e746de8dc71b721b6c19b89191ad60d9c032949f1aa637042598dc30a2258546e7872f1b951b6e0018dbd1b72371c36d8d6b03220d9c9ff46db800637446e383df07a20d6c2fc86071232159c6a7854118890e761bd83df0f2217e46db839d12320cdc00183d106b60be43e08c4d06260c542208bed17562c0c38d88de873b0dec09288251b1e0e744d28d87308235a21cec5111b3e12e41ce8e1d1c261cbcc71439d9b0e35a435e819106ce539c419930f073a273419a96150db520961bd81251a56) (ReplayFast.packedGroup 6 0x19d43438763204505464ad88c3000e035c2e283c70695035e461800712b6035c0bd81fd04120834103834d02a21dcc40483c907121e0c51b4809840e2024493899490130fbc20694cf1012371a1a6c34d12660e644ee434d886a082410682070ee60f24ba983890f06270c4dd434b8cea004c0128687040e04f4b7d41fd9186001c4ad867500260094343834c82f7230c003895b0cea004c0128687069a035c0bd895a81af230c003895b0cea004c0128687069a001c06b876f1246189c29789d31ade41fc2b140d79186001c4ad867500260094343834d12b6001c46180d7081607f431d89230a5e16944e18791069636c494b49c3881a104c6b5817513c5248e461895b078f19d400980250d0e0834103813d0ec60d2c1b040d787260fbc21d8dc710be1d3c406975d020e495c06b8923078e598c499499d8e9e270a1e3ca09078e26720fec8c3000e256c33a8013004a1a1c0fe834d8eca04ec92b80d683fb0e4c1f7820d040e07f43c1834b125e370421d8dc710be1d3c4068d3706c10d2e1c98405124e26820fec625072610d43e08a37082607f4202834b069a28cc92b98a51339230e003895b138a0e4c51383a71476230c698874f07de371a461ca210cea1a1c3b1895b000e271451383ef0c3e0e4c1d38a3b0876217c40681d1020e248cc4485cd040e371c461854113420a648484a3b881658246e04a338c3e0fbc1038dc708766224461885f101a5d740838541124644fc14c89a0944f19d434387651466173431d86270ac6495c0d18d6f2af52716003895b138a28ec513840b082258244c14a3b8cfa19d4104820705f25be2519ca212faa2722513c6250cea1a1c3b283ef087a5e2c42f8993101a36f24e2c209000e372c1e4985b2c123704202895b086a081c4ddc929123718941f7843d10125e2a003c0071236256a4bdc9b1019a25ea48dc91b1376104420689832ad227724ddc8c30e02285a48dc393144e5a2c4d0817b13921ffc1ca881913ba55a46ab8983028e35420bdc4050ee5001e499895b000e05ec48d892f0c4a249c4d0840513920c34bfa49278c4a27ca48dc92f07362724202968b134105ee012801b02f610d448d89bb0726355c49349bb8c4a0fbc4c189330822492cbe989c49237082c10389bb2eba53d408380ab14761d3c936890910ca246c519843f080a0be415e491b804a006c0bd862504120e4cc2687731b82101448d87b113b926ee012801b02f610d41048815121233d468a8393309a1dcc20289ba9a2b20544848cf50dea203442f820b040e28cc21f82f9247928ee103835f12460e4c519ca330822260a519c62507de246c513924b314a259a06bc993123a035a491c20d040e512a48dd8a51245180e2fd860290131d3c42f880906bd1dce106820706b6346c1ac415188260fbc312815083fb104c1f7820d040e18946e39685147505466e395751475001e4ad83ef0cfa07f434387851aca28dc209891b144e18d468a800712663714519893b1186371c42e8695248a1e9cad086eb0ee61dc4b5540078c6a189448d841307de07f4ab489831c5a33044618dc71476622442e814702a21a5492492451b9e07b4b3295c91392026c3b987710dd6001a68ac209041a0e4c1c68389028e34541e4842b1b96260c4e4927b03d5372e10682071b9535964ad8a37040e289c4ee95550eea243c6b2880d2d1a2682646c7c119193746bab911c9b9f08241068207074e5d4c1e48dcb86b204c48914d4f8e0626524ddc703137535266a78f771a923d9c14a8f6a9b93185cb9942fb85f610da6e3d787087524be0e2892e9b8b0fbcbbb97709b873cd4840818720753706208840d12e136f6bae89c3820e495a4a8c5bb13c1250e30b978a925f1e442199296923b250c48e892e9287250c4a889c292530c341858996924f24a449349bb932e248c1cc8994924f26ec4e8839b124d281e1fd98d29333265c4b3899f13320fc46a1478d8f1a0ebc6de436b9b820dac503906a86d70db41b591489b8345d41b590729b7b1e3433a98431b7a19f427386e8922f185cc4a42cf8e2a2e7c16782cd1fd11e363c689a1084e1084211842507f6260c4ee81c1139228dc4da831b0c72245a3c6c9a10cea1e34341870b0e060c2c7034dbd875e5f3a3c6c78d1b731c0c4d04dab89b613942b44cf9936633e24c9c99313911e36175878d252d367e894917305263e624c9c75b14411e3620183ff1326004c01097cf01761e324c9c40307fe004c012844926ea272433a86870eca081c9db478d8d061e3434382071eee43348498d4f25c2264c19a910c924b082c106840130ce61841f3491d924a044c48e4d59a1260cec88649518216254268ac20900360094106817b2f3e05fa21cc905121220f4432829f078610e21cfc39f1a290cce84d90d50666356219ec80d249e1ffc19e908a9b0f1a0c33a84091b0b1c24c334d7da60650da6bbc997002600844a380bb015e3dda6b7c6750026130c2434d6b8822104c4c44d658c6a48e4ad082f92542243a6b0c31b2cb5357628885a69ab30cd406b4943821a043c4a149bda0c6417c8974929937a0e5c1ca8928937b24941cc89bc9aaf19f41048687041a0e1c1c6842d0f0921461999339032e21426aac317217d354e0708eda9a9f352484982932175352614c829721110c961e4838685e7256c05789a080bf)))) (q (q (ReplayFast.packedGroup 6 0x37148788d51220e43f46de8ed9097e139c86090251b9e426433494cd10a242b435b8365222a0b7c9664dcf9b8a58dc8784dc5a04a43f46de8ed91aa2441c25f805d1b8a434c6e5d36f005d37166a89107204a43f46de8ed909ce43046e28dc784b642626e2c19527a136f687e8dbd2132372c8788d51220e1aec6e284e7218240941338dc69b9743f46de9099204a354488384e721823714288911504ce1adc6e3d4cd21a537166a891070966370687896151adf14446b7910e9b7b139c12e90c09ad74dac85647358aae542a273c7351fc23544883873309cd1cd639a80e509b63b6239acd51220e35ac76c8735221e51d469b4d858a2243c26b5c0451ad5360e87885111adf1cbc88a4d6b8e6a50348874d578e6a443a6a8cd51218253f47be8d6b1aae42b26b5c4d909a6359697f90989aa335441358ed91fc253f40708f7c9aa3354484c825f2182099476c94fd1a6d357e12f90c09aa340946a890ad04a64304a7e8f7d1aaf09640738ed89aa3252c26990c104d63b6401c8db11b663544a0584b521fa1364a7f80829aa3064c13490d299fb03d408b466ba94a43c226ac295221d134e3358ed909a643c467e90e309aa353e68d910699fb353c67e8fe09a9f134c87880610a2244549f6882f25fa0c2c684466b8062134c878866b10d9346e39985209a273df4a3a910e99fb134c4a5c51321e121b62898fe08cd70b2c26990f10cd623c4887886d1296441a436d37924c621b24a5c4d31a2643c2335c05b1046498c9f685218a224452269c0690cd6134c4a58ed9096212d487190fd29fa3df4672911527da1cc4417910f25fa36ec29091189297134c255866b0d9201a44a590e3007a09b48698d1b105e4bf44788d0929ee443c146911919fa53ea68dd3ed282a445428c8fe09297138433544e78a324452269c66b0d9201a468d8ed909a6438cb0a94fd221e3df410a882324c60c1411944d38cd6346c76c84e7091a252c269826d21a5346e68d8d3781ce3df268dc0310cd653f4871869d294a208c478934310df443c146870e8cd7441c33591070d920be4107822d095612dc25784b31db2438c87e886f008a340ca89806b10463f84931941490df441c17c820f045a3df433584ab096e12bc2598ed921c643f401f8d031a762994a8c862b08121564220486d80621a4c411830b268519ae349939c89a7134c8128d3310de208c41490fd268a21b49b48e330ade14ec0d385dc89a71b2403484d3105e21cca31866b26d1252e878826d1296416268ac51305e1335e81284d3119d333e0ca818f204a280c82c4a778e0e29da632c54b0c1d0ac601982b098a700cc25d952694770044006817e946f0fec18498310f3928ceafd92c7199d289e1f793249443075ca0e48df8852237a154c0030551282625a8d5e82230e5c08849b58dce26d24fac05b27d9274e2e289d293c7191c66b45638c4e158a4eec69d315d086619d821893b318e4bb4476b87aa1daa01bc3d1006d0f060018dd4851f0a64147437388520dca16ac3c105a9090e33e824293a30714b9748dfaf7a237a4e2d5f118a51e06216878093871a7cbff49bb87f65a024dac3b318c926aeaae984480fb036403e48d9876623623b5c3e30ed526663228cd10f6d265629785c717e1264e93c8654924f26844c98926859f0be41679003059645a24c9c40105f226ea496c20b041a1e4421383e6924f24b4493497181622cea496c30d13de26843418675127e1c24496496188620f9a0fec3f106064c5c42f924f2b7a0b240fe81e512c2445c28c897b1fc525860f28209215e0b2400d802105a6037c7f141fd85921a0c33e89610e5a07f488b4961ae46260a012c96113de25c44da86870cfa1e1488e8209215e006c012842f0852060c4ca497184122584857840b079219f433a801b004a1a1c106820707e226d421784290f0e44744b887632236264c89183610726041c21d885f101a5d744ad812902f226524b8d55112e2185c54d4971aaa2102cc52842f07921a0c33a82070e125dd44cc4961886226d215cc2b9222e0f244b0844513761e324b0c2b9041242ac1e4801b004a1f042188433085a1eb488a896112e20da41b690cf20aa05e40d184410c521f224b8c40b13a226ac18183f1087a217c92795bd13b125863e487b3800e27ba15cc31905721ebc3e043198d0619f4170c42726f90ae6341867d0cea08244b0910913860b84396842d0f660ae4385911104d237446a742b9841242bc341867d05c21cb43d9911d0d8e10b421989612212081c84d828d0632444434b826b04d23b6c6e882b886330adc7bf89711db60c640708fe293870f2434186751b0a430c3c6892892c30f24341867512c2430c4dd870b0e6a44424ddc6830cea36124b0c2072136082485786830cfa0b843968427086610b43d989711db600c44dd8317051a1f3c4b0882292e3082418c82671fc637444d580cd12e126ee25b94a286930d24ba48fdd059a3f324cacd8320b52586a5294a2924b24943c6493f88460c4449249338c624d4a493c30d060a26b2491c3ed1a552476209987891870fd4a284809a66232da3b9c54b26b90f1e7b98f6f09723dd21a6c9ad0e3627d21a5c63526a507f638d8a3682f70fac6934151927e1c6c4b040d787fa185cb75833b2f15001e0098025000e230c06b85c5027a054448e85c51326) (q (ReplayFast.packedGroup 6 0x144c7f08061048d01660169107000a530c8714035800a438c0169107006a21e446998d0806b00b4883806928bd00be0d38cca805b00b476c802f006a42b2016c02d21a60164131909880b300bc856802d21a6134c13490c0805b00bc856805b000a438c0198059005a20d43f4887919fe021c87e818d20b2134412d405980b2426400290e3096243c4289824e805b00b4878802f215a016c1198511048d08ce4a5802d80b24264103802f215a016c00290e3006622cca97941920b20b241b2823310f61fac0168087204a061402680f9052221ac55e429180b24264127cfe101ca357a119c02f1ad5016601790ad00b6001487180330d3a016411987e50fc64b2497e93451a12085ca7b832b0662093c289825ba6d643c2127d1190d420a3400290e329f238cc9a29263005e42b434e820108ba36bc7f08247256e443c14886fb0a2243c4364952f26d22304168852b10b21cfa123d0ad222a3c7ca784233805e42b402d800521c601643069025006633fc66490fd20b21344878802f215a0014871869d09c6536c10b94f706524464a7d855b2c1d016601790ad00b600148718033095612c425d90f121fa1b3c268851320b253ec1b3911929ee208c931822f0a223c7a017c00521c609641298ed9218200bc258805921e100be0179025049a426412c8ed904ae434c12990c10412039c7be82330fca4bf4123423381ca33241194247800a438c126909904a6430412c8ed9006623c44378d0882af430402cc0e510d900be00290e304b23b6412b90d304a6430412690991a6620a43f480e51fc2252c016c4b1005d00160168ed9000a441c02c8259215901660029107005a3b6401ac26b04ca43042699098800b00b476c84db000900b60ab802d220e1a8c02784d9090d00b60ab8005095600b4856803521e21aec9a3911909ae43f402c909927a223240cc818f119a434c82c934500ee0de4983931080b300b402c90ac805b016c00284ab02ae135c26190fd21e24d1c0169118846741645018fe080b301648608035041209248698d3721e21aec00284ab048e416411990fd11ca1b52123c157140603947f04059806a43c411990fd00b23742119c4d7000901660cc93d1048e426201ac4c3000b055c027926722321a3c02c80051db24bfc84c803129ee4bf446780352b2e443c397911504664ebc6c24233896e361201ad2ff213201640ab92672232001476c803129ee4bf4467882711d20cd429d855908ea12fc87e4005800a00d41259098806b08cc87e800500b2055c93391190d1e36c46d9824f0abe00d497e88cf11926324878403582ae499c88c833529ee084c01a8f7d04a251d426a90c0849f055c933911900b20cd4002868f009e565c887824f04260a5412890c0849f055c0279597221e08cc87e926722324bf446788c91b0508ce0028157009e156412895971aae4302002c1572a0243f400284bf0966370476c400580b21b840ab9267215a1af488c868f009e5194c2088d320b21fa400288dd1db100161c9815721fa01fc0cc827504ee0014557950b1efa04c415793ac80b3055c93391190d1e434c02c9099040e542c29d855904b6098412490fd21823b6485684bf2a461ccc46688d1222a498c452945301ce3f847be85231406333c4d985c280b3434c0ab804f046642b412790c100b21564acb8d5680b3095476c8031049e430426281571b6236cc87e832f20b201640c780e71a02344a197c209009e03e4adb81a300ee0de40bf80290c8e4c7c11ac4f50aa108ce86984c502ae499c88c868f1b5e1af426990c104ce3b64018805b09ce43f4a918235119e233446992fd24c61fa43e782170466021c1978339082a09f40c7884a898b055c2a990ad09a6430413384c48aa7055c12a84c59db212fc26244e7aa02055a262d50121f9055e0ab90f10e6a131482c86690aa6434c27390c11aa2441c812866b22325454a0082df1db11cd60ab90f10aa6434c4288d51220e409425584df1db201746e544c5898a19a64288d51220e1a4c34790990e6a4462262c55321a63544883902502ae43c442895151db20114a77415790a213146b28851098a154c86984e721823544883902502ae3b6402293df223253bc82c940105bf0944856415782ae154c8698d51220e0b7c8568dbb0cd10b7e42884c51b6236cc975850931ae14a20abc55321a6214427390c11aa2441c81286bb0d7a1adc87890ad222a1314123950d25d6094416f909920b215bc76c92cd267201640c380f506ca055a2a9c4e7218235448838dcf09ce43046e2902511aa42646de8dc71db2154c0258f7d0cd644646e6882301c23f84a52894a8cd758b4428455391aa42646de8dc71db221442a991190d5a155c26b84888aa7016c81288511b9a208c26b85530cd5371e2738267218136f646a909909ce43046dd82671db136ee2558d51220e08b402d84b721e2154c02585111efa36ec41192631b7a08ca6ddc851204a373410a91191b76443a2a9c8511b6236cc700910f1b8e0a3414c8f7d286a19b4a8c8a652616154c2c684a89b8f35448839025007208b43e7882324c608cc2888dbd8a263c7a46ac4e704b64302428c4e7218221448698dc71aa2441c27390c110a2434c6e790fd1b7a3b6425f90250d26374c46a90ac9ba7139c86088511ba3093c8694dcf8d7a371612790ac90a3) (ReplayFast.packedGroup 6 0x208645384fe8b0b118c22f87750b0917c60e0846308c217c441081ea925b18e451c492987e238b2493c6fd03d610444fb4925861a24363108701184d242e33485670d5a585a473d5bd143123963c185a691c31c0467a48dd8e02351246ac7bd0ccd234631b889f91a2227c4108de491a3118c22f814b0afd2336323957a91930ffc9b142b18d3a12ec1584807900e03ca463c0490051230e46191d7096247c2461c4bd096e472245dc0b12e2a0334182953490f31c84437d2c7118521b623084630f9521ae21495dc90a30ff463845e98b76567c19b89070bd222344a847398e72242cae4484ba18a432c25790c6908b0fc4b4e9732906b20d41cb8399186920d654a839515511f9ec3897528f672f245d397d515c51e36624875b19691e0603484ad280e4ff4719413d808e5f7c09e4765861e54fa39fc6410a42179a39ac6570c6218cc5ca468583861a1430747218c2a61a2385c3ed12391bee2bb857320e91be68b0836d21011bbe014813b028202dcc0f46db8812078219fc31b067d1b5624082f68d7b0f4c94c46b590c62234358c63108b51abe83a90790ae641da344c6890d5e29240898aac8d5f042c0878b1e8d132bf4547810d18711a1e37686ee867700fc035937b065e5cfa117c2cb00c208ba01ac33b24e2085a003c00700691a0e0038cde8cfb001c4cc4675800e280a045c007011519ae0038a108cd3001c668460d800e28aa02fc00700bd170e0038cdc8abf001c6494015800e00522adc0071371015e00380568ab3001c5c04555800e25522a9c007126d1486003890c82bf001c0af44e7800e239a26ac0070f01134e00388e089a3001c39044c5800e231a261c00713a1120600388ba88eb001c43540d1800e03421bcc0070df10d360038d0e8673001c35a4333800e1ac2198c0070d5d0cbe00386da8633001c2aa42f3800e1a22014c007005107760ed81dd07920b7e2f985e68573062c0cb906a8417150401c8cfc840f107442241518a9a1772003c151040e001c1058d871251082e00386830cea361c3858db92175081e0038d870f190546003820b0f1a081c200828d0156619c37a82eb125a249c6c58925127e0ae459d8150841727bc3d980070f920c348614207800e082c10394430f190ad60a38cc0852351e40ed425b9d0e0a647a0420d87e2185c104c70324a5035e20e8617318902ee3198d2a804303347ef4013828e5e82003c0130176035c00980210176001c3e441fda766009628c96508027004c05d86830cfa19d434381c308121c2401289eb0e02369c94b82b903fa24bc218897519b226b40668fda83fb0c3c1a640258176004c01086750d061c2412d80ab0812070c17c80250f820fc43c8892f252e102c21e885f10c2493c3f995bd12f603ba012c0130812070c01080bb0f82497c9c14021802602ec01087b30049035e4a3935913d5009654d8025061e26b46a3897501ae445c061834c81af1a0c33e970f0e590096103909b1b6e36d410490af05f219f433a8687041a256c0fe8025252e0a944d282b51efe272488882150666035c4118393081a498c21f823110c21af4361957c804302ec00986830cea070c2048709004207f40128c9a8043284c4f54013802636e433a86830e164442009c0131341006e30e978a802719d4341870b0e06004c7bb80b3142d004e33a80bb05221a1c1058021062e497c00d80130f821e444a08765041a19f40e187e70e061a0c385820703ae407c6ac89c8852302ec18b82df000e0a4216fc29105f2256cb45899f25220c62148c6750d061c2c4cb87031aed02ee148844b0802004c0108403017619d4341870b05e636e47de42918d0619f433a829105be0c4c197892d252e1cb418a870b066225b44c496b312cd0cc630085f9002649649c996cf05e636e4688432f85be07144c14319a5a2259a16fc6750d060b7c188870b05220c6494b8db91b490c6633a868306221c2c6dc8da685bf079414886830cfa19d43438cd905be03346908d23252d0b7e34186750e1226c43808da71b4a4a5a168c52702490a4634386750d06109433e842319b2109c18c8445062a1c2c148898912da259c38d870324390a461489689131d0a46066900320021c6c38189a684b7082c10384090589093e30b8c26848f14bc2e285a4846706440c68ece82af3f8c6a98f7e80b3154424089ae806b1ac4972402d84ee010c1384005805a441c00290e3006a12f476c84af21e2144488a8059213209740ab40598466434c01a800521c600b488384af21e2016425c90fd097a3b6412781a7035a416481293391046498ca7390ad04a2091c860424f8466434c01a84ab000a438c0169107095e43c402c84bd1db201c425c90fd048e430412890ad288e025c81280112672208c93194e720b2164c289937e848f00b4883800521c600d42578d1b21e108ce0169107000a438c01a84bd1db212bc8788511222a099c0abc7332181016e6bf85e6806b00b4883805b21e235bc1198f7d006a3b6402d90f102ae0adc3874233806a3b6402d90f101c221b202dc00521c600d476c802d30be441a02cc02d220e1adc2904035805a441c02c90f10d7600d4856800521c6092c12a909921a6016cc6894cd19ad016e82c8067005a441c00293f121c5016602c803505bd0166860802d1a9d00d601a90f100b22334931822d0a22))) (q (ReplayFast.packedGroup 6 0x122e29d8129120254446b989f088bb075429d88450b72286430b85ad08ba118c2308713080e570443e80ab09fe122c6c888171105122e025848a89ff185c22e846109fd205e31989848aff18bcc5f445f83aa117c51485b50b5e15fc49585ef13d915fe30b8a29102e211496f95e7015615fc4d14845945216bc51148178b6a24d22f7c3f1082618c42bec61708d5117e40b86310c2e118c230845f03be4b7caf393bf07920fa4055874f2c121e6c47e8883038215f222fc81703aa16b451185b910da59cc0b196092c22102c43e845f093a185c4e089e713aa1d6c1ca884488bf18c4231845f08c2169c3b787a5121e365c2f7487f813e06d456a803f005121f6b05816302525704a7081b5013e022c500486d830a18c430b85ad10da04a4a7095c1015621f41d881b7037a051c0b3803f005202dc43f841f0be121fe22e89c914ee25a243ed2770be617d44c286310f42185c23184610382107c3e5890f10321e943b785a5028e249a436c87d0c62185c2318461110621b243ec1c1130921b647e959f1395205e0ea89350b7e205c410c5bb1445205e3d081132aba2804afc89850c8e58441c589df0f8627c41db839921a91f6e323852f024604d43db80a7067200a425088cc8f6f191c297862b038607d492c89f906720f64a2a420784fa081a30dc74f1c9d170e3c196d30a3616aa0eac1d50c2e11742308a190cb222dc44395908b0b0e6c44a45838f921eda090c53702da0484a43450588ba1184282980a8aff1174230893e8afb11742308969127e25f227fc88509fd151e21284c489fb10bc06881f289830cc4a1f438b880610942e141d59462044e4dc85850a7621f4293881702260e2c516895709fa07521c5c38b0226205c4dc85850982258c314953d291e02ac0838a1d08ba118c230861a898326e42c2853b10fa149c2be84c109fb562c2ee44c193720e2c5e2876f02261614293845d08c6117c23089490c3a253438084fd12f62214444875b112e21fc44889450b0613042a395d7030e247a2bec9b907161f6c22f971921cd0e2e08988170fb6161429385ad03aa16c45028a1f1291075608988170fb621f45168a1f12ad044e2c2887d0a4e07544fe899703aa21f44dc8817145a161430f87db08ba118c2308a0f0e0213f444495b31122271c089854683ab205c0ea8637104221b42bf838b029624e21c5c9b9102e0754410886d0c6e15fc0a989e50842051c2c2861f037e1f6c1d59539079615f41c5457f8b0a187c0df857e90db18dc2c2861f037e26e42be8bc49043161429385b11401075640b89b90a4e0754502888112f107562c2861f102e26e422e846308be11842d8886d03aa262c5e2876f12fa1c0427e897b110a1d6c44b896f0b06575c0a6892083ab205c3ed89b90b0a109444f88212b9e28744e780b11126553c0ea489f93722206440967490db16142d8881713722614b3a886d13ca220628c845890db205c4dc9569113e20862c289371271205e41089b88fb721f451487db12ba220431a89b90b0a06fc30f896d11a221b44ef88fd121e205cacc9281136e27ec4d14881910226e23edc9b90f7a072c314855f291e041c51c88dd13721f6c2c2861d0a4e11742318461140226142d881c1115115f63b7857c91bb21f451448d188c6118431a88828b0b251c4f88585144628e43de86270c7e199c22c87912e32142c22e845f21ae3664632489f88b2227c4c2457d88c6117c2be489f8a3259d2440c7bd1471215e32e8629291e070c3c884590a1615322c2c87d145226e444088570b0a1f6c51185272cb228044cc8985113e24d2440c58512b9215e2c288dd13711f6e43e86350c72255c2af89808b0b16143d0892d037e118c230862507fa215c48388e68b0b22044dc887d317655a40a38a2913be18d42c287db12225552440c9b9102f06fc43e8527140228a449a899f0c6a23444c298bb028e18942bf461b8c3613fc40b854690fb28644b389b913a217342e285ad08ba11844408931131e21f4443889312a654f4055862109fd224e22e84610162188c27f4881937227442e685ad08ba118c30d88811126151c0839557125e2572440c967137227442e685ad08ba1184440888b131e13fc05580b12a7a247a4f7c4a5012d27ae06697d893a326e431d89d11bae1ef451c882193a2157c4c289d12a7a02ac4108a1893a32864453895c9257282cb2c892a925b24b44c249c992fa59cc49549b9928e27c22bfc46308be15fa0cfc085033d26c69d98523308d2676927880d2eba267493642478c76091a4d7c5772cc926b619c9484934f049430749a5886613124a3c9471431268624385629043188422e846308c2070431c8820933f28a44ccc5b7126918362049237016e110405c860c932f16c4514457d90da15f24c7c45d08be5c824a5c7a106ca252a4c4c48509060034c3b48a99152151a4c1c04500e2025a4bdc45d08c6118430d85b109fa205c2a249758236057a4b6c46308c218d4aad955492cf149c500495b861a5a424aac629081248dc33a8440928f0fc4310894692a30ce423e961692971e243ba8004928f117423087012b2656f24a0c31d074e572a44cc5f530fd15fe43688990afd24fead287070a0b24144458504926f189422e8463021a34a4b31492f8c4a11742318547021a24d246ec55f12b9229e22e846111b9) (q (ReplayFast.packedGroup 6 0x5c14b5d84250c9a48aca02815927661e440e296590806208409392cb108a5ac4c6790bb07ce158422695ef2ded211638087031795208609380b9319d0b8e6428c0318ee185c43695d526b224845b98bbb162a1e4421981c50c9a102496f926924b2179c63e8c51018a208420a83bd18621c541fb959f06365ab4c69890901fe17b4b7a885881e32afc07882e3015a0fc4422830d126e254421e4845861a22b442288e991a22512456c3f1126a2424432843f0736311a3aec75d11d222b2498c79326390b8e078894912620b8c1868ca7121a24b62098411171d0b8e171830d166a24b42089691194d0b8e218827f03861e4420483e70e564a7c3a4894d05f22ea495782e32f8125364a6895188222e324a6c90d194d252696889308c1b18a430641098016208a053c0a7021123ee05388fa8017029c0054009814e0022455c0a71155251e0539424915b029c45648c1814e23024a2cb252d922b92498c0f1086a02b446e870f062e0c34498830d0c421c04b648c27081e2e72498d6a91795237646e8931127224fe208840f16a924c6498893987e20c3421e893790be493c49ad5bd194d24c6207840d15e62fdc45dc4090e7d03c655f80f111cd222eb538811111602c4312892f183a2e342f588ba925f1c04281492da6b22dfa46fcb2515ca1c3c0608e18912b1c6c1dec701060a4c8439b83bd0772497217ec2fd04fa26ea24bc0b10b7a125a078c0f1190e02b444a8b8d0a4e02b4428953d0156555c2018cbd008e329c64b8085125a55749c28c4707ee56f447e8905249249143f98ca12b9203cc633871505f2237a496cc97194e4c7c65885bd08de122a493c3150fb52256428874daa7a02ac3a688951979247e112906701d52256b9b8c1c8e9b2e3c5bf8b550c425eca349d519263e4f62245d0e5053f199486c420d819a03bc3f787f12492221caaf971481e302b42af8c86815b02b465d40bb88121a0a056cabf124e02ec1838617314a122c10689ff0e060f0c1cd8905120e20f43ee888d053e33ec39d8659015a1a4c10b86b70b7e4c0205dc9270e9a03c405d8895123e24b41868583197924b64ac8bca923f0374217965307e20c342c1932117ba1c549714895923e22541868583195122565e58c112d42218c44686590b76102421988949257185c18687010b06309c2078c1e923f185c1868701123e309a493c0f1190d244627a975a90af22dc45f87ff2ec51d3605d80f103fa4b4430b89111242215c60f86310e99215eb508863111a215a490cc89250e300a48fc40f1839244658a8b371222229e1f88617114d24469688af2914f0c0448e470b860e1c2a078c0f119751ac638990fa81e303c496880ba81e302ec4538abf0c9a109447393b307165014ba780c5307a176c87f865911721fcc60e85190a2614a4b5690f921ce12ac9c690a5059a1ac4078844d293a0602473cb3511bb4d6465348d1ad162f6a454d6c3137d229e65e8617250e307244fc3f731a522563418c9e90af185c32b863126b232a2172c315257d02ee65d82e50176594c30b9887171a215c449c41111130fc4235485785ca321a05dcb8d10ae22241f880bb1839222630b8c03019a106cb5a899090db351c6014857954a2a14339c3f101750dce339929101c660a2172ccbb06e62e34319886d10ae0c443e882e515661c044f48885818a33ca172c8850c2e070c3c8899b05ca319a442c63310ae100418886170cae22dc9528b3490db0dcc5c697db10af18cc3f0d8bf17b51ac6c1e85db216d11c695288b686e70dcc30b8b8d0c66221423881c30806351c4448657116a22dc6089249249e1c04c69932d26960fdc5fb874f17d248fc1d1831d2e1a52aa30dc7e118d111c644286330c2e351c57983fd0cae22d445b9249101a493c99681d1256249b45fb81070c362fa21b9d88706e621b444286b1116a49249228b2d0dfa215cb328c11028e1dbcc69847107ee2fa21b9cb5501ae2e3a172c633317e100c5ed827f06e603144f48701194d07a611c82e5018a07a2444c6331a8e62fc5ce48859a8e2a1243ecd47183921b66a38c1e90af2cb46508bf690a3555c31481c30f2218fc22c8bc50f7a287c28588572b76183a39fc6292a761104023873e908b101ca9d86292cf604cc39f96cf138a521239fc42b0e7e027c9ed4821ae9a570404f84e6902f5d3493b95c1025217d405b84e705be0f4c082815e8fb710841d485708607104c181923b2b311f2e181840f264d1d361fe8851123a1cc4c3646b58f7a4b3a33ec8190df917c618e83a52cc1160e35a97908abb10b43c184608227044c17940a79432229c05345058e3e19f227fc74f1a59044e29a874c814f044c0538a3088c71f2454d44618c92160a22fc6ad09d511760a4855c83f7191c19c81fa814f029c4ae41d5894a61fa053c1d508be11742828461126a18ac2d685bf0b6a28e450089f1145213fc2978645130a50149d987db014e2542230c5050c56185c0e185ad08c61184961948f126a16fc2da8a39140228a43c8852f0fb6191430789850146070431983310f96128440c957b265a05dc4ef4505904224d227fc61708c611840e086330822220c2f8885d032224a2245c703146d117622e8a1914464b7cb2c95e7015627c430b85050e0e268a22ec1d508be286429d8947108a11742458a3913963c4c1fb8d431309) (ReplayFast.packedGroup 6 0x10443198ac7189a190c25283eb07360ad4abd4055931e2b1a005c43b0196002420481cb0c9e06140ef89630542067c194927702525384ae087c30bea17cc05b9027005201540b3905b01ea161c2d685cf2bfe26ac06390e5007604543fc8a350015161e0b385a300e206d2150c6131269067e21d80cb001218cc2088c4d020b0fac23540cb991e002621d80090196041430b974d2aba107c319864f033e57fc32a984f10a60a8406288b50ede1c540a3946b27c220820cfc1e50b5a2442082c41f0812161c30886130c2a1b6c22080b7020e328c29795f90662129408285ad156e310464a839b07d6067a2c3c41f0812190c2c3852f0c564e14b3384410dde129408285ad309e004c15045878c86107c319864f0d2a161c32a984f054222d43b781472ce24f842d545878c8607942d696710b0d032e004843b083e193c065955d3046185cc278853054226443b78715028e0314a3593e10f8e2272065c617083e102432780cb0a5e18ac9c2966708821bbcafc8643094a04142d6984f05421dbc0a39618820b190cc3f93c30b41032e20f864f30461a544c0984f10a60a844c888b50ede1c540a380c50c8651ac9f09670801310ec0048617083e24ea004c617087604140c2841f0c6615bc49485ad2bfe195442980cb116a22dc45f924f10ca0022494c96303ca24462c388218c8618ccb388e250bea14dc252893e9033190c0f2987f0c0a4b542c3c8b50e69041620481df0c2e258c20f864f0f86206463482250dfa2084062814704fe244444e85ad309e214c3b7871528d612942c38029023604141e992e2913b107c87f9825093a61fc68697ec8d2b10242fa85370db6110405c8140868701c4bf14009a48a599492492271b92602c494873d0d2a0d0c00448218c2e2f9c44e8c0090332064924924f116a1c843dbcc752b3e30ba21dc7b7172a1edc21d8b7710425574c15897d2caa22fc43281c30c9e299c3d88b6b0f8636dcb50927d16b120865bb8413170620845338d1f16c11ede3db898a931f313465c8d1f0b76628a4c5c98b0876263c2699611076e193c3e190d5152a0e64615498f9316584421d864f06520edc19487c30e26435488d839b1271262e647898b0f6f10249c2966708ea1eda4c5c98b09a630d24c5c43b304630946404985812e53bc03581f4930318c4390865518ea16ec550497d8c2618545be49358c2a329221dc40903be24d45bb8b9517062e1c30a9869116e22fc927886508260fc4acf879b08762d843a7839309f925ee713865692f31d6c5be489dab3e2274c34496f82ce560a4b6c4a50b4d25a63ad8b6092bb0574014495782ba046c0db4953893a13aa045c08b09d5254635383e6927f00a405b86da9277190c318896324ee5384ae085f5016e00a40b384a50b56254cc3f49398eb62aea3dbd6670f6d134e090974d09a611d40b9893786721a9c488493592c6057eb0483d32c16058c069815f12ea574200ec409003924b6b0483d302c6590c269461b8c66186a495c3151f21117620b845c91d3006400681408bb312ac2ec48e7b07a32ea447c64b29e6130a445c0b9005121061f6861501661c14473966f0bd6140c44788651082222a473c3ed116e22fc962886511175a041e197a68e8f1d1c0808538908b60f42ed919690434c8c39042ad8ece4052078c2ad01e20c2c5ed45ff885256b2078c0f10bfe100495a82ad060a30721bfc37f0e925f022ffc2ad061a321a27ec1292de5139e3ff893a81a35a9c963872080b710bc13f840912c6016c27e80d109ce17fc92c405b82b2046c02d474d87ea074a171c06d03050abe02281bc855b1d340e582ad01821c3c0e58821108a3dda156c2af055a0b8a440c40125690b8e3a682e31116329a171c2e3055e59d40628881197a329c44a8c1c91bb100418a929c8e9b2cd417182af0e9a03c4b2c95db126e555c08d8127080654f4aed86292cb2070c211863d0a4e049446e80bf050a028c1f3860f0e9614e246ec31112691d3617182af11ba239c59a82e30e9a0aba473c55f166923764288b34855f321c15792d112a224e2414c62912c610241978441002e25d2157c2af05c6321c46e88e8855f24ac17180f12bb618a40c2828d12c64b7c19786db0e2624dc02a911b217e603c1578089221a425c76b869700624d0c41487e9010e12ac24290e10976199487d42e391ce10d417148e799760b8c1f88617127e239cc43892d264d239eb2988e6927f4b44473ccbb190e239c49f895c91cf239c495c3170e1e211485d48e7990e239c30b83f11256255a473c0f111ce259e21984c512c71024c0b495d8c2e0fc4c60892516fd255e48e8ca892a71dbc2d69640929b0ed4b364949876a0c542b849458e0224ca3f0c0b70bea057c273810485c70b8c3f08c86926f311c3ad8cb08fc31f8465d4935acb2237e38990be8fc30ab446f92d10fc218cc5a1968b15a52486adc860e91bf03c4468c403256922b61888de8855b100495a80f085470a8c15683e690fb17ccb674821904202cc0588ae490432f2c0578b2485c703c41718821171a21f465d482181e2061421288210f7e192cbc084c50a5249643c4802b0956024428c8513000a3b6c88b90f30d7e376c02e82b2904303c49d997050c9a10942628519028a5ab491596bb0e1220841da88ad108a234446f48ad880221b618a844e9043)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1274879808b00ce43fa045c7b90ff2185c08a807d0c9e608c045812090ef1bf443b49438e2a604249fcacf26b22dba033c06710e64bf448dc329051a266a108c329051a086c84889dd0426084486c868b00564c221b9c52f0b4201e49f241158c9e00241b981150a5e01f4194828d0ade1f243fc84ab0b8e12745f8815521e624fc063887325fa086cbbe909b25ca084401c902686e7193c03e9611022a07f43e3853b06520a342b787f909561274879821b018e426c43994d525fa439410884db00623b6a08ac64f0012262c42d891b022a18641b983ef00fa26ec3e38db524fa26dc4a1928310c622344cb49bb923626e63279652936f104c2068b6c92870c342c189429237045430c837313160fbc48d851516b1246e4c5811500fa218c446861906e60c345ac840f04361964c1583b31235268e19c95d093174b444c5491d861a24724c5c1fd022a0fbcb088bfd1316267e73588be931758445fe811507de4a0c08a83ef0c32262c4cbc85f101a48a492786590a8237224c5c30d123a32e20fec64f03f9206636785a6822b1fe424e84ab0c9e002440c885b131622d4924807d06520a342b789970f8e36d4879898124fa031c43992fd022a43fc4cdc4d721ca277410d909a822b185c2d68b3d022a2b5a4cbc64f2ca6260657b8c6915ad20663fc849d0956193c03e8329051a15bc4c087c72c2243cc10d80c7213621cc97e821104262774015868b26124392045c5cf093a071420281631cca022c2fa8607063a522c46c88189317185c004898b0cae18cc56b498b8012195c3188b3d13030024594895915ee25a620789248a2b0c0428a49618f060e324a1cb31171222861869290911712bc879487b8d4a1ba243bc94f18ad1ed663c80b1163115b63188657111658fa1c2cb8916c617a4534407d8ade01f429d852f0f720e140c285c90ff212ac24e8bf102d243fc87988a1018d125623e84ea88bf0114a0643858a5e193c22f87b50ff2171c0aac49d21e612ac1b293c117e20e142b690ae818f12549b5934900c642bc3608fe3227a445a03ec0c700fa055241ac4b724011fae0e397ac834b011402781b482ab1ee43fc849d018e00242b781a517e214dc0aa408b97e214d430486070bea12742d384ab03ca0d8cbbf92a30f0e5fb4366881901a602440454363818610ccbe441a5893a15bc0ae8155a1fe43cc2558185012a3b6c02e849510f61fac043945d0056050c813408b9d6e00ac0c286430ade022ca88804f106a069424a887710f60d8c3f58155010e03d475641a5a07244dc0d28f28906b420483e906926aa3b023dcc64f0f911b16607935915e111fe1ca8d60818f11fc3278835018e1f1c004828d095604fc813849d21e6019c43987b90e26446a033c56f269212543628067133d1ee696492fd2936086487295112135031e32787b92c2211fc30b87c721fe031cc118115305524fe69d807300da055a41ac64f0bc200243dc961108fe04fc32787c521fe409c54f86890b7216fc5308821861a4a323dcc47f0c9e1ed61db839b2e5911fe327847e8ce71464b5645c38f2209fc4b044fd80e64b9223dc2d32149078e20484408117168c2948537011501f62e787f880ab19142e1400980121914204807d0c56599c27e85c92bfa04ac9df893508f6078c05b819f27ca55ec9d484a100a913f6004807d0c9e557423fc7c908bf4cbc4cd839b873620d462a4227951216ec60c407d8012193c3e4932f00fa3c4cb2986170242089c1868b4d251a250c127c969170d089e03e812909fa002420482270c9e16b429485110766117a113c64f0f9219143da87b907a60eccbd1412196ee18cc32b88b5249231a4603407d8012193c3e4932f09fa608c23f807d305619ccb29898080fb002432787c9265e13f4c11847f073610cc061963d0ef625643358af5061a26042078943049e1d3c37a8121044e24fc03e447f89fa608c004864f0f924cbc23f982b0c66185c32b9653117e21944c5447f8012193c3e48433018658f43bd866b1336048449f82272f9214a428c88210266024c23f805289fb193c4d187c9132d117e27e801d012a4f4c350845e932f193c4cb439b906a0e6a4d5c17702de00a24d1c64f0f9243fc2f084ab0f9215bc9f084e309ae43cc88490e50d22124a4cfc0050b2a416a4cdd32f302926663e4911a932f5e6487f439b953a0e6c615498f98822adc2f48ca2931710fc1808bfb0f622a224c0cbfb07322a224aecc350eb6320249fc0b7017211d40fd407d88120b14160961f05025bb4133807d0aa524ee00586da926b24d4afe4055881204a4a708054926f17d4a7146f38de60bca49ad589277d24a6297987e922319b4366930909d5230e13f830f05792276001970691171074c4f4587816e161a410c17302da24da40cc4750a6e1474c3f47f98c9e14a23e6d319008213aa2f4c10f0bd11c8646187cc8b0f02e419c44a58bee02a221dc27f061e1024b9a439dafda61fa15ac72117050a861f5839c833f059c4ae41158c8618c4327986d3052195c45a8715018a59c43028bbc8197609424e881880ab078c005c0b7111500260e1864f0876216c00480cb00160154aae82a1018e57fc0668ac71846629c93e8c6c818f2b1c2dd8cb880ab185c208863300aa195445f8865158e347c6264055882210242d680550c564e14b3384410dde) (ReplayFast.packedGroup 6 0xdcb5741178072045a416c4b91059242e1cc8c5e91d7103c2088b589103103c209841116b5001e24e8643132a171c03980071216168236bc70130150d861b086f52d0d17ae50395a50e0e17acaa543398672179a099c4070266076a34ac0090dae13dc34a46d780120c3434ac3170f72430a27bc30506162e5a252d25907aa12944fc428989ee0a22282c0e71d910f86175899107c1115636785a0878b265429442cf827e408a113d6f712a1022e18a807588025672004c00900ea55640454121859e2e7a045c00900ea491c004888100ea100422a84250842115c8618121222e089c7f18abd075e57143fc89950115089e0728edb04da1ccc88440c7995e5a9c59e408b8c2e089c063982101150af634a85a683e7544c35b82cd1665019e0cf8066839f1b2424d41218a32220403a800908ae00241da864f110201d4004840108ae14a409086cb04c61b9c282872d05065bfa090c00900ea0484bf788ea8243144409082bd1a7602ac0048075080224ac44096a308ae1c3401b81cf0dae012410f850527ee4a8c0f981d30b4e185c2d683c48a0b109c28241cf807e073a15ec009110201d422b8e7f080209849c582bc8243002444080752962279c20096a30e1a23ac01b89e904361c5428598070c2e0484113861b018d27a64408009080201d49c582be93cf220403a97650011220618a800882ab0ed413b4075801201d4440815480bf0c4427c824100bd279603992e682ab0554239470d85d61c344c8c6f51b510556004807508460c4413f84010f225c4c6798c7f0e56031406d927f0fa233bc12497750dea0bac1f3815525ce185c3fc8bf10b5a196445b924f0f3a0ee41fb899116c1277e29782ab2781277619981bc91cb05a447249db8f22358a4eac1690bc1089ec15861b044d274634f93e693971914b6949bf8ce24aa24c0d385001521ee1b38bfa8e6b0874b3f407580120c542008075089e109c23946958a6a1e1a2fec6432da61e0cbaa42818a5e18b42fe809681530a04054462d808a01042b245fd80da01c4abd45e18c865b4c3c18d5c878b196445a88b724922034412874d13010a9e96681f70d9e09da0fbc27710f609ba049c27704de1a9499d4075812601d42e387f880eb024c1e28009076a193c2f084e30996139422183af07520c542008643054e146428685fd00ea5dcc38694c10c5a162203ac56d30262af40e1869503b607dc2d587bf00ea5bdc3bf877b04e65c7410f8cd88bfb190c32784430bce1654a6042a780120ed432780930bc2190c1e284e3099613942d68443075e0ea418a84011c0639fc2fe8d3b03a61cd4a3585ab0c12055415386d784e61b5c97447359a764e3c9fc82732f8e2ef22fece7f0c86070c34a80b90bfa0a9c1f387352e8a56fa39ac1c30cb222dc927850b27f2183c2d58611028e1cd4acf882492233f7c85f80e51dad20965f6982116c11cd64df9821170d17f632182730bfa5d1422088e927324e3c2d545fda7f21b5cc0d85aa855720942b341cf84c24e02049c2ab0012193c0e78401062a0ed4294852f08860ebc1d48bf127824e3407f85fd13a207144b6971d043a024c13986e70cd21efa2fec3af07520ed418a84011c064f2c3b381d31cfe09846d589db2701074e9e58d3b1395073e0048443075e0ea41da831508021fe40e781d30a262af44e898490b4e17d42fe86050c0e18240aa94eb05064d6c48885590dce087c13941d3839e0aac0e980088d8b000c30741d38c8e110c2f3864f0a3214342398647038a1e44b56862d25d9073e0048e030ff212ac1da83af055604fc18a8401093a185c0e782550126136c13093811bd61cd430b982b1202186c36241cf98b239fcc1580ab0c66186c32b88b5116e4924406898103a6073c1dc83f503d6062c53e496d8c86179c0b68474818f031c4b649d1957a2fc2155c009062a0ed41d483af08861fe40e184010c9e1efc3c88645055614bc3159667270a274422081e10dde02341b996f72e3a0f9c33482a70dce09ca155c64f0f7e1e440048315076a0ea41d784430ff2070c20087130d2a27445f893c101fe5c741f386690dce087c139809309b64e6435982ab03b5274632288cb259a52ca4e7c3e702aa5bdc2d249cbafbe05e20c0c1811d3e3b240cb8ece939319b4a5a41f3880210940f9816d064e25424e3c60902a927068ca90fb0a8643624dfcb53129e2fd24ddcd7521cd266e0e392f6932f5524160498da59a4e3c2d3498b9a765cfa063c659116a49240638633265a2f942f48bf4818f031c5a9496d950629f46128a8a927f142c307491ba05e45c40c4907091170a0c01484f7022921de39697ec8e6b42dc85290e728263f5a355d39700e625b22b6d81330920502161c2c30d560af21c2c52f0d29048630b81210709055630397e907cd04863188801131a0ee4c698b66822b00a400580a881972fc44f7987e818f2d2c2f48a568117185c943838480cf173c5f840098f72019c29781150012185c045893f0ff218cc2e3865702aa2fc445a81472492253c6348877259e2fba045c647022a1ee403386170a5e4b44b0887f90b8e12742d0876f2e4615b4647407d91164422033c07d00ce193c968885b0f7236d493e92cf022a15bc30b87f90956127487980c710e64bf448d8735116a492487f8b7710ee051c0658c8e80cf1ee403e87f90956)) (q (ReplayFast.packedGroup 6 0x3c410888b5248a555445b924f101a160c58494f5250233d496080ab175e1bd47118bf28b0704cc07881fd042222dc92788b5248a4b044ff8211116e13bc1ff83a3063a2f3c4f6957915dd0efe30b83be88f7104c2c1980b0e62214a1dfc1fd08f60efa2d9d555029a285a2d4c1fd195d16062d98ca2817702ec3db452d943a2c4a277c211116e203450c447b94562e0a1dfc13303fa329a17dc3ed081e0bea1ddc14d02962d921dcc14d0eea4a12184c81f122a1ea2108c62f19c108061f68309318107f60fe8a310c5e1bb20fec1fd0266080407896b5077d08060fe85a90422193430a81330c9e28c431785b50ca622d444b83b927660e2c968870f01b250143fc85db028e12ac87b85190a265ab487c90e70ede091437586c10b024294296820126d621cc37f89468773084496881fd146218bc30a85b50ca622dc927880d14025a9c51b437186162efa0fec371042207f42d443718b5208444ac89830b6a16a4108864d0266193c1b893b30716036406994050bb61fe428c851309565ab48738245214a4dac43992c9124e28ecb5d80152612406c86c949b259643ea1b8c615130616d43178653116e20341b896a715ed0dc62d48211026613bc2ec847b060a18544c185b50c5e194c45c87dd116e493c45a88490e02634c3cb873707720eec3a787152d5a1dbc33b96bb0e122c340a6837107260c54731447b8c2a260c2da862f0ca622dc927847b0e9e55c22ecc615130616d43178653116e493cbeb8b0289df18544c185b50c5e194c45b880d2d4d11ee200821b07465242108c21108f628c42da83bf8c5e1a42108c64f08f628c42d488250422594c5a7421188f604cc518864f104a16d431798d3077e185432988b7101a5a9c567924f2fae2d74aae8b710a561f6427787010f2e1d443ab897311721f7418287370e761c644a388c1119e208c37185d9042111ee09980f108f620943178a07168d209630a862f1a4a0ee4c69447b8b52109c945847b038610042d487910266209413f85c30e564a7c1bf927e904b18544c185b50c5e194c45b924f2fae209223dc5a9084e4a2c30a89830b6a18bc32988b7249e22d4924847b2d32589c44289fc950b18cc5034a7d85ce29f20f4c427062607a467b4a83875e27b253ec6772d5929de927880d2d3d1486290940494c31b4c4544a49850a284251cc3ed07d62eb2420c307108128d61869328940b0f6c1e6835c8d234cac5df40bb885602ea341c1c32aba49f42ed8e5a8b5304cc34180f10b6a193c3e390ff0ff2176c255853b09c6132c26b84e5221243cc8728edb0b521a449fe94208d071a0c09980f1146a18542da862f140a194a51aca350c9e5d6251ac13301e218bc44f8c4c8d071a0c51a4a178eea55aa341c13301e216d4201864f142e109434144518b524ff42284a178c2a04cc0788a2b0b6a285c5248425026603c42da84031471292609980f10c2a28ac32787bf250e55645ac4a398c9e1a0e3df90ff0d06176a51aca3501a218c45038ae6946f57545734a3585861854068928715ed28c609980f0945b615462a4a2b883e3492514c41b1a49288e30b98a4943b4ac4617413382664b440098b830012004c31998bf179d286659492b11881282e53996051495280e2068924802704cc96880128ddb0fc4c6942c38c9e5f6a009c0131406299a124c7d1080209fc1618e23132e1c2412486ed24fd280e00986330012250ec5f8a78910f29e4b118a508bd70c1c1f68d268a070ebc67b40138bd600245a386330c2a195c45c87dd0fe622dc443864f0a0604cc00480130c66185432b88b524924cb4b898bb48027004c5018a0a802722e43ee87f3116e221c30a864f0a0600245a38009002622dc45c87dd0fe6221c30a864f17c6140e05987050616140c077873709da250a009c8b500261fe250bc63126562d1a508c42926c5281645b924f1409283e4cd86ee941b56945d54a0bb13a59ba502d5a517c5280e319966e8b7f049498145bb816602c457341339406305430b8a03156e280c34a8a050c8604cc2dd8ca30716186c5c14133b04200242df8427026617a672089fe8267190c5a083052f0a0e2c0628bc912da58042f480ab02662e9a502c0091406245e5e7968b165116fe6578643140a245c2dd85bf194657e41c58b82922f18c43218655116a22dc924924f2e2a245c3a78b83084a5e141c5896d131e0ebcbce4a0580122f3a501ca030bd702cc30a85ea9407280c0048ba094071a54aea894500121c3c30a861b140628145a38647071629e42dd8bd4940b281421286472f0a03142f38be30e020ef487b87152ef1281630a861b168d280e9ac8ae6940356945d0447b88f656f2009c49d002511ee1fe8a0084533f5c23d90f882731d8409c822894030fdc56649fd91c22bda4fcd3912675004e92292490c864b5437e96650c0a004a4fbc0b101662b6a2dfc5bf192904563538114925f1884497433b86764f524bac12712e9029e03280a689ef5c5c27b49818812260244ec1c3300d0d4e1a9889c80ab181402a401d876600724f8c5af19b5232621088c893df1a7c956494b8ade252a2d9c5b3141926de20889b69307002407844c98992260a3b2c27f0ec927b6188937093d30ebc38949e78c8635f219ec3fd06792646321983488730fb421c495188223302053c6c7014d090e24082429257) (q (ReplayFast.packedGroup 6 0x494c3818ba1001210144c188a90c5e195c45b88bf249e219410d8dc9087e1d3c1c996ec8e7302b41f88617123a308a33bc05f151102b641e80ad086a4ee428a885f0b73493c5068c408a472f542dc8bc686c711843e486770e7102b605683630602148a41cc57b21e5148e21a864f102e5c921b1c83d06c50dd6207830126510d8e180840f015a0d8c99480f086c70c0420783f1087a217c406843502c6229c1ba864f0a461f241b1452399722cf4b2e8be286eb058c21a864f0b9223341ba93b30a465942056c0ad107220f62078a35130520e61808133107120ee30b88889073193c21a955d0f920c5c42248258c264c9a056c0ad0f97017c52840ad815a260c31783ef0c321f2a056c3ef0c32193c180840f087a48d4431888d026602b4c4c964e8f3f18641f7846a8eaf5ec4ae043758602103c1f8851510be2034962837515d25a445e84375ac1a0bf4595432d8c32289a145c791038a0dd414583e6851f0fcc20d828e865717244ee429b87ee1d6c30e832d0a5616c4ad1428f84fa1c0c14d832b051e1d5a196c75b0f3d0a6e41c832d27620a6a40fc011001a060a409d0f71da6065480f47f9a03640240c78e9e8f53013c243473b8e7632ea1dcc3b911361ea23dbc1850f6d04ee006813a8f6f5c0c47347b187aa0f6c1d68386877318d41dc432587960c923cbc323023e56123abc2ff2a391d4665f87891c7a001239dc5b7193107ee27a81fa8e7307149d984332c7a030cb588a608e33104c489412d8766196a08ec11d025a00a2382c5c928f91bfe38d83050e711b8e3ba8a9c8d230fdc1fe8a428d071c1cad295e51209194e497954d2b790ce632383388acf189c2b3430986124cfa2a4c75b0a910a161e682852da10bee2078395063626a417d45d981661c142ec883a8c43199c286858e8bcb4d4c2ecc5e3256516ce06294848b0742dc85c84b9216514b639486dd1a290ef67958d671a790926389910c83fb2b0c55b81fd04921c3c50987bd0c4209243878701077a18a4a9e84032d9e02ac5328fdb158e160c29692b314d5160e38085272e7e3b4c072831321750ef638083bc8a5b0fecad28905107a569c54443bd81823ddc05980b1147d092655b87010c4209242c183bd2a7a157c10880ab14ae4acc53443bd8b0609242c4852d0b661c6c9ac83bd147a0314b3a45b3a6b229022c4c315046d160e12487010c42160ca9e8211015616249598a888b132a2c182820c8b07160c9ac97371481160e9ac8a53148211640668715077909262c182490b1218345334589a5a228f2124c3110e022cec05582488b070c4413f84230b064bbc47e97d719de2a522c1d5590f7a2b1a108c7bd178a18fc22c8791038618a44288dd70a1616220fec2111552160c55a81fd12122194b509653150d160e5548583156d16a60e184090b85160e1f895bd120e242440988652d4214842c185b30b52295c65b88bb148116ceb648a788b530fc418697f32641160e1f895bd12122194b5085832d9216cc2d48a0314fd16ce5018a6e8b530fc4ade890710261c04310860d061a309c2068cb71489160e5018a5a8a4310444924211842214845628aab15720fc4ade890910ca5a845458925082229a430696c914f514862908aa88b031f04888421184222ae4296d35914a5084629082111541148655b8413124908469ac8a4683fb4ae4553405f83fa017c3278133015a148462f8617042222fc43287b118f114861df80bb084e04cc02f85210a5a4ecca0295f114760054c67928b138914b60fe8b29077e193c09980ad0c2e084445b924f24da1d3c67a86f5101a5d7408394f50156587c916428b94fa0a2a277c90b18f10efe0fe83bf026603c402f839b18f231042da862f18be0fac206861713250efe09984ef01e202ec0fe85210c9a0e2c1df4521826603c402f81fd0b6a2e0c62f8617314d00d634d8034877f1604620405f80be02ec0fe81330c9e03c463c9647117e2194b2996a11829017e05d805f0c9a160c0e187912766100c1c583bf063a0e8c46480a52f5214821dfc1fd131d017e02f83bf0b06070c05d879103fa04cc2968b7f16de185c10888b7117e493c43289ff2d422d0493e8b508a5b017c0fe8133194e185c2968d2480bf07f45c181fd0176160c5189647116a4924b24841b2c4e031445b924f0f22017a296c41118f10efe30b813303fa02ec2c18ca70b5214b45af83bf16dd14b610888b5249202ec0fe864f2ca614b22d4cca70c2e084445b924f116a49243c88b831452589c062805f982a27fc02f8bce8b0b161457f810f16451616085810d1879160e0fe8b290c2e04cc0fe8ca7042213bc45b8583116e493c9408bce8b070c7410d840514ed14b6c408a2917fd13be30b813303fa13bc65340bb817616a223dc5b50c6210643ba85b30bca613a1dfc5b50b0902ee30b83bf03fa04cc32780f10b6a084445a88b7248a493caaa852d0b061f142ec81fd042222d492285b5116e493c96081330c9e27fc23d8bb717fe1a0c0fe80ba8b0704cc0fe83bf01e2084445a92452aaa160c96092d117e5160e29683bf03fa04cc0788211116e493c45a9245258227fc49392d1173114b609981fd077e03c410888b5248a555445b924f0b6a160c29685d988f6313a296d24f101a071496089ff08f62c4c2968bff176e0c7493e8405000629da2c1c13303fa) (ReplayFast.packedGroup 6 0x27fa077c64f0f7e140c5df861717c6104442980ef07e20b9a102c42904091dc61fe880d249e383c0e84725a5a22dda334c63307f6634c594424384861c9423d864f0ee221cc291888501e2140c18989b50cd21efa3b8c8210e4919a694f86690e1e0a1a392d2d10be32d1c2f4d68b15ad090e2f48242840b08e4102424395ce185c39286330caa22dc927880d116a49243b8842307fe11ec1d985f101e253841fe957929ea5d74936879d07b60c8405581070e9e1bd4b1c835f050e090c11182f28be30ffc23d83b3267e21245f185f11769212631981e917691dc630b88490c66195445f8865110a25dc3b84849a5a2212431888ab111226e456c488993722222455c9b9169121264248b4690a3214459a488790e62f6a442cae711422efa439c5af17a9216e06080d49093581c56b47d9a5a22d1a3dcd6a7176d1dc65df960716311c9696888848daf2e0c5bb96c9168d054e0a989508af3012cac442b380ba0acc69c44f18392292223dc6d7065222a4327847b10b613c493e87b91b6913c610186d7130621cc19484f11151080e19488a9040613c6327965308f71b5c1948a831151080e36b8405065222a413f88bb0c9e1efcaac82031306002442d89151b6a2842101c64f065222a445d86d70f7e5564202827f1306216c6da8a1108f502760e08655116a492445b841f10a6613c11286fd04061bac35f87710af222ac3ec809d09e11b5e45d805f0c2e2124317845b116e22fc9278865123a221c39289770dae29ca443c05f1176212422d88b7249e22d4924891d267e24cc18e8329115210a431783a32a8223cc02f88bb1092116c45b924f116a492448e933f12660e8c44384070c5e0ca40f488a8910f017c45d884908b622dc927880d110e242a499ca992b4a29ba48eca5f2b4a2952424c05f026621245598a8514e91dfe4398abe87f30fe4b8898928e4f1c9c3bf8468922b05f4953887292270c74508800306b50ef679583bd1ace282469a48f380be23cc53d490b94e64a0452548f380be281c55c446188c22aaa439c56f0f120014371c6e3158d1dae1ed88730ed50e961d2884c91cf1b9437382f2919b017cc698ab6857b0af42d1450387fe140a45dc32925a222a23c7c6710cda1e3a454c5610026017c05688a908b522e645a92492d3122a645a92492d32299a22dc62f08b511ee5b5847b1729226e82d9049089a411a392d8bf14e119de12e94ba802703c42b0889b0c2a186c44d8561015a004c00493592baa2b22009c6771136004c2b080ad13061c94aea894516911c96ae092770bee02b41d8970b0c9e2ef489a8a650be604a40e183ff0e49226e44d88a79a8e1582392c4271282232c392871f2d860bccbe2822304ea0254294489b815a2e0a44bc67503752226c4e9606910b17a45a3484980be298a34ad82d29f5081e38d82068cef1a54078456197da0a8e33b8561015a2d641d883ff05463064b2c8af710422e844c186330c2e212432b48218c6662fa151c3b107fe185c410898305462bdc2d7863313c2212645a88b7249255e499f831d17f50a8e4c182a305162fea410c633317e2e823abc6332c090a8e93b85f90252070c1d883ff08420c7468c82a3297515860568b591042301a239c4f72f110b9e398834e8517054c4a740ef8c2e286a056c0ad01de0b9c5f68c0711ba2124145842525360be49d980c511e64d645cc428b88e6109494d83b107fe07143c8970527660a2c57a83e715ee557409495c10eae15849ea93d32f8a09d2424d67306c75e040b042e781de19da0b0cc1d0f120014611877517f503be173836302c221244b389830c5e4ecc0628b030c320c1432b88b90fe603bc0588c4090930584626816105ce260c1b180092f0221163c48005102f1dd461545558c325912173c16105ce0c142aa93b3018a2c0c4798baa8ce75aecb56455585ce1934219879106c6058405681c524d24ecca0281590aaa100c14583e72dee19ca2aacba52baa30ba173c36302c20b9cb3988170aa91ce63a583268aab03c439c8554902f0d8c32787bf12991ce631796051755155656e883d16090efe05880af174d0d8e0b08a9502c20efa173c161015a30d2145d3b30c9a10ccb5882e724565ab20b0c16108660d8c9458363015a058414585550e721e8e9ac8c788e7310140ef8b188aab3c4cbf880f10c5e205c58c964d116e0ecc3d1436382c20a2c326843306c60ffc1d8970527662bd42a385550442023c46c963904ea06f419097412f8a53ec2ea876286c7058414580ad06c613dc9d980c50e710d8e3278f1316321934219840724d20d8a39cc8f3177d0a2e0b08739051610cc945428b82c21ce4145805f10910a2e9d980d308661934ba781330aa621141d1828a90e7088cc25484994f25a2c5284739815a017c554441d8b6a2aa20b0c739015a11cc6478849083a21cc00488850ede058451648858c325daa439c8490c6258145df484988e62122428c5af165d11ce21284732b9d212658c8c8f025259ec2f9926910921e2451680049093101cb04815f07a62362422c4250ae20ffc32597850bce5d3c0698553319e1584a5d8a4e907b1c0c499473980be2b1c4a28ab688c3555454b428b8c9a10ccba794051476257c9d984072aba609c1459700815b02b45f680ad086a0714327861707e21ce421984610f920c3406187150e4a)))) (q (q (ReplayFast.packedGroup 6 0x59645a38633092a004cb3788b7249e238444f8adc892b11cc5e7447d889a42ea239c82102a60c9cb2c80250bd10c9e1938bd508e618cc3098327002625ec5d54473804a2d1c193c327004a20845c34327904200940a9832708064ad4c1b8b58864f0c9c31996050cd20c9e0128013064e5f5456b4327ad162b3218ec31d1f260a5c7c2431da27235c48c942b582ba05a4193417b912e06f20a9c15302f62efa0f6cc8108de31ca0bdc153004a2ddc5428c7902a705ec5e782b50c6605ec30a8153063a195c1f58615082218cc45a88bf2492219491381ed1c5a10f40a380c5176a0e4c17c861b109a2e8218ec6150c6658ec150415382f6054a15ac31d02f75b240bd420182d249ba0bdc20102f600945c18411056a4efc3a78617060e5e2a15ac0130c9e1c4c6208ca30eb62662100c4730bd605ec100812b287e02ac2398025056a11f2239cca707da009431782b5170634ac60a42b593720ad2100c617040200945c68013004a5d0c4be862f08e511f63418b58887f1034c5042b5804a03c415a897710ba218c446843f05ce196221fc025056a0fb41838d27195d0ad621f84132f4e218c44682b4887f2e1430a843e88e7195445b924f2b4a37244bc8b5e821300ec0ff81091a6510fe3858b9487e71724949415b82b61e5a181c1690bf905ee0bd8bbf07e61d5c0bd830287e72c640bdc17b004a0fcc4508b4687e7228430c80af2bee0c1c5ec89f31022203420683930fe622dcb0286590c5e03cc2d680f100fe06ec0b48b6a82f700941f9817b07da0c1c30b98c082f7004c56e8ae3061a05ea1f9cad110822b221d2c16703a90c760128b46860700945bb42e7a49249144d786fc82a7004c5d540ef872a054a048c143038e51a2012c64f01de081401296590a8e4ecc060809101de193c18140258c9e081401282e68123036406983330a52144c23e8091092a014c13181bc8607175429442e7a7660816077820501e20a8e2e4852f02c60754b0580d3066606d4047892c840f21bc32b420581de004c327820503be0f2409585290c9613142ea847d01224964aef85690a2614c49708494840b0a8c317856f040e18649689781040a4a1c0b04207854618bc10382a30c5e192c9689269015a2c3c56f8b0715d60fcc1814207884a192c968978124b22c3c56f8aeb018a0c2c10342a385ce192c96882a3084a4964062894b0aaa2f8a173d2d1167a2b9c41e8af68547193c23941dd87d60a8a077c0ef1e260774078862f25a2328c18e8907111a185c17386512baa221a18ed5a517a907760778f13074903be07781dd194657545ea41dd81de4b440ee863105cf2e6c5038c0e83bb2f5c65295d5183503be07780130c9e0b9c96880ad063a03c4b3981630e261f0c0af812703ba01249db44078022049c43f81dc863b02b42d78c2485cf0b9c1d2967324ea31ec5e095d518110b9e0098a3905ce03c4b049275081602b45d18e7308790b9e96885af0c5e184cbc08bfd002628e45d1932481df03bc18e82e72ce63202173c0ef01e22cbc1738bd4863b4b440778bd5165e186491a8c1881df03bc96897d5015903be1d2967316320e94b3980ef25a202b4576864f0aba0c74739843e874b4b4405680f105f7389c4f840ef81de0bec30c84072ce64b441d2863108d658145dc446b8c62104c3cf43a5874a320a203c2fb01de101c318846b2c0a2f4a235d78108d6252c5d8446bac1a202c922955518c5101e6598bd70c5e6144b0343a597ae48d460d42fb965e03be30982fb080e0e9431880ef2c06597a1d2c013074a203445b89f101e259cc647440785f6184c96880ad2cbe203445b9869015a597c406885f07de145461143a5acbe59745d642fbaf020bec1d2967316310e963098b3d0c62214432a88b5248a03c41aed55516190bee325926925a202b41ae85ed0c622ba458782fb15f10d7696880ad06ba0fac21a8aed10490d76207841315f10c761ca8b0c85470e5438c420984122cf2143c5af11fd08263ba8b0c83d30fec10440efa5a202b2009c32901de004c2bf832903d20ca40778d47054508162788bb483d303bc0568b4681df07a423d80ef02624b441d28205063a2b5a102c28706ba081407881e925a22dac20683072651081623d92d103d20d741028b4716d6103451143a5874a03c496881e905ce2d1a1d2c0ef08f6072c1d981310b9253840db926b00da023c42d802886bb07a423542e78c5e5812143c7d903d30a1c424863303d2104441d41e988f603bc0f4965905cd0c7620383b3063a0c8600194ba85cf26e429141e983d20a1e30b982e83d311ec1d9863301de04c445a88b7117e492443281e908220fc491381ed087a051c0db80c505f217241d280f1267e0b9c5da41e9909222dc40688b5249211ec1d986330c9e0c841ff8503050e07a43df4287916e2034190870f116a4924077847b0a460a1c078933f15be5a9c5d743218f722b82143c5c9076604c41ff87270dae0a1cb95835d30ea088c19084d10de50a1e3b0875f050e0bca36bc76b0ebe2812291c64f0f7e140c5df44f1ac0a2c3a077d2d101de148c21a86d6863b0ecc203831d0faa13c445797ab0051148e077846ba5a233bc5bb42438e022f42077c0ef19de26e2096c617083e18cc23540ef81de20842d6847b048604a4096852281df03bc31986170caa212645b82e7a49e) (q (ReplayFast.packedGroup 6 0x3152190c025015a080c32797db020a0bfcb2788bf10ca080c63682a1191d041617f862f01760bec30b8655116a49141ae409d813a04141a7832087eb02b44c18311080211c4b27434f87ea1864056832d0c620d3c32a86f5116e2034afd874d0156388c1d3d60714f10cb64bf857c864304140a7c0bb0f950416082809d815a053c31883a70642186419686190c62195445b880d2bf6493c05d83f7015a0f841a780d124da260c3ac809d25a2184a196c413269a2894196885307261dbc17c871510d50e9e190814f10f2186417f964f116e22fc432924f015a18c41fb834f24da1d6404e96db09cd0c860a783f706c6104c4cf8658829f0bec1d38321130603c40a79611114218ca190c20306410e9e17d82ff0c5e080c30d8c8e86c702ec58c432194662b1a17dc0bb0c99053e05d820316362f04b0380ad04064b44afa4105815a27ec01240bb80be041431880bb08f6134432b88b7249e053c1ba92b91521053e0a781330176080c3bf414f815a4b4405d810514ce02b4a3f8aa8820b15f405dc0bb020a053c056802500b60bfc17d8617082618bcbb586570eea22dc2918b6685f7053c20980ad004a185cbf988008517252c5b5414f815a009402d814f05fe18bc13f84090386080c06b865716de22d445b889f0e0249149278b5d2696623c1d3874f1225053e30a897d2cb22dba082c0bb015a009402d84728177185c082812d020a009400480ad01762014ae68a2c8177041417f841f0c5e02b401280bb0cae5dac45a876f24921bf40a3814f186a02b401280bb05fe18bc102c89f18f1041610282ff0c5e041414582030dda3182082c205082202b401284090386080c08282e7025249f41d3832085cf2494621410588220bfc317810485870a2c62b420585fe18bc0128409015a080c06b8c7b0cae1c0444f88b5116e30dc924924f02524cfc9a584ff18ad035e0128203058502ee1888d18815b080c05d80d715120b9c06b82fb0c6202b4102800904060d8a102c203040a29acb028a4086eb18c42098104815b0bec31880d705ce02b42f685ae85f70bec06bc0d7040602ec2be837505ce23740124375804a260c1ba856082a7080c09980f10c5e185c65781531679081e32882030266294c55c8407040d194610186190c2a2caa326c203167918ce10180bb14d1184e52e8a3316b915f61018ac68ac3080c64742e78c26080c099988705ce11cc06b805f0ac2295c5a8861510f215f45659659169d184e173820312fa04ccc438657116a4914239959916b115f61018881020911ce1018b9488b7227407842e78c6604cc6a385610c2e0fdc0788657116a22dc927879b0f3a1d6422d82e7113e027222dc5610406227c60b42fb8406308a143c481050d080e2be8202850f4a7c395861284070bec0568287040619345b0428785f61584143840f08b611cc18680252652260a22dc2fb050e1584328898308b6158432888b9130519463198013004a248c536428785f602b41438b770c9b0bec453461b8c2e0c3442b86568bdb129401241338266002401243e1804a29c4b038a4685f7017c1f082fb07ee260c31788cc85f70bec2bec28713710bee1f0857d094a0bec1f0800901e218bc30b83750c362bda2bec2fb07c2002407888eb07ee18bc2be42fb850e0f8400480f105f632042f692df163117b614383e1001203c4317861702a631e21f0c025050e2aa453c96c9156d0a1e2f68287001200e61888401253e1cac93f83e10072170a2f6c64d002617b45d5882116c1193696882868bdb017c32689830c5e17b433483f711991936012813301e218bc01289428bdb0a1c30b85ed026603c43178657116e19342008311254a2942326c13301e218bc1948a0b0d22634a2f6c617004a260c31785ed116e193444f8b288c9b0a1c012831108024a922f6c62f0cad0bfe4c18024850f017c36b85ed015a193417f800901e218bc379838b09a260f41438651116e493cbeb46f385fe002436b85ed01e218bc0568a5107ea233236bc5ed11ba0bfa2f6c5ed151217b46a38a668bdb0bfc2f68669884e25222f6c2ff0bda2bdc00480f10c5e185c30dc153182917b62f68d4715ad17b617f800901e218bc30b81531a8e2e0a17fc61b015a193401280130c9e0bfc099838b0bb61c4cc1e893921f50bfe01282ff14825a2c53542ff804a0bfc51f935914e50bfe30d80ad004a004c34886170e0627fc13e82ff11fa5b7cc5f81e90bda18bc38a9553149a11a43c18a448c37009430d8d47104229aa30dc02514cd184e01c86bc8bfb1b441c644a58bfa046c4ba84a5002e002a2fec963098a0f4c20481db0fc21102252c64b024e046c4ba84750949101e31786311581057eb05815f02c6101a104c209166917ae918874c8bd30f2cc48405180a2323a2a4c52b0a9115fe209857f08b516be44f8a80850f017c1438ab088e711cc0568a588aff0fd445b969b117d157620b841118a9139e2738b768aab01fcac740678a6e019a291d24f257104b61f8812c887f18943b8433f8c3a0cfa028c56f145900e6028803887d70fac21f4503af2e1eda278c30d1011134630b81fc892b15845f54203830a080a239c3291151040e08187388177061405d405f830a017a003c52f000d0dfe2e389de864f1f340a0403987b60dfa01ac0390069054eb0196a6804b11cc0a98025064e) (ReplayFast.packedGroup 6 0xfdc31b810301de318a081c63703820fdc3c881c30a561874acf88fd1212220c43284ed0c1e040c2d4897701de2ed2056c29b003618fc314804903863204295861d2b3e23f4392924918aa070431b96bf110603142768d8880370a6c31480492ad210a400d82870f821c4c05682d5172a2e1c186863508261d6cacf91a31cea23f41c992450f4e1e9411c830f0e2a1dbc1c486bd07965b3a16ac41105aa249465142d58eb6446a056c29b00360a1c38987c112ba32040568bbf0e061c3c90f42878c52174c0f4c7c12ad9006e14d80490ade0c1c14d82ff050e55a4186801b064255a45c3861d0c7e1e4402484290c5215bc0e1823905f6183c16a83cd0a1a0bdc38a81e886431c0c18684112d92309c30e8ca280372d1c5ea84110eb6006a17fc29b009215bc17f83078256174c0ef95e7143e0f2c1e682c285ff0a6cab48b770c6e070431f87910c5201242b781c3190214ac30e959f11fa220c276860f05f71f5411c83ad2fce14e216ac6292a7611040518127017d0b0e2148239075a5f9c1c4865b037a518419d82f685670a6c143c0490ade070c204832f12c6170c00c82868537035c4688048840f00243a84203801231aa0f7c3070e0e02cc21c95a483bb00245ef4153861a07720a7c2392d1d04b60048b908093012409695db17da012e09695db0092012c2af821116c2313405dc0cd112a3102025c12d2bb6012405d9569009607bc6268635102e568441485b9121d012eab486292bb606143c89405276610cc57a84a502b213dc18b84c30a4e00ac093870f099e26c49ec914d23164f5402586c91dfe053c8be40bb825a576c024815316c218dc05d41ef825a01240a9d5db186904b60248105813a03de00480f6813b00246244049820a07bc0968629013a157c0248c8d0ba63062024d5690abe1294194940527662bd40ac83170a4e11d409393d927aa012c02482031831041604e812d0a761d6c08283290e26054c0f79569040d054e2af9569030a50149d98af502b20c5c27b852708ea26c4349802b024e4f649ea8152840f567c47e8c232e962fea0f7c09d025a07bc10381050abe1f0418b84f70e1e58748cf827d8e061c045e44207820a027409681ef0abe14ec19487130eb608163e0831709ee468a0f7c55f2ad20ca40c293b308662bd4252831709ee149c26289b10056049c9ec80ab27aa012402581ef04063204651868317a9080e2e98569255609ca0f7c3290a761d6c38981539e06453c8c691810d92053e25882b2825b00240968c208267002462e95d5176504b6004859100120fdc04e83292e0a035cb2c87130f1a04b425296e90e1e4cf473788fd2ff6554a096c00918ba57542528bb2820b129404e40d78012118a068c4ab010d02ee06696d4813b027405d92df16b260dc5a340bb813a02ec2b78b870a5603442938b7a81a32e1cacf8903112218743ad89d70a8a11bc5c1409d813a104431b80bb07ee034409585d325be579cb8b80ab087a217443092490fe607ac2aa80f281a3027431b830d08220fdc695843d1ce6306205dc00917220274004863707ee34ac610409d8176027406896591832555c083852b066e16c42938c0c81a3301c05dc09d017603441fb80d70c6a30145c140d784222e52068cb770177027405d953d01560c1420d80cd0c6e54da05dc0cd01764b7caf3831709ee1c3cb858fed0e061c045db40bb813a0ca44ae8713017613dc6aa40bb990202b631484090882041c63c87010536149c639409d80122e440048c2100122a6c04e96590f910276004841b019a18dc0e083f7191632d42c883052b3e109c47e89092492210cb5f81ef18d6051c1d582d510b209f44a48bde80bf00246104025801232d2009cc8b001302b49688025001211ec17f805f05160024009847b015a22b402f802505fe5c240968c5480bf02b4004801304fe11ec45684050406193c3e28db51b6e2842012c0250012004c23d80ad115a193c17f862f04061f146da8db724fa017c5bc89b70f3d017e004801308f602b4456864f04061f146da8db724fa009430b88a1001211ec17f8013015a22b410182c2804b185c004847b05fe18bc0568013115a02ec1018ad911262c6a004c009029e0274b458baa8013035c0a780d10012017c04e8a91130616d41fa40098406027402f82ff004a002420080ad0622054c17f862f00be02b401283110802185c04e80bb040604cc582405f813a0414103805f0409081e05d8203013a02b45828c3711424b445b14105820a0814068809d08d630ba102c09d017617bc57d410585fe18bc04e80bb015a080c0828b0482a752f4422405f80be11ac546414f817602745814105986e22843cf8b63081a5b6c61640d78406313404ec09d01ae0414102814e820b02ec17d820681af041406b80ac82674a947a64105813a0c840a98105026615fc20e420580be21e455b4105820a04ce09980f082a70bfc190862f040a11ac05d815286430d8c10180bb0c2e0dd459e42fb8b6a2942103c05f026629320a7c0bb00be081a082c2030b6a2b1a04ec09d020a0bec318814f0c32195445b880d2bf60c841fa83a6864318c430c8655116e2034afd88b5248a02ec10187ff269a0f842308982829f0274082814e85f70274082832d05f5041605682030c9e0094bed82ff020a593c45a92450642555445b87ff269a))) (q (ReplayFast.packedGroup 6 0x1c043818b40802b00540b5855f01ba04ac20184250c8e179c2c381e10bf2076c0b696730716380c0e184d30a52144c28c84690ef6054c2ca828311ce0c9a06ec55f0256157c06e84730e1e0c1400a967303fa191c1c584252e9e380c2af80d312da05c416f8553093e092216fc47d0325037600a8e030abe037402f4171808200fcc67416b8abe1efc2af812a802b03c400d816b2d2a57c40b882df0806192c4e2801503b505c6212840310da1094a638403084a05ac0b8855f295a19d419c42df82d603c400d8425080628eca46887d0bcd05c60f082df0be65d3a0b5c425298e03c400d816b02e24dfc078801b02d605c40fe855f0ab6145cc67800b27aa0e8a0c9d0cd1da6064c80f43a38bb606041d185028a2f05c42ad80f1003607f42af80d30aa6140a16fc1db03c24c4416f4505a4c627d200ac4252f0a00542f34339816e109405c8339291e18ac078801b03fa03dc281c5db0a06127c3584501925e5534beb429b8f860a6a111c0b10c4617aa089c2230225118e284860e84331504231821880030da439e88ed0ef2000447a883726e513fe74f8ed32a8e3b2a273c4b91146219a231c827114a118a268d0f50aea43a2004c0090f31130e004873a83fb00240fe44a58012164224fc0090f1912660048e7888f7002440d447380125ba2238c00917f111ae0048b5688cb0024655446380121702230c009185110e60048b68883f002461f441d80122a4a206c0091865101e0048c4a87eb002456143e180122eca1d3c00916890e560048bcc86eb0024593437180122c021b1c00918250d760048b92869f00245f0433f834a121219bc9bf25590a46006801905221b6a197c66509d50cb63b285192fc90c8676d8187204d0c7e3e095570f7d0c1e002839f0d12403c80b9019232a406c3c09010813f027cbe1430384fe397494a42ff8c5249dc0f74059802e13d402c42fb8f261e5417942f7a16214147b642e780e212a2094c0091671007602d801b0766007409480f1063e57044b180b70016067c04481b285670be46cf8295052e3e02147cec92116427c13a82b3218a0a3c1738fd0851f00246c68d8f09b20a3c2868517260a52dc29486270c1e152c0c081bd03f90b9e07094fd1ed90ace36484b10566127ca7c42b385663f44364849909621a7402e80310fc6208c43480871a12085c23b80b3051a043c7b696cd20290ace258869d00ba00c4159847705ce1f8c411808701c2342410b81851eda0a34087801f202a011ca3942e789625292159c6c9093d0a3e84590cd0d2e07fca7e8f6d042a208c14790d10d461ba467286cd219e0014375873d0d190a3ea7e8f6d1d920a3c25a90c929f6155cc16428fa9b60852142c4b129b63422120d1d3260a481a0e0c1c1051d04de4d98137000907be00d80f101ae173431d86290cce07bc78987c083df006c07880d704820acc2e6863b0c52199c3e082e700b62754150871300fe1a4c38782f707e207bc208843d10c21fcc14290bb216e42cc07990bf0a7a13ec65142858c52006c07885cd04ce0c5c128808f12ae10c4142872b0da907be5c18b6b168e2d841ca81ee85ef2efc63c83fb016607b428042e78c521734297862d12690b56218872b0902584a120c01b01e2035c159824105aa173431d86290cce016c3e083030a261a4c1cf82e685ab035c00d80f10b9a18ec314866700b60bdc3e082b30482020c10082d505ce095c13482f509ee316485984bb1d8d0bde06b82b3003603c412086930b9a18ec314866700b6070c3e089d505ce0ef428885092dae0a8418b858285cf1b7c6398bc703de325216ac01b01e2080423281c3037606f40b39303024e067c27a85250f5e4cec39586a5062e232c13742c38e062cfa159c52701ad0a86186837085370024389878d22350a1e004878d11bd09069df95e70af257f20efc1c303b229949cb80bf073a028c2ce41538f5a1e0c5c5412b80122a6a081c0a1139d036e0048c9880b7016c00d80f101b617344b7832e81df046c0ae81b481b7016c056c949084e1efc923405b81ae18a400d80f10c761734333832f0f82016c31d86290b9a199c3e0923701560cbc0b3956f03aa1eac30295e9018a5b741c980ad061a1fd2056c4090c5211040838c350812077c640833f18a9016e0b385e08037006c024d5db01ed006e02488d10036016c056870f099e1602056c01b00924b445b0805b0536012400d8c35015a579c0ef83cb0ba604ac967872b25a24ee42188629050a15bc31b924d018a576416180da815b4b440778b6080b702b400d829b009218341598c3516c21044173894b25be15bc092805b185503be1908baa81b704acaf38a6527b206dc00f8182815b149c14d405b8c7a10a431481c3081209fc197893107ce006412080db0a7224fc35e401b80922344024801b00b6040c96880ad136e0fdc31b80ee8207016c00d8c55191e5554487924f2fae31e2056cb9502a62daa02dc01b00b64b7c0ef83e9015a040c1438b6b168e0e540f78b82850f18dc20880ef81de249462f410380b60a6c2e995e70156077c1f492df025618fc00d80490ade2efc1858703020615a4236850118f1040e3a7933d120a1f7439b871525f60b72056d2d10091016e14d863f003618a402480ad02060a1c6318b87072a016c5ea81ef19450a1eacf890910ca4b441508b6a8207) (q (ReplayFast.packedGroup 6 0x34c0cc92d10a4e05cc0ba83db00ce15bc1028263050a24640228043060e1a24389901d2036408c81090170d6e20b2183c3af06b10a1614289e90e2660b49749254850b0a1409f83af162d0a160fe8181075e1a2480e902320321a3c249426383fa0a14041834504ae098c1d789e9027e0cdc1834345830204fc34a8b16840b057c0e2813d07c64f6c28682452a56102c2938205050a020c1cf428584da09ac227420582be071409e83e32a564f6c286840b01a606644b692d10a4e05cc03381fd050a5cfc022834527160c543319395137608142c14345808a0a3e98983c6850b4b440b9817507c6019c0fe815f077a4bfc0278181068a09cc18a844d2d6255443378482848b189c9ca42058b7a0c1460c416dae7e535a09ec13d05a2057a09ec15f0c8e4f6c2f380d3033204f40b6815f27b6191cb0881c50a1a0814307928b138d0816331938882db057c9ed86470bce034c0cc813d038a0f9c0b685f70cc6102c2298399075e03fa0b6c15f27b6191c2f380d3033204f4102815f27b6191c2f3816d038a0f9c286860f0a6a6072110c15f0c8e0714310420582be4f6c32385e701a6066406080c3089e0ad448b85bb0e1e3de47bb871b02a5066631489552da104f60af93db0c8e179c06181c50a1a102c09e840c80031b1c000413d838a057c32385e727b6143420580c3040a25b4293974f2c224b441f3806701fe166c122860f0c4e6164110841d027a5ebc1af413d83fa041c09e8745281209bc18b828d058a1bd41428199051e431a0ccc19909fe3b0ca998ed6850b439c767909121b20a14852441db0b207f420e9409073d10761af8d05109626ec0cb901909664072061c15f038a5ab4061859b0a1a198c4ed4205838a08141f3440d8f820e62205c6610b1d0d160af8647038a53ac974825704aa274c3368483077a143433093f2840b1f040af93db12da191cba7961125a2019c0e2856f040a00141db822128660d1488b90f32136409c88d86bf03fe1a6c6e6873d104623049a286eb0936444403489c925d242ba1ccc8710ccd08160af955127b625b401585270c8e5d3c2f3961125a2019c0e2856f01fe16541229117215e1b0c3a481fd0f0e26fc4e486cd090608121a0c341073241740c78ede873306440cc8eb086834184893818d1dc508161a09433068a081413387210732122c81d913f0fae483a1ccc7210732102c81f81951e75102e416868f092647221ccd041032a3d22102c92b09ee08148c29197105a466a1b8c2bd064f325459084f118e50af606282bd09de0c9c1cc84f116190c9e58c849719010af6062808505360a8e58c8c81092e31e214dc30d0fbd07b6204976082bf057c00a80d682bf058c193815e82c74d64232415f81ee019c968961102c60dc420e849508c210340af83fd081e0e6421b885f101a32dc20f416380ce0fd4b0892d10252004c2388a2e82bf1254180840c80cf59cc03385cd0b923c4c14d80670b9a03da033c49902c616342bf808f03760e4c2be960b020e0a8c0f695692c12102c0af8f1300ce191c28985a7057a1b341de8b210ac2203c30f8c908aff582c0b186470afd15f6b0483d32c16058c2be458d8a4e1262273c53f09cd07b60b1960b2c120f4c0f6857d836a57442be45819eae3d6c25685131eb107b693a8163093255a4b0580d9131a034c0af80672ce606142b783330b02149c2c684750056011c63c87b503da3e247ce8e8326aa144c7cd458dac16058c323930c8b03582c0b18647008215fe98684748afb023c23a44999e2659cc24c40679e26058c0d281632c16034c23a853700ce61fc251961113c650bc4f19643137e12222bcd2ff2e5506e698f8485008a06e2202c3ef080915861f781d1101a217c94144059cc2145217ec0b30e0e20fc17e4361880a5e2c613874f06c1157e0868d1c8ab743e486781991da9155637d91b08aa7414c7698187203d15162a290970d3242322a2c69d0d364382295c58d3075145e0cc904e83171fe40c58187032a413a0c5cecf03163aba269c63f11a911f62978537028111a623498ad1df511a66b684bb096a45da1fdd80907f6461c25f918887f712d425b9190874728b40288c8887172484b56435382ba047cae84339825a0c9e00a812885bf113409542b58626017c0efc313062a077c5d042839eba3e640cb8fac849327dc0578aee83bf077c38183152f95077e17c831307f6077c38a93211829077e1898445089a112c0ef8315056a0a0c31382df2d9e092216fc63d0c4e1c0c168870f1b4a0924a9e95572da25964aae8a65014602849cf860f0a4a0f9c29386f125d6595c1c642b58c7a0c4c22581df0c4e0fec38183150a5e149c092870f1b4a183c27684f52da20ad4059865283bf1c0c18a83130e1e077ca9e8e19056b5a2c57741df85f20c4c18a8445089a112c387828305be07f431e87031b4a0fec060801f2aae18a4b68801b24ee149c09380a3014203c409285cd07ce54c43a5952d056a0804128838d03be1c5499092530c3a303a16fc7031b4a0fec0c282df0182007c532970b2aae18a4b688047014602840a08353182a18f499092510e2a1b84168852511924b34293973f04e90b7eb4587032a7a38645774283802a0926b458af684873b4c7bb80e11fb505c60b89035030e3c2a0b8c18d03123aa20b5c7011705054e381824281bb) (ReplayFast.packedGroup 6 0x42ac129824d217a42546df82b10d3a3424885853b042e0a34194951e86fb1a8c3d4413b803204ea1bac0230ecd0dc6057846901060fea1acd093215200048864345a062443c8c9914d233245f4363946e867316f40574137826e3832193d1f923d241ec2d3857701e10c1e0fe85d301050bf613f840108460f9a042c085015d0af6387815330a63dda124c2490b762e620e5c1cb06710ae61df82b8856706f40c081fc820303f408082ad836a0aca086c10d190102a63028537015200a214bc0710a120914254407d815e01f48724009893e0022149cdf305263e0c14a8fa685270a4c14b91308407080c1fa8397013907e61de80ae83df11bc05741dfa58607ba06dc52f285502be0578c9d03be31cc20980db1642256c64a40db83be31cc06d82ad16f5036e0ef8c73015e32749688c0d01b62f1c1f685d91929036e06d81df18e60c3417f8aaf0c5202bc20486db0e7e02ac0fc87530fea161c2d941df83be2dec00a8b2126b232520efc0af193a049406d9737181a108c0ef82db04fe0c4459092ef038618a4a4788fd0fa23254a1997d71875077e06d80af193a2f1c381830b2e6e1c3c0ef90ba815f036c17e8c730f7a02bc17c976506162f1a057c2bd015e2f1a15ec0db05fa162463940af815e036c17e8c7304222c8415e9675018a116438a95a90d6a3032057c0db05fa31cc1088b210c4a0f0c1838bc7015e1c0c1fc4307857a036c17e8c7331761ef45e28433080255642298c0d06fa105462d42fd857a036c1868c95121a5b249ac840f178e2c843068c0c857b0bf45908b7b01b60ab463987bd05790bf65bd80db04220ab463942bd992a2dec05896a710221fcc4f592cf18190ae62dd8afe8567062c0fe42ad8a423252151c57521dd0a3ea859896850b272c2e6851111c90a0e24398d5090907e63c48005311632720a7c429029d01d615a807503b902b6056816382c604a207dc62927b21104b9f806b03f102ee1518283055a093c24f82110806313407d80bb256a2fb207dc283093e100c31495572fee5b44141849f04223134156824f2e6e2fb421195572a7a011c0a080fb0806070c13f82d107cd0a0e4ae8283050a093a141cc41093e0a3c141895d05662eac306896917d90aceb64895c85072a541418b02855b0054151cb0305374d64620428fa5a22fb4620828f093e31142938c3b05fa23745d5428f851e07bc581428f9882257424f9569185610544ad4285882224946204283988a2574bb88815121223846204221860a017a0afc15f025908160309263013507ee0608f6b016716ec059839483e306140e5810b0559015627a89ab00a907a6a4787c882eb37ec37141738e02317a06cc6710fa5002609f87130012408a069c2b31f1d02ce05980af06e9033e0cc89a081371b0ca33405382be014c06c9745086610940f4815f00a6034c06c974528da149c006806703fa07942b785c50b2a19940b98005010a3f8c88b90f31db61afc031973f09363dfc43a809b01c61fb40678fe3222e3b6c86182d304a242ba0b9c66502e60104023815682e710bc2158425086619ec10240d981a6014c215842507920f4c0af852701b205cc0af80c500ce198422083270cc21714062844103fa0a8c0ba83932d060e6a0bac085053505ce06c815f00a6149c0f880c5085610941e480670c8e55ecc3f85f508820c9c22082bd03f903660af80530a4e07c406280d3085610cc21283c90082013c023953b01b2169c1938337077903660af80530792034c023953b0082149c062842500ce0c9c33281fd010a3b6a069c05307a605cc06c80d282e7057c323852509ea26b206cc05307b2057c323847501b218a4286868481b3191c02981f108ea14dc2d584330856057cc3f80d9085e149ca8085c500ce025c2128665137e4ab4390820480a7014c4b680530c8e07ec29240d381a6268c23a413d9236030e15c900b032240a2029c1c502be04f41e886470bce4f6c286840b0186149c142806700a605cc0ba87c11bb105d60af86470bce4f6c06185272c224b44033820482e700541ff8401027e1a240608f550b762f0a029d611001a4b440b992e9038a057c09e83d10c8e179c9ed850d0816149c142806703fa05d400a83ff080204fc02992ff010601140c0844704e5014e060870f027e07f414786e90d4a014c136828282eb584400692d102be191c2f393db0186149c142806702ea2464b9f93d9068905d60e2815f027a0f4432385e727b614342058527050a05d40af86470bce4f6c06187c082eb62e404181751db505ce0e2815f027a0f4432385e727b6143420580c30a4e5844968828500ce0c1c1ac82210cda120c0fe89c90f8200541ff8401089204fc060817305070dc49898283099e0e66085810f165d0dc606093130b0105ce09f8689232a05ca1acc5270cda120c2fa86290cc61684366834507fe100409f828f0d12409a147c0c1051d0d160fe82bd04090c1ec168285827a0f440af81c5048a14349ed41998ac6013c92b413d833204f2102c1fd02e608146378b1d1816098e312810d080908161029359162108165fe8924833354ac0af80c327b505d60ba91ed097e47c20bac4b5106905ce58f9359192104f60af85272a5605d409e83e300ce07f40e293db018a034c2868199048a0dc40e2815f027a0f8c9ed850d048a54ac205896d0056))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c1ec80e70e2660b4aed806f04364f8c32d828f01824c4c24740e78c4e274c981824681ab1c3435083b512de035431389d3048e015c98140d58e2660b434a92e9012a196c1ab826e814708dc3c4863b0c4e14bc051942b006d028e11b87890a5e554496f86270c76183c06a83d307aa110c1a984012856534c15f80a31a76231a06ac2370f1218ec4df84012536113c9d492570332068c08f957b044e1284067406580ca004c21182f9076a113c1e883cf08ae1ef43e888d1004a0884073810701aa03c43c48005041234741858731176a2f8c1848b4681ab04bc313863b12de14bc307833326160352073c01300ca108c17c83b508ae1ef43e888d12536009411081b7037a051c044808f013a57b418580e395ce2eac5f18b47067a19f204ed25730d6159a032c42305f20ed43e888d125360094389809d01c601940608f6d1ee63d542a092f081c70c2c3e880e2813b0be4009842325361c4c22783d1079a0fa422b87bd0fa22344110810714420274127830b15ce038c0e6880b25de2f8a071c5bb0f6502760098f7b01c6039c331865f1fbe3b5c047850d012101960608f7a802713fc1868012804b01942eb85cf06a204a403285d701ee027403285d70baa173c07885ad0a920092032c065095613fe05684e786160772255c06505f212ac332845689770c140b044ab876a01921e1c50b05610d4600d80f0817b0d4405e414fad764ab2032c0d70b9a019417c84eb029e0eb411c962103ee1b34365886a829f199496784ba8213127c25540c99faa0fec7ec40bd9d963b441ed8ecc81331a9c15f406581ae023c04481b1034e06b417c85d30b9a0bfc078814f0cc2199432e84e70e1a032403280e31fc501961e18259290209948519019209a431c7b8908f00ca03d405e809902110f0e7bf82f9017a5f8405190f325d660ec3628d0281930be438683db09fe038c0648f7520a2368c05e97e10af6028c49080048193038c12c826501923d7c822904301820a34c6d40c9878615ec00289ef0192433484f8d8121150326071909b0192407c6c09010819303d40848d330132032441197c324c654bc7b444ff87b63f0c7e08fd11fb209641328fcd1f9622cc9328d3289cf02240a7865d0cc2173407882ff0ba6023c0d382f90e1a0bbc6ca8fd32096038c7b780bd2fc2028c307852b2b7239f20a7c1a70b9a13ac33292cf05f212ec28c814e89bb4c5425a43018f12058400283010745088611084dd05f24b4427b806701e2139ca0281592ad22bd49d98475011e087413984f18c8210ccba085270a3219cc37444ef9d9e039c7b944eb861a0c1460344e789ba0884ab4856f0975137696888dd09b30c14268c30b174108869688220898f0c344ae44bb8f12001418683a2855f11bc02782ae89731224237435186a2436c1f190e886a30fec20990d6842b3dc41fd8f74814f085436784d10a260d4493992eb30fa003428785090a220bc40538e8f1e023bac75a82d30972017c66a8cd30c4e183c0788531081615dc0fe8f052bd61e2a25cce8f1e023bac16982f130ae12ec77b840503de3042053c0af0a221b3cc3e92eb0a2653ec37484c723021a2c7f5917f22fa452c83686eb05a60bec05387a101b2460a1a8c2150a26134436790890a1214441a880af09b2144405782570a260bc436794fb098e158c7f5917f0972452a26cc0310a22144c36781ff29f6095c37484c723020bc48a5868b1fd645fc8be86c305a6026c3758c19105e4bf44a38755042d0d4632184d906a24eec77b44d99e023a3c66a8cd3048a095c17884b91dd50d4626c8ea509ba0d44781853d04ae12ee78084bb1d1d0d463508351255a1da43a185a489bb3c04747825703460bc477582d318320ce454444d99e023a3c29f825709770bc425d8eea89a31ff410ad0b507f20f1c77b86a30ff642d41fc90891dfe0fe41e38ef729fa3a043518ce51e021b0495686e91e0a1b442b98eeb042a01a44b244bfafc2050a25ec95701e112ee1698c18896f011425b44b985a6017a25bc48705de19b414b44b5a5d60e32259c3a90f8d12c68678ed5031a4152257c6af095e46b42bd91b8895f15d42aa44379d9243240c79048864f10dc19344ad8c5212b2255c7131dad012e314804b095512b600d84abaaee03c224dc4eb08dd126619c8c80886f10dc738920c892f24dcabb449392022702248c3ef061a5b02151d0fb0546415a237c46f21d243d41e390da891f3d547b98f7509ce3dba23bd0ff21ca103488444718d025aea237c46f07da103486b446fa1ce0f6c86c4469a1ea15dc82844618aee3d82223c62711f110de2ba8573210910be8bd9189078e4642212d17907da45da20fc4d120a110768b5908706da489220ac4ab08ed02be25d80ae882712f4057440d897202ba205c5b7015d10162d880ae87f712dc05743f9896a02ba1f6c4b3015d0f8e25880ae87b712bc05743c7895a02ba1e1c491015d0efe24780ae877b12fc057429188120a42183c4dd060d077eb3e81de873f1eac3df42d5801e0b5204dc0610135012e164804a872b166c3a342fb80c2026c41888d705a61b0c375871c85630bec2ac40878c524f6402088f680bb017476a84b5097643b426390de80bb3b5405784e3099a136437290f90ab643b486f805d18a600cc88980870fca1f8c97e9263268a501c00287412466) (q (ReplayFast.packedGroup 6 0x45bc1e39170814f1a7c13680a7035e03d40728ed281eb06bc08b80f5014e095c13686a504f20cf47618ec51b7e4994165433d835e039405342cb8cda19c4a0a822f0d8e0d9495d800484f3045c07a80a70dce09e405787310a2243e213cc0f5035e045c053825704da1a947618ec51b7e208c931809b0a223b5210fc511241506be07a81af0a26029c398882a835f144c34f8fda822f03d405386a30d3e4374398851121bd03d608b86a301ea435a08bc6a304da03d476583530dce0fe410f86a301ea0a7c0538731043e19c435186a501ea06bc3df82792256045c28c929f1fca0b2c02f4279806223c44119263060a54ba10fc0f504da1a8c76590d70d3e1a8c07a90dd01ea1a94351908d0d46029c07a81af006223c4411926313ea23147fa851923b906be12b90a081eb1b9c07a83e3014e1a7c0d790ed0e6243aa0d7c6e701ea0f8c053851901ca3f5208bd3870f5612ca07ac26d1d9a1b9c1e380f5022e09b412b8ec481eb03d413686a510463b0c053826d0d3e1b9c345803d1a1236fc10b94ed051a261c6d28f2d06523a140d785290353011c31e930b017e1534bfb41178dce09b405383c701ea1a8c931941906ca1b24a0a806927da4d1410f81cf0ade045c2ef85dd0c7a06a474b8ceb19d214342a641a98a32142c6628cc30a99045e6838e9281eb029c12b826d0d4a1a7c35086e7022e00ec07a833d1e4a3bcc79f88f11b024d9c4118e9924c64fb428c8f42822f3a9c7518ea11d5201a401e88f11b02208c744926327da146475540f5814e095c13686a50d461b9c2a183a1078e09e40c283ad06da087c7778edd0352045c07a8eb286db0ecc1da80a704da1a9437388231b9a3b8c29485d3098d087e364806924c64d14a0c93ed282a073c2b796bb043e14647978f4503520db475e421f9d263a6c0d4836d043d0e86053825704da1a9434f86711dc23bb47908dcd1046498c3988f230a323a44117941506ca1b1c79393871e5109e60fe83a11b9a09e44119263268a095c1368eb7014e1a8c34f86e70aa60a5476298db28324fb40e7814d1d7a146410f43a184da1a9476142798dce14a41e380a704ae09b4352869f1b9a208c9319345074209e4777829500d24fb468383e88743095c13686a30d421b9c337866d0cc219941d085dd0ad614cc762952f28320b241b28a3b2d7605f4b1e847510ed0e862b78ef5039f01a40e740a78dce14a437386a30d4a09b413483a10a26029c3328220814f029c0e6c1cd230d0e86134826d0dce0e841da81fd010a3b1a212c6e70a510e8606b83a104d2199486143a18d4a09a413686e707410fa67498eef1dc6636c78e43a1814e31620a8c5092a1205421acce95015e3fe21abc663134d0d4e13686a30d3e1b9c15f427984f23c841e38f2c867b44cc1f18ee6866f1994237432f9b3a364c05780e2864f0e3c25a431d88524bac55193a08613173410042f7a39e47141fc8f16857f3b4c86e83e321d50af676d90e5054f0f8c87942939e8247d41f191da851f0a3c7908f2d078e3c52147c279239a0fe48e14279815e0f8c8f2424d9d9e0fb476640e39da2038c767410d821a2c62115c66308ed089e7b98f6f081a3dd2085c10b020908868c2918f07c63c1a10fcfc71f8a0f8c74541f7863a0fe414941cd9df60f8c8bc419987f20f1c77b415d885e10941ed840d230d047ec6798ab0281039e19c80e6823b3cec2068f1a81cf07bc78840e3881a3b2a06acf351e760fb479440a39d9a0f1c765409d9e9e3d442068f528127024c7d58fa5078e3e7a049c0931f3a0f6c7d1409387da10347cd4065866a0c9a026c09d036d00b600982f9004a088403283b508ae1ef406a802d097618ec026809300de09e4138866d0dba023c04a87050971024e0268013076a035401282f90442019401684570f7a12ecb14800301ce038c04980a304964e4410f834909a1038e1da96290006039ca8880e302aa254c96680bc81c70254289846e81470be40098065076a58a4110802501aa00b422b87bd0976013400180e712de024c04780950496122423784a30c760be433185110a120d243f5860f182a14d4185935905e62e844458af681270ed422b8155259a544419780bc809b004c17c8065076a115c3de8221004a035425d80930d4a0132049c3b508ae1ef4016800512de5e342b7809304de270c9c8807f01460d2460a870106b24332051c4570f7a0314355953d29a60af42f89313123d024e31d83b508ae1ef413796f9012a1b3c36589c90b4e50f4292814712321aacaab835f29a63524071404d8026009417c8065076a115c3de822101aa12ec4b7863b2c5210d40c28003049a09940dd81bd02ba013401484f5048a149c04981f7054e19e44e48525068e047c062817b0652576cabf82f709de0af41d085f126260174427891f0a0a3da2016c3b508ae1ef40168527066d00b61da84570f7a1e244b7938f137e1dbcb14903304ee00b404a80a3091211bc47786d9036e1e1c33f87490e12047caed929b2afe04741ea85f101820af4ab395c2823f0ed4115801d097e534a051c0a31a6208aa06ac2f900260ed422b87bd004a03540028789137e5ebc3a096d92752189c297977f0d9a04c4bbe856525fe09c206ac2f900260ed4b1484570f7a0194012876f0976035408f83d107fe039c389411f876a15bcb148185089e) (ReplayFast.packedGroup 6 0x1a7c35186a5014e00cc090868b23be46148968335052a084c411873124c647740b685191fe905b68e4918523be0a8473184c70ac603c41df941522b2096413c848a8243144c288812104b24bac0e785090a2204940b687311e8e0394801416d9c223c1c057919731ae04aa090c26f024252042b781cf02da454c398916882db092416686c3013605b411888ef06d2401a166d1a12442451c8018001045e488c1b388ef2105092641792fd03ae36fc398914683af4224c5a91a2839f461439891dc806702d402e80a70d4a1a8c35086e704d6094c0198f1b23be4564896803129ee208c9319345284647840b991c90a261444477816d23b905ce3368671283250440e740338d421a94351803308ea0fa40eb8ee91e5200f4a7b806902e5075e19e812a835f47dc1f18f4682e7208c931934526e650640e78f4b06ca15bcb5d40338d421a9435185130a22075c01980af222e144c35086a50cda06bc0b990ae835f3fec7f392f9035d05ce04d81732135075e74e83a11de906be0b9816d215d05ce41792fd29ee446a0b6c6c30136539c7e440b580ba029c86a405d884a199402e406586be131a02ec065084a1ef4350869f0f421b9c09280a70d4a1a8c345866300ba09ac12c816d02e606bc05a81d721ba0f1c87541d783ae43bc84790d70a7a1c0423c41d7878e423485090e1052a0cd41098d7b09d506be85d90b3213a0f1c85a92d30a220bec85e417380ba09ac85b86a3084a0a7c350869f0d4a029c03284250f7a017413586e70d4605b4092866304b202d48738173035e480c8af9139240a0b341b640b58c92144c2888509290201c417a80b509ee167425987ba835f1b9c350869f0d461a940538065084a01740b682590f7a05cc85281af0e6244ea0d7c0690cda19c46df882324c64d149f6941926e6073c1b2940f241105ce39584ea82db0964135816d236a449c8d3917122aa1cc48db85110a3246b46c08ff082db09ac3de86e102da07f417f90b1061a1e8c58c416d8672102c0788563194612641f8830d24a1017637380a70d4610a421286630dce049405386a30d3e19b402e8da5051e04e40dd81fd0466021475d4139a60661f208bc0672e0a13c49d9405d8dce1a7c35186a5014e0194212805d0cc610d432487a1024a144c288850902e606bc08b816d05f604e20b9c25325d612cc386859d0f7505b67e980af1d1904e62478ec4822f31647eb825305f6429202ec6630f7a1924092805d086a144c288850918b2094c18b929f0d7a36742ce831d2dad01763de8117015e0a8421a87a10a26144402e8ec71d1a094c17d8ec4822f1ef43d082a12166094c18b872b00ba10d485082fb0a263f4a07ec0cd025901963df87c10d4218f434f80651b4a1b9c05386a50d4619bc33686710cca03f4aab953d0806011c04c930b272602fc53283570142045c09c844f2b3a108c17089bf25d21494887826f290215bc26c9089229a45cc000919c82733694092826b088a0a3c1f392732a5a080423e41178f8203f4a9e869f0d4a029c201809914ca555c0239393002a19940328da50dce049435186a1065261c492084ef06b633bcaed826b04a60ad44df92e713f207f41ac910f09620d0488682d30e7a457c671915681fb1f0403286a50d3e03f422284b301a503f633287c100ca029c35286a30d3e1b9c07e8099089e0304135828f0a26090a07ec7c100ca100434f80d381824c4c7bb40659bbe019204cc3152ac9019605386a50d3e1b9c3e0813900ca0acc18f826b01a603f40608d3b2fc2100404c40fd8d461a844e8849304f9034e006808f02da1c42032c0d30dce029c352869f0d4201940208117096a03f425f41178f820c5415a831302a61c6c4fc81ae81fb1a9435186a1022e0cd425c8ec280cb04e43e087bf0cc618f406986e7024a029c352869f0d421b843368671049258a425a84bf02e603f407c83570a12382c078878500ca26f20b9c0a70d4a19b40a181412a7a075c3ed805b14ca4ad4974817304dd04e63e087bf0cc6034c37380a70d4a1a8c34f86a10cda19c42b1856901e21e1409c84bf1c7200142b9857709f60cd4217891920ad13ee25c908f29023b0a124c315056a11140a9888f049104e63738125014e1a9435086e130e24a2c9208139111e054c06e86ff056913beb7688c889571c0465142498dfe0372069c7bf014e1a9434f87c10976029c35286a30d3e1a8437386e102a610a413581730182034c12481fd09564322124c08f0a8e037437f90b11eda00b4a3f824882e7096413580a70dce555ca9e87db123260144df8173005a0daa268c4fb05322f3a25fc7c1099e12ee18a8dec897338e4057908c822f045c2898910896b61c492087c089670f24ab144ab8672102c255827c86db0db4a9744ab8ac62f6a23cc4791b7d128634f86a123e647641f18f3e867b09e419e43e987d23d22247c0af214111d68ae83e31de910d60518ecf09160f8c87340a3814602bc1fc90d6885f438476b80af21f510a68648ec9015e43120d7c05d21f1045e0d7811686b30d647f943e9a3be0f8c8fd43a19e1a3d1c7a48f1b1dd2026c1b6c03d1ab50d4e0d3802329dd0cf6153848a85973c248d383e3235909e613c83f9015e472213ccf29078e3c6a0d7c1af1e320f1c792425787c647b20d7c3f9015e471a08bd1d123d20f8c79840f5a2da))) (q (ReplayFast.packedGroup 6 0x100c0e180f90dde07649cc8077285613e401b860f09da142c1a484950a020d8a052c103002607f4095864300fe00540e182df088a0acc0d480f9279605e40d780f70282047c1b98a6501fe0a92009c643020601fc20180150386596400980ad01ee03bc095852908e61c3c85d80fd05be111432d81bb024e067c27a81d703c2090c2fa85f9014a5e3c9e041d782f6028469f89c72a61073e03f8c59031e073a0eac08507e9040e03f9557037207f42568665032e075422181a306a218a4256865f0cca555c08d95db00b654f420181c30a4e5b44092810283ab06e40fe807f06a218a42568665032e00b432f953d2aae011c02d930b2cb2576c20181c30376067c0508527024a0d5c98189c7088a0dc20e7cfc301ca411a0dcc527010906be68b8d8e835301fc21b818d0a2d065e1a883ab284d064621d823b005103f607e82b482e303dc099c713093e1c3c239910c82430c540e5812107ea0ad438784732f9a04ca090c2b50396033418a9405089a0b2422581fd01ee05cc0a580f10242258411f870f08e605c47ed83790ad905ce07b82b50396033420d82c905f23f0c0f3981330922074930811e82db5e541124169a45e53d20add30b0b1d055e09e85cf012a080209ec13d0b9a05a40ab815b0a5e211cc39862703aa1424092859d039200a4199862d07e5055e09e85cd02d20eb4184962f011e055c0b68663024a05cca5e8d19247e17a40a18191287505ce0b483ad027a0c24047815702da049433185cd021606e4128838d032211ba0b6d53908ae0944192415782ae04f4184808f075a05cc0b4810b024a065c0c885fb0cc605b48844197827a05a42e683ad037211ba0c8c5090b3a34bcc5e4157827a17340b9816902ad05ce142813c82db04f40b485cd075a06e40ab86e1024a11bc284822b0b39055e3e08496827b035c09e8d19015a004c0fd413d827a0eb40b48121025504f607b812b0026035c05683ab00ce05a409e82b5025a03343df89cb12c21c5411682d71086236c2398736827b04f42e48013050d04f60b481bb0756035a085c3ad0066042a09dc3bd015e475a08ec11d1e6904863df825112c1042e07a85fd0dd103d601992ac81a341f42bb91fc809701b402540c3a37646ac1ed91b2816b05f423d85df0986413a00dc0c309c242dc00d81fd021609b407a8197032202d448c906d078e41ba05ad02d078e40aa00dc01b007e049c9ec401b80b61c3c0618125003601cc068401b80360d4413684bd0052067cb6e80710169034602d83510c5218f40e184f50512183c019853505e61b3c17f97ed08065b3a061c0c306a20344177804512690346061805b0c5218f409283510386057403884a301a2144428493030082046c0d5860f0b3a00a429a812104960d44afe805b2bb61c3c14482f30e261aca090c27106d60e341078bb5053a317a061c6290c7a070c0fe90b70672102c078828105de05740389409012e5cfc0f696b907a24c0c284870f0186167412a827d0689016eaed805a821701c4a4081fd281203ec04b973f04da0964b5c813d07960f249e5859f07110346aab82fe816b0d44039839c814f035c00a8162813308cc784407380664cea034c7bd2cd501961ff83af2516086cc388deb013100ee01d88cf11a64b2497e87e9082a085c08780d080c7042c094406180da01cc69d8e7e80bb0fe41f683c71d8e42e427090b28097189c04b8a3b0b8a0a02019c69f0d4a029c02e803305ca1a7c0308da500ca018c02e86a10d4a029c019812b0d461b9c337866d08ae62a413582b506261cb402581fd032602d409f813b00d2158c78591a924e60f8c8d740b58c7a54f46eb95ab07b206a2034c0c100d1012e095804b01824334034c06930a63e1c19a8c4c80d3030403482b90e363eea034d1bd066a4512030c06500c6017435086a5014e00cc09586a30dce19bc336845704d60c5415a831302a61cb4c5484cf00d207f402580610a261c6c0d791dc80d3021476183351d91019602e80a70066115c02e86a10d461b9c13583e900661a8402e812b00ca0c5415a85132cea0374066900480cb018c02e86a1014e00cc34f86e70cde19b422b826b04a60ad418984a122ca1cb4289921b05a63ffa031c05d0066029cad8851902560844030c45704d60c5401ec0c102ad00ce05a86e700ba1a94351869f0d4200cc8ed921f228a00f4a7b882324c6018480085130a320a4c8fa921d04d609648cf94df22cd0186030919f00c60a4c8fa825922ce1b24a0a40638a22487404d916704b203947a0406184d6094c14991670a22026c90e4033816a017405386a50d461a843738033024205b4034806103ae463c110882300c60964931934522a64dcc0b991a480c305b402e80b50d421b9c35186a5014e00cc0908061054e3b6a030c06902da017405a812b0d421b9c35186a5014e00cc0908259215e426c0308dbf1b02208c8fd9263045e4dcc1b2836723fa41f4b5d89190ac60192034c6e700ba00cc35086a30d4a029c05a8121025605b40e7873100d220bc97e8dbf1fce14648a341cf8d4a1a8c8448fef04420cec4e884d11f2d01a60b6805d016a04ac37386a10d461a94053803302421cc40348519035e451c19d89d109a23efa034c05d0d4a1b9c7fb8fe707c636fc74e882304b24d147f4806926e605cc803416d80ba02d409586e70d42) (q (ReplayFast.packedGroup 6 0x5f41d18175061a41aa030c5270001004e4938001084654f405b87d12aae102413f860d02060184009825504760644198899b13d2093c6764013800218340308b6b0002084430695572a7a13e493f851f00c61e24078871500b613f4211831100c22e5408180b703fa09fc1dc8ebf170e5db400940638002016c31481c30c760e14168860e80c3000408187d100b60e4c21183112a7a02acaab810703fa084413f806309f20b64062806108ba30b2030c06118c25f5cbd280ea80c70004a9e80b70fa2108caab840904fe09540c88ccd133501860a4831b03360dbc401405f80661ba201bc1cd006e06648bb40558842490ca5e403981463b3c87383e321b100de0e68199015e3be200fd273001a524a00ac00f001a00fc2604013898200fc4c080be80130ef48c4400181ae00040b180a1094a109c1da857080030fd400080d6800f021407940018002029c09640018012061400081e5000e03c40a580f7020a018c0948013002a0ad431291e2802b411c1ba901280270c2c1828074801306140f2800701e2052c07b817d040e080c44d830b060a077401c805e800303dc00380f1030a00540008013001211ec0be801f0c6e411c1858015030a11ec0be8eaf0806140c10180b50c564e14c55948f020e0234656800b082e0f8200fc007030a0054004817d08f603c4082843902220e5c1ae889b06160c141d3803908d5002600087da800f057c252800700120414094971300be0c14066822308c900262b7812b001218acba384a508b6015409a81e880131294b8980d701ee000402f8305050d001e07b84a501ae109c0048001002615c4003828702120c2c182825500be1cac00f4007830a079425280d700120004201864502565d1c2b7852f08b618acc5584f509e61104b688529132a171c0038036801303dc08284a5025606140f2820301ae002429780630252109c32297470a520f1424e85c703a64f2c2d0876703e21eac07f8d4b1eaa0dfc22482df07ce02ccba280612665007e93f81dc80030be4009801f2a7a555c0558107014207f4052800101e2102c04c814b100e067204cc0a5003e02840fe800101e2102caab953d0422004c2018015062a02b4bfc83a9300a026405c8a65273d02663328098815b0ad418a80f1081605f405680e5029a2db4161834a81cb3b0405cc6651d7102b618a98048003029400f80a12a7a02ac10882f900260c5415a8001019a05b4387980502a63b4a000c315003e0294050953d300a005400f8001014a02840fe86292aae54f400981c3024a0c5431d8047261602b4333860f089a14bc5c3833901323ae2056c6651db5000600f80a5014207f4aab953d008e18a40098015038619d448c8315056a5cf405683150c7615bc333844d26160d5c2978599072a2e1ca8c833903f20b2c799825f04a61a547718eef00023cc2056d5572a7a18ec0238629038617142c59399075e02b41ec860b06ae56aa056c1c302b50296293801e8143007caab953d008e100c0e1805b095a576cb2c835102364c2c29380218c76113422285cd06ae04f4a8c89c70142067c01481bb00e209ac19b401f862a007cb2c8170803f005418a80fd056a0b2417c801301ee008440e87f301d202acc5598cf0ada007a010c1cb056a5cdc07b841b002a0c5407e82c902560b7c17c81e7028e02940908fd1069e07042034013802a01fc081801306a207f40428021015a02e415a82df030206a407c802301ee047c0e5817d06ca033407740b981ca004c1a880150fb605f405c83af015a008408181fd00fe073c0c58047208e0c14281805f02461202072c01306a200543ed817d01720ebc08181fd3156140a05cc02100260d440d481fc815b0084081801306a207f403f8015028e063423d83a9086d0086081801306a207f407880150042052c0964021815a005400983510172008c0108103062603dc072970b003d03be9cf86752d8a01e47e683811fa90396c6798ab273102e6081801306a200540b980ad8fb6040c01084e7002a040c009835101ee05f423d820311350086081801306a2176c29d81fd010a005401083a908f605f426b84cb09c6412c826845120a10086081812b0f7e100c18a95d28027040c07b801302060084b2c85c703a90086056810300fe127c38989110e26040c24f80ad056a00840e540ad820603dc05c9659015a04ca05cc10301ee02e40098403002a070c0fe80850b8e127c3898dad01ca076c811818720ae4f2c55e89e505fa4e4a072c10301ee1c4c24f80150ada0c4c143851909c6444c39991048173100cb78808b02ae03dc052c0153092604cb85811e8027040c03f8403002a004c05280b9030a5bc41d49849030206a40bb831901ee0de4bfb40b9802601fc05c40a5802601fc05280b9832e07f2052c103025602140c280130206100c00a87db05be06a407b816f02ee007c1c2800b093a4f040f0839f2e89007e239870f01fa3f6a009c1030806005400981fd010a029405c84730e1e007cb6785f517e24f2c27e9862803f07f403f81cf0486299400f817881730294081801303fa0214095849d0c8601fc07780e5017239fa072c01509fa0392077c1030b4603dc1c240e583fa100c00a81c3056611040c584430bf22794ad740b983fa190c081807f18b2073c0ca80f7070a00dc80980e51f8100de07b80b90156) (ReplayFast.packedGroup 6 0x1d417392eb0026028427540afa5fe017c03a849b02ba092c17884ea8027004c8bd9191015e3bf20ccc51326064dfa0caced121ea06540c895472039014e9d58052832f0ef4209811a832343d405790da831b09341de83fb21cd061e88190f9077a3b520c0c33902c505de57b855f183105c606580b3050104ce19c840b196104ae1f18f2e8227479c17b80af1e4503ce079826b007103ce336826904d61ea40de406f816a02cc040404984d20aca019c001012a023c0958485268e0684079401b83920b1a000c01b0066025405b846f04a2099c04a808f016e1444099806f062a0ad42898113038600ec0ab804903be255c201930b0001044e04880c126260272048c0c12626024408982d31f1210347c541139f4210347d740919f6e0b4c7c6406f812a14441288267027a02dc091806f0342144c0c8830f003a044c0b8840d2196429c881809120a105c6852904f045221ec8644113a096431485090df01230d9ca27401d9fa63f5c2068fd8803700cc0c080b7003600740918133012a04f403783b30e26124c0b880fc80df02dc04a808f036e067c0e48599019614240c3401d812a02dc1da84572c5206dc03185be803704cc0c685f50c0a181c29a8597003a06ac04a8511027a128c00d81770ec64ad4bfe401b819602dc0d58095027a023c016801b012233bc032929b00de1c3c1ea96e502250076065818d026617d405b80810b2e14dc00e419181824c4c113401d8246023c04481a1012a144409e85130f8200a405b82d5223e263400e418d812a022404780cb016e14240c68029038e061a0c6c095016e032c28481c9030f057c23b401d87aa0074bdb4133812a022405b80cb0a5e05240d08333024a4f940e486d90265007600e971b02850606019809502fb02dc23740338066025437486cf21ae025401986e90d9e03d407f86cb016e05b40d0825904da0994135813d02fa001480c90a3218e0da429f8c6282fb461c8ad91ad225e40dc8f391eb1a6649944e641798d9e017a0bbc3550e2505d61f796c082e7257420e8c5481fb317c07e8c7882e34d6459740fd9652328c23f8c4081e703cc07e852f016e032c1d28bf10666049402c80ce81b7032c06d416f8196017c07a845482db017c07a881881b702cc06d4163965e25c46514021903e060c242810102990006010800080d301a4000401b803600020afc3570001045e08b80008097012c000415b866e00020abc4ad0001054e25b8000829b111c0004149a952000209fc4d3000101360268000826b0c1c0004087810e0002099c297000104b6301800082570a0c00040cf819e0002094c245000103ee07d8000824f55dc000412385fe0002090c6930001047e245800082370a7c00041158d6a0002088c33b000104264ce8000820b091c0004103978a000207fc9d3000103f62b1800081ef08dc00040f3a4ae0002077d53d000103aeaa8800081d355b400040e5a7b2000206bc4590001032e31d80008187197400040bb8b8a000205cc5d3000102de2e68000816b18f400040b38c4e0002056c5d70001029e31f80008147190400040998f7a0002040c667000101d6332800080c7198c000405b8cc20002023c65f000100ee31480008027004c8bc84131df5004e1de840d1ded000e00086070bf218041f2860b0026011c02d81250002175c27285d10996138c26b871303fa04fc0318d4d000602046ca88bd1b36368c2a2803b0d764492031c71319da331c1cc80ba808f011c02dc329000219941e081250996138c26b8e4d1cd2537471d40478002011c2e88124808f000433284ad0bf2078422080470c020f649cc85e700b6172c38980f103fa36b4127814b1ad1016e00085f90882199425688e9300207f40428ccc8027199c29383568017000404c823b061e08e421d801300b6102413f860d03860e6c1db800b00ea029c05186050c0e0f9c17481150a6e018a051c0010c1a004c187800b014e016c04c8239076e08f411d843b015a1e244df80b31bee17142e5848900be199405140b380020264204800b04721834009830f0476029c05687890c76016c31480b32fa2168a059c0010016026411c87890026029c02d83b7073610ec2cf800100b60d0c21b40ad8002016c1db839b081218a4be880010c52070c031863b0b4a16ac2e581252a1101d6000805b013208ec21d840904fe0f4c1ef8a0f00e9018e03180f0801700042048629088200040e184090b8610c431f8791013208ec187823904fe266cada800b06060b72052cdc3014a5d4476040a5832a063c80640a18a22345204cc00100b607f404c832d00260e6c1db81b91d9102660008099065a004c02d840904fe183421d830f0142172c2e884e907360edc078827100060294053c00100b607f2052c0750282266c218806281430004187843b0132016c204827f0c5262dc04b82f105da01c4050844081470e6c06140a180020064196801300b60dec1cd83b70e52497c02f80c281330004196801300b60e6c000805b087602640368527012d026600080990876016c065847d00e90266000843b00b60d0c000832d00b6004c1db80010876016c196830f0132149cc5b4099800203c4306805b02fa12bc31e862903862ea4178878f0e461ca41e1408da19241242ba90c680eb0004204958680c71e240be806320f245d418683ba80c7)))) (q (q (ReplayFast.packedGroup 6 0x11340de81bb0f524c7c02c833300ee09d2009c0ef00260184079805e802703bc1da806100e600d400940ef899a05e200dc01b00c20ed405b816f0c1217d40b680f500e6000c4f380ef022205ea077c0b7003601840b783b5161605b42cc805f01e6534c077813d262600b47b5401b803604a4019848d016e032c059808f0a5e1c1449481a1055504a6030801b025200cc246817c8253136c177401b876a02dc0de801b00c24c7c03d401b816e06ec0b38003019602cc297801b0655047662f8775195d023e030808e81f7063476890f507f243a2047c3b3017249ac04780b924d604c40db806d016603a400080fb0f82011c092814d0a5e14c42998029023a15a43b0866b051213544d282e2823b1824302854f0af103ee05c813107fe0ec493581b700da023c0a685470a5e14cc0c18677247d028e07d8041123262dca364019814662dc04b81f50032515a001c3d10005046e1778113817605c206dc0db022635e47d141138ae6118206dcf651f6215d47d440bfa16642e41ed90b480bb42d402e90b6805700ac06d4027804e0012012c005004a009a050c1e3017e0392013c027208d026e41c905a80630e0c2868030810701144c2405788ae094419297f8809301d476d401f803e3b4c02490eb07f64402024c01f057e020c00f8ed300ae53f497f837d01ca01240fb82c10b762f3a041c083030a04d2041c8550d4636946858011001a04d404185530326028405d817f00460ddc286933480af53f47bb403586fa0aca018c05b0186183c05087730ce2120a00fc01f02f23b4c2099100803f00c400f8e5f1c621a8c02b401f806a00c46d285090a26044c00f81292a32020c7da80e11ff9007e6d280cf25fe144c28892eb1312007c071809a822700c40bc91d4813745047fe921322c6485481e809b24ca373201ac0311b4a3c5479b8ce70d46120c24380b3001a631c93940319b4a00c478a8ce7006a3cfc067d679016a14242a74035819e3cb46738da5006a443c28788ef1d764bfc772850901be26242a880f11d52102c10540df8a1223bc094931f055900d639e8ce71b4a4bfc77280df0a7600d475480e3816a14242a840dfa5fe3b940678f2d263e3aa42a08034819f033c2c995010aa602ba067d2eb1de2339c6d292ff2a0226247728ea90166155c2a580b50a3a3cfc3078e951b9a146c41182051e7900c66d290dd019e00c44c480b30a9602d428489a6806300c42c995010aa5033e86e8031077a369472880cf0a1204a498f8812819f39446d280b50a1226242a8881280630ef405780cf25d6457c28985111ff207f497f920306a244e4a83882f25fa00c43e780e1051a03047d640cf877a02bc7288da50196033c059852f08c5033ea8c8fad0a2603847fc40af83fa02e405b89888153016c06193cf0a12269c0fe80b926b900de26f82ee805700ac79383ed1e7100ae1fc83bd23dd0026004819c802700dc00980010055028605980c30a96269a015c28f0e6200aa004c0a107f20022050cef907da3bf2045c0cb016614bc4d3407b81c6057420983bd21b1014e08e813b2402104c8e9402fa2123b6c20990e48057044c17b83c702550076879801d07b60fec78d401d9e760f8c8eb401384f2474c12b8f34801f0ed4b14400bb13610040d3803f0086022c461802f00a64f2a000c075003a004c00589c900be550c38786f50a26144418a808b0a0e0bac966800100e209cc13b82ad068e110c15440018026002c28480470e1e0c544e485130a22141c04592cd0132550c3c38063003a123402f800f024a12a408287eb127600ac0fe800102a900ae96686f5015208a40bb401d8026002c4e4870f0dea04940318139062a0baa009c9c900be033a005cb0b001e11bc00e81230a26144401580170032003403c807100f6129c15680a12aba1c3c0058291301e004a050c03b11ee050405f82b72d8d00ae00e81c3024a00ec02385090c1e00ac01d870f0a6624ea015c01d024607f4007802b01420652015c3432e7e0044043401d819e144c00e80af03fa003c054811b005643d42098ece8057033c2848047001e00ac0af851100c6007405781fd024a0d0c038898b002201040cc9657044e60ec3b684672626099c00940a98dea0602015cd931b3a10346d0401d819e02bc0fe800f0a261444387828d003a00ac0548149065e01041a1402b81660494304852f319203c4205811b214a43e487a84130136038c417834325fa00ac02187cf2121033e007846e815f003c23780cf001e02ba067c00f091a000404489c90951003e97f86a928ea066c007844d0892265c387400f88be551c15686a9281a4c14023870f1392550c3e08709278a033ca06800d001e117caa382ad033661f4343819f032e037a0cfc2ad25a20cb4010419da3223bec1fd918681b73ccc8ff83fb23d5033e06d80cf139607141ee83cf2a8a23649e5419baa8e117c1594197a5e65ab20c8c023268102be057815d8322038a057c0750143065c071401380be1bd4175807500265fb4050846e8153018c03a8047285502860318075008e50ac98240138026017c05082e725d609ca050c04700c6049437a82eb027214240af848d0026017c03a89912bd2165c98287c1175217843dd898d07920f54139873500020d0a009c6f505d6011c97f82bb043a02bc284815f002657a4054401380be) (q (ReplayFast.packedGroup 6 0xef47a48ee91d5a096c10c403fa42e450c7dc903f0532086201cc02100a6049482d8185014a499c027803908160ce40c780f11e7603546788f4901964bfc06f8e010d1e3ba47a585a5003e07fc35c873d08fa1bdc194875c8073014c79a920107f647b4700801f0e5e087a010c021007e05b4078803901ea484201fc02120b615d40b680f0804305e40b680f101ea008201ec1571a7603847d940398af615cc8404011802200fc043402da9de246401f80e480470644078813701ea00e2002c005007200b40fe8485008a013c011818a805b01bc002c0250bba02cc01c854b018601d40788db5005a269c1a980450136342c285800508e2036201cc46f00ea01f201bc40101ee0ebc1d48c5f1652310465783fd0c4a106418d81bf04f500d65ba940880670c5407b402f8342003a012c075015a00cc0128185005e009405682bc8067009c05680b7030a4bac49e80a8805b00b476d4025834e0092014c06125d5009e0078029036a0184013931f006301ec0bc8038804f0184001800f036a02d40134029801e0614056802900ea00be76d8135015e00b688483fb21e500a6056800f00ea00ac007802e804f02cc09780e90002007c0138039031a55eca49841f01e1009e03080b50a1214440bc807b030e15443978da0801f01840074013816248bcb8f400f804e12340198025001e0004038944924e65c9c013848d006602d40389449071e01fc01292eb005203c4939800508d2004c3dd83d7024a15dc20681532095004e1a8800901e20e8c186801280530eb41c64027804e03d40128028804f009401380298b4e04dc0784027801e0094092815b034a12142438025125202d4b5d83ad036e01640448332804b01d4007401b80ea144c02e400f801e5254030801a804303448f6401b816a008400d802701720092013c08108ee02cc19f401b8036003c01092cf00064bac1738071071e5124289852d07220974013812d02a611da013c66d0cf2006c05c81ad036200240ab876306be00a407e81730aba2492010c01b290203c407a826b004204da012c03700f9008601280f0801f003c00dc0b70066049c2468898801f025400d83ad064e006c04a810b001e0eb40db800901e2055c03f808d08de585493382a309d6430c18b825104ba0c943d887e729060b1419a80ab02d22c0a00dc00f01e202540ab801b014e020405982ef0042053c1c7846e80432854288813680370024078807f0f12006a007c1b1001203c404a815700fe003c28884dd071e285400dc00506020144009c20902ea0472007c0f10026025400780b900365aec010401b8036025400780c30172002421686810efa009c01b84eb017d009e061805b036202e404a8251317a0e1c19185390a16269a00dc095001e02e400d80d900434d3c03e401b81e2004e04d8004801f002407880f500e609ac0858a150602009a004c3b50042115c17c800f0012006c02d80c3002601fc0d3969500ae00b406b810300d21c7c369850b2d760f3c158402d82c200a48e086370c7232f2014cb8d05162e52009c009015a00a401680bd0042144c0099247007900b60048029004202b4015c05f0d9e0af2014c009030a04d400480ad00520714b4a8031295900a600480b9015a0ed401080292a32061401683cf2a0206cc0548031005500b600480b9015a0ed401080292a32003c00d818508a654e41eb950103663504054802b9db6085407080c88053002405c8036804301d4004401380360d42007c01b06a2002400780752ab1003e004807501824c4c7bf400d95ee2ca444a8b3c80130184007800d04d60022007c00f00360d44015800c801f0024010850d0a2601ac062801b06a2003400980b5001e000c17c83b500fe024c076804505de0d343f787f10a8e154418a82b5249220340db814700522764063402981ba2e0c2f28b948043008400d8351001a004c078800f005211bc9758315056a00ac048809c80570c5498940298012006c02282ef090e19b406c82e72fda05340d0813680430024006800f0a2209ac2378045090e0c4c9c84013862a0302007c00d0012035c09f851104d602cc04a82ef08dd0036006801b00120ed422b80f101320d44bf080c1013e10043e894ad297a1e2401682e319f24b341b58c5f26b22c32006c00d00360ed422b80610002534c009800f297a0f2c1e68f6b09b20c7404980730bfd004e00d83512625003e387802d0e223e52006c009008a006c1da845701e20264b1483510006585426d92ff090e054c2a380d9001a12ec060400d89c2011426d84870d5a0bbc97f961505824c4c06d806d03420134138823909b20172004c02b001a02d400483ab297a48fc68c81bd037658a41e8804f01f20594014823502850026009800d001e01840168008801f00ac0068021036a000c030800f01c64c7a010c0210a2652b2010c035034601e4015801b00c2008201ac02b003606f40dd804f01f201e42a3818280570034009801b093600ac023806300c21424289832f25d60ed44d394ad03760404477807900aa060a015c00d076a115a006c061016a006c009800d0056020422681bd037661f433687a900f500ae00d80130166262403d400d803603c4009849b006a02cc031930509064c7c242801f037a06d400683ab00425aecb1e802b0e02047201ac01309364bfc00180b50102) (ReplayFast.packedGroup 5 0xfbc28a885d10c249143f992bd018a07d49d99259002632ba008c06103fa003c96884eb00222c6457b840f1219004e21581190e36012c0788ed50a16022a008c08509d60072001d2d109d6003c00880610006019c0fe8085002a004c248810c802b328c63c82631829000e05a92d109d600840408001000607f40428133216e3b3c18b82ef131600d400c804304ce09ac113901b2e5202c42c24003816a008404087c1016a000c0e293b3280a143428c8159071500460078b2916324b4457b840f09d62432007c061005607f4008800f005a005404b801700da028400280010056004400a809700da001403a80b50056004400a809700e2028c078840b0006070c011837d0aa2142cb93402d805607f4008800f01e2102c0428ecf005607f40428048801f00ac00181c30176022c089800f0a1203d407d4011805600f40308121005a00bc0088343012e01b42d380f508dd00be030802d024200c2016c03d00c2048400181c300ea00bc002802d057900f60208061005607f40788021010a102c01e803f170d0106078802b00c2008420281fd0242021401e80411706039c00883430045010601581fd010a00fe0518ece807b02140f2814b1d9e0644827403983de047a007c00f020900be02d950880230054008402b8012048a014c029005612ac31292b1102a24241fb879c80572cbc014c75b021e0ca43898009059d008601285dc803b02c40b4400f81664c0c07f4005801e00a4002801d20b60084133826104aa061403e851100e25cfc88490af2186426c88b81f31efd00860c28029000a00740108041068601f2010c02120b500a600e905b0052003c1368020801f007400781fc80530074017826504d601041a198b704b2001487290f3215e3f8c861909b0616636a010d0d50312409a002c01d008a00140378484800b0074022802501861324041811b2926001200ec021004a00e4010802503fa00740159108803b0084014805b018600942d681250dc200f400e8cf102a100f6209811e807354040fe80298642416a010c02100a600e401f8f35240200f4908920107f647b472c846d024a033c05a85110a26483c9058ffb0d1e1cf4023802927ca1cbc12040478d72458437c950705a620cc47d88b10e2e1dda01ecf3507f647b472c81250a261b6406f8ffb03fa00f4254403f8072008482d803f008e03541de83f923e1011e0268053024a011c06792ff01c6013c1de8ee91e92082c756404fa42e450c105903e809b33c41de8e66808f037c4c4403f80720084029905b008e15dc07880cb27ca54449829519003e59e4023857700a64c7c01f40479e960ef490c403f807e))) (q (ReplayFast.packedGroup 4 0x203421f91cb03a25dbc05581070a8607f41b080252a224362003c411081e00445c14003800200ec00189250822103c00292d126b22bda002c03b26b22b5a001c00100764d6458c400180c2003c00393130156000c0028001182a0c1400983152185004e0028003000e02ac0079313000230541828099195e5cdc5c194ad062a006a000d5590002388a003c003001207f400780051652245ca7a88110fe6018400382f9060a00dc3e88c1480234b4460a4005a6b20012005c71501320512002c061001e000c00481fd0e0200145978339007200449829110800b00240fe80050002004400f840b022603c2002c0b5001207f404280812222001476d80eb0e1e2724a7781912e46002a008c00100ea43da001c00f0006004c00893590027004c0fe800f00062ca45c18c7925ea217442f9249101a6204bb880f10212328a009c0b5001e000c012808100262ca45c18c79004e4bd4208814710ba217c924880d03d61bf40f385e3195e031406691cb182a4c4c92f872b25c5004e9ac800f0006004658c852115ad000e00792d109d6000c03080112f02023c009935916322c3458183eb0a46217a009c06701e25e0401292d109d6317c4a58caf136210cc08b805d098a03ec13382ae802302d4001806125a2071400781fd010a00445948c79182a) (q (ReplayFast.packedGroup 3 0x1e000803b0006001408a92d126b22ca448b8caf05b62e0a002c001000600240fe80b30076001c0028b290abe328a002c0070006000401d80b3001207f40148177001a001405880651605001605a8305007602cc0b1800903fa184410685e5000a52b406297d90fe21fdc40688e312d61cdc0058b3c801b1c3c0694007800200ec00380c12626018c7bf40078002000c0078007018a00ec059800903fa00a4019806505360032003c003295a001c0b5400f8e023052003c003000200ecb9b80cd1fc6026459e9359195d000e0018c79000200ec00183f1061a02cc3088ca316525f54b458c41179e001c21e978b10be) (ReplayFast.packedGroup 0 0x803b0166000c00481fd005200140038cef1605)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37709 : (runProg 6 (evenMask 217) (s37709,get4 s37709 0) p37709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h62 h64 h72 h80 h84 h102 h103 h104 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,(R Z7166 u64 64),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4579 u60 60) u124 124),(R Z7822 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5535,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6470,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u8 Z146 8),Z3656,(R Z7382 u64 64),(R u8 Z146 8)⟩,⟨(R u93 Z1076 93),(R Z4970 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1758,(R (R Z5735 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2516 113),Z6719,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R Z7474 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u8 Z1209 8),Z5122,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1947 u40 40),Z6052,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6825,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z563,Z4231,Z7649,Z563⟩,⟨Z1402,(R Z5280 u102 102),Z1402,Z1402⟩,⟨Z2212,Z6288,Z2212,Z2212⟩,⟨Z3043,Z6948,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7198 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),(R (R Z4662 u60 60) u124 124),(R Z7850 u64 64),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6528,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R (R Z7413 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1121,(R Z5003 u102 102),Z1121,Z1121⟩,⟨Z1800,(R Z5797 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6750,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z4055,Z7503,Z491⟩,⟨(R u93 Z1287 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2828,Z6851,Z2828,Z2828⟩⟩,⟨⟨Z593,(R (R Z4358 u60 60) u124 124),(R Z7684 u64 64),Z593⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5428 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2236,(R (R Z6326 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R Z7291 u64 64),(R u65 Z63 65)⟩,⟨Z979,Z4907,Z979,Z979⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6580,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3765,(R (R Z7432 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨Z1144,Z5046,Z1144,Z1144⟩,⟨(R Z1840 u40 40),Z5954,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2587 49),(R Z6778 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z509,Z4136,Z7552,Z509⟩,⟨Z1335,(R Z5213 u102 102),Z1335,Z1335⟩,⟨Z2152,Z6154,Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R Z6877 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4431,Z7735,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5463,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2265 u60 60),Z6364,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z7038 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z7313,(R u1 Z100 1)⟩,⟨(R u84 Z1029 84),Z4930,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2472 104),Z6660,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u8 Z354 8),Z3830,(R (R Z7450 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1183,Z5091,Z1183,Z1183⟩,⟨Z1860,Z6004,Z1860,Z1860⟩,⟨Z2628,Z6797,Z2628,Z2628⟩⟩,⟨⟨Z544,Z4186,(R Z7617 u64 64),Z544⟩,⟨Z1358,(R (R Z5244 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2182,Z6216,Z2182,Z2182⟩,⟨Z2992,Z6923,Z2992,Z2992⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4504 u60 60) u124 124),(R Z7768 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),Z5502,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u124 124),Z6416,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3339,(R (R Z7080 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R (R Z7173 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4594 u102 102),Z7828,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5541,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6480,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3674,(R (R Z7399 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u93 Z1088 93),(R (R Z4976 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1762,Z5742,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6731,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z465,Z3879,(R (R (R Z7478 u16 16) u64 64) u80 80),Z465⟩,⟨(R u56 Z1216 56),(R Z5129 u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6066,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6832,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z568,Z4250,Z7654,Z568⟩,⟨Z1408,Z5297,Z1408,Z1408⟩,⟨Z2218,(R (R Z6302 u16 16) u80 80),Z2218,Z2218⟩,⟨(R Z3048 u124 124),Z6961,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7227,(R u65 Z34 65)⟩,⟨Z929,(R (R Z4683 u60 60) u124 124),Z929,Z929⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6542,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3735,(R (R Z7418 u16 16) u80 80),Z244⟩,⟨Z1128,(R (R Z5009 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1815,(R Z5806 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6759,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z4078,Z7517,Z497⟩,⟨Z1307,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1307,Z1307⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z6120,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u103 Z2832 103),(R Z6855 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z601,Z4368,Z7692,Z601⟩,⟨(R u84 Z1444 84),Z5436,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2240,(R (R Z6334 u16 16) u80 80),Z2240,Z2240⟩,⟨(R Z3237 u61 61),Z7007,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R (R Z7296 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z4911,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1645,(R (R Z5644 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6592,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3773,(R (R Z7437 u16 16) u80 80),(R u8 Z303 8)⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨Z1848,Z5968,Z1848,Z1848⟩,⟨(R u49 Z2591 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,Z4151,Z7567,Z518⟩,⟨Z1343,Z5221,Z1343,Z1343⟩,⟨Z2159,Z6172,Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R Z6882 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4458 u60 60) u124 124),(R Z7740 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5474 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2272,Z6382,Z2272,Z2272⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7067 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z7331 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1033 84),Z4936,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5697,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6672 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3847,(R (R Z7455 u16 16) u80 80),(R (R u8 Z374 8) u16 16)⟩,⟨Z1191,Z5101,Z1191,Z1191⟩,⟨Z1864,Z6014,Z1864,Z1864⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6805 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z548,Z4195,(R Z7629 u64 64),Z548⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2186,(R (R Z6236 u16 16) u80 80),Z2186,Z2186⟩,⟨(R Z2996 u124 124),(R (R Z6933 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4516,Z7779,(R Z746 u16 16)⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z6432,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,(R Z7106 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R (R Z7189 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),(R Z4600 u102 102),(R Z7832 u64 64),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5553 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R Z6490 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z182,Z3710,(R (R Z7404 u16 16) u80 80),Z182⟩,⟨Z1102,(R Z4982 u102 102),Z1102,Z1102⟩,⟨Z1774,(R Z5754 u102 102),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6739,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z476,Z3883,(R (R (R Z7482 u16 16) u64 64) u80 80),Z476⟩,⟨Z1229,Z5138,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6084,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6841,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z575,Z4316,Z7667,Z575⟩,⟨Z1412,(R (R Z5304 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2223,(R (R Z6309 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6973,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7233,(R u1 Z38 1)⟩,⟨(R Z958 u20 20),(R (R Z4699 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1594 93),Z5602,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3741,(R (R Z7423 u16 16) u80 80),(R u8 Z262 8)⟩,⟨Z1134,(R Z5022 u102 102),Z1134,Z1134⟩,⟨Z1822,(R (R Z5840 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6765,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,Z4095,Z7534,Z501⟩,⟨Z1318,Z5177,Z1318,Z1318⟩,⟨(R u109 Z2115 109),Z6132,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2844 56),Z6866,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z611,(R Z4386 u102 102),Z7703,Z611⟩,⟨Z1451,Z5447,Z1451,Z1451⟩,⟨Z2244,(R (R Z6342 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3254,Z7020,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R (R Z7301 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1021 84),(R (R Z4918 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z5657,Z1654,Z1654⟩,⟨(R (R Z2456 u40 40) u64 64),Z6636,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z340,Z3797,(R (R Z7441 u16 16) u80 80),Z340⟩,⟨Z1165,(R Z5064 u102 102),Z1165,Z1165⟩,⟨Z1852,Z5980,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z530,Z4162,Z7576,Z530⟩,⟨Z1349,(R Z5226 u102 102),Z1349,Z1349⟩,⟨Z2171,Z6184,Z2171,Z2171⟩,⟨(R u62 Z2952 62),Z6894,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4470,Z7751,(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5480 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,Z6392,Z2279,Z2279⟩,⟨Z3324,(R (R Z7071 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z7336,(R u65 Z118 65)⟩,⟨(R u84 Z1037 84),Z4955,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3854,(R (R Z7459 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1197,Z5108,Z1197,Z1197⟩,⟨(R Z1894 u39 39),(R Z6026 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z6813,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z555,Z4206,Z7636,Z555⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨Z2191,Z6252,Z2191,Z2191⟩,⟨Z3011,(R (R Z6937 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z767,(R (R Z4543 u60 60) u124 124),(R Z7786 u64 64),Z767⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5522,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6444,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3393,Z7121,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7193 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z908,(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z7842 u64 64),Z908⟩,⟨(R u29 Z1566 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),Z6512,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3718,(R (R Z7409 u16 16) u80 80),Z194⟩,⟨Z1114,(R Z4993 u102 102),Z1114,Z1114⟩,⟨Z1789,(R (R Z5780 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6745,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z484,(R (R Z3962 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z484⟩,⟨Z1254,(R (R Z5145 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6096,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u56 Z2794 56),Z6845,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z585,(R Z4334 u102 102),Z7673,Z585⟩,⟨Z1419,(R Z5422 u102 102),Z1419,Z1419⟩,⟨Z2230,(R (R Z6314 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6987,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R Z7264 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R (R Z4727 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1628 u64 64),Z5610,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2398 45),Z6564,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z290,Z3761,(R (R Z7428 u16 16) u80 80),Z290⟩,⟨Z1139,(R Z5028 u102 102),Z1139,Z1139⟩,⟨Z1832,(R (R Z5851 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6772,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z505,Z4119,Z7547,Z505⟩,⟨Z1325,(R (R Z5184 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2133,Z6146,Z2133,Z2133⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z6872,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4412 u60 60) u124 124),Z7716,Z615⟩,⟨(R u29 Z1468 29),Z5457,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,⟨Z3261,(R Z7026 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R (R Z7305 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1025 84),Z4924,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1658 u80 80),Z5666,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6650 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z3823,(R (R Z7446 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1172,Z5072,Z1172,Z1172⟩,⟨(R u104 Z1856 104),Z5990,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2615 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z539,Z4172,(R Z7596 u64 64),Z539⟩,⟨Z1354,(R (R Z5232 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2177,Z6196,Z2177,Z2177⟩,⟨(R u62 Z2964 62),Z6908,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z715,(R Z4478 u102 102),Z7760,Z715⟩,⟨(R u93 Z1492 93),Z5494,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2290,Z6408,Z2290,Z2290⟩,⟨Z3331,(R (R Z7076 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z7351,(R u65 Z129 65)⟩,⟨(R u84 Z1041 84),(R (R Z4963 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1737,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R (R Z7470 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1201,Z5114,Z1201,Z1201⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨(R u62 Z2742 62),Z6820,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z559,Z4215,Z7645,Z559⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨Z2205,Z6272,Z2205,Z2205⟩,⟨(R Z3023 u60 60),(R (R Z6942 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4552,Z7794,(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),Z5527,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6456,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,Z7153,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R Z7169 u64 64),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4580 u60 60) u124 124),Z7823,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5536,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6472,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3665,(R Z7394 u64 64),(R u8 Z148 8)⟩,⟨(R u93 Z1077 93),Z4972,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u102 102),Z5737,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2517 113),Z6721,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R (R Z7475 u16 16) u80 80),(R u65 Z452 65)⟩,⟨(R u56 Z1210 56),(R (R Z5124 u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1948 u40 40),Z6054,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6826,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z564,(R (R Z4242 u60 60) u124 124),Z7650,Z564⟩,⟨Z1404,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1404,Z1404⟩,⟨Z2213,(R (R Z6294 u16 16) u80 80),Z2213,Z2213⟩,⟨Z3044,Z6950,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7199 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),(R (R Z4663 u60 60) u124 124),(R Z7851 u64 64),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),(R Z6532 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R (R Z7414 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1122,Z5005,Z1122,Z1122⟩,⟨(R u103 Z1808 103),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),Z6751,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z4062,Z7505,Z492⟩,⟨(R u93 Z1292 93),(R Z5158 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),Z6852,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z594,(R (R Z4359 u60 60) u124 124),(R Z7686 u64 64),Z594⟩,⟨Z1440,Z5430,Z1440,Z1440⟩,⟨Z2237,(R (R Z6328 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R Z3233 u61 61) u64 64),Z7002,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R (R Z7293 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z981,Z4908,Z981,Z981⟩,⟨Z1639,(R Z5624 u102 102),Z1639,Z1639⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6584,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3767,(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨Z1145,(R (R Z5048 u60 60) u124 124),Z1145,Z1145⟩,⟨(R u104 Z1845 104),Z5958,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2588 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z510,Z4138,(R Z7556 u64 64),Z510⟩,⟨Z1336,Z5216,Z1336,Z1336⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6878,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4442,Z7736,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5464 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2266 u60 60),Z6366,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z7318,(R u1 Z101 1)⟩,⟨(R u84 Z1030 84),Z4931,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5690 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2475 104),Z6664,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u8 Z356 8),Z3832,(R (R Z7451 u16 16) u80 80),(R u8 Z356 8)⟩,⟨Z1186,(R Z5093 u102 102),Z1186,Z1186⟩,⟨(R u104 Z1861 104),Z6008,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6799,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z545,Z4187,Z7618,Z545⟩,⟨Z1359,Z5246,Z1359,Z1359⟩,⟨Z2183,Z6220,Z2183,Z2183⟩,⟨(R (R Z2993 u124 124) u126 126),Z6925,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z722,Z4510,Z7776,Z722⟩,⟨(R u93 Z1497 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z6424,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7176,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4595 u102 102),(R Z7829 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R Z5542 u102 102),Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6484,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3675,(R (R Z7400 u16 16) u80 80),Z176⟩,⟨Z1091,Z4978,Z1091,Z1091⟩,⟨(R Z1763 u102 102),(R (R Z5744 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2522,Z6732,Z2522,Z2522⟩⟩,⟨⟨Z471,Z3880,(R (R Z7479 u16 16) u80 80),Z471⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5133,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6078,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6834,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z569,Z4251,Z7655,Z569⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨Z2219,(R (R Z6304 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z3049 u124 124),Z6964,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7228,Z35⟩,⟨Z934,(R (R Z4684 u60 60) u124 124),Z934,Z934⟩,⟨(R u93 Z1591 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z6544,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3737,(R (R Z7419 u16 16) u80 80),Z247⟩,⟨Z1131,Z5011,Z1131,Z1131⟩,⟨Z1818,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6760,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,(R Z4087 u102 102),Z7527,Z498⟩,⟨Z1309,(R Z5164 u102 102),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6124,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),Z6863,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z605,Z4374,(R Z7696 u64 64),Z605⟩,⟨Z1445,(R (R Z5440 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2241,(R (R Z6336 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3242,Z7016,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R (R Z7297 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1018 84),(R Z4912 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1647,Z5646,Z1647,Z1647⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6596,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u8 Z305 8),Z3774,(R (R Z7438 u16 16) u80 80),(R u8 Z305 8)⟩,⟨Z1154,Z5059,Z1154,Z1154⟩,⟨(R u104 Z1849 104),(R (R Z5970 u16 16) u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2602 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,Z4152,Z7568,Z519⟩,⟨Z1345,Z5222,Z1345,Z1345⟩,⟨Z2164,(R (R Z6174 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u113 Z2939 113),(R Z6883 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,(R (R Z4459 u60 60) u124 124),Z7748,Z671⟩,⟨(R u93 Z1485 93),(R Z5475 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z6384,Z2273,Z2273⟩,⟨Z3317,(R (R Z7068 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7332,(R u65 Z115 65)⟩,⟨(R u84 Z1034 84),Z4952,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5699 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6674,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3849,(R (R Z7456 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨Z1868,Z6016,Z1868,Z1868⟩,⟨(R u49 Z2682 49),Z6806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z550,Z4196,(R Z7631 u64 64),Z550⟩,⟨Z1370,(R (R Z5255 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2187,Z6240,Z2187,Z2187⟩,⟨(R Z2997 u126 126),(R (R Z6934 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4518 u102 102),Z7780,(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z6434,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R Z7190 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),(R Z4602 u102 102),Z7833,(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),(R Z5554 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3712,(R (R Z7406 u16 16) u80 80),(R u84 Z183 84)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨(R Z1786 u39 39),(R Z5755 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),Z6741,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3884,(R (R Z7483 u16 16) u80 80),Z478⟩,⟨(R u84 Z1232 84),(R Z5139 u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6086,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6842,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z579,Z4318,Z7668,Z579⟩,⟨Z1413,Z5306,Z1413,Z1413⟩,⟨Z2224,(R (R Z6310 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6975,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R Z7237 u64 64),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R (R Z4700 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1595 93),Z5603,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),Z6554,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3756,(R (R Z7424 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1135,(R Z5023 u102 102),Z1135,Z1135⟩,⟨Z1826,Z5842,Z1826,Z1826⟩,⟨Z2574,Z6766,Z2574,Z2574⟩⟩,⟨⟨Z502,(R (R Z4110 u60 60) u124 124),Z7536,Z502⟩,⟨Z1321,Z5178,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2847 56),Z6867,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4388 u102 102),(R Z7704 u64 64),(R Z612 u80 80)⟩,⟨(R u84 Z1453 84),Z5449,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2246,(R (R Z6344 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3255,(R Z7021 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z87,Z3585,(R (R Z7302 u16 16) u80 80),Z87⟩,⟨(R u84 Z1022 84),Z4920,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6640,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z341 103),Z3799,(R (R Z7442 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z1853,Z5982,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z4163,(R Z7577 u64 64),Z531⟩,⟨Z1350,Z5228,Z1350,Z1350⟩,⟨Z2173,Z6186,Z2173,Z2173⟩,⟨(R u62 Z2953 62),Z6895,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z695 u16 16),Z4474,(R Z7753 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5488,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2281,Z6396,Z2281,Z2281⟩,⟨Z3325,(R (R Z7072 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,Z7341,(R u65 Z125 65)⟩,⟨(R u84 Z1038 84),(R Z4957 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1733,(R (R Z5714 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3855,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1198,Z5109,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6028 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z6815,Z2731,Z2731⟩⟩,⟨⟨Z556,Z4209,Z7638,Z556⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨Z2197,Z6256,Z2197,Z2197⟩,⟨Z3016,(R (R Z6939 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4544 u60 60) u124 124),Z7788,(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5523 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),(R Z6448 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,Z7132,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7195 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),(R (R (R Z4612 u60 60) u102 102) u124 124),Z7843,(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),Z5571,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6516,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1117,Z4997,Z1117,Z1117⟩,⟨(R Z1791 u39 39),Z5782,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6746,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,(R (R Z3963 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),Z486⟩,⟨(R u29 Z1255 29),Z5147,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),Z6102,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2796 56),(R Z6847 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4336 u102 102),(R Z7677 u64 64),(R Z586 u16 16)⟩,⟨Z1425,Z5424,Z1425,Z1425⟩,⟨Z2231,(R (R Z6316 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6992,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R Z7277 u64 64),(R u1 Z44 1)⟩,⟨(R u84 Z968 84),(R (R Z4728 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5614 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),(R Z6568 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3762,(R (R Z7429 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1140,(R (R Z5039 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1833,(R (R Z5854 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6774,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z506,Z4124,Z7548,Z506⟩,⟨Z1327,Z5186,Z1327,Z1327⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z6873 u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4422,(R Z7722 u64 64),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z5458,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2255,Z6354,Z2255,Z2255⟩,⟨Z3263,Z7027,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1026 84),Z4925,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1659,(R (R Z5669 u60 60) u124 124),Z1659,Z1659⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6652 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3826,(R (R Z7447 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1173,Z5088,Z1173,Z1173⟩,⟨(R u104 Z1857 104),Z5992,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2616 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z541,(R (R Z4178 u60 60) u124 124),Z7598,Z541⟩,⟨Z1355,Z5234,Z1355,Z1355⟩,⟨Z2178,Z6200,Z2178,Z2178⟩,⟨(R u62 Z2965 62),Z6910,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4492,(R Z7762 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u124 124),Z6410,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3333,(R (R Z7077 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z7367,(R u65 Z130 65)⟩,⟨Z1042,Z4965,Z1042,Z1042⟩,⟨Z1752,(R Z5724 u102 102),Z1752,Z1752⟩,⟨(R u113 Z2513 113),Z6704,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R (R Z7471 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1203,Z5116,Z1203,Z1203⟩,⟨Z1943,(R (R Z6042 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2744,Z6822,Z2744,Z2744⟩⟩,⟨⟨Z560,(R Z4218 u102 102),Z7646,Z560⟩,⟨Z1395,(R (R Z5274 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2209,Z6276,Z2209,Z2209⟩,⟨Z3037,(R (R Z6943 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z776,(R Z4556 u102 102),(R Z7795 u64 64),Z776⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5529 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2317 109),Z6458,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7157 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R Z7171 u64 64),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4587,Z7824,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z6474,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3671,Z7395,(R u8 Z159 8)⟩,⟨(R u93 Z1082 93),Z4973,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u102 102),Z5738,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2518 113),Z6726,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3877,(R (R Z7476 u16 16) u80 80),Z455⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5126,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1949,Z6062,Z1949,Z1949⟩,⟨(R u56 Z2750 56),Z6827,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,(R (R Z4243 u60 60) u124 124),(R Z7651 u64 64),Z565⟩,⟨Z1406,(R Z5284 u102 102),Z1406,Z1406⟩,⟨Z2215,(R (R Z6296 u16 16) u80 80),Z2215,Z2215⟩,⟨(R Z3046 u124 124),Z6952,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R (R Z7200 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4664 u60 60) u124 124),(R Z7852 u64 64),Z926⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6534,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R (R Z7416 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨(R u103 Z1809 103),(R Z5801 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),Z6752,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z4070,(R Z7511 u64 64),Z495⟩,⟨(R u93 Z1293 93),(R Z5159 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),Z6116,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),Z6853,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z595,(R (R Z4360 u60 60) u124 124),(R Z7687 u64 64),Z595⟩,⟨(R u84 Z1441 84),Z5432,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2238,(R (R Z6330 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R Z3234 u61 61) u64 64),Z7003,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R (R Z7294 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z988,Z4909,Z988,Z988⟩,⟨Z1641,(R (R Z5635 u60 60) u124 124),Z1641,Z1641⟩,⟨(R u109 Z2420 109),Z6586,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z300,Z3769,(R (R Z7434 u16 16) u80 80),Z300⟩,⟨Z1146,Z5050,Z1146,Z1146⟩,⟨Z1846,Z5960,Z1846,Z1846⟩,⟨(R u49 Z2589 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z511,Z4139,(R Z7560 u64 64),Z511⟩,⟨Z1337,Z5217,Z1337,Z1337⟩,⟨Z2157,Z6160,Z2157,Z2157⟩,⟨(R u113 Z2928 113),Z6879,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4446,Z7737,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z6368,Z2269,Z2269⟩,⟨(R (R Z3314 u120 120) u126 126),Z7058,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z7320,(R u1 Z102 1)⟩,⟨(R u84 Z1031 84),Z4932,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2478 104),Z6668,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u8 Z359 8),Z3841,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u8 Z359 8)⟩,⟨Z1187,Z5096,Z1187,Z1187⟩,⟨(R u104 Z1862 104),Z6010,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u84 Z2664 84),Z6801,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z546,Z4188,Z7624,Z546⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨Z2184,Z6224,Z2184,Z2184⟩,⟨(R (R Z2994 u124 124) u126 126),Z6930,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z724,Z4511,Z7777,Z724⟩,⟨(R u93 Z1498 93),Z5509,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),Z6428,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,Z7085,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z7187 u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4596 u102 102),Z7830,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6488,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3677,(R (R Z7401 u16 16) u80 80),(R u84 Z177 84)⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3881,(R (R Z7480 u16 16) u80 80),Z472⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5135 u60 60) u124 124),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6080,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6838 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z573,Z4252,Z7657,Z573⟩,⟨Z1410,(R (R Z5300 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2220,(R (R Z6306 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z3050 u124 124),Z6965,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7229,(R u1 Z36 1)⟩,⟨Z936,Z4691,Z936,Z936⟩,⟨(R u93 Z1592 93),Z5597,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6546,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z259 8),Z3738,(R (R Z7421 u16 16) u80 80),(R u8 Z259 8)⟩,⟨Z1132,Z5014,Z1132,Z1132⟩,⟨Z1820,(R Z5810 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z6763 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,(R Z4088 u102 102),(R Z7530 u64 64),Z499⟩,⟨Z1311,Z5173,Z1311,Z1311⟩,⟨(R u45 Z2095 45),Z6128,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2835 u120 120),Z6864,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z606,Z4378,Z7698,Z606⟩,⟨(R u84 Z1447 84),Z5442,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2242,(R (R Z6340 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3244,Z7017,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R (R Z7298 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),Z4915,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1650,(R (R Z5651 u60 60) u124 124),Z1650,Z1650⟩,⟨(R u109 Z2424 109),(R Z6600 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3793,(R (R Z7439 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1155,Z5060,Z1155,Z1155⟩,⟨(R u104 Z1850 104),(R (R Z5972 u16 16) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2603 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,(R Z4155 u102 102),Z7573,Z522⟩,⟨Z1346,Z5223,Z1346,Z1346⟩,⟨Z2166,(R (R Z6176 u16 16) u80 80),Z2166,Z2166⟩,⟨Z2942,(R (R Z6886 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4460 u60 60) u124 124),Z7749,(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5476 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2275,Z6386,Z2275,Z2275⟩,⟨Z3318,(R (R Z7069 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7333,(R u65 Z116 65)⟩,⟨(R u84 Z1035 84),Z4953,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1712,(R (R Z5706 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3850,(R (R Z7457 u16 16) u80 80),(R (R u8 Z376 8) u40 40)⟩,⟨Z1195,Z5104,Z1195,Z1195⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6809,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z4198,Z7633,Z551⟩,⟨Z1380,Z5257,Z1380,Z1380⟩,⟨Z2188,Z6244,Z2188,Z2188⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6935 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4519 u102 102),(R Z7781 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z6436,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,Z7113,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R Z7191 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),(R Z4604 u102 102),Z7834,(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6500,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3715,(R (R Z7407 u16 16) u80 80),(R u84 Z187 84)⟩,⟨Z1108,(R (R Z4988 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1787 u39 39),(R (R (R Z5758 u60 60) u102 102) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z6743,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z480,Z3885,(R (R Z7484 u16 16) u80 80),Z480⟩,⟨(R u84 Z1238 84),Z5142,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6090,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨Z580,Z4322,Z7671,Z580⟩,⟨Z1414,(R (R Z5311 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2225,(R (R Z6312 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6977,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7243,(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R (R Z4725 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1606,(R (R Z5605 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z6556,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z267,Z3758,(R (R Z7425 u16 16) u80 80),Z267⟩,⟨Z1136,(R Z5024 u102 102),Z1136,Z1136⟩,⟨Z1827,(R (R Z5844 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2575,Z6767,Z2575,Z2575⟩⟩,⟨⟨Z503,(R (R Z4111 u60 60) u124 124),Z7537,Z503⟩,⟨Z1322,(R (R Z5180 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6142,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2853 56),(R Z6868 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4410 u60 60) u124 124),Z7713,(R Z613 u80 80)⟩,⟨(R u84 Z1456 84),(R (R Z5451 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2249,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2249,Z2249⟩,⟨Z3258,Z7022,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7303 u16 16) u80 80),Z88⟩,⟨(R u84 Z1023 84),Z4922,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1656 u80 80),(R (R Z5660 u60 60) u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6644,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3800,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z342 103)⟩,⟨Z1169,Z5068,Z1169,Z1169⟩,⟨Z1854,Z5984,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z534,Z4164,Z7581,Z534⟩,⟨Z1352,Z5229,Z1352,Z1352⟩,⟨Z2175,Z6188,Z2175,Z2175⟩,⟨Z2956,(R (R Z6902 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z696,Z4475,Z7754,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2283,(R Z6400 u64 64),Z2283,Z2283⟩,⟨Z3327,(R (R Z7073 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,Z7344,(R u65 Z126 65)⟩,⟨(R u84 Z1039 84),Z4960,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1735,(R Z5718 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R (R Z7468 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1199,Z5110,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6030,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z557,Z4210,Z7641,Z557⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,⟨Z3018,(R (R Z6940 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z772 u80 80),Z4550,(R Z7790 u64 64),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5525,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6452,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3397,(R Z7136 u64 64),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7196 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),(R Z4619 u102 102),(R Z7845 u64 64),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6520,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R (R Z7411 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1118,(R (R Z4999 u60 60) u124 124),Z1118,Z1118⟩,⟨(R u103 Z1796 103),(R (R Z5787 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),(R Z6747 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z4050,(R (R (R Z7488 u16 16) u64 64) u80 80),Z488⟩,⟨(R u93 Z1281 93),(R Z5148 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z6104,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2813 u39 39),Z6849,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z587 u16 16),Z4342,Z7679,(R Z587 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5425,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2232,(R (R Z6322 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6994,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7278,(R u1 Z45 1)⟩,⟨(R u84 Z969 84),Z4904,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5618 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6574,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3763,(R (R Z7430 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1142,Z5042,Z1142,Z1142⟩,⟨Z1834,(R (R Z5861 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6775,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z507,Z4132,Z7550,Z507⟩,⟨Z1328,(R (R Z5191 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2150,Z6150,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z6874,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z617 u80 80),Z4426,(R Z7726 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),Z5459,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2257,Z6360,Z2257,Z2257⟩,⟨Z3300,(R Z7030 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7309,(R u1 Z92 1)⟩,⟨(R u84 Z1027 84),Z4926,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5675 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2466 104),Z6654,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u103 Z346 103),Z3827,(R (R Z7448 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1858,Z5994,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6793,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z542,(R (R Z4179 u60 60) u124 124),(R Z7604 u64 64),Z542⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨Z2179,Z6208,Z2179,Z2179⟩,⟨(R Z2970 u60 60),Z6912,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4502 u60 60) u124 124),(R Z7765 u64 64),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),Z5498,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u124 124),Z6412,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3335,(R (R Z7078 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3653,(R Z7369 u64 64),Z139⟩,⟨(R u29 Z1044 29),Z4966,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z5732,Z1753,Z1753⟩,⟨(R u113 Z2514 113),(R Z6712 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7472 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u8 Z1204 8),Z5117,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1945 u40 40),Z6046,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6823,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z561,(R Z4219 u102 102),Z7647,Z561⟩,⟨Z1396,(R Z5278 u102 102),Z1396,Z1396⟩,⟨Z2210,Z6280,Z2210,Z2210⟩,⟨Z3038,(R (R Z6944 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z830,Z4567,(R Z7796 u64 64),Z830⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5531,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2318 109),Z6460,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3436,(R Z7172 u64 64),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4588,(R Z7826 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6476,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3672,(R Z7396 u64 64),(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z4974,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u102 102),(R (R Z5740 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2519 113),(R Z6730 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3878,(R (R Z7477 u16 16) u80 80),Z459⟩,⟨(R u8 Z1215 8),Z5127,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1950 u40 40),Z6064,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2754 62),(R Z6828 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z567,(R (R Z4244 u60 60) u124 124),Z7653,Z567⟩,⟨Z1407,(R (R Z5295 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2217,(R (R Z6300 u16 16) u80 80),Z2217,Z2217⟩,⟨(R Z3047 u124 124),Z6954,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4682 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1583 93),Z5592,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z6536,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7417 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1127,Z5007,Z1127,Z1127⟩,⟨(R u103 Z1810 103),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2553 113),Z6755,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z4074,Z7515,Z496⟩,⟨Z1304,(R Z5160 u102 102),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6118,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2831,Z6854,Z2831,Z2831⟩⟩,⟨⟨Z600,Z4366,Z7690,Z600⟩,⟨Z1442,(R Z5434 u102 102),Z1442,Z1442⟩,⟨Z2239,(R (R Z6332 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R Z3235 u61 61) u64 64),Z7004,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z7295 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1016 84),Z4910,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1643,(R (R Z5640 u60 60) u124 124),Z1643,Z1643⟩,⟨(R u109 Z2421 109),Z6588,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3771,(R (R Z7435 u16 16) u80 80),(R u8 Z302 8)⟩,⟨Z1147,(R (R Z5055 u60 60) u124 124),Z1147,Z1147⟩,⟨Z1847,Z5964,Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z4146,(R Z7563 u64 64),Z512⟩,⟨Z1341,(R (R Z5219 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2158,Z6164,Z2158,Z2158⟩,⟨(R u113 Z2933 113),(R Z6880 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4447,Z7738,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5470 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2270,Z6376,Z2270,Z2270⟩,⟨(R (R Z3315 u120 120) u124 124),Z7059,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z7323,(R u1 Z103 1)⟩,⟨(R u84 Z1032 84),(R (R Z4934 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5695 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6670 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u8 Z365 8),Z3843,(R (R Z7454 u16 16) u80 80),(R u8 Z365 8)⟩,⟨Z1190,(R (R Z5099 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u104 Z1863 104),Z6012,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u84 Z2670 84),Z6803,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z547,Z4194,(R Z7626 u64 64),Z547⟩,⟨Z1368,(R Z5249 u102 102),Z1368,Z1368⟩,⟨Z2185,Z6228,Z2185,Z2185⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z6932 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z745 u16 16),Z4515,Z7778,(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5510,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3355,(R Z7094 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R (R Z7188 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z883,(R Z4599 u102 102),(R Z7831 u64 64),Z883⟩,⟨(R u29 Z1555 29),(R Z5552 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),(R Z6489 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3679,(R (R Z7402 u16 16) u80 80),(R u84 Z181 84)⟩,⟨Z1101,Z4981,Z1101,Z1101⟩,⟨Z1773,(R (R Z5751 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3882,(R (R Z7481 u16 16) u80 80),Z475⟩,⟨(R u84 Z1228 84),Z5137,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6082,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6839,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z574,Z4314,(R Z7659 u64 64),Z574⟩,⟨Z1411,Z5302,Z1411,Z1411⟩,⟨Z2222,(R (R Z6308 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3051,Z6971,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7231,(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4692,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5599 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3739,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u8 Z261 8)⟩,⟨Z1133,(R (R Z5018 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1821,(R (R (R Z5815 u60 60) u102 102) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z4094,Z7532,Z500⟩,⟨Z1316,(R (R Z5175 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z6130,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2841 56),Z6865,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z607,Z4384,Z7700,Z607⟩,⟨(R u84 Z1450 84),(R Z5445 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2243,(R (R Z6341 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3246,Z7018,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R (R Z7300 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z1020 84),Z4916,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1653 u80 80),(R Z5654 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z6632,Z2435,Z2435⟩⟩,⟨⟨(R Z326 u39 39),Z3794,(R (R Z7440 u16 16) u80 80),(R Z326 u39 39)⟩,⟨Z1158,Z5062,Z1158,Z1158⟩,⟨(R u104 Z1851 104),Z5976,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2604 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,(R Z4156 u102 102),Z7575,Z525⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨Z2170,Z6180,Z2170,Z2170⟩,⟨Z2946,Z6891,Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z4467,Z7750,(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2277,Z6388,Z2277,Z2277⟩,⟨Z3320,(R (R Z7070 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7334,(R u65 Z117 65)⟩,⟨(R u84 Z1036 84),Z4954,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1723,(R Z5708 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6677,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3852,(R (R Z7458 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1196,(R Z5106 u102 102),Z1196,Z1196⟩,⟨(R u45 Z1879 45),Z6024,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z6811,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z4203,Z7634,Z554⟩,⟨Z1381,(R Z5259 u102 102),Z1381,Z1381⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨Z2999,(R (R Z6936 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z750,(R (R Z4542 u60 60) u124 124),Z7785,Z750⟩,⟨(R u29 Z1503 29),Z5521,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z6440,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,(R Z7117 u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7192 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z7841 u64 64),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5558 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6508,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R (R Z7408 u16 16) u80 80),(R Z189 u72 72)⟩,⟨Z1111,Z4991,Z1111,Z1111⟩,⟨(R Z1788 u39 39),(R (R Z5776 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6744,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3886,(R (R (R Z7485 u16 16) u64 64) u80 80),Z483⟩,⟨(R (R Z1251 u72 72) u120 120),Z5143,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6092,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u56 Z2789 56),Z6844,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z581,Z4326,(R Z7672 u64 64),Z581⟩,⟨Z1416,Z5420,Z1416,Z1416⟩,⟨Z2229,(R (R Z6313 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6981 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z7258,(R u1 Z42 1)⟩,⟨Z962,(R (R Z4726 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1627 u16 16),Z5607,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2395 45),Z6560,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3759,(R (R Z7427 u16 16) u80 80),Z281⟩,⟨Z1137,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1137,Z1137⟩,⟨Z1828,Z5846,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6770,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z504,(R (R Z4112 u60 60) u124 124),(R Z7538 u64 64),Z504⟩,⟨Z1323,Z5182,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6144,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6869,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4411 u60 60) u124 124),Z7714,(R Z614 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5455 u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2251,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2251,Z2251⟩,⟨Z3260,Z7023,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7304 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z1024 84),Z4923,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1657 u80 80),Z5662,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6648,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z343,Z3821,(R (R Z7444 u16 16) u80 80),Z343⟩,⟨Z1171,(R (R Z5070 u60 60) u124 124),Z1171,Z1171⟩,⟨(R u104 Z1855 104),Z5988,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2614 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z4167,Z7592,Z536⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨Z2176,Z6192,Z2176,Z2176⟩,⟨(R u62 Z2963 62),Z6907,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z714,Z4476,(R Z7758 u64 64),Z714⟩,⟨(R u93 Z1491 93),Z5493,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2286,Z6404,Z2286,Z2286⟩,⟨Z3328,(R (R Z7075 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,Z7346,(R u65 Z128 65)⟩,⟨(R u84 Z1040 84),Z4961,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1736,(R Z5719 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R (R Z7469 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1200,(R (R Z5112 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z1917 109),Z6034,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6819,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z558,Z4212,Z7643,Z558⟩,⟨Z1392,(R (R Z5265 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2199,Z6268,Z2199,Z2199⟩,⟨(R Z3021 u60 60),(R (R Z6941 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4551,(R Z7793 u64 64),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5526,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2315 109),Z6454,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R Z7144 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7197 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),(R Z4620 u102 102),(R Z7847 u64 64),(R u84 Z922 84)⟩,⟨(R u29 Z1569 29),Z5576,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6524,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R (R Z7412 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1119,Z5002,Z1119,Z1119⟩,⟨Z1799,(R Z5796 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2549 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,Z4051,Z7501,Z489⟩,⟨(R u93 Z1286 93),Z5150,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z6108,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),Z6850,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z591 u16 16),Z4350,(R Z7681 u64 64),(R Z591 u16 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5426,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2235,(R (R Z6324 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6995,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R Z7282 u64 64),(R u65 Z62 65)⟩,⟨(R u84 Z970 84),Z4906,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5620 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6576,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3764,(R (R Z7431 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1143,(R (R Z5044 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1838,(R (R Z5867 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z6777,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z508,Z4134,(R Z7551 u64 64),Z508⟩,⟨Z1330,Z5210,Z1330,Z1330⟩,⟨Z2151,Z6152,Z2151,Z2151⟩,⟨(R Z2916 u61 61),Z6875,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4430,Z7734,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2260,Z6362,Z2260,Z2260⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7033 u64 64),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,Z7311,(R u1 Z99 1)⟩,⟨(R u84 Z1028 84),(R Z4928 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2469 104),Z6656,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z347 u72 72),Z3829,(R (R Z7449 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1181,Z5090,Z1181,Z1181⟩,⟨Z1859,Z5996,Z1859,Z1859⟩,⟨Z2626,Z6795,Z2626,Z2626⟩⟩,⟨⟨Z543,(R (R Z4180 u60 60) u124 124),Z7613,Z543⟩,⟨Z1357,(R Z5238 u102 102),Z1357,Z1357⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨Z2982,(R (R Z6917 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4503 u60 60) u124 124),(R Z7767 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2293 u124 124),Z6414,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,(R (R Z7079 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z7380,Z141⟩,⟨(R u93 Z1070 93),Z4967,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1754,Z5733,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨(R u56 Z1205 56),(R Z5118 u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1946 u40 40),Z6050,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2746 56),Z6824,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z562,(R Z4220 u102 102),Z7648,Z562⟩,⟨Z1401,(R Z5279 u102 102),Z1401,Z1401⟩,⟨Z2211,Z6284,Z2211,Z2211⟩,⟨Z3042,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,Z7821,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5533 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6468,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,Z7164,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37709 ok37709)
