import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 1044917583902015510) (lf 57349)) (node (lf 22542605918217) (lf 1144046255204073539) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 918834384642506806) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404841) (lf 138004547862598) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261111941) (lf 3416479) (lf 9002893914660080746552) (lf 110512261111941)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 117661166649416) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 7969669054559328321544) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 878297596391964716) (lf 1108015258624950352) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 8264925065921484406828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 140754333794312) (lf 1810587) (lf 1810587)) (node (lf 69826975162455) (lf 7969669056758351577100) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1302559) (lf 123156241842240) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 95663149285422) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106994141370981130044981282) (lf 140747891458070) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1153022669206519822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7231952429390097743908) (lf 1597579)) (node (lf 7046766601) (lf 783712102706954268) (lf 7046766601) (lf 7046766601)) (node (lf 5167996939) (lf 117659958689846) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 1130531064315183192) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 878297595318222876) (lf 9002983986652628320312) (lf 7453250302387237781643)) (node (lf 7583834159) (lf 8855211866882985787432) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726246480931749908) (lf 139651667968076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 828737103596027912) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838725143) (lf 11543273516) (lf 9076897092324469669996) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1130522263121756172) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 1153022669072302092) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1835164) (lf 963880282359513160) (lf 1835164) (lf 1835164)) (node (lf 17114325167) (lf 1135002771931168814) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 140754334023716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 7969669061156398088212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 1044925280483409956) (lf 13221568645)) (node (lf 1044936279962468488) (lf 8855401011470265925660) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827885064449117683724) (lf 1080976068271767616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 140754334613612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 1044942872669454404) (lf 918828891447050372)) (node (lf 16308936883) (lf 1008898681950699560) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 9372026971011221946454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 1062924286098456584) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 1135002774548742190) (lf 1543675913) (lf 1543675913)) (node (lf 101717040857256) (lf 1008900880974118956) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 1130531059349127182) (lf 8523604055) (lf 8523604055)) (node (lf 1153060609606975724) (lf 9076770938758344933388) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 125905692598437) (lf 13691805772) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 9297978767246163886132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 138001057972280) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 972858889278636052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 1153022670817132582) (lf 4765048839)) (node (lf 130303739125901) (lf 8855247890182446678046) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 1135030259721961536) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167084) (lf 5534662808028219293704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 122889) (lf 13087522846) (lf 134148203872326) (lf 122889)) (node (lf 134702322573477) (lf 1134999473396285480) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564376776) (lf 1130494775062216712) (lf 14564376776) (lf 14564376776)) (node (lf 13724936101522781798452) (lf 1153056753664835592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 253979) (lf 1135006070465912884) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 139649520484396) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1130537656821645332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904033) (lf 738668409583337486) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005338443943) (lf 1080981569252753494) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 8855355988668131672116) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1130522266879852612) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 747680006213517334) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 1153040261929697302) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 16912449603) (lf 7046766631) (lf 7046766631)) (node (lf 99135164195684672269221896) (lf 1080963973643763766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 17181139014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812293645844612) (lf 3539325) (lf 1044936275599605816) (lf 900812293645844612)) (node (lf 131404458745999) (lf 1134993975838146590) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771729391762) (lf 9298239987019668127816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040943791) (lf 6789140484234552836104) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 918828892922937388) (lf 140753998102608) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 810742495222071340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 738667309400621068) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399822) (lf 131948912074816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 11677466670) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1130511269615927332) (lf 1876163) (lf 1876163)) (node (lf 3490059) (lf 1044913185855422478) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1153022670682914852) (lf 1089541)) (node (lf 128104447402149) (lf 98966515908636) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 9371954895824997842998) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 140754334449752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167620109) (lf 900805692213452828) (lf 1153049060304551992) (lf 5167620109)) (node (lf 532525) (lf 8264925063722461151272) (lf 532525) (lf 532525)) (node (lf 65426915254295) (lf 15033172052) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161873) (lf 9002839845076273135624) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615985488019) (lf 819750793317302307) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 1080958476085624876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1130533258238197772) (lf 6241755165) (lf 6241755165)) (node (lf 1007723) (lf 76971183226892) (lf 1007723) (lf 1007723))) (node (node (lf 1351843) (lf 13423108168) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 9298122879135705120814) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 91269867634726) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 6789149498030877360148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 1107975676206120996) (lf 11074183301)) (node (lf 11611234443) (lf 139648446742556) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 123151745450048) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 140753864188020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3154370575) (lf 819744752982736926) (lf 140750642348100) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 900812290088566824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 140746615734280) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972877321) (lf 819754099167117364) (lf 5972877321) (lf 5972877321)) (node (lf 12416614568) (lf 8265105209906579554348) (lf 12416614568) (lf 12416614568)) (node (lf 1843423) (lf 1130537656418992142) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 6051198666989325418510) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 123151745450051) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 1008905279020466228) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 1062930883168305172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 140748629000230) (lf 10134610055)) (node (lf 129753983303820) (lf 7527091324072197799966) (lf 129753983303820) (lf 129753983303820)) (node (lf 130856783528078) (lf 1144046255204073536) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007367613317292) (lf 7969633025762309292040) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5435924489) (lf 1144021518340046878) (lf 140751984590918) (lf 5435924489)) (node (lf 134702591025301) (lf 123156577386536) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 85221278531592) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 639588117598289932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 12215148598) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 7527082325669036064814) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 1130493676490096662) (lf 15101321433) (lf 15101321433)) (node (lf 141304291885280) (lf 9002749776382260445198) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 100617059360903) (lf 14362001475) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 12080283700) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 1130534361507938372) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 828744800177422358) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1153052356557783062) (lf 1335429)) (node (lf 3825541157) (lf 17047249022) (lf 3825541157) (lf 3825541157)) (node (lf 128107668906121) (lf 918834385179476022) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 138004279394384) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033517067) (lf 3441023) (lf 1044936275599687736) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9372026940224896368670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 13690896460) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718383) (lf 1153011673687425032) (lf 17114718383) (lf 17114718383))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 1153055659521900632) (lf 810733704834072708)) (node (lf 101717107859607) (lf 8264952087519248678956) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 1130504670935449612) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 1153012773467504652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 138549404860480) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 8855337970971087274030) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 137999715794980) (lf 1892547) (lf 1892547)) (node (lf 3424531) (lf 140747018469390) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 101716168319113) (lf 7527172387765978988572) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 9372080996614564446262) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 1130537662458789992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479093899) (lf 85767544659996) (lf 9003083065844430651448) (lf 112710479093899)) (node (lf 7583834153) (lf 98967321215016) (lf 7583834153) (lf 7583834153)) (node (lf 103366625961301253300994070) (lf 16912449620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 882780299124572168) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 7527172396562072010796) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 140754333827084) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 140746884169740) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 131953073193006) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1062940781927301158) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 828743700665794580) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3506539) (lf 1153049058962374692) (lf 1105927)) (node (lf 8633859947400709554314) (lf 6420241643651337650206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 139646433132608) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 5460866824533992112136) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938911367) (lf 86867056287774) (lf 1153049061109858372) (lf 96217938911367)) (node (lf 64325255864341) (lf 9298059825442386935848) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401673) (lf 9372081028500401651824) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 1098953083654373384) (lf 2007157) (lf 2007157))) (node (node (lf 5973155861) (lf 107214463991860) (lf 5973155861) (lf 5973155861)) (node (lf 1007677) (lf 8855446056262632734764) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 6789077437138304417806) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526040113556504708) (lf 1335380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1144013269854847028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 107756837699611) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 1153049057888632852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3252619) (lf 9076861025044543668262) (lf 1122313)) (node (lf 3154468903) (lf 918821190502973470) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 918844280784126024) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 666607517010395144) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 82814444134824463330082835) (lf 900827139132686376) (lf 140753998102598) (lf 82814444134824463330082835)) (node (lf 1098979476296319124) (lf 138549740404776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778323) (lf 1130522262853320712) (lf 778323) (lf 778323)) (node (lf 138554908754100) (lf 5534689831825006821388) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10478020865789331144716) (lf 109962102112320) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 9297969756748374245422) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 137998776188950) (lf 17248821465) (lf 17248821465)) (node (lf 3187075) (lf 747675608838094862) (lf 3187075) (lf 3187075))) (node (node (lf 6715398561535624495238) (lf 15033172035) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 8855401024664405458996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 140754334285892) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 9002839852772854530070) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 747687702794911780) (lf 1335431)) (node (lf 57728185999397) (lf 7527028272577902870556) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296242312) (lf 1008906378532257846) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 138005084799056) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 878288799225069596) (lf 1107986671322398776) (lf 13624254603)) (node (lf 385069) (lf 774711499179786280) (lf 385069) (lf 385069)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 8560036922513145774088) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966516703364) (lf 1080958479508570156) (lf 1153052362060709992) (lf 98966516703364)) (node (lf 135801968418983) (lf 9371756731943835041836) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 137998105100300) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365750) (lf 7969822179145682452492) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1294492) (lf 139646432993344) (lf 1294492) (lf 1294492)) (node (lf 12819292335) (lf 112161863598126) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 9076861011850404134926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1044925280483328036) (lf 4630814725)) (node (lf 828755251310133384) (lf 112160655638556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 13422362688) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 10469531676) (lf 972885277557702724) (lf 112711552835717)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 123159664394326) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753663541484) (lf 1153029265873731592) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 963857191810515078) (lf 1080959579020197934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 109962706092076) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 1130494775464869902) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 1098955282677628940) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 112163272949836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 819754092523339828) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130538757541249062) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 1153022669609173012) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 7315234829) (lf 94568603549726) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097464460) (lf 1135024762163740736) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 630578719320277000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 1080950779504255006) (lf 118753162035270) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 9298077839840896450600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 1130480481410842632) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 1153040260990173192) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1261056277933637652) (lf 12080021539) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 94905178124558540946620442) (lf 131952938975276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 137998642053140) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 6125057700878335901710) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120682653817520134) (lf 138551552344148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 109963242962996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 138001863278660) (lf 7986864231) (lf 7986864231)) (node (lf 3440955) (lf 1153055654958497812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335881) (lf 3187075) (lf 7969876246530466807864) (lf 335881)) (node (lf 61026049810471) (lf 1134993975837982750) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 9298077857433082495048) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090799) (lf 6124994647185017716744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 1108004263508508752) (lf 12013723795)) (node (lf 31339772698647) (lf 783720897457799212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1130534357481406472) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1153002877862707212) (lf 2023543) (lf 2023543))) (node (node (lf 10537312397) (lf 5637693504) (lf 10537312397) (lf 10537312397)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 1130533258909286422) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 828740402130911246) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 16107462768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 9372026952319524274228) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 118757658394694) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211591) (lf 1153029266813255702) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 1062931982679932950) (lf 548869)) (node (lf 57727112241189) (lf 1144046259834699888) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 100061195796534) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608430249) (lf 138004682096710) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 92368171745412) (lf 3441021) (lf 1153029269094957112) (lf 92368171745412)) (node (lf 105015105872015) (lf 9298077834343338311710) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 8855446071655795523656) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 8707538817509052563464) (lf 16175194287) (lf 16175194287))) (node (node (lf 3557007381) (lf 94568939257900) (lf 140753326932048) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 698136016963354636) (lf 1827027) (lf 1827027)) (node (lf 69826975162423) (lf 9076473701182937939980) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551816850382935736334) (lf 123151745310784) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 963865983540789294) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 140754333909014) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1153029266276384782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3490135) (lf 828752496758816804) (lf 1335443)) (node (lf 57728185999369) (lf 95667980976156) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328511995280900106) (lf 9371909859828724056118) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726059) (lf 1130533263338471512) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 810737553593761820) (lf 9076770962947600744504) (lf 1155085)) (node (lf 925743) (lf 94569274638376) (lf 925743) (lf 925743)) (node (lf 1761367) (lf 1008923970718318676) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 7969822176946659196936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659591) (lf 13087637548) (lf 1153055660864077932) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 94563637657644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 1044920335097200652) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 882782498147827724) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 963880284506996808) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1144009971320127534) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 8707538824106122330132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 1062939679261327396) (lf 10000375941)) (node (lf 1044936279962452104) (lf 8855446047466539712540) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 13690830912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 1130538762373087342) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707914) (lf 878296495940796446) (lf 1062957271447371844) (lf 918828892453707914)) (node (lf 12282388627) (lf 1080956277062369320) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 138552827412566) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577896691) (lf 1071931485487415304) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393685) (lf 1135014320159031342) (lf 3825393685) (lf 3825393685)) (node (lf 12416630964) (lf 1080958476085788716) (lf 12416630964) (lf 12416630964)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815)) (node (lf 1153060609606975708) (lf 1153049057351761932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517145063557) (lf 1135019269370642508) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 9371765743541136310324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 140747421040660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 882796791798988838) (lf 9597689991)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728458) (lf 1144037459110920256) (lf 15973728458) (lf 15973728458)) (node (lf 8855504637150434525356) (lf 6789041405042750504968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435940873) (lf 1134996726899245086) (lf 135247849717830) (lf 5435940873)) (node (lf 134702322573461) (lf 8855401018067335692328) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866687688) (lf 1130504670667014152) (lf 123159866687688) (lf 123159866687688)) (node (lf 13724936101522781667380) (lf 5534662810227242549260) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 221203) (lf 100066497396790) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 9372080991117006307372) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1130538756333289492) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224686305) (lf 7969732108252646506510) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100616656707719) (lf 1080981565829988419) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166964805) (lf 112162266251316) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 9076545764274534137878) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1153049058022850582) (lf 1106053)) (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 12214337590) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 17181925446) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 109962438189190) (lf 3359103) (lf 1107986671322316856) (lf 109962438189190)) (node (lf 855780147877691534) (lf 8855401012569777553438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610195) (lf 138551887888456) (lf 64327403610195) (lf 64327403610195)) (node (lf 17114718439) (lf 738665110377365512) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371454885892) (lf 918841537910636588) (lf 1153049062452035672) (lf 83418980840616371454885892)) (node (lf 93696104730988573316399126) (lf 7379508371979579588652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728715) (lf 1130493675819008012) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 738667310071709708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546511) (lf 1335360) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 1135002771931004974) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 90170355925028) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 140747018387470) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 882795691616272420) (lf 2483101701)) (node (lf 101716168335497) (lf 918820090991345692) (lf 101716168335497) (lf 101716168335497)) (node (lf 1925323) (lf 131953610063926) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1062977065811017832) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 900827138327379996) (lf 9003074058645175894072) (lf 5167751181)) (node (lf 7583834157) (lf 8855220874082240544808) (lf 7583834157) (lf 7583834157)) (node (lf 65427317907527) (lf 1144037459110920276) (lf 65427317907527) (lf 65427317907527)) (node (lf 13577312605488510992464) (lf 9076626821371245559816) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532435) (lf 95668450885678) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 11543248940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1071941932861472780) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 972854491232124940) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 13422362691) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8855446057362144362542) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 137999850012710) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 9076545763175022510100) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 140748494864420) (lf 13221666949)) (node (lf 15772000427) (lf 7379454321087469649950) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 131948912214080) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 140754334679156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911371) (lf 89620801388574) (lf 8560262135479863541828) (lf 96217938911371)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 139653010145376) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 972852292208951304) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155863) (lf 98966985769012) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 8855401020266358947884) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1130538755930636302) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 6789068429939049660430) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113757855906) (lf 123158389325908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907571875973) (lf 1080962874132135988) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 1130537659237564472) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1098959680724140052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 1044926379995037734) (lf 11208351879)) (node (lf 1062944631225090188) (lf 8855256897381701435422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15973728398) (lf 16912449600) (lf 15973728398) (lf 15973728398)) (node (lf 1957999) (lf 1152999579059339272) (lf 1957999) (lf 1957999))) (node (node (lf 663565) (lf 783718705078321192) (lf 140753058463814) (lf 663565)) (node (lf 134702322458773) (lf 9298167911833444024360) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 137997836664840) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 639588118269378572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 12214362166) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 810743596075876398) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 1130494776001740822) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345056) (lf 9076536752677232869390) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1135006070466052148) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 7969822184643240591382) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1153055655092715542) (lf 1597573)) (node (lf 2751766537) (lf 1144052854756982908) (lf 2751766537) (lf 2751766537)) (node (lf 127557845983428) (lf 7896125297933001785398) (lf 127557845983428) (lf 127557845983428)) (node (lf 1080992019110232232) (lf 129752774836304) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 80396297311661228071944203) (lf 3506559) (lf 1062950674377605176) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 138549069316126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 1135019264605585484) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 6789149491433807593480) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85771907383428) (lf 1008900880973979692) (lf 1153056759033544792) (lf 85771907383428)) (node (lf 135802102669479) (lf 8855247897879028072492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 882790748511567884) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 7231952416195958210572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579343) (lf 138546787147840) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1130522264732368932) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 8560262105793049591822) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 1153029267752779812) (lf 4630618117)) (node (lf 128105521160357) (lf 900805693018800156) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132727140421) (lf 918844280247222336) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930637) (lf 1130538761970434152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 107212853379100) (lf 1153052358839484472) (lf 112711552835723)) (node (lf 925737) (lf 9297969753449839362088) (lf 925737) (lf 925737)) (node (lf 103367511432038939215151126) (lf 17046683732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 7969876220142187741192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 918841538044854318) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 900814489111822380) (lf 4362543159) (lf 4362543159)) (node (lf 16980353229) (lf 738668406630473742) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 972854491232206860) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1144024269602144328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 138550143057966) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 7969822183543728963604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 9076861023945032040484) (lf 1543577607)) (node (lf 1417261) (lf 774706001621647390) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1008923970718318656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 5534653800828964536328) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 107212987596830) (lf 9076861041537218084932) (lf 10671480967)) (node (lf 64324987297813) (lf 918826688598081576) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 139654889193596) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415253) (lf 140746615816200) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5973155849) (lf 963869287243235380) (lf 5973155849) (lf 5973155849)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887647) (lf 675618014800035854) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 688195) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 900818887158333492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 107762541969476) (lf 7986815079) (lf 7986815079)) (node (lf 3522871) (lf 9076861015148939018260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3277175) (lf 1153055656166457382) (lf 73735)) (node (lf 3154436111) (lf 963857187447767070) (lf 3154436111) (lf 3154436111)) (node (lf 6510223437) (lf 8265060189303468556360) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541573222) (lf 7969660047360073564168) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10134659219) (lf 918826688060915747) (lf 1044953867785797712) (lf 10134659219)) (node (lf 1098977826827436180) (lf 139649252048936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778315) (lf 1130531058946473992) (lf 778315) (lf 778315)) (node (lf 134706416615604) (lf 6789068428839538032652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10478164980977407000588) (lf 112161125400640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 819750793988456494) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 137998776270870) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 1153012773601722382) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707362447522) (lf 15033983072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 10402529350) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293509) (lf 9076626829067826954262) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 747687703466000420) (lf 1597575)) (node (lf 57727112224777) (lf 6641602571436743295004) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845983368) (lf 1080963973643927606) (lf 127557845983368) (lf 127557845983368)) (node (lf 7181262891) (lf 138005219033168) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 774708756574732316) (lf 140749837041720) (lf 11476787339)) (node (lf 385065) (lf 7379472340983537303592) (lf 385065) (lf 385065)) (node (lf 102762974726248130400632900) (lf 131955086458956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 1153012773199069192) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 1080971124496269356) (lf 1153055660595642472) (lf 1237015)) (node (lf 135801968418967) (lf 819749694476828716) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 85221547048972) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280234678) (lf 8560117989505461846028) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15033680028) (lf 139651063988288) (lf 15033680028) (lf 15033680028)) (node (lf 12819292319) (lf 1008901980485746734) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1130534359360454692) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 6124994653782087483412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1062939679261245476) (lf 9463472261)) (node (lf 1044936279962468516) (lf 9298077833243826683932) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 112155823800384) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 1130537662727225452) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112711552966797) (lf 13087506460) (lf 1044942872669372484) (lf 112711552966797)) (node (lf 7717969971) (lf 9371765736944066543656) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415255) (lf 9298167937122211463254) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663541480) (lf 74772159971336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 963870386419851410) (lf 1080971124630487086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825639465) (lf 918828887621337132) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 1130504671069667342) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719085) (lf 140746884251660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 1008918473160097859) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 140754334040102) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 882786896194338836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3211631) (lf 828753596270444582) (lf 4764852231)) (node (lf 59926403915789) (lf 6715398556030482104350) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1144031961552699456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 630578719991365640) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739465) (lf 1080971123556745246) (lf 127550328799302) (lf 1006739465)) (node (lf 101716973740197) (lf 9371864816135868874792) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 1130481580922486792) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329300533) (lf 1153049057083326472) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1261056277933637640) (lf 12080930868) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564851) (lf 9298239971626505338924) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1130522263658627092) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 6789140487533087719438) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120685952352403462) (lf 139646433132611) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 972885277557686299) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 6125057705276382412822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598025) (lf 3219847) (lf 8560172056890246201400) (lf 598025)) (node (lf 61026049777679) (lf 1144001175226941470) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 963880277192114248) (lf 7584096337) (lf 7584096337)) (node (lf 16175194343) (lf 6789077433839769534472) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 11274838056) (lf 140751984590928) (lf 14161207443)) (node (lf 65424767508519) (lf 7379481350381815316524) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 1130537656016338952) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 6789077436038792790028) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14832345237) (lf 13086916672) (lf 14832345237) (lf 14832345237)) (node (lf 4094009373) (lf 100067235512366) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 1130534358420930582) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7969822180245194080270) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 16107044931) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 138550545711156) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960348811304) (lf 138003205521478) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293511) (lf 82468741365782) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3293515) (lf 1107967979624726550) (lf 548871)) (node (lf 3825541159) (lf 16912449571) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874249) (lf 963870381587300406) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 138005084799046) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960357789828) (lf 3473789) (lf 101160439038008) (lf 109960357789828)) (node (lf 131404458746023) (lf 1080950779504394270) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 1153003977105915912) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704491029) (lf 94562496806956) (lf 140753461166160) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 9371729710346070769708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 698139315498287116) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 1153003977374351372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960965571011592206) (lf 123158389325888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 1008901980485582894) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1130494776941264932) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 78070694854670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3539287) (lf 8560118002699601379364) (lf 1597587)) (node (lf 101716168335525) (lf 7379508363183486566428) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679563) (lf 8855446061760190873654) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263563) (lf 810733699330375708) (lf 1153040264211398712) (lf 1946263563)) (node (lf 4362444841) (lf 783718698434543656) (lf 4362444841) (lf 4362444841)) (node (lf 65426915254343) (lf 1080981565829988436) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 8560117987306438590472) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838921751) (lf 1135014320024813612) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 963864884029161516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1130531059214909452) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 7969876222341210996748) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 1080973869248479299) (lf 303139) (lf 303139)) (node (lf 1144019320927797406) (lf 8855401021365870575662) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315726437) (lf 1130511269750145062) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1153003977911222292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 1071946878650286116) (lf 11074117765)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1135019264605519936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 140754334629998) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828892453707908) (lf 783715955963707422) (lf 1071964470836330564) (lf 918828892453707908)) (node (lf 16308953267) (lf 11274813480) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568621101206) (lf 139652339056726) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16443662547) (lf 1098953083654291464) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877333) (lf 1144009973803499566) (lf 5972877333) (lf 5972877333)) (node (lf 101717040857256) (lf 11543412780) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999)) (node (lf 1153060609606910172) (lf 9076861010750892507148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99517413499013) (lf 1144026466477916236) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 900818886352961588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 972858889278717972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 91264834388006) (lf 10134560903)) (node (lf 95119165653132) (lf 9371756724247253647390) (lf 95119165653132) (lf 95119165653132)) (node (lf 14899822734) (lf 16107044928) (lf 14899822734) (lf 14899822734)) (node (lf 9298240007368015970476) (lf 639585918575034376) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 663567) (lf 1134993975838007326) (lf 17180524614) (lf 663567)) (node (lf 101716973625493) (lf 117659019165736) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163400) (lf 1130511267736879112) (lf 15034163400) (lf 15034163400)) (node (lf 13724904574675183108148) (lf 6051171644292049518604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 221195) (lf 900827140072210486) (lf 221195) (lf 221195)) (node (lf 1466523) (lf 810743594733699118) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 140747891441684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124345056) (lf 8560027918612425900046) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 127005875314855) (lf 1080981571400237142) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 9298077846437966217268) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1062957274601717828) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 1153012774138593302) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 9076861016248450646038) (lf 1138821)) (node (lf 57728185999399) (lf 17046986878) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 1135007169977516086) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 118757658394704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109962438189188) (lf 3383707) (lf 140749836959800) (lf 109962438189188)) (node (lf 1071961176664260774) (lf 117658348077086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 139651399532616) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773452463) (lf 738665111048454152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 94563637682220) (lf 9076861052532334362712) (lf 99516339626131)) (node (lf 101717107957927) (lf 7527082324569524437036) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 7969732107153134878732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12819095703) (lf 548928) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 1144009971319963694) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 137999715713060) (lf 1925351) (lf 1925351)) (node (lf 3358995) (lf 972855590743834638) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 882795692287361060) (lf 4630585349)) (node (lf 128105521160359) (lf 1080949679992602652) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663115) (lf 138550679928886) (lf 1663115) (lf 1663115)) (node (lf 68727060930667) (lf 1130533264412213352) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42334217805837) (lf 918841536836894748) (lf 9076861034940148318264) (lf 42334217805837)) (node (lf 925741) (lf 95668786282536) (lf 925741) (lf 925741)) (node (lf 65426780905495) (lf 16107044948) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1153022668803866632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145171) (lf 107214061174830) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 1135001672419377196) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 1062926485121712140) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130522264866586662) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 7231952420594004721684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3260777) (lf 8707836070477622345764) (lf 13221798021)) (node (lf 11745452171) (lf 92369580261406) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 688192) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 140754334695542) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480971) (lf 918823944785068062) (lf 8707836088069808390212) (lf 10671480971)) (node (lf 31339638464533) (lf 8855337967672552390696) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 138554572243056) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 1044909887320621064) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825377289) (lf 918841538447507508) (lf 3825377289) (lf 3825377289)) (node (lf 499763) (lf 117659287601196) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 140754333843470) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902398014) (lf 7969660050658608447502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 131948912214083) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649893058) (lf 12080119860) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041038983332) (lf 1130538758749208632) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 140747421122580) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3162487) (lf 140748629082150) (lf 11208417415)) (node (lf 129753983254668) (lf 100066161770526) (lf 129753983254668) (lf 129753983254668)) (node (lf 130856783528078) (lf 17046683712) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826572574767) (lf 5534689829625983565832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 663561) (lf 92369916002344) (lf 1108015258624950342) (lf 663561)) (node (lf 828761849185206420) (lf 131952670539816) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1007709) (lf 85221278613512) (lf 1007709) (lf 1007709)) (node (lf 138554908754148) (lf 7969633027961332547596) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1269899) (lf 13087719478) (lf 1269899) (lf 1269899)) (node (lf 1126004372394033306) (lf 8264952088618760306734) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101305049) (lf 1130504671606538262) (lf 15101305049) (lf 15101305049)) (node (lf 141304291786976) (lf 1153011674090078222) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 127005338427527) (lf 1144031966183538774) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 1144013269855010868) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 8560117995003019984918) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 1153056754604359702) (lf 1138823)) (node (lf 7046766629) (lf 1144052852273938499) (lf 7046766629) (lf 7046766629)) (node (lf 118760746287240) (lf 112162400469046) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080992018976014504) (lf 138004547862608) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9597722763) (lf 3539327) (lf 1071957873766563896) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 139648580960286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 8855401037858544992332) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 747672309632122888) (lf 1974385) (lf 1974385))) (node (node (lf 98966516703378) (lf 1008913530458210348) (lf 9076861061328427384936) (lf 98966516703378)) (node (lf 135802102669463) (lf 98967589650476) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 1130511268005314572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 828739301948194828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140077751713934) (lf 138551552344128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 918829987132964910) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1153040261392826382) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 90165322760228) (lf 2483200005)) (node (lf 128104447385737) (lf 109961632350236) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 1008916274136809536) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 140754334580840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 1080971123422527516) (lf 1153055657374416952) (lf 95118293049477)) (node (lf 925761) (lf 7379517376979811090472) (lf 925761) (lf 925761)) (node (lf 135804250415315) (lf 1144052852273938516) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153054011731837160) (lf 8560172030501967134728) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145159) (lf 107214061338670) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 8265042159511796252716) (lf 3825655849) (lf 3825655849)) (node (lf 14832738461) (lf 738668412469018638) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 1044912086343876620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274414894044227608610) (lf 112155823800355) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 139649654702126) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8560117993903508357140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 1153051257985663012) (lf 2617319431)) (node (lf 3020201997) (lf 774706002963824670) (lf 3020201997) (lf 3020201997)) (node (lf 990904631520952460) (lf 1080981565829988416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 6789032397843495747592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 1008893184392585246) (lf 1153051260133146692) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 8855355982071061905448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510288981) (lf 137999849668635) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415221) (lf 8560262102494514708488) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1261038683465875464) (lf 1008905279020490804) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516123) (lf 9298167914032467279916) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 137998641971220) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 7969669057857863204878) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811120685952419553314) (lf 1597524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026932878448541828) (lf 7896107282434980642868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 138001863196740) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 1153051256911921172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899020807) (lf 3309943) (lf 1153056755678101542) (lf 4899020807)) (node (lf 7449468967) (lf 1008893184392560670) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 8855355999663247949896) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666995246) (lf 8707529810309797806088) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 918841537642201128) (lf 1062968266563715152) (lf 12013707411)) (node (lf 1098979476296204436) (lf 9372080988917983051816) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 680011) (lf 1062934733338279944) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 7231790286609372577804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164998020038606868) (lf 112155286855744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1130522263792844822) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7231952417295469838350) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 1135030259721961539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 131953475846196) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960349040680) (lf 16844980294) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342661) (lf 1153022669743390742) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 8560036937906308562980) (lf 1204363)) (node (lf 3825541129) (lf 7527046286976412385308) (lf 3825541129) (lf 3825541129)) (node (lf 1044953874296242312) (lf 12214501430) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 109412288176133265261412394) (lf 17181139024) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624270987) (lf 774704902311346204) (lf 8560262128882793775160) (lf 13624270987)) (node (lf 7583686697) (lf 7895981175048344272936) (lf 7583686697) (lf 7583686697)) (node (lf 102762089264516544363790356) (lf 9298239989218691383372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 7231952413996934955016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691175955) (lf 11543085091) (lf 1153056760107286632) (lf 3691175955)) (node (lf 135802505322663) (lf 7527091331768779194412) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 137998105182220) (lf 8389402717) (lf 8389402717)) (node (lf 1112522164304265398) (lf 8707691942095406694412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15033680028) (lf 918844286085726280) (lf 15033680028) (lf 15033680028)) (node (lf 17114325175) (lf 1080959575597416494) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1130537657895387172) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 6789077440436839301140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 140748494782500) (lf 10000343173)) (node (lf 1044928033423917192) (lf 9371864809538799108124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 963882476215304256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1108015261108060268) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774704907278172292) (lf 1135014318951071772) (lf 140750642266180) (lf 774704907278172292)) (node (lf 12282405043) (lf 900812289283194920) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101266) (lf 131955757547606) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140753663525096) (lf 972852292208869384) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 963870385950048390) (lf 11677491246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543145) (lf 8855355984270085161004) (lf 4362543145) (lf 4362543145)) (node (lf 8523620447) (lf 1130511268139532302) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719069) (lf 8560262104693537964044) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413531813) (lf 1080976073842098252) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336097181701) (lf 8264961099116549947444) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1130511270958104632) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1153029266679037972) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 95119232770189) (lf 783713200876404766) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1080987063388209216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127393965) (lf 7969624018563054534664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122893) (lf 10940039198) (lf 129749620490310) (lf 122893)) (node (lf 134702591025331) (lf 1080956277062533160) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687688) (lf 1130485978969063432) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329169461) (lf 9076861008551869251592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056277933621256) (lf 12080144436) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564843) (lf 9372026947921477763116) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002353) (lf 7231862345302922264590) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059377319) (lf 139651063988308) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 918833285667848244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 972885282054144068) (lf 7986798663) (lf 7986798663)) (node (lf 3277117) (lf 738672807629848598) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4899282953) (lf 3375485) (lf 8707746009480191049784) (lf 4899282953)) (node (lf 96218744414351) (lf 109961766567966) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755400) (lf 1080973869248577608) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 675614715594063880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 13087604776) (lf 1062977062656868432) (lf 14161436819)) (node (lf 65424767508503) (lf 783720898799976492) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1130538755527983112) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 675616914617319436) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832345229) (lf 117658683621440) (lf 14832345229) (lf 14832345229)) (node (lf 8389107757) (lf 9371765740242601426990) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 1130537656955863062) (lf 876611) (lf 876611)) (node (lf 3416479) (lf 8560117990604973473806) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 16107724912) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 139650057355316) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960214593576) (lf 138004279394374) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342663) (lf 140747555258390) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548883) (lf 3375437) (lf 140747555340310) (lf 548883)) (node (lf 2751782921) (lf 16912769148) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745161) (lf 1008906378532094006) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388457) (lf 138005219033158) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812293645844612) (lf 3506557) (lf 972878680487936056) (lf 900812293645844612)) (node (lf 131403384938639) (lf 10603888670) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 131954818023496) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 6125057697579801018376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687637) (lf 107213926957100) (lf 140753863868496) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 6715425585324827770924) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 1130484879725854732) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 6789140486433576091660) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399830) (lf 131952334995520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 1080959575597252654) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130504672546062372) (lf 1990885) (lf 1990885)) (node (lf 3358987) (lf 972855590743752718) (lf 3358987) (lf 3358987)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 9002839860469435924516) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 7527082315773431414812) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 123157516910646) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1130538760896692312) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136461) (lf 89620667170844) (lf 9003056044246666379320) (lf 3020136461)) (node (lf 368681) (lf 7379481348182792060968) (lf 368681) (lf 368681)) (node (lf 48934106488855) (lf 14362001492) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194641) (lf 8707691939896383438856) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447049751) (lf 1144021519279570988) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1008900880973955116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1062934733606715404) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 1153029266142167052) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 137999849930790) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 738671708118220820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 1098968476817162276) (lf 13221601413)) (node (lf 11745468587) (lf 138548935098396) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 1144026463994478656) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1130538762775740532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1098986069003206724) (lf 1171471)) (node (lf 16308920467) (lf 7527172394363048755240) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 131956428636256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662515) (lf 1107960283043250184) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 1144021519413788718) (lf 3825393673) (lf 3825393673)) (node (lf 12416630952) (lf 1135001672419541036) (lf 12416630952) (lf 12416630952)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054703836) (lf 5534689832924518449166) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125906229502117) (lf 1144026468625399884) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 98961684168756) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1130533261190987832) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1044916484390387732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 1044926379994955814) (lf 11208302727)) (node (lf 129753983303844) (lf 819741997895434270) (lf 129753983303844) (lf 129753983303844)) (node (lf 15973564558) (lf 1135039055815114816) (lf 15973564558) (lf 15973564558)) (node (lf 9298226494919463764140) (lf 639585919246123016) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 106505) (lf 1135014319085289502) (lf 1044953867785797702) (lf 106505)) (node (lf 134702591025317) (lf 8855446054063609479208) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 74771488530440) (lf 778333) (lf 778333)) (node (lf 13724936101521842143284) (lf 6789041407241773760524) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1286299) (lf 963877534855512118) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 7379508373079091216430) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 140754333892628) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304291885296) (lf 8707601871202370748430) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 127004935774343) (lf 14362632278) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 1080962874132299828) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 828744799506333718) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 1153051257046138902) (lf 1204357)) (node (lf 57727112241161) (lf 17046683715) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 138003205521488) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033271307) (lf 3408255) (lf 972878680488017976) (lf 5033271307)) (node (lf 1071952929991475342) (lf 131951999451166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672078421) (lf 1080976068271833164) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040911023) (lf 8560027915313891016712) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 963864889196724268) (lf 1153051261475323992) (lf 99516339626117)) (node (lf 135802102669491) (lf 810742496564248620) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 828747552983023628) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 1153011673955860492) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579351) (lf 1597504) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 7527172397661583638574) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 90170356006948) (lf 1990887) (lf 1990887)) (node (lf 3391763) (lf 1044913185855504398) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 7969876235535350530084) (lf 1409392645)) (node (lf 128104447402121) (lf 10469507100) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 139650191573046) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1130534363923857512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293049483) (lf 89620667334684) (lf 1153051259327840312) (lf 95118293049483)) (node (lf 532521) (lf 7379508369780556333096) (lf 532521) (lf 532521)) (node (lf 103367511432038939215151174) (lf 1135039055815114836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363565) (lf 882780298453483528) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488007) (lf 900827139535339566) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 1144008871808335916) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1130537656284774412) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 1107962482066505740) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1135017065582231619) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 828743699994705940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 1153040262869221412) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 9371702681051725103134) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 138546787287104) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 5239505895649074839560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 918841536971112478) (lf 1153040265016705092) (lf 11745222795)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 139654083887216) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 1062924286098538504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972860937) (lf 98966985932852) (lf 5972860937) (lf 5972860937)) (node (lf 499739) (lf 9298122878036193493036) (lf 499739) (lf 499739)) (node (lf 1827031) (lf 1130493676355878932) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 6051207674188580175886) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526037914533249156) (lf 131954482479188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 1135006070465888308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 140754334187576) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1153040261795479572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 747680011046158471) (lf 3228023) (lf 1153049059096592422) (lf 747680011046158471)) (node (lf 1433647) (lf 9371765731446508404766) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1144052852273938496) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324271) (lf 6789068426640514777096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225023080049508360) (lf 900812289282998307) (lf 140753863868486) (lf 1225023080049508360)) (node (lf 1098979476296319140) (lf 9372026945722454507560) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761883) (lf 137997836746760) (lf 761883) (lf 761883)) (node (lf 1135041812513980596) (lf 1152999579327774732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 98967723868206) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 1130511268676403222) (lf 17248821469) (lf 17248821469)) (node (lf 141304157569248) (lf 6789149494732342476814) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 127005875298439) (lf 1080987063388209219) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 8265105214304626065460) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365787996326) (lf 140750642962500) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3195205) (lf 8707691947592964833302) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 6789149506826970382372) (lf 1204359)) (node (lf 31338833158153) (lf 1144052856904466556) (lf 31338833158153) (lf 31338833158153)) (node (lf 127556839309448) (lf 9298077847537477845046) (lf 127556839309448) (lf 127556839309448)) (node (lf 1925227) (lf 138004682096720) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 1335363) (lf 1098979471933440056) (lf 11476770955)) (node (lf 4362461229) (lf 6641602578033813061672) (lf 4362461229) (lf 4362461229)) (node (lf 64327672045637) (lf 117661435084876) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946281) (lf 747672310303211528) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966046916740) (lf 1080958476085461027) (lf 1153051262549065832) (lf 98966046916740)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 85221546967052) (lf 1810525) (lf 1810525)) (node (lf 1144050111280365782) (lf 828739302619283468) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15100797085) (lf 139648916504640) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 8855355985369596788782) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 1153049057485979662) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 972867685371658276) (lf 4630683653)) (node (lf 128105521160329) (lf 918820091528314908) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 1080973869248479296) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093893) (lf 10940022812) (lf 107757508804676) (lf 112710479093893)) (node (lf 1466419) (lf 7896026211044618059816) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 8855446079352376918102) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 9002893888271801679880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819742003734659206) (lf 1008901980485607470) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953542185) (lf 8855337969871575646252) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 747682759824424974) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675216444) (lf 1062926485121794060) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 112155823800387) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 8707691946493453205524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 1153055656032239652) (lf 4764803079)) (node (lf 7315234853) (lf 8264916051025648255006) (lf 7315234853) (lf 7315234853)) (node (lf 1062962225558880396) (lf 14362001472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590605) (lf 7231754255613330292744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745353871) (lf 1080953531370700830) (lf 1153055658179723332) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 112161460944936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385289) (lf 698134917183275016) (lf 5973385289) (lf 5973385289)) (node (lf 64329148440629) (lf 8707836055084459556872) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1261056275651919880) (lf 1008913530995081268) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1007679) (lf 9371954890327439704108) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 85222083919892) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 1153003977508569102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811084653856798556166) (lf 138549404860500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504451858498) (lf 8265042163909842763828) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 107762542051396) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 1153052356423565332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73733) (lf 3449251) (lf 882806687403638840) (lf 73733)) (node (lf 7449468943) (lf 10603724830) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 112163608428616) (lf 6510223433) (lf 6510223433)) (node (lf 16175194347) (lf 1153002877594271752) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 107213658685480) (lf 1098997064119550032) (lf 14161191059)) (node (lf 1499191) (lf 6641611587432091074604) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1130533257969762312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 138554908639412) (lf 7969660049559096819724) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10478164998020038606860) (lf 112163272884288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130531059885998102) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 828740401459822606) (lf 3293443) (lf 3293443))) (node (node (lf 8486322021408760414342) (lf 1144037459110920259) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 9298239976024551850036) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 118753161953307) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 882787995705966614) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1153012775078117412) (lf 1335435)) (node (lf 7046897705) (lf 94568469331996) (lf 7046897705) (lf 7046897705)) (node (lf 7181279307) (lf 8855401025763917086774) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 17181925456) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 878296495806578716) (lf 8707836081472738623544) (lf 13624500363)) (node (lf 532527) (lf 8264916056523206393896) (lf 532527) (lf 532527)) (node (lf 102762974726248130400632852) (lf 138552156323916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 828737102924939272) (lf 7584211049) (lf 7584211049))) (node (node (lf 3691241495) (lf 11544059948) (lf 1153052362329145452) (lf 3691241495)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 972862741059141644) (lf 6510321693) (lf 6510321693)) (node (lf 1144050110474928310) (lf 9076626823570268815372) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1835166) (lf 109956800512067) (lf 1835166) (lf 1835166)) (node (lf 12819226783) (lf 11677630510) (lf 12819226783) (lf 12819226783)) (node (lf 1597603) (lf 1130538757407031332) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 675621313334919188) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 972867685371740196) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 10469670940) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 1008918473160097856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 1130538762238869612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918820095354028164) (lf 1144021518205829148) (lf 972885277557784644) (lf 918820095354028164)) (node (lf 12148170899) (lf 963862685005905960) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176150) (lf 9298239994716249522262) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1990771) (lf 1044909887320539144) (lf 1990771) (lf 1990771))) (node (node (lf 963870386419851398) (lf 13087653934) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 112161729380396) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 137998239318030) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131228) (lf 8707836057283482812428) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552453) (lf 13690830915) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943860034904130) (lf 100067638165556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 138001057890360) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 81369229738004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 9002839861568947552294) (lf 4764917767)) (node (lf 130303739125925) (lf 95668115193886) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681615) (lf 15033172032) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167116) (lf 1152998479547695112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435940877) (lf 10603749406) (lf 130849266335814) (lf 5435940877)) (node (lf 99517816152213) (lf 11274977320) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034163414) (lf 1130493675550572552) (lf 15034163414) (lf 15034163414)) (node (lf 64328208916533) (lf 1153052355618258952) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 237595) (lf 13087703092) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 138550008840236) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 1130533258775068692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002337) (lf 738668408912248846) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 96218610196615) (lf 1008923970718318659) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 972885279906660420) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 8781532985775163473976) (lf 110512261111943)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 13422461000) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 675614716265152520) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 140753058463824) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 7895990184446622285868) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 140747891343368) (lf 2056413) (lf 2056413)) (node (lf 65428660084791) (lf 675616915288408076) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 990878240020267148) (lf 117653516083264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107741) (lf 900815587818078254) (lf 8389107741) (lf 8389107741)) (node (lf 942147) (lf 1130538756467507222) (lf 942147) (lf 942147)) (node (lf 3449251) (lf 9076626824669780443150) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174565) (lf 1135039060579942512) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 9372080995515052818484) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 129752774836294) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375433) (lf 972859988790345750) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p31735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x408c11692c5862607da961c3ab005a0f0a960c4a305ee04f2957c3b3255d4afe93b865ea57b1b0c39d86eca57716f41e952b984e63d8295bc24f06d94abe02592aea56b069c2f081d8a37f179c8df52b3910220cc2af52b1805200b481683b30b7a4abe20583d2a55b062c7b052ab8d62412a954c7df0ffa4832953c1491fb94a960a99022a54705e402191d4a5430eb42ee84a507b544d6005801b22694a7e005801702254a7694384dea537412c94cc57109c94a5e0a78fa6a52b04941ed5293a2e21fe2948d04709323e9a947c41709c94a360a38fdca517002c00b927ca51320bc3e152878ae2412a25cc5a50bf112de25c84b70a294a1693f85f8a50717e4940d20b24ff479c424527d82f2044a93dc27503ad49e639d866124ef16543765275875616cc24883c2a4e71f7c3fe920aa4e3054c81f44c58ea2412a261c4c30a061312937c493078549b62e391f0a4d70ecc89a5269805a0f04217814101c2039c7d38f6124ca3c2a933c04324cb05e490d526385fe4942930c5dd095a0f6a194c06501110c9e193835b0651497e01d922aa4bb16ec30851db834a476a92dc6ed058219a2928c1a724a1496609e800f0109495e0d382fb041a07648fd85faa4ab003c0058136a4a7002c09c52518bae01740ec524f846e4936208808ca497153c25e52498aaa19fc3aa517b874245ea09fc37506de0dc458b413b827e005c09d4337866e1bda923c1a9008a072237bc33d17991bc621284648cd31bdc2c386f08ccb19a42c28664a48b11ac231809d01b1490e2ea85f8a4830c7c18a823aa47f025405e523d8d861bba91dc5c70ddd48e609480f905e60d0a91bc399064148d60798138a46721e43fb920a836f0694018825b036d48c60798116a45f187c333522d812a0362915c09501811c7e396872b0ed11c6e38d858f0e3d48a60d581f98bda07e2913c3b30a5a0f52912c305112322443e7c8770f9d488e2f487510e3148861d9858707a9487e1d985cb07a9487638c8717063e12fa90dc095017d48660b68167017d485e3fc886790f6219a90ac1ad0492009a909c7510d25484617d81d8a41f00642d0520d8bc2482e1d683d8a4130eb403083daa40f1ee4434c85f10d148160d585eb0b41480e2a48464a40308ac2f5806703e9475e03191d6a3ff17dc8fec1d723f71fa44244815905e2052408d1e7102147e620283eb19d547de6e582cd1ac147d624d8883103721dc40d51f38d22036423251f1876610348f7c04107a521fe2f1860e8efb21fc3be88330ac147b61b983a6a3d70eac1e04ef5806200e477a51e9875a0f5a8f3c8790fed2ad617d8ab4a3cb06940db51e380ca021239ac7250e69477639791dca3c30eac2d483f70781477e3a985150d8a1bb28eec6c50a29476e16685ab006a06e28ecc5a907f617e28ebc247013603628eac0f3022503162ac83a30eb1030e061800d0189474e39685510e261d5a8e8c161071e047c0c344eb86fa18e439c4445907220ec3f34441888213ac22251cf896647363bf87ac8e8b14cc3a241198e561d0c3a286c30b82168208ac115001e04628e5c1a9007e17241738231039d0236046800b01154726032808a8eeb012c1e7477380121dd43b951c78ac61d3c8e2c88b10611e6643b8798a3870e843ad51c18b7a0f328dfc1ab062208b40fb51bd8d3e17442fd51bb8b5606da8dcc31f233946de04d827d01b1208e0cf8531033100160028001104546d6162836ca3670af419151af831646bc06c51b18096045a8d7c01d027146b643c884882ff059c0bf5127a24e28e40558a1ea35703cc09e475b8e5a1d6a8d4c3b30352013401351a78b8611341ea486b848e099242cc87910b11de63bc886a9a8b351c6a28514a34b1ed442551a38b9601341e851a1905e1fca8cfc18b026e007406c47b590f61ed28cec6c30e39466e07a836ca33303cc3dec04905d6045a3bdc77b0f7902860b680a0904716a42fc916707851ea641187a8a32f14b48cac42508a9464e0df8026a307460c3d451918cd60a428c7c72d03f217ac2f6875aa31b17b40fb518b835607e28c4c0f9026d461e0798136a30b035c1485183911a20c28c0c0d722ff091c148517da2d6158a8bdc72d0aaa1a443ac485790e2215a8bcc6c30dd945de2968454a2eb14bc8b9c72b0e8945c643d87eea2df215c43887f0903b223440e516d8f3e20ca8b5d12f1065208e446887c904320ec411477f8efe20828b4c7f3105e1eea8b3c7ef10f6212a8b2c61f0cc1458e3e4887711054586123828ca2bf1794306515d848e196c0e082668c2b160c38c46138c26160c30a515b8f06221a431c5e90e311e063c08862a2870dec8a1515986c60a528abc1ad035e0db28aac24704d1454e2148514a2a31cac32e8746a26f1c9489b5139870a44e28a7d13b074d45363f1879f91021e7a8a5c1bd04c91f1e44087c6a2930ed41db8514a28f1204259514585b644fa8a1c52b0c6a1ce28a0c2bd227f091c1b6513d82be14ac0ba513ba25e1f8a89cc2b9060944de2958736a26b171c1e9483f8f661fa643c87be8f0b1e143f447718ee220fc2c0513387421d9a898c1c3047d44be440887ea25b1f84895c88d0f5144a644987af90761eba445c88d11151e962c0884910f220fa3c1c7830f49449e05380a9167d159e0b0853f0712061a2b2c56709ce1592892c42b08c5) (ReplayFast.packedGroup 6 0x11267d3929b0892105a820d03501163a341f9844f044217c45678417028e3f74036814d1f4e012c8ea9235032e137a227c08b0be2090c2278fdd047a3a34430c31100da36446c780e11ec2062c8cf9189236e0a0c1b6444f9d1a05047d3808b0be208f494d8417253a112602583b3035636446c780e101ce3d84785806b012a4994013844f089203dc9534841a2ce490a35fc6912385131635285f6877f14f48e3408b877e014481a83ad20824aec746806500ce018c7ee901b1ec2069c2f0808b0bc61794822904904f612b417f93068117022c82092bb1d1a131411b9035252240b41f1924f207d131681a83bf25763a34033901b0bc201947ee8051075a4104811820504fa1f143ef87fd0d7e40fc26285e524f91afe1df806502963f72262c3bf25763a340328fdd20464104262902d255e4be230bc16f033113161df92bb1d1a019c80d80651fba408c81a85e100a20eb4102827d0f8a1f7c3fe927d077e014481a92bb1d1a01947ee80672036081413e87c50fbe21843fe80631ec209cc2f090410c2e16e482186bf208a13142c383ad251a1c5a35fc6190d3619d230bc3bf25763a34028903500ca3f74033901b040a09f43e287df10c21f0443d884100c63d8413985e1034e006400d83ad01160f7c820860d0c2e1afc36190470b66160482586b10d664bda30bc6950b42185c33a92aaa5770efc005801b206a022c1ef904107ce4aec816485590f62152983d30703b511ae212851488cf119c282846aa60716cc24c86e490e30104044485d90e221721dfd035077e4c0a983c7c50fbe1ff41ee530587be0212981c08b07be40fc1f1902d07e21f547465301807a0222970c7c50fbe2182968c18b02714a3625183dca4fb412425683dc8fab010404243bf81160f7c94d4345911a1f541ac408b8116410481a928d24fa019c80d80631ec209cc02880651fba17840d38237075a002c00a92d1207e129c1ed87f90ff621ec41787ef0f86076c17b82ff068a41242f29291205a05147d382e9208e49d424885b300660efc785842f25c14b46033901b00c63d8413980510bc2069c11b841125a2076c97dc2f7068d4b6e8f8902ca4fb022c746927d00d24b6a97bd0450c32410a93ecfdd1d1a05047d3800b002e039c93e52f58a9215ca978c6c30e2d4b6e0708f60a51b4b6c94652ed83f6023296dc0631ec201947ee90230016005c0a18fa701ba49f693e8f0aa51b4a347465289894e4a22946d023251a01a47b0814d1f4e036c9518f0aa57316e430f86ad0cc54a261d6820b0bc24bb413ec2f92569022e13e8e8d208240d4045823701064ae48df928920354ae613e8e8d2082022c11b8083007a3e9c927903f028a3f72045d03520464bc4811808b1fba0eb40fd822f2036069c03085e12512021420892f525b60f6c3fd882f0f864ad40eb82f725714b6e251901b00c203cc96d813ca5eb408c97b903ea513178403081a7001a003c01d8f0b01ba3d840c580d9026e483413782f725121fea045d2fb25ea022a97dc05f075a07ec117901b0bc20be495a87c50fbe1ff41ed84a7207e104497d8084a5ff00f404252fd892231fa97dc03d25f3050c7d352e980c24ba297bc1511f4d49a6030926924214bd6208814b207d4bce1d983d2a5e30234208903f02a23e9c977c03d01054bb696e83daa5a3178403083ad25a21f12944d28903b54bae285850509794b6601d8082a59b00ec04252aba5564112948c40f259909f613e9040a4e30be40ec519d88a20f521e0c3b3008e467213ed03501c2039c7b08f0b25da4bac0738f0b01c23d8403c83c11b22363c948902325b24124938901b0356179c13e52d98b464b62975c0e71e1603847b092eb25db40fc0a781491f4e3f740bc818b03314bae0738f0b01c23d8403c83c10b464a44811822d203649c482492d9a5b240b42d990470d864b2c7d381411fba062c25d831502754ba695092e7a5ba4842972c42508d148460d39210a5c7186431e52e182f202fa1e0c07907814b1e0bc8198878340d496383c120354b7e1d682ff24c24ad496ed2890ff50f061e0927120914b6e17b9269256949c60d385dd00ae03847b092710ff620bc3e192b503ae0bdc17f826f233e3f72963c0e101ce3d8478585e7035636446c79291204608b413ec1f503ee0e6413e92b1861a0db2938c5dd24150f061e09034a33b11441e843c1a4e2406c1e0919ca4e317940d592c701c23d8493881471fba0c7c25d92a9831604ea8ced03f01c2039c7b0919d1e154a9e2a785148783039c1e08f0b20464a460a3814d1fba4a8c7d3519d8bc201540d3919d04de075c934d2a90f894676916818b254d0f060738f0b01c23d842f08055034e179495892d9205a4b6c1e081d704de49a21e0c0e71e160eb43e087c510f61f7c3f787fd07820f0c1ed842f094649948ce9290a4d30eb402a919f1fba48340a087f91f4e21ec02187ef24d14b6e1d6805505ee0c5495a8fdd0f8221ec3f792690282010c7d352d9876616f4205804707a54a369469022a4cb010c07092651ec14b5e0bc8043017d49ce93987c4a5ab015c95052d38d8e0db218ec319063a0db2968c7df0ffa0f6c25184e0a59f21ec42085808fe706ac0fb47798ef21fca436c87910d94b362de8610a5970ba437952af8b7a4aba95cd18703164ae2964c1a700aa48462ef9210a58f)) (q (ReplayFast.packedGroup 6 0x108e40184228f23201421143818fba0e021acc7db06b11e3e3ec83588f1b1f5c1ac40f18f1a03c23c4c79101e11e1e3c780f081271e1c04947778f12024a004c7770011411603292d8a087018495a503f87e24b520dbc5b1036d40d63969248a05b01849064ef5806a3bd23a2c72b0e89408e10c91da8eeb0ecc3ba501b8766469a7eec3b3238103fe0b580fe8d9f1cbc3674251835a09423aac72d0ea91d5e39687568eb31cb43ac41f5835607d20f9c1ab03e507460d481d0839f06a40e741cb8352072a0e6c1a9039907c60d581f0879f0ecc1e743d587660f52314c7310c511d0e39587428e831cac3a0473f8e561cfa164c1af059112261db8488839306a40e4419582d206523a3c72b0e8d3d861bf913687a30ecc1e843cd87660f32785c06d23191afe2aa86be9b1f01b48df44b9873a474a062c72d018911361d991a2889314cc8a843d780b601847ac41d986c60d74191408ba06a0764030901b1fba0f5c0fd808b043e408c188834687af3c2c1ef9035075a022c2ea844909460f5c3fd882f109e153c0ec8061203606ac02d8f611b1e48042fd84b9237a168c2d385a90d2a410c8229047205a412c39d85eb08be187c1d9865f0b4211348ee4449a06a076402d8f6108923f74032903f031647fc041503fa06a0764030901b00b63d842248fdd00ca062c8d781dd02753c2e8ef84a3206a11247ee80650116476481f92db1e1648062ea83ad250a0f5a8ecc4a3089240d404585d5075a0fbc1eb87fb105e213c92191d90b4640b48f7c3b323dd477e2248fdd23be47228ffc00f0271477e7ee903503b2018480d844900ca49640ee84491fba40d40ec805b1ec201948d751c38d821b928d6c3fb25894676171836ca09313f423450418d061ada7eec1d91fba017c81a4fa78d2e17ca6c8c6830d7521e601b926e8fef08248ff47bf845602321ecc61f0cbd0f4e0c0819e83ef175498991ad24850766045903507a640fc1f781f70baa36446c7820923fa41141ec8fa7258a40b40ec8879109217e42fd84b92386412c2d186952086411c39d861f0cbe1d9c226844723bd07661e9903f03ee022c10481d91fba40d41f781a70baa0eb495543d9889207dc045820903b23f7403290350baa0f4c81f83ef23fa411401e80f3262621e442485f90bf612e48ec91c32096168c34a9043205a411c39d861f076619848ce920083b3022c81a83d3207e0fbc0fb81450296076496f8fa72046169c2d49049208e410481643c18b860f021e9c1f701160824224903507b20f94816804107660f7c96d85d5075a138425183d30b86410c35285f5109221e43fb83dc87b34b6c0fb808b206a17541d6820907b107660d385d5075a490c42488790f7e1fdc94a81d8a2830e648a041f7811640d4224901b00ce07dc1ef8f0b87ca1f5481641f78892406c03381f71f4e00f4785822b01053c2e2248fa700ce40d48118f0b207e052c7ee80f326221fec417884f01e6112401e808b0baa087c8ec91c3248617ec25c902d208e168c34a90430766412c93c92a3240348541324f0ba5b6408c045930b206921ee079930e8fdf0b2c08b41f78892406c033808b206a1754943822b25ce1fe43fd887b105e1fbc42781f7207e4b64785802f24de40b413fc041010507de80d808b25b617cc224822b00ce06ac0458d911b1e1a7c82292010bd609fc14292b103ed4b9e22487df209208ac033808b206a17541d683db24c2128c7ee831125cd4a1e8118151207e4b6c045821f250e022c81a85d5075a490c42488790fee0f6c25184de8fbf019c11591b68f8b1f7c3e244c5843e1312938c20d24e14c561cf819ea627069c1d687bf0fee076496083daa6231124033808b07de17541d683db2542128c824930f863e04f2986c03d23c54c2e2ea83ad043e0f6296dc4490116168c2d492daa3fb08240d391bd04ea47f2984c42508b14c1e2a786f0a5f3018c04252918bd24a428ffc1a704ea1a7c8ff51fba3f617da97bc041081a0ca2939c5d524e54aae3df87f703b2075c1ed82f704e6128c95552e788924b2e09e800f01054b1601b91d922ce49ba8c6c1ab063e463295ed27f0bed4aee28584c6a567155c956c42508c546de0d591b6a5574ab409d52a589364a76419881991022062937c3ab0b5249ba93dc3ad24f54a6e2ab819c87870eac1e15297834e0762938c1a70bae49c28cec04723390f661ec9242a5231d4438b41f980da06ac18f81f8a33b0ecc04585d5248612e42d1919d208549962e092bc9d1b175490544499d1a112493284a3206a022c2038221075a175402b83db0ff620bc0a98149029e213c8118fdd1f4e03cc8e1904705d2039c7858043251b05e4088527d819e009a932c08b1d1a112426485f10836499493e823d011608842038acb099a2b2293ed29702923f740368311235549ee25383daa4cb3a349528448a3ab069c93d48618b52174434f85f68893112481f444fa5662062224ce8d206a015c04583f30baa0eb422782210892406c4309023253a128c1ed87fb105e1f0c97d92b4a38f175494043d9909221e43fb83d8a0831b0c2e392ca90c3112480d8e8d206a015c04583f30baa0eb411081471fba4a7425d84a320924b9c1ed44499d1a4104811844910c23f72224c08b1d1a4a742f881410891470e2d39242a36f17b496250419d1a022c2f89041029a) (ReplayFast.packedGroup 6 0x488292bc2311ec9478601f826ca3bf16dc8f29169078546e693f83daa31b03ac88051398bc243b281bc5e70b7e1fcc0fa81cf22820732818c5cb039d3db611b90ac9ed7172c0e64f698faa49c4032900c9ecf1ed40dc4f65829642b27b1c03f010509fe031827e9ebf00e42d585f7109645c43da91eb23ca10bc129925e9ebb00e43f781b89eb7175c97347cd8bae083c0eb445d8f9a0c1222bc45709fa11727a7c5e100c209d489b4f498caa1ada420c5a91082467a772d195084a13e42314d35850e34ce2f5918a89c70a1c81b4433a062467a218c4870d9603fa0edd1df1ebe477c0ed8067011610c4041803b24ad10c68ef81db09c60f7c04581fb045e08ac7b285d50d5215d442491e708623d8c25584331e9d12ae02f927a88673d8c1ef8f5b231910c627191df03b6022c233822f1eca10347ae83df045607ec35485751092479c425917108623d3c02f932e886317ac0758ee50baa0f7c89c8473086610d4218920b000a4a8c7a484991ed246e47b591e909023da47b38d331a6a12ac3ec887d1eda1cd42b8873b199144e68f0803725463d227adcf5b107644e22fdc2610c4617ea998c5610fae20ca997c5d52416479c42486a90be615d42d4821f20414cb622883d4a6571aa42ba5329857a0bb2993c17905e94c96447874ea647093c2d053218a06142c234531f8a12144c232531d84ee19d297dc5d50b524a0a7acc58d0cbd1ff62ab81948f8b189c2fdc09704a10f5e3f591670be5076e27183df0116477c7ac8f5f0bc2076c7b18411081a3d947ae82090d524b6c8dd41dba3be17ec04580eb1dca41147a78f5909c63d7c2f083d707be129c1ed87fd0f8a4c747ad8ae505364bec0ed531d840a09f298dc55b033d4c662f185b90d5a183a98bc5b90c1d4c4e21a91e0a6231094229530f873a0db2985c06501054bc6297873ea527223497a503382de06822fdc4e307be07ec03f85fb082208dc0459033011603947ad8f631ebe4a4c0a58f4ea5274a4c7b1813d01e644e60a88f488bf7138c2fd83df03f63d9480e9139207117ee27185fb01154b9e2d486a90bee21243f491be8bf707ec1ef85fb1eb23d7c92cc6a925b615d22fdc5fb20321aa402d85d524b117ee8df86a90fd217ea96fc17902294af6905869d25794a463619290a5b7212496ad1e720594b163648488a55714b422944e38116138c8ef8067259a495e0758ee4a35f169c2fc519f8066467a271d1df25563d7c7ac84e31e9e46bc04681fb046e495a95ac5b307854aae8ef8f59235e3d94955808aa5634a5c96e83daa5571aa47af82090bae40b407591e71dca21248dd85f71eba16941e08f66a52b04941ed5257a4ae3d6a949c2f7234d49e62ab839b032947f613981d6a35f023427191df1e9e022c93c91af23fa4abc7a4823702863d6a944c0410b7a0f42943c68308cd4a1611d808ca4f3022c8ef8f6307d23d7a937c5e50c21498609083dca4b3482c93f8574a4af0be48d35249813202fa91cc2bf01fd4886358860ca43f019c043521d8bca4bc2906c2c301fd412e82590250412405a2fec0330baa467c94983da8bf721242bac5fd0aea17ea8ffc5c32611476e16380fea3b315640ca4d8d885202826c5cd8b1b1a1452817c3630655138e04691db045e478c0fd8065001e04f417b84e30076022c81791a7206703947ac502fa3b23d7a271d1e30082022c81784e3011640f41f09032a3fb3d7c1f08f5ca3b702348f1803b008200a404581fb2056477c7b28f5f1dca3d742ea919f22e2212c8ed51df81ca022a8edc6a92375476606f8f08a063459c8dd502ba06240e41fb902aa3a746ec2d48037109645c41e151c1885a11a28dfc05904e6175c0eb51bb8b5217da8d7cf6507d63d7a8d3d02d23474b7482144e38ae2138a8cfc43723c140c61f583e1206144e602d9138a26f44dc816518f8b860f428c6c5d50d5217ec42491e7241647a402d8f63094a3daa8a8c5030a1611928a1c5bd25e544e681685e104e644de3fe87c503ad412e10f8205203940de2f581f4a05f412c81b83e1205d412e1fa83e92055223627c888ca08f1524378488d89fa1192440c0f3247121ee2f6921c90f301a492c48778bae495a3fbc5d70fed13162d284c490e7175c8fe486580c24a2242fc00f24412146026921e908f01a48cf484580d246ba421c1ab231d20ee036887a9073018496f482f875a498213ec06104f920b60d291ba89d71c94275417582be05d20c1c161030506260b08188836b06940da41bb834a06ea0d9c1a5036506e60d281b882ef057c0bb417182be05c20b9c15f02e50f161d583c490570cbc89c418782c2061a0c2c1610309076e0d381da87b70eb41ed41d7834e075a0eac1a703a91d2e393874a8e9b1c9c3a648298e4a450a39bc7250e6d0f761d683dc8e731c9439c474f8e4e1d3a3f5c3fb10f11f4e3f587d28f631fac3d847a78fd61e9a3bbc83b0eed209e41d8838901b20ec406479b90761e6a3c8c82f0f21002641780088ff720bc3fd480b90ca202a3c5c8650f151e2643b87888f9321dc3e447d791021f5a3c6c8810f191e1e44087869013220440447d9911a1f62078c88d01e1024e44680928f9722343e5438190be0e02402c85f10e51876428861c8b03211c2c04803908a16023eec8430b0113de41684f68fb720ac27b47d9904e13da3ebc82909ed))) (q (q (ReplayFast.packedGroup 6 0x10b4050521f8b82487c331538b8a4e1ce29c4c0c723214e1e2e485c50e8d4e1629384eaa70719ac3a753819036127a9bfc66922214df6385871126f7193c32185a0a6f30e2c3a6537786f21b7439b4821904212ca9bac1bd057e0bb29b1c52f0a961d7c1ce91730eae1d643239362a6e706f417653718cda1d3a9b7c1bd0471428633490a0a6db44ec39b536b8b864bca9b4c1e306414d9e2978742912322443a642d986f20b6439b53658f9e1eb29afc52f26bd4d8e2f48118a6c3222c3a7535f8ec64d629aec2650b8a073a9adc1bd05dd4d663299172a6af221c413855ca6ab0ba43345353872e1d349a8d12903114d3e2f48716a69b4774379534b8c5609a29a4c7051979458e081817485b3458c16c534786c6099a9a2cc8709ae32b29a1c7050e994d0621f880b0f4520864108892a67f2034443533d910a202c221533b84ca4cce125865ea60b01240e44fe183ba0a2a0e5c5bf039539e67f0930500c2017c73c53059fc23a5402e8e7c9fc3014c02a80571fc138f62db8e3ca5bf00e47b4916924e94b062f081d6a57b03d41644d3580d634d295ac6a90bed4ac624c92b4a4b3128c17b92b089c701ac271521f8b2a1bca0d9c2cd03653d762db8f5ca3ab1b1c164518d80da0c443f951398092172417581cea243011c1e751158b5638f2880c25106d9189e313825081ef03dc24445858b2a161437950ed8b9601349794edd8ba24af23f7c7ef1dba03b488050d3809649aa81bc229206d42b62ed91d4a0e305e491f505385ca073a7b4c2cf1ed13e662db91ea9ed316d40dc4f65884e18a27a2c26f01b121e6023914290831fec90547ef9eca21047a287ef03f6104488a820920e2019c96c4841a5da1fbe8768f4500763d943f790ad108217542f0911520e2104411b921e90833d943f790ad1082493c88a48419ed22104033806320e23e648df87e91092414a420cf45007602147b48f6507be103488090d3201a210443c8848a0a74404806c6a907d617da7a2d18d1e893f4e02c883f23f938fe8f591670bed21e696a907090830fdc35484331e8a00ec8dd884923ce019c92c920a8fdf2104838913910f21fba71ec03104aa479243ccf6510f2414c2da85b71c7d21e671e9115108241c4102832d1eca08d4999900d064e0be455c47ef9c7a44544209071040a0cb43f7900d064e0be493d87c10f6a21e48298235157121e671e9115108241c41028f6510f2434c93692af22423f4c16892c090f32104838820500724ce40dc91e51fa60b2c12a92df1e891fbe71e9115108241c41028f6521da018443c8f9923fa1f043da930521a64ccc829933900723f4c0dc803d01e61fba99cc037059a06e2999c411007e08d419453059c7a44544209071040a3d9493692af25ee44847e9823505a2414c960c035037121e671e91151eca43b4208884120e208140308065010a00a401f803b20a63d1412a91e50f661fa48f3904305ee21e4941c4a307b949ee02e82f9252d38f671e90ec9ed33d942d485a71c7f434c93691209c7b38f41f591009c7b3d9471e90d324da44842d3840d108241c403085d7040a17e442487e91ed138f6420907100c2175c10285a907ca4a0a420cf6500ce38f488a821f1c7e0f7c20690ed2202434c2ea86a910823d1401d92fb24b3016c7cc8f5f0106089c8294e3fa4b2089c8298e3f059a3f4c938c06725fd38fe71e9115043e38fc0338084a4b349c403393011fa6496416882cd2242414c01f925d8b92073a92cc0671c7a445410f80891c7f010401f90d32582414a71ed27100ce3d9471f8e3d082208bc92c85e72602414c92e8fd3042244841698ab0a4e33d9493d9271222a104411785e724b949c67b2927b24da434c1658067043e4b049389052a58316a497390eca4f70b2c033832d224249ec82982f5042216d4977822f222a4b0497f52e780720f940dc91a524854b067b283df081a43b4869924300723d9e7b3884aa4f7019c938c03f044e020a92cc235007e019c81b52578b7e07328efc7b5109617da886c0390b6e4cd41668f6d8fea1dec0dc4f65a21a3d94876927124f6414c7b68029008200f401d90d31fa63d141f1849304aa477a7b6cf6500ca4c148868f6521da49ec92b911520a601947b685b724b13db692b911520a649c4032933325ce4b0486980f300723f4c99a87f50ef606e41668f6d01054cce92b911520a60b2c999533780c217848ea533589260f0a999d27100ca020c042822f081e41c4869803903724cbe96a87b2a58349c4032932f0f821fe4041822f20e201842f0904325820f6a997c06522e24cbc92cd25921a54cbe01c83c30926045c7e952e780ca49662078084a4af414c93885d507de16ac92b9259215a17e442588490f6a479c8118fd301e61fbc0dc80012415495e0148041007a00ec8698fd31e8a124c12a9256a4b34c2c115925920e149ee8768f65221a49ec88a803f261649641139070a4b30fbc9389259220149ee01f8f65046a4c2a938c1fb24e2414c01f930aa4e308540fe8211222a41c46c790aca4af08541fd91de9ecb3d947cc80e522013d968c68f450076018c041900d221a07ec92b905324e20f7c7b29071045e44542d590ed00be129c2ea83db24fe490a7b2c3df21da495c82981fb0bc23d9496a8237109244542d585f70d524402938d18d1e8a018c96652218bc6) (ReplayFast.packedGroup 6 0x4fd62b091c50e994fce26591469fc30e647f053f18ab20e8c3ab53ef8cfe03129f6c36327d706f41335347a68e0bba9f4c52b02ed4f9e0bb87a711121ce29f2c06b24514f8e025936aa7c319743a253df815205da9eec1bd04854f6e38f8e1e96ff2dfc14f82a3186d2dfe5c882b516fd47661d191d8a7b3011413181d0a75f170450e43098baa16a4921802d109621248b891e70786133466b430786120d4c18347cd80aa1f327aec7b51eb94d4e02583d49f4f16947d351ab80ca46aa99cc4ab25ba49ea996c121024a29b295fcaad053e2b128fdc5c1257d3b7616981b89bf3018476e4df3a2e244526eed1fb03ad374e6ee8df91be60fd46e94ddda65a37741f48dd6a65b0f8c1f08e0ca2d316dc8b4513780c244da8b4c03922d13db695882d31ed934362f38d0ca63f00e42db91e4a41f006c9075169a3d645a48f251378bc244da981c5b726714a062e18047265948ce4258574a2fb45c43da917d0785486694091aea2fb041c0dc51158b5247aa3a8c61f0ea21abc3494f45a2fa1ce2709c0451c2534de2dc8d369c6f1c4c19547798ef24c0a709c5c504c607326a1c06308c902b60568e129a4f00f40894cf5823a1dca289c83f23c9140668491e4815b33d40568d2706d2099c28981670a0205b406180bd008e114a67ac0ad1a4e144c0b5850102da01146a185130a12119403180ed19e9350e8d48453243102b605680e919e902b671b8d430146018c0564e37818e4c7a715c545031137962d2820f0bed36d6295837f0e7136c689683a69b53059c0b4819a90cb0fc44324d97807216dc71e916923d5355e3da884b0be934de359860e9a571a0c1464d238bce183a68bc2650cc9343e2a293529a1b08b43074d09907e075a682c5950ccd340e03087f699db085488a4cd780ae0f6a50ec61f240923fe2e985f891431634333484188161842056c0ad1a4e03ac70940ad86d209a40568841114223fc0758cec91ff228447f804101d6375a47fc5010a26010422d803d04b210ec47f80eb1aad24ee0b3892f82d2066247fc167143a041459d48a18a26140466b8041007e116c681889b167d210607380ed1a350d7e29f93ae815b0da4134851302d60d7c280816d108223fc0d481b12352343c013845b1a1202b412c8d051a56344c68b8d0d27b60a3434d82751a4624ec11a860b19ae0f9c49740ad8a02144c22d836902ce0d7c6938e3727c20a346d88275126602b44504d0986d209a447f816d02d606a401385010a2646a422d81671bca227c69b836904d21404289816d02d623fc8d4845b0352009c0d8884106be34141468d0891ff21041b4826902d60d7c0b688ff1a063794684828d0356009c1d9889b1a06059c44f8d378152349a684cd090a2614242364d039b2e4f6469348ff90820da4134851302d60d7c280816d08b60ecc01381ab051a342469b88ff1b2e340c6934d9784aa09646cb4d379a6e09dc1398db49a6f144c28485010a1e34dc13a8d449a1305b40b480d89a0734346818d0904e6095c47f484190824c7a687c16b02da38aa420c84106d209a468785130a0211647a281fb1b5234340fe82091a12495c6914da982d605b412c8de5113610e48d48da903fa022a7a2c16b02da3d1412c8de5113610e41d991a91b5237cc013808b0bc201842c581b707a21ecc1ef92329e8b05ac0b681691a361a9c9ee8d0904ae379444d83b3004e3d1448c53dd82d605b40b481a92352009c44d89bd1e8b1a0c06c4e2b839a06a42c480269bff0e241d34de582d605b4484890b004d226e44d8439086a344a44dcd1b0876375a420c36904d205ac0b68841004e349c0d48d9704aa059c44d8de5015224226f2c5130a021162420c36904d2343c69385130a020ecc22d8de51082365c12a890b086e384a420c589039a2104715823527bd21060fd8db11bfe01842f083b31bca0f9442080610bc205b40b487c3237e075c7a28d429a1f144c0b5850102da06ac01383b30b12116c9ee8d271a1e365c0e693e1844e4f7e0738cf49a1f059c12a8d0ea7bb140428983b308b64f7468251df842a477c41653dd8a02144c1d9845b04ae242c9ee8d13086a346a9eec3b3087610e46eb4d058b12059c68282591a1f242c054889e9a0b05ac0b38d09039a08941138d0f19ae05340898d04a7b734ac69385a506d209a40b5835f02da3434146827511fe095c68491a91a26345c03083e50fed23fe0b5816d120223fc01353d984ae34220c2c12103091906320864d0b414f5e1db84bea7ab14748a78738a7a7035c94353d1870a0c041d393cf8f9e1f92312c7310c4a14529e6c51f22c54f2e0958131004d4f2627284c2a78f093414853c587660ed422953c38c9618fc2d053c18dd21bac2d053bf8a7614f462d53bd8b1e160c37953bb8a3e4eaa9dcc42525e6114a9dbc51f275645b42b053b582fe434c22b52f38b8e434c97993b3816e05fa9d8c50b0a0a13029d7c189275b460c2b052bb8a9e4aec23653ab86f6029c0bb53a987461db29d3d0c11d9a0f9c86d53a587c20fe474f53a383ba0a3a9d0c481099a127a9abc53722e50a4e348828f85260d7414744eb8a364d5c275539f8ca2114a9cec1dd064d4e6e8ee8488a7331d849c9c68127254e5e0ee81d905194e563c284f6a7270e843ac53918bda07ca9c0c48501fd220e9c08882a71f0e5c2a2874ea71b)) (q (ReplayFast.packedGroup 6 0x4da23a5c6f90cd61d2aa6ec7cb0f29535ea6b82b5198d536e92a930aa9b3091c8c2541b8c9e506aa6bd4cd048e53560cf9185873e4612a69c0b504c9451e2669146a9a3047c18254cf86c60bb2a66c29f1759532e26b8ca8a993018c3fe54b18a9e0e7438994b0a98f0e74a4654c58a8a4742a61c52708721ce2a60c0bb0a6a4c22a5fd151097d52f61cc8247037a0cfc0ee826722c21ab411d54bb870a0ccc1d354b9a40e1b92a5bc559074607e2a5ac36305e552ce389875aa96319fc3ad51858d064612a57c0db1d5952b632a826ca9571d1c9e0824f28c552a6a2684be8e7b1cf48a493c0a94f452408c537d8d7e4df42f6828ca94b070c176468d87421a3414685ed287934d61d0855922921684065868d052907e60fc8d352879523633f948ca9471d748bd47458ca21d12684c37327bd017602e8d08a9431554a4fc67f08c550c6a188894a93b1a04a39549ba81652668948186a92f155c341949688b713ec285845aa92f035c9725495835e5162a03c38b280d4e269c793891c55524e21d9076a3031a448c054918a9e4b92a29c54528a5501e43e8889280e50c2a47c063010d50d605d9434a91b15543ac484381a6210aa45c1bd0c561b449a354898a561ce2a43d12f0e7149f606a927ca27f05ac15f913ea8ff14ac1bf947f02e9032e06880caa90b41b480382f92135520e15f810d05e210c437653b3821e4ecaa40c23b00ce090aa16c0c9072650b23e9c7d3111151fe8ad8f608ef31b043bc547d8dda0bbaa3dc64f038e09aaa3cc4cd195151de37682f0a2df45bc31e5475821a043c01354738aaa4ab2a38c49923a551be24485149087033401341f983f2210c03591d89a6b34d4421806d03292eae15a829f175551b61b18369264551ae1b182ee8197032c0135469876a11b23bcc7792561519e1998b1ea3030e848c05463885618a2a2cc2bf004d290e16085a082fb2fcc6658a4302fa5164a319465964e0a645c25463833e1a04a30c0d708cd517e1538ac0a8b3332c5f98a4302fa510aa1ac53502fd056e3cc815a8e231c44a1a545783be0344147544d8a16118a9bec28d26fa0a42991d15726460db2181c2b706c60c0c0e9829496030a7c1548b00a8870aa45a9537d80d61fca54fc2af05522a7a0bed44d2886067ca2f86b30cfe15544c0898507461d6c0be937d068e06f40d08467019a034c914945882fb155433f83a30eb61cb40be9456a8bf19fc8bd86bb170a182ca2ec29b1581510ea268981130a19fc35b86050c1617fc0cf85550e5a05a41d19442a8b706f411e544da89a067c33f855528961cb41d193ef0eb61acc233893b22ae033406980d715520cfc0de92290342516611e8081004e451615f810d24ca0bca0bec93b22ae193c321914522c203448db9401034205f48a45457874245faa2ac2c106d9514e0648188a8a3161c2c1871ca843508417947b790ae1edaa26c67f0d6e181430585ff0aaa512ca26819ea89f0db48ab824b0b4151362aa872d02d20e8c8ab9443a8861d6c12585a10e160d1aa25c3b508c551266d891d0a88f452490a4c25803a04f2554c2af053e2aa2521ca430ede3092a1fc6c90b41309662e917b05462e12573c06323b107c603381f0948750fc5a8862b06ea0cb4396829f056a2b9c5d5833f074230948a2838501460e9c3f1879f225e4fa439c852714854516123893b228a099264cc0bb0341290e64c80bb148550fea1f8b50a88b026c1284b51856a0aa45a8544384ce510616d836ca87f0a7c15a8ae7175606f433e543d8ab20e8c3ad543b8dca21a4401543982f20bcaa1bc68d0b412b9e15782b515cd50d638585a09ecb092c7b25433870a453aa18c785074d50be30586b6a85b150c0c4542b817609a2a14c0bb22a9509e1cd836ca84b06f49f682f2a71718cc9c55423849a3f829d5c52b275550861b1826aa83f0b7c135541d8cee19ec2d0541b838e19f612382668cf319e433e85a0a76b14d49da541987c2471a1dfc727077d0c261f28308a673178499c4df987d637e27b6c5b51ed937962eb8de4a7ab0dd49ea52e78b6e4b9a806c5d5201910ce1fb84329eb70fdc7ad45fd87d617f297dc3e525f54bce2e392f2a6e30e549b851ff884a47fa9f9c53b27e53e9e2e88fa6a66b169c47f4edd8b6a3b720c2c543030921062de8840a2c70ddc8b141b3806a06ca968c06925a147f601b93348f1301648fe472982c61e22078c16301e11876394861c8f0f058c3c3477782ca1dda049c16501251e461d7879088470ebc211540b8a8a502a9a1c3912685505e2a492e4a82b15249fd53e986fe4fa2a09c52d26113e6601c8f988ea317a43a852c180c24b029bbc52326ed4ac601b92b0a823019491a51bf841246fa417c05f105d50162ab9404a7b317149ec53538b8e4d4a7b5c04d1ed54a2629b87428caf103c94446458e56059c3a386570c8a145424185a0a81f0e5c895888b0a8a502c0c386f902361302a06c44d07820992a05c3970e995026291810506fe05d291bc1dd246d4d0e2a09342a5e70f3429a92f2a80f1514895888b030e0bf43a653df8a524f7aa02c39f01ae0652a01c53d0ac147fe8ff8454a80350042d0872f058244faa00c1e10cfa45829ffc76f22f5348629d851f0ac1347e6908d1f0a294ff60999278a7f714b42b951cfa39e061a9fcc5430242061a9fbc4cf0ac9) (q (ReplayFast.packedGroup 6 0x1f2636193bd0e311e3e3e4878e85031a44146409b8502026a9cec1dd0d6907660ee81d9273a062c7f0522587221c149129342a93b091c8aa8267008a16fc0e742d783620b5aa33c52b22c504261bb8525021205d2a2bc385074d4e261cb9388a88718ac1335437aa3e456c9c54627873e189a818c04d206149763d087c905a9332e2dd86ee96a3003c00b8082922b09a4133804524b91b9e022804305d91b8e6138ccb0e0a32e22bbc6e70aee1b8a343cf171d42036c7bc417da9ae05f45a8424d95ce08fa0f6c687286d064e99f94e7018105f6ab781ed0342059c0be872b299a067c1cf91570a6e535ca3395570e8e192c31f86af28ae064c126817f021e043448a859b288509360b381790499064e1cf816706c60afc14895770026064a126c36d05e609340e180c0a8cf05f4a66956f0342059c395819f0a6e1ba4375944283db535ca66817d0342067cab781ed02ce1cac1cf915725124d5c29b86e90dd6519aa39c5ab0371519e06b855722921a24aa5945f0cc507b694486eb0dd24d5c3a2957d02ce1cac1cf91570a6e4f0c33c81e10c0207b4147817f24be48ac0e1823ca887155c8a49442a8bf18842365443873e461435a81e128d950e601e82388327064c8a480caa67f005400580c0a5cb008400980bca56f15141cb81869c570e5c7154c3f8bfe105a61ad4cb19091106220933f27092c9e348947295d30e9c89694c49303154c488c0d70de11f4e2ac80d70d224b92183c24d01623632127c54f297d05f6a6b891102fa0cfc574417da9ae4adc127891105961f4c3b4874902fa0c1c61a47d3833e093ca6680ed01c2035c7c84307a9ae510a127d4d7256e067c488824f0ed21dbc19694cd0d0250f437c94d7293a501435a811b03a6510c5938c07187e0c1c3e993848d6b035c4c0424f92220d1c0cf81a1299a535c5a880d7292e4614341828f06c6093c115822d044a39ac35a80dd0cce397c2e09438968304349c04ac1a8be2c9a4c2c66b018e0a3a4c0c683051d24460d089111681245601380cb049a53fa488c2bd299a535c4c082a9153e067c48a8911246e5294a334981857a2c9c4c28981054e2b0491b94a5033e519e9b4818b0252508c0134b4196823176a6b8b5196a22c9c1568c5ca6db17043304b4196820d8ca6a94cca62b17b438e4b41a9ae2d0495bcb55055231825a0d4cd0d064c540d08167299a535c5a0819f26da166c2c48591256e24525a0d4d70da22d041548c5ea78f50c43a7536d85de06a4178810d021e533406593c7051e546401352b7a6da4adc2d082a913014db6154898483db4d9408781ec96832c9ca338b1f16820e141ba852326da0e9aabec985055224520f6c10d01964f1c14781ed004d4c5698a94ccaaf709349c65365835a06ac1464301a6ca0c029a8d38f072e15149a855798b3a162c376557782ce515414681e10b414ade39892b68d131a2434785a0aaeb55241475573825e04a4013462781ae5014313806d051551563979454aae3010c02282f4aadf535c574cb53054e2ba2313c291051617ac3f9409b8136189a5c2c53702ce4d5c5c2861f01894ece29a93b2aadb1564956556b8c161aeaab4d2ef25b205faab3c6c30c2a1bb2ab2c4850a29529608794a4a8cf519c59355638f5a1e640ac5561a3ba1bb2aafc6d102024e82aaec2ed0b920bc2aadc39b064555162ab846708c60644aa25541884a11a433b9540a6d30e6c9b45465857a509a580cb0128c9473e2a184cd239d05563d6879902a9556611d824300ce462a406c80d0885555e29986510e8d555644987af27f1554e0348136aaa3018c041554fa612114caa6c047247d44ee89d8f60aa97155c97255498bda1c62aa3c78311255516288809d08564402aa1ce931d0e086474c554188d219ec2d086410b8e114aa40c0af2902009aa9fc559229154162f19504a99b533462f514da29a0e9aa9bc5252a6d54f6916800b243554ee24284c6aa7314941b99537820a05d2a9ac06300ce0a2aa99c557229154c61b182e104cd54be13682eb02fd2e1639593f1018a15642f494a695532aa45c2552d85d6098c0bf552b8bd2131aa64d30b2992020aa88c0792a2154a608d9404aa4f0714a6954e9838a53a2a92c013004a044a3a0c6eb0cb21d02a4dc6f90236526aa91c0a902e5548605780a0aa3f0dfc9ef551d8cd64e3a0adc15b0f5944f61bf913caa37195435c5463a6f6518c2d051cf8902473aa6bd4d718bd52661cb854529324e3aa8cc06d2809545e1f28ebaa2530e5c89455159d36082476d5513857a0c82573c06515cd544674d81fd1d214f9e1bf852b27cd51760a28e76970b51745c2550f90861ff2a86cce3043e33caa85c4f9209154263588466aa0f019409b55058bca1d6aa81c54f08c554061b18264a953153ca5454ff86da144405054fd8bda01ac0fa54afa95e3c82a7cc06329f2020aa7dc5e50e3153e600680d8a9ef150c1cb9343024e5262a6fc39329bd53d616f836ca9e720649d054f1a0c23a6c10b901ea9df071408782eca9db429480481471db1538e05a94e2986b01ec61a54eb80ca04f2a74c03b04c944a6123828b22c2031c33591291c554d1e0e39346a597019496554e7801e04f2a72c1eb0519538e0bc80af28b20bb2914c2430476019c9144d3380ce34caa70c03d05e9537e3369453225344a49c75369825e) (ReplayFast.packedGroup 6 0x1acc8a18452a383156caef4a538ed214dc9cd800f021a5782448c51d0a32313a302c70518ad0c2e448830a8a13013452943699caa03ac75042e385c6181427c81f90ab61da432987470dd60da420b83d5084a530494d846286d3156c0fc87690ca613e43a386e90dd61c7c2ff9531238214241b48095262202fa1b4c26922aa0d741b4824b289e54ccad9450987660f5421284630a12513c1ae82670352518a8e0c4f90e8e1baca60952f07aa10540b386e90dd6156caa291c0abc7146c28c89b8a383137c0cf854f01a60644a2591c0aa8b0b7426f819f0a9e0644a25944e85c74dbc302855b05c6105c20d86b709be170ca81842507a90b8e359860503f213e42ad87690e8e0b8c0bf922b084a118c2ab819e85c7059c17194ab833e035caa24c3f8d6e194c3b446058ab607e430281a0971f00440098a43a7821d1a302c011002613e40b3810f02fe02d40238c3f082e1acc3028a4329561da2521c011002657542ab9545224a290a27cc4f9171d4fd629e93f4a8df14cc22942c1857e0b02682c5871a090b061b382c128dd5786915817e85e3525417882ef035251d2aefc19f01ae2be2aeec53508a54e6e0b387692bb614dc9cd8746abb7059c3b4871f0a6e1452aa1c1a92a85576615e839d064122862c188a0abaf133c26c8c80abab003400580d8ab9b170c35b4abd954e0a7c55e5493a926424aae2c34705e955c60de8666aa8706ac11c489ba1b243cc1f98eca815b226c05654e38b860f32a41d1dd05e151f61ad82f2a8d300f41795459865a0e9a9d6c53f275a061aa23c03f291d4c3e39682bd261d40760c580fe8447407411194470406086caa14223a03a088c1069542a88f3a241079016a03b4074a2381ff042e550aa23d05d04023a9280ed025203a082c74754218b8e1bb2529c04700965082528ca5114a531fe26a84d918fd07e60fc936f8ab606828e0c0af02ce455c8e0825d29c5499614c8b8295f3574457c525b8a3a146c62251c182ce46ae8ab945906d94516413856294bb03840728eca94a7294c14c8a5c95f32be414d829915312be657c82a715491b9e373957124b617042dd86b6968306a40d78b40a0931954a604b8f89fa118a5a0c59d0b1651f2528c2a9053e2942269cc4d09a630e2573c4d518990d7e1c9835e8e1711dc2398b8e8d93147428d8519192518a633f855500c6512c01341f98ab6067cae692650e1618a436481f90aaa19fc39681670746455ca3491d923564b2c5739049037a538a0fcc555074646040fc936f230252d2440c2f10d8651da364d5cd24ca1c2c3148555074619fca1e872d02ce455c3ae818b0d92512c5a046c9a8a2520cae288428c5315541d1918103f219fc1a38467037a1cb40b383a322ae19fca1e8555228a08f4a8286b30c52512c9f686c910860434361888101fd451639681670746455c33f943d0aaa08dca2586b7228a210a385d2652b9a1cb40b383a322ae19fca1e875d0aaa0af438591c106da034caea944728ed5756ae69181067e52d6a5a8b8905362b12a23c167021a05eca235265ab9a19fca1e810f038a02d4132836305e6499413655d3899e135465355cda7a657328e0c67f0aaa51a48e04b4190860afc5a046298e5a059c1d191570cfe1554a258843021a18a2ae6d5d12b9952d615792be8c531d7433f86070d661684376842b296a18a2ae8c29f2abb0aa458151c1a3b24704ab95477aaba51daae7c4cf18ad573633f94612b91572e14c8b88965b0a6459655c99712571e14c8b2aa35747049e54c25802a3092824c67f0aaa46ac824817eab8b166c2c8871ca9130dfc3cf912f27d2522405184ecab870484ab193f8ab7f059cadf55c18242056aadfc537294d1f3e1c787ceab7b426c79080e91d5956ceac695b30b4156ee2e486f4ab7317140e854d3ab6a554aa57c1bf29a50c6e1d181670e5a455c5c240f9863603e27c0d4af1f0156de01d921aab6b007400b80d8a87f4524a1f8514ab67483c01080d881f303e4912c6cb0591049e0939224ab6301b48c455af84063b32a29c39528a55666acc92eeab5b050c80755aba5de00f4acc41558722151408f8155030d56a606b819eab4f04cca0255a586ea1ce2ad1c047245556862418514ab3f4cfc966559d8aa6059ca878179090a03fc1b38514ab37041c9d047cf8f5a1f3ca68542b8caa50aaa68c2b906625342accc017022d565e2c185c52ab1565605a817ea9370e640ee83970a8a48dca4d8322a2cb459430f94feab2701ac916559184ca187cac7c5c50cbd563600f801901b11c461ce85550e221a143ad525d8d22561a3c7c331060913b6315826c85ab040c1bb815f24ba0b54276878ea4bb0ddc081925d22c51c462aa85a10e221a2c3ad543786fe50da088c0430221562e36684850591515e197945695d30e5c574558983ba0e64894558783ba0e648b053c787164f1aac2c4870d9d4f4615c93d0ab03560407580ed1cbd560e7c880e11da5560679d80e71da54f4619793d0aaff007400780bea71344ac445938885b31b74291810705b155f612380d71fc1456e1bc938a821304248ad9376aaef0ce48a69162aadf06a40d5823aaa9f06fc05c826caa3300ec05f54ff8b061a4aa73c1252449535e1618324a9ab182c35e54b3873a52ca16bc6d105ad533629986512611532e2998651084a553aa5fc75d27dd))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc1b0872d04de0a340ea85e905ee46bc3908dd5097637ec3f592751aaa46647024d39844e580c11a926923ce0dac1b08d39051a019401f80850bd246bc397872d0826582e25d87169a73369c02d8d392c162112b01c227046249a48f387e92c0658346d3805b1a7158368df80611a7d580eb0481fb2c0609bcb06806103aa0bec703560d86ce0d841918da7031604ecb05c4a323d1580e1b383612c0558266df80611b45581e6d580611be9580e1918846a4d321241188227046a07ec2ba8dc51b5e37f49348235044e07ec11888490aea36bc6fe9137046a38cc6fe82271b5e07ec397872d04ea38bc8d382f710c546be398872f03520ecc2e585a09c8f13148d78e3a8aeb46f42ba96052c0609bc72391371baa46ec3548df4ac075814b018dbf1b7a16a48068dc0ac0b17542eb8da6ac071cc439684c52c0617a434986952376379c3a88df0ac07391cb018ded1c0e16a48068e1aac070becaf785a9234e3752723cda72be236922bac7310e5e06a41d985cb0b42173c2f48e470aea1aa46d54e479c8e580c2ba86a91c364ba46fa56038aea1aa46e04e47ac0601847238dc31b9a49b499a8dca9c8f46bc7238e0f1c4e1aa443b4e47a4da391c43b86a91c31580e6fd91af24da38128ded1bd2656385ab00cdfd1bc60f9c67955ff8b52169c6f555fd8bc207f43c4883f263d021e033822b010d57ee118808c9bbb08240308ddcabf3095c8f255f780b208241398ddc9e1b095c78655f580ce00fc1138086abe711c43198f44abe316a41f29242a57b178c2f5823c85bf0b7c95e55ef8bae17e2af6c05f095a0f72af5c3e1086a16bc905800123d537762eb8ddcabd319b41df55d786fa18d47a25563820a44f48b695d6a673047c8e883312ac507fe0ff9338abc3578476c81511ced57860a9814d1f9d53c6a78820b03fe3a4298ed5e121ca42f41fa90e89fb30b341678fd8a5c309dc10285db03ae4b8498e55e782963a12af0d5e1219e0f8487d55e187d25782af2c14f1f7148262f09208abc343241f190e48aef00e424882cf0aee3da2aefc2d31f61576e01c81baabaf132c690543180ce4c02903d43126f1451629e914526f1448e5a18639191d140e281857298eb11dc2398c74a1ab4354891510f8116441c167909aa1ab443c24890d48aef481c2bb444f8a3214ec22793a0ab67047c1c793aca9fb14c40bf54e78572539a8e2d38f238a1592441d3770dba220a521d4fd148556361ca93f4aa4714a4a914f5b84123d6a76ec0351db934362dd8d0ca79b0ddc9e6557b819e55eaac2c2c72b095586015808a83ef01840fb46458a6e19129dcc5352771521e2a784649e8b14747a24b7387222dca8f6c37323d94d1e2dd934686bf521c4a3835f11d1521e9b08397072a231a9b0c53d26c215825bec38b070e0e145be539b86ea521a8f6d14d02ed06760ce931aa0d7141c2324e6987124fe272dc38923d9393e07080dd01ca396a234c5070a2211a252ec54f097d1cf607680eb1c9d19de00a800b01790b8e10d820120d50b6e52e939b01da39a20cec2db05c61abc8ab86770cf6155c0b4819d03f2156c39e45098a120f3aa31c5a10496518a9cdca5d1f194a6e94d939aaa8b146c28c8c90a7373acc9cd8ed485c7067417186af08cd45168a28892a6c34d84418544d85322cba9c8c53d26f12c1614f82a91609290e785927927210b8e521819d03f2156c171954305b619ec33b944ca99710b4232544d8aae05a439ec7690e3e223439e42e385c60b6a39ec73d0e8d290e9b7855b03f2155c3b485370e8e0b9c37486eb02d21c7c8a482db0d6219ec33b873d240a06b411e9465068d0b6e0ce84668183007400780c0833b156c0fc82db0d5e117c33d867708c20674521915783525132521c1a114861da25c7c5370e8d294e2e3956085c71a0c57c419d85b6118433b867b08be1a0c35781f90ab61da4171958d033a290eaed8537076e290a171c55b03f21da438f82db0136118433b867b08be1abc0b4819103160db48ab82e30a66532c9d99309278a567416042e38ab6068438f876902d206448ab818b01a6576c529853705c60edc5c7959caa670e2c1df55318a0e1444231546582d25192a86d50d043a08846e2552f876e166c2c8871909794a6e94d90cb07ce439aa55cecb1ffe05047e242db8ab60b6c0cf544d835a099a16dc0d3019a155c0b4855b05b607e43b486530e3e06840c8818b0a6e455c3a3914905c651d4a9880b51086513407f539b87ca3af294dc3f307fe42e293bc51b0a3230ea8e0c5c50ccd3cdea2684c68e17095c12a8f3685c71cac0d0819f0a6e0334171817e8dcf11341e687750b8e0bd2171c17b229251d216dc55b03420b8c2ad92770ab60b8c0fc82db2766109429a929b0d6e19443b442db85b64704aa1855b0dce14dc0cf855701ae0334069944b28ea05fc91581c3294a090c11c82bd0c02462a373c55b05b61b9c17184e50e1549de0cf84d301ae57427b6c5c124ee199a373c6e724551c2e3858ecb01ce3cca6d4c5bb0b7e0bba385c0ed01d6397216dc55b03f247043b4871f03f60b8c2728da90342067c0c585370aae035c06680d3032245248ab947502fe118ca55850b084a0b6c16e9495097e1d1c01480472bae1acc385808b1f8a42fc87b889b1ed931c6239847709aa31c2385c4730e1611dc14c8b30a537) (ReplayFast.packedGroup 6 0x337467580612506389a15dc3e5256109c68218cea836306c417b831524a233720d8c72f0e5a218c675933719f1058e049823102ca36e42eb81fb01e217d42d38de519f503c63548cee812736e404980f107e6015493940f181261fa44248db90bae05940fd8de501e237d420292b4812736e40498405023b0fcc6fa40f18b4e3812049c1651bca07ec02a8db919aa46fc2eb929705ee1f341378e4301e2024c6a48e05108e35ac6be40f199aa212496a8dd4812701540fd81651b723354721884f01ce212c8b88855109a57fc3e68271237e175c94b838d034e0cb439183ab005a445496192b1092e123493a816301da0a8c14f829901264b3c15d86c10da61b5c31d80f108421dcc08e878708b903c63bb844306b2203c1c087a702e5024e0fd81651b723354721802d01da212c8b8927500aa57fc961848d092e4ac488a83ab01ce219c3e68271215a46fc2eb9297034e0cb42bd841f0c3a1ddc315862f0fa21b8415c81b124c605643ca809301e21dca0d8c1b11b721f340fd816504e20cb42eb8055252e0e3415c82d505325344182811b024a0dac288836109fe1cac0d48b5f1416291c5498cc3037e567413447778f361ddc67a81588c3b107c406861c9c8757fc0fd95ee9bcb1cbc3958e4299ab01540fd90ad19aa03b470b4cd59b7246bc0fd81650e5e1cac2f480e720d633546f29335226e467c9ec95bb1a5d467e397872b2b7638ea89bc5cb0e621cac17381bd1c7634bc228866699ab36e402a91c719a941ae0768e1a9c870b9cadd4de58d4a3792713c2f7255136e60b28233046235fe6798d7b81da38426a2c51120d50596118816504812dde25d92d085f31cbc39687170e32128c17b8d7482cb2ddc118836106ce059430085e50c060c8c17c89a3981e0ccc61c42f9a1da0be21edc9a31c1d0be66a289a312ca382a0b2c1a90b7e05945bb82f904621cc439791af0b420f6c66a4d3987f237d266ac0ed1be90f6e66a83e71afe35ec1b38361064634e41ed860b13590f6e39683db1422141c28687051b7227aa1edc36706c20f6a6dcc4bd134636ea6bdc1fb1b7226b43058d7b1e9e390a6bfccd507ce07ec397872d0e2e1c6425184bb05ee35fc6bad1a3241133560fd872f0e5a36942f08cd51bda1c5c38c84a309760bdc6a2904325ba335a66acda506c20d9c37c82fb07b70c8c4b641659aea2ddc17c823119e60f6c8d7816519c90f6e670836b06c20d9c2f285e3064633f414683db19f105961dc8ceb19c21cbc396816519fa3354b058d4499ab178403081fb0e5e1cb438b92590e3105966758ce103f60bec8d38ceb07c233ba0b1c16302ca33540d380089b930fcc02b91c69b5b1cbc39586ec9aff054c6d64b779b7e35fc6de91af0462338c0fd8d751b8a18042f285e31b9a2ddc3e187fb207e370c4d18dce9aff08c4120823119c636fc1f38da303f635fc2f18dc89aff368c0fd8d7f1b933d3c6e44d7f83f635ec3588dce9af71cc4396869304de44da6bac2310be209026b5c5d700aa21246a5c7e923ce4a548214c23887647aa52dc1471aed259e1f983ff1ba921968f38e8c85ff0f948768ce485f30d9c1b08321046207ec283850d048234fc17c85cf0c02178c26382ff19fa37346dc8d7f1c0e219471389a31c990bfe73c836106ce0c8417f896706d60d841468da71c060f6e17d83da92cf0dac1b0828d0e5a259c6b58db705fa12b45bd8c230cda307a4b3d21105f61f0c3fd95ed07b635ea17fc36b06c20a341b383211b4635b46df8dc905fe12b452d49659be20f9c68042f983520d9c1b08321046209042df8d3f0e621cbc8d785a104820be41b383610642259c4b28d4b1aea33f470383e71bd935d64b682fb05fe35b26a5cce11b4e0f9c6d2496786ce0d8419081fb07be182c4b389a31b76393469cc2fb12d9268e395872d0ae21d924b3cda31ada36fc41c8dcc85f30d9c1b0832103f60be46718d6d0292370a17cc5070a1a131c17c8d6b1b4e36b46dc84a505fa259a17ccd4505f234e46bf42f985f225b24b2c5070a1a131c1b3836106421cb44b289a313661c146e68db905f235fa6a2cd4519e237ec1f38de09a8b351467283f11ba935161f183fd19d534fe397872d29f52dde6d18dc92c1242b21edc27516f508c611883db07be43b413e4a5b84ea2dda3f5c33318c915d65ac8bb1052e319213ec27d07d60fdc6ea427d9bea0f946ec427384e60f941f78de084e737ec1fd8dd484630f6c11883df007e478a118c235044e36bc1188dc51aee0be41b0836b03f600fc1ed83df1bfa0d9c190827d25f20a2c6a082730a0e065452d87c30ff61784030926087b708d41ed8dfd07b608d4934822725aa36ba1edd26923ce1fa411881fb07b61fac2ba4d399aea4ba46b847eb8fd640b46b847eb8bae49ec8168dbe8aeb089c1ed926923ce35acb028da700be482a1edc2272c0a07ec93487e90aea1fac8df81d7252e09bc69c91e703f61fa4856929705ee075c13791bf0a221cbc28384ff0e5a14341ed87210bd2211c6a243db89460f6c4238d3e9a730bdc1188d39108e34ea69cc1fb24d21fa490888471a951fae2ba822724d2479c9058da68aeb580c00081fb044e08c49348575109645c43f48d3900c258343f5960f04ea380c2f491af1baa4454b03842f2626467c7008d1904c6497ab07c1fb03aa0bdc42347eb86d6)) (q (ReplayFast.packedGroup 6 0x15c6ec82711aa644e41ed8de30baa57fc2198d151c26379c35185f71092479c2bd92671a7915ee02d8e8c8867015c0758dd887b7015c1c687310e5616fc2198de707b6197a138c057071a1cc439582711bce171432f95310d5e37c2138c0571bb20e341ac80930e621cbc395872d035218ac2198de30baa169435185f7109209c44788ad1158e2b3431c8a9b0d6e15ec3bb92051bda18b46d2457b86b2024c39585c9038e18746f5427180ae10cc6f185d506b2376420984170af6160c2e486ff1bda09c417c8da484e304043ef830504e2050c6b746ff80ae10cc6f185a50baa0d646ec86a30bee21241c680930a22141c395872d0c5a54c46d286fd89c611922bdc43300ae378c2d285d506b2376435185f710920e3404987310e5e1cac396857b1bda54c43168da511fa4812316d1e70fd20eb40d3904324121bfc382877115ea18bc56d457b80ae10cc6f185a51bb21cc439781a90af616842f685e91b4a37e46f4457b812623f2219c359012606a42df84330e621cbc47885a1092f178ca9844338b7e015c6ec80930e621cbc0d486a703990f6e6f886b12a61073642c8aec80af0e3404983db00ae10d456b4057839a16fc1ed8057071a0d6404981a91b5a1cc4397872b1c322b3c24c8ad715c223dc31985a10bfe2b720e6c3db00ae00dc1c6835901261cac0e685c90866175424b8e1909322b84569863323a5125e9899167092d10ce7088e31086a126456941cd87b616bc02b8037071a0eb41ac80930e621cbc395872d035207342198e11086a2b6447a88f315b647ac56a862d0b421fb434c85cf0fd238bc3b892050bd236bc71986fd208510ce0e683db071a024c21984350d462b52219c5d507b6015c1ac872f0e561a942bd41cd87b616bc02b803706b21cbc3958695039a17542fb91d3109612648b893130865073634a83db0b5e015c01b838d06b2024c39781a91c2210d456388f523d6105c3f8803f10ae073412992e3283a38ba1edc057071a0d64398872f0e560f6c70a85c50cbe1a544068e110baa15ee8e9849908671bb470c43db80ae0e341ac80930ee610cc3e883db09322b2447b88ef1c5a21342bd48ef81261cc4397872b0352384c2e28d250b4217fc32f47d18202024c27f80a3086e05fc5698105143110ce2ea87d10d5210ca3e8c057071a1dcc2ea835901260f6c24c8ad308ea474a3d2d2052a61125e2ea86a323750f6e0498e3b1c2634ba02bc7d100ae125c67783db01ce34721edc093227238642d9838d06b206a47098e150f4a16fc567841509921cc43978e1f07b621662ff88fd0b411e961d6872b1c22105c2ea86a5159223bc5688ac70bee1b4c31787a4892f015c3e880490126125c1c680932272386442c8e0f09222b7a42cc859012644e4024835912ce493470849679b82385470c85b30baa391c425917110ce3474041801525ad219e0198c2290b3024c89c8e190b661cc439585c50cbe203470888591c2e1abc70f485986b2024c6818dab00ce3d8a406c6b31c3d015e04987d122720e34398872b101a10d421b80570b7e15ec426865f0d5a54c2426c5bf06b2024c398872f035238ec42685a10bce178c6d98f4f1c71213647888f708221244711457b81260bfc70980ed19ed0bfe0768cd880af10dc21a857b109a0bfc42c8d2519b2015ca0c95f090b3024c7098dc719ee051c9518d78909b024c0248417109a2d44089484d886e024c024808300a205e497d8d248af7024c89c83590e56123417285c51c7618742bd8416901b0e34406480f8a22141c6a180828fa30e346ac87d1101b024c56b47d1812610d421b8d5f1c26341a3cdd2fd1c611e569858d6e8f0f216433a4777a3ce1cc439788f10b4217b48168da48ee717246d647238e5e1cb42f683130e3118765688ac90dba2aba2bdc03f092f0b94acc42fd9b8a1be4283836106ce14346bb84c7064a12b417e8ab6891b0124829420b84164b2222ec2071b75108655382a31599107e13a8aa686b30f7c1ac841f089a108422e83ed07ce376222eccef07c23392210c35907be107c2268ceb1a72375220fc3df21da0e36049851109fe115470984528703259c67583e519c904768fc811d19dd0d661ef82ff8126023216acdfb1c420fac70741c983920b546fd83e11c1d0b561fa83e31be907266ea8dd907d237820b2c09306d607240e785c504d1024e0b280931be909c66e28dbd1b9635443519470846300b4989416581da024c1188cea812708c40b282ff19ca33bc04982290462059467985a905aa17540fd86a9201a10cc425884919b245c48f395eb04e2171467b42718baa1cc43958e8d2bd6000467b911504c609c217fc0930e62144439785070766172c902846285ab024c114823102ca33cc1ef82fe82cb059404982291af509c6217866682cb024c0fd87310e5e0fcc0b283b30b9648146e491bc82cb0fcc2ea8093044a07ec0b282711b7a372c2d4830905aa070c0de83592376403434a83db1b9d0d66016884b22e2445421780e701c234449158d3a84e3015c0fd92fb04e10c1625d816285ab1724397872b0de909c60b28deb029a051c6a991991add06c6397872d0bda0c7c390416583f60fcc2ea80572431058e397872d0bda1c5a049c231012633840768daa812736e4118809302ca07ec2eb816310921fa48df8cdb04e2479c0d88cfd24c6) (ReplayFast.packedGroup 6 0xa7631483b3216e43243d2884d06fe1ccc051880d0152270422b8ee513aa18ac33586af0db236d43b289fd110a1a447a28781127e14ec14e92010d5520361d986290e6616242cd86ed218d1e961d990c91bb2375c41746fd8ae24322314c9ad0dfa1e543148859139518a631487950f4a13241bf852b13d61204a9b81050fe31e8440d849c8f4b136c42647958c5213242958795085e1ddc41985610a7a1e9450847958f2a0ecc3cf912f0fe11bf64d686290a560ecc3b886fd101a272c43988330f3e44bc9f48db5014618ac22b89b890e713242b0853f0a7a234c4ee89b9256619fc23d89ce901b17cc4dc46fd8ee226b437e879590661e5431484c90a5627cc4e085610a7e14f44708a11256619fc40647958be62702314c7950c51219e1c583a68f2b004c0b780210be602fc4e083b30f292166009816f004217cc05f83b313721e5605487711e4e344c2b587948c5318a4426c84d0212272a2f9c52d0be521360be89568f2b0ecc7938d150f2920be2b587958ade4522314c3b30c521e54419879f225e1ddc3f8d3e91b6a028c3158457281226e2314c3b3082a14e429f853d0fe22034407859f004a004c1da80210c521192407d3d72a5e04cc474480d88f627f23f8c53d0a7614e41da89ed08c619fc23d89e48fa3133c4f547a5876a27042388555293e27f23cac52b0ac21de626a89d48eef0dfc3cf912f29864fa23b9c60b01051dc621b843527cd1bf63cf912f227a12647b0462d8da20404a3f461d8e5a152c8a445f3876a0ecc9e284550c5617ae05193e68b971244249947e8b4b0ecc20183f1216d0f1624c83c487af174c1fd85a907ad125e2c1858d0cc5075617d827503a912562d585f688bb550c4764433a5024d4c0bf435986fa18d428e87388577170439d923c846310dc6cb41cb8b56085480640938c3e53fc32f405780720f0a026c25704224792016c50d0a0e1cbc398809306b200b41d98f6b0b9646bc02682bb1c1e08c46e088510396384410f8433240a17b46fa8e171e92386c25e869f00ad10ce6d5821f1bea581c97488731c3617a470b4231857601347078093005a40c416591af0b963dac1ac82e7091a38646ac8851092a072c70885a704623d2421942318bd617a46fa96070462386a219ccad15be1a7c1048e170bd636aa0e5c1cb00590e362558d6c857708840268e1e81e30dfc8a78db4809b013407842718412087c6d142318d824a8490b86e481e303c40768cea81e31cc401683b30e5e172c3d280f0844315c438f40f1805a46bc11080ed01e21a8467985e319f1088601691af044203b424b8cf284430d6411080ed19c233e41048f4e844303b401691af0bd2024c818835919c233f4104806110ee338c1738cfb25b64cd2026c02d0126013440741cb892e46ba02bc4a515c500b6219807104e20e3402b8359012637540168dfd082e072c7008e131a3210dc1108ac68397015c6ea802d1bfa09c42198071082e0e341ac80930a22141c21a8231158e45c4107884b1b4e1bf47d38e02805b10cc02b8dd5005a09c41c68359012606a42df845d1c0216bc21a91eb0fe2215c0e582530416380c2d2869510fd082e34c92e28397015c6ea827108ba380421a8433005a0d642d791eb0fda1fa42df83ab01261cc439781a90396495c00985a10bca179c15d8e071b4e381410582e71b7d1696398872f0bc616844de86b11c15117602b838d0b4a1acc705443380ae024c675803f101d0f6e28885071a850b9634c843904b24b8a15dc5cf0bc617942f38e031c0e369c30c86c1034e1dc2138c0571be905963198635167d015e1ac809300ae0f6c138845d1c2217542d4861d1c32059470a862d08663474923877305ca356415d917110961a942f94773843e3702219c38d00ae0f6c138845d1c22187470c81650c5a38542d485d506b2024c288850710ce45c44258433260a0b946e0820d1b563e9c37e8e16886716a44339171109610ec70c872b1ab2126459d8c930c6a17ca0b2c3590126384c2e28221043e08246778dc11b5600fc3ef848d02ca386c2198d588c5b094c1ed827108ba38442d483591c2a18b470b86190d2e1dcc68e843b22de219a3b9c27108ba384402b8093008a08841048cef1b561bfe03380828c5b09c470a805707b6117470885a90baa0d640498221043e08243528cef1b8236ac3ef85eb1c3646346b985f324fe20ba30ec221043e33bc8e58dc088bb54c413885bf00ae024c398872f0352178c2d080130e621cbc2f1920f0a22141c23284e31b56081c0418cee84e30f6c02b838d01261cc4288872f0a0e1cb40d4953104e216fc2f1920f0b42004c92b861d08ba1a4c23284e301ae18b46d98207010633da316c3610e5a10d44e39129119d11761b586b104d203946a684e308ba4b64680461d8e621cac356865e84e354c402b80930c3a03946a084e31b5e081c1388cf28c3b54c4288850708ca015c04984e30c3a08841388ce08c3b082402b45a58e621cacac7443385961de21edd5311a8a024c1ed8de30b7e1cbc39885e309c636949078057040e3d8c67243db9bb2015c1ac85d507b634f42bd87fb109e0d6410f82210d5236f467291cb2bfe17ca1edc5d51bb2015c1ac8093043e088410486a91b7a33946d2803f00c6472c8db95ff1bda17cc42491e7105e1e52138c0631ec5015e1c683590126))) (q (q (ReplayFast.packedGroup 6 0x39a2406c555101923a622283a691c307e4a4648d38eba531a43ac16910e9226645d802f141522164428898919f19449ab48bf8c160212459c107267122b68c1855e9157059c29a9148910b00bc47348778d26119a43ac72d2a7d1dc629987708fcb05743cc87e5074d04de09b84c690e70ce41d34859822e05fa407c6530cf91ede446817e8f071cac0b38537229118c69f6935a875324d414f897a83770dd4a5d41a5805e04144ec4025804a004c1d981a52292059c6f787430226359424c89d9005e22ca0d2c783076637c4012801313aa12646b38113034a137c396859b0b221c5c7268e0b004a006c4f584ad1b06065c09c41a5894600b41b389d5004a004c1d98df10932359c08b82ef0f6e16cc705872b0b22006c1db880f07be282c3698859098e39342ee8873034a1fe49048cd71b76340411587f2834b0ecc6f8802d1b4200e40d2872b0b2e16241d491710f6a4b3c7cc81bb0c6210bc12986671c8121ce2ee82f706221c1c6dd88750ff6482242cc72d005a36842c8859b0e321c8c19f8dbb03fa23f2429c38b27e9203e4d68e0b0766006c009808512c91ede0168da1004a004c16582d3022e359a3c1c3b31be238a424889d48ee70ed41db8e491c961452119c4730ac5016602c877304651dc61da83b3273d016602c82330ee2152402686b10ae5016602c87b6839f08d40e742338a921dc42cb85890036004c2cd83b3004208cc20a880f282a15cc29785310cbe02fc0419525046e08d4376826d0f0627fc15689248f070bd43c1484d805e22fa407c04d0a920ed423285970b2215bc407869301ae2134395914902ce0662426c80f0ecd08ce1198770905f14bc2a5875f0ae5203e30e872d125e20ba30ec1670a6218723b8c3b308261dc23dbc52f0a6226c401788aa8f071e0c1d990d520aa42bc7ec89508f4b23a406489468f0f27f431989c08f071e0c4de863912351e0e319863512151dde2a384be8ee301644d645b18b6257e2370c257263d18a62568f0080b3004c1ef801b010a01622d2c2551e7d0b9694e849c853b21a437041d58aa2145202cc05903a9082e01788ac83ab0ecc0ea8eb31d7a0f8476541d5876607541f683f9217107561d990bf07ce43620e4c47b13fd01f629693c4809b1524a25402f853a00bc02683b5076e01f42e585710ad215b41f08e091c16145203ec3b30392374c03e41c98766072203ec3b3105e4c72026c3b507660edc026931d0ade15ac0e48dd30a2901361d985710ad215b46f88def229100be03e802f03aa0a7402684771099013602c83b309924c7485b83fb21b608dc11a822f210a022c83280390b6e082c86f82750bb60b9434a86b321ba186402687870f650b961d990b707f6436c1ef82338b221624306420b876642dc1fd90db09924c741ef85892441075614e80590766132498e81fb07be16241f483e307de430411b8235045e41dc045906300c2075491090c483ab05bc39985970b120ecc85687c10f6a07546da90c3110e1acc3c18661227a094c0d941d5a15a1f043da885500260ecc01085b104ae1a6c30c81b70c7a3c8c21780be80b316941d9880e805f01f40fd829d07be05bc2c885890c5200bc1fc877107c20fdc3d287771d923afc30692210d2a1acc7618ec10b5e0164745803904ae47943db92e280b316bc30c83f907ee0f8475f8ceb19d207ec012801b002640dc1198e95274a176c02c8e650416214c3f4927b03aa39f45bb8ec68417004c01082e50416396412980bc80b3016497047a58c520a7401783e107f20f7c00d8013010a3af2017c62900fa00bc4f943c587fe545a017c1fb07661594419879f225e1e9489e93e91ec236d401780a30b6618ac22b83c50fea1dec0db808b28ce25340de93ab121518a614e83df076621643148eb113e61594419879f01ce4fa242cc3b310b20a743bb80ed1d5d216614e83df07660fb442c86291d71216614e83eb07da0f7c1d988590c523ad242cc29d07da0f7c295858924421ddc42c80a327d21e7c41989f30ac214e4a254859876603ac72b477787be18a203ec29d07be006c0098089053a01f43bb480f901e3abc1f48eb0901f0fd41f18eba8eef0f7c2c8858907661ddc7588ebb07ca203a3bbc3df0b2216243bb83e107ee184475f477787be16442c483b31d5e0fac3088eb480fb0a741ef85910b120ecc42c807d106616942b283f907da101430890ba8b4b0ff42d2407d853a0ecc3cf912f0eee4fa46da80a30c56115c03e88f490b30a7403e88f88eef0a741ef85910b120ecc3bb87a5216e0fcc407c611274d1e0615e93728c53006c00980848be720cc3cf9408853b1e044268629053a172e2b885690ada387470f9148853b17cc14e862902de004c01080bf101e21642e589b9015215bc79d48598ade43ea407c29d0c52203c2e58e0f1c1a15248a4480f802605bc01085f3017e18a44dc80a91a363cec68e856b22911dce00d8013076610543b984128f1f0ae43c74781853a18a43c085650b9627523c0c78113820ecc419879f225e4fa46da80a30c56115a3c0c29d0f0220cc3d2c79f225e4fa421d8db48f0318a429585650ac6132429c853f0a7614f43d28781101b0ed4a4f47a5901e27b23c0d43713f91aae0549340853b18a43d2852b109a0a749f4879f106615942b184c90a7214fc29d83b511c227ac232818b27ad) (ReplayFast.packedGroup 6 0x844395861d24da37c401c83e503721eec3da91a1109647ac2fb84c5085e1a548fd8e408c3b38d4705802d06ce0bbc5ec85cb87d6387a0ffc1ff1b761cbc283872d0a1a172c43d84bc8b9738a470585cb0c3a06c472686e1894a320230ece291b9e052c6c145cb802606ac398872f07de0f8c71a8df10bce16f42d041ff9c5200b46d08dcf0b96360c705861d03fd172e6e78e290b961f0c3fd8e0b205a18761f48e1e8b9700b46d082111c16178482192c10f120bdc13788471a99167e2c187168b370d841b386f906462ad22cbc1fb005a368410981fd1a0250c46dd45918672242a0b9c10502e5162633f956c8a03004c1348267012a464a24cd02b01150ed6558833915890dc600792528037006c1b88f33086a3c921b8c439087642fa00dd0f51e7e10dc86640138026006c4f940138ef2263c0098a11101a1d4a009c01314160ed41b7837112be248c15a829f055e27f449f88fd037a203a1dac0131416275428c9403107a1e1439584991176059c1c583a7053e0aa41da8333127e248c8a0896c8027004c28e9403107a0a7c15782a90f0a24fc47e89230376561c4b644998ab640ca248c36f10e511862568e4c876f0dcc43343b5931e0ce44af430b85720c2a1d9c53d26e10ea623d837d872a57a2119c53d04650a2606b846c8417153c263417b872e4fe2056d04b042208540fe905c80b300b46c98d8909223672026c77d0e7100be0168257011500961f584051d5d006e0268013815a0094399802f13e6004c29880590b12166c2b886ed003502b601789f30ad2016203ec5230902041c44140258512282a00dc0250ee5004e01789f3002614b400d807d0caa0ecc1da92e508a9004e14480130416270a010c21303fa085474c401387520a2401789f300b2165c2c48013076600842b68569017e0df433380ad229202a41d9817b1a5210d468a43a9851200bc4f98059002600842b68569017e0df445e85970b120ecc333889f015a18e40558d2922910df649d914906bf0dac0168264851300bc4f980590ad215b43958794840f405c1038e8882f7016468d8d1d0ada15a48a4402f805e05ec28d837d12ed05ee1af82890a7a05ec2b1437d86be0a24017866b2bc654ca1afc02f003611cc3418933053e25da144c01b101a28420d2d0c921ca0f9c769417b803619ac418888b02f505d68288209203d00be017842f00361a541da83b302ea23bc29a95dd08aa1abc86490e521fe255c2ea85a90336022c70981fb237638fc424800110c905d600d8771005e006c406866b109a14f445d851f077e158c1a588330f3e06940ba419b8b5200e410a8e3e805f006c1da83b30ee200bcaee8898805f00bc00d86ad0caa18ac3b8880d0cd60ecc0cd8a170a3a11dc4d984130d0613243d2835e8337006c0cd88930f5e0a2447394530d06250a144c19b11261ebc447912f0036147439c837d1186514c3418900833714f400d866b271e1d3c1ca8683118d00be00d87710c5619540cd802f124a0aa44ca402f8a3a00bc39c419b80361954406887d1116066c493899b052e525c4a3419b803619ac29e817b8e9e0e2c1ca8683125900be1ba837d120d006e0cd83b7005e14cc43a801a805f0a244f9817b005e0edc14489f302f6066c39684610ab20ea2230c01b03350ede14489f311f205ea1d4c8ab11e9072696a87b30dc105ee0cd801b0336072430e83b7076643242cf85890b3621d45c286ed220e11840bd83a909323f32230c691033507260e485cb03410a260cd81c9003615b443a419b8cd6165c2c883b50d2609bc4a8819b0f0e0a24230825312ce1e0c4f985490a5a119414385010f2b24ec8a44783916a236c50183970a3e0efa230c2890b22165c34989510f0e236c50181c9099219ac1da846108ca15248e289f28513165c2c883b50512118423287870a9e2794349895111b6280c1cb866b2aaa4e3a230c19b0b2e16241da83b308c224d4aee87830cc10a262c885970d2625443c388db1406066c3ca8289050e44a23cac967116a0ed41d9888d08ca114c2a4865d13e627fc3ca88f68f0f066c2c885970d2625442c483b50f0e1524296807d08ca0a24143893b22921cac3308967110a44a44264501805a0ecc6d596071bb237d404585e103fa00e42db85008f0f066c2c885970d2625440e484c90cd627cc4a6878712ce0ab4493494d88f625348e2897a929b0ed41d989350aca20c4445938f129a22124bdc967055a230a3c3c3b5076624d44a6884c833707240cd89fd0b9611d44e0419b93e623e40cd85970b12197c3b291030f0e282a4abc3b3219243941f290fe8337066c2a4854f09be07220cdc5910b2e1a4c395893b229214bc3c18951033524be1a5938a87030e04b00437b86f609640bb484d909a285a3e8c02d06d6099a3a9c2b513f90ede3a987830edd072602c89f3076e255c1da855708ca062c52e87d10b22165c4a886930e5a06844558783125e1dbc87d402f805e07224b3c3b5076614d405d845492af01640cf4951876a155c06b8464929b1974a3749358b2e16241da83b325ca115422b85330cc124be02c89f311f311ec47c491b829a3e82485ce69225a37fa47cc4731379006e2aa801b076a00848f9846291ef11ec23b89a691eb11ec45a48f388f631d2478c3f31d6123be1da83b30d5a57722afc55f101620da456c4cf115a)) (q (ReplayFast.packedGroup 6 0x85e0168d89042a1aa41398ce5042e0dac1b08b3715361abc1158de91b4a0a3413a8afa84e700b46c4840500562cdc41686af0f6a37a442585d1092900de0e48089005a0dac13380371b12379c12b8b391bc6085e1108272806f13fc2888453039200b410b85af006e1734191841f0d4a1184045802f007208546ab882c88c3107c21a83f718ed107e016836b04ce36547088257086a2cc41f08dfc8647004c27f851108a600b41b582670e621cbc2e785a1064636547088257086a2422191c1ab0bae09f46d58435133900de0e4821709fe1444229802d06d6099c19180370ba6175c13e8329086a2cc412b8d9f0e463612194ce1b0e4636aa191c089005a0dac13381c91b2a384412b8435166209ee1fa82211c4100de27f851108a600b41b5826704fa1a942d7802d04f6022c21a8b31054e00b43958e3f006e4d546a7427b8d4a16bc01c825723bd085e016872b1c2a366471686a9007216dc10a83f7042e09ec8dd884b0f6a06e418ac2cb0cd109ee2e985d70fde1c8c6d94217802638b401687310e5e173471d82170b9e175c2d081ab1b65085e0168d990b6e1cac8dd884b03ff015c64541ef84b2342a0e4c0890e561cb4a9886b10ecd02260168da11c16022471a81c90b2e359c13d8df10b6e0c5471483e323fa1fb48f381ef1b76018490492a10946085c72641ef83de382c0448e3503920c5471485971ace00b46d0827b1be216dc1f191fd0fda479c1918d010926363c0ff87df1b06118463d4323805a3684100903f1b761c8c7264315811238d40f781c9005a36840fe8dbb03fe138213dc1c903f6022471a802d1b4209ec42085e703fa36ea13dc0131c16022471a81c903f616f49378e4d0b2e359c0168da10e621cbc283850d1c5212f4252827b134216842f38dbb040234040208329028a360a13dce29011238d42de8e0b07e247bc68041c98392022471a8e0b03de141c286827b0bca34fc10b8315097e107c42084c484f707240448e351c1607bc283850d04f612f4263841f06461316927896486474bdc191441f9c1607240448e3503de08dc191cd0107da387a13dc32303922b940448e351c1607bc11b8d0107e209ea191c0891c6a382c25182171c9a129413dc4e11c51085e397872d0bca1c5a0e4c0891c6a07bc0e48dbb045a2b3a0e4c0131c16022471a87310e5e09ec72285e3042e00b46d085bd0b7237c40e48e4085f70a3420f427b9e9e382a0ffc5070a1a363c39184c680af00e48b887b500ae1b740dc40899c1600b46d085ab011238a41f781ff1c9a129417d920083ff07bc3918dbb1c1607fc72280891c520fbc0168da10b56340a0ffce0b011238a439785070e5a14340ff8dbb10f6382c0448e2907de141c2868e4d097a1b820ffc3ef005a36842d5820300c207fc72688ff24fe4a820ffc02d1b42080c1f785e905f1022670585cb03de02243918dbb05f600b46d085ab1c160be42f48e451bf2387a044ce0b011234041f9802d1b420bec2d58dc9248507de397872b0b821bb2044ce4d05f607bc04487bf1c1636ec03282fb005a36840ff81f71be24b34698932f1c7907de032802d1b4216ac9368e4b266a07dc42580f30f6a09ec6b341ff9c160f940ff8df08113393470585070a1a360c26384ad011236ec2e588388113382c0f7822b00ce2b2c04483e5008237c217dc02d042a368213dc02d1b4200d4397872b03723b74165923b1c95085e4d485a083ff01048f141ef84f638d40f781ff1a02373c0168da11c1616ac10b802b07e6490c60783311ecd09ee0f7827b1a7e393213dc0131b9e1de40f781ff005a1cc439783670ee60bbc5ec8bbf12b60bec6dd85e70b42382c2de896483df382c009827b035607fc6e7802d1b421cc41b5872f06ce07bc71a85e70b4216ec2de85b91b52392c4b28e4104ce0b3c12b8b0a83df373c0ff8d010ee217540168da10b5607fc68083f303de373c10b802b2486054c0a6884b109238a46b387b523ce03cc0dc8cd70596128c09c84dd032e045213dc2f71b9e00b46d081ff1a02085c01583610e5a0d9c6dd83230642382c82187c10f6a3da40a98e4b1c521d4c25d81b9243a16ac71a41ef9b9e00b46d081ff1a02085c01583610e5a0d9c13d82f7098a07bc6dd8321026a382c82187c10f6a3da4725921d0ea651cc71a41ef84f6373c0168da103fe340410b87310e5e141c1b0806b03c601b40f781e91a9a0654705920f0f0638d41f98aa70192292a3c1cdcf005a36840ff8d01042e0d9c2dd85bd1b52392c4b282cf155d13161b08367064601b4192427b9b9e07fc680827b00da1dc213dce0b1b7617842628e4d1b9e00b46d081ff1a02085c015872f0e5a054c71487831c963da43d987e9258249ec6c1806909763534390827b0bd239123c1c72b0e5a559a262cdbb00a2373c0168da103fe340410b802b05f648443e087b51ed2392c70584c5234d1dc60a38d82898b44d44b241ff9b9e07fc26287790ee200b46d0821106ce1dcc1778783045e2ac23c1c72f06c21cb41b3832306421794b0547738e5e1cac3b94779805a3684397872b05960b3c6658e4a8ee313140168da11b9e0844397872b0ee21dce2dd86ec8ee334fc7268dcf005a0d9c1778ab1045e36ec17d8bbe898b373c2628753805a368439582cb059e18763348e4a898b38d40ff8e0b0baa00b46d085ab1b9e) (q (ReplayFast.packedGroup 6 0x129490041b79b7e0b346aa405980b237320d9c013006e16ac00282210062087c11881ab03a600b4398872f0a0e1cb41b3850d05de06cc2e185a10b9e17b42fc84bd109232045678c8d17b2479c2a081e503fe12ac60784a507220c2a0d9c02d06ce001417782310366371c71d82cf17b106ce0168367000a0bbc01b85ab044200c410f8231042e07fc0d985d52486012c42588490f6a479c0db84ab043234446b680f32519086616781531afa09c467d4217805a0d9c00282ef0462095c3e88b0a8063087c1188037000a00b4288850709fe14346c98dc30b5608646fd924310961ed48118d5b21a6389410b8f69036a00c468f83c1047d087e1188037000a087c6f0802d1b26370c10c85ab0e5e1cac6fd92e724860b2c10b884b0f6a4c7c37a85c1047f095c711421f8462088401b8005043e16ac11f8dbd1baa08642ea9243109621243da91e7204612ac0a98d531ade339401e827180da021211fc2711b7e08542ea85ab0612490c8d68ce3109621246a8823f23ce0e32138c5ab0e5e141c396850d04324b7c13882730612381413d80390b561cbc39587b5263e06e416586f50b82095c70042738e5633ac67d831525cd09c610c85ab0e5e141c396850d04e209cc13dc84b11fe21ec7034273a21a355411f814b1ae109c60338219221a4b7c39592e705964bfc3348d60847f03cc01e8f5c843f00b4288850709fe14346c48d8b0baa00b46c3821f061246b466f92711a9d08c601b823107de10046fa42318be20b52110c037044208c411f8cf107de33aa11fc40707e637ea118c005006e09c42f8802d044208fc5674221800a00b401b85f12509085e6e182cf1c4907fe70282cf1b7d07de0fb81ff161a18cc58941ff8c7218d45f041f797ca2c5c31b8bf683df012c8a141c986662ba20d9c02d0366361c6ce82d11a9d06ce8fb82cf05a6354201bc1c9006d066e033822f260101660168d9f059a358a01bc005011200b41b38dc5006e016411d8067033607bc17692cd1aba00b46ca821106d613fc395872d1a4a09940bf825503662c5c58c8a1b0f7205440a181050a5621a47108d770ae20c145888e330a7a1584419912f1ec216d48e141ef806e00b402c92710475066e01b802d00b208ec0338d951b8a0b3497f8d5c80b3023401bc02d1b2a37141088367048601641778e31059e2abc1c0802d1b2a00dc54b825704aa066a02cc02d1b2a33cc1218dc5042237f402c81ef029a039c6ae8d2503ee38cc95182fc83ef3c2c52d41ef805a36546e2821106d60d846d7859b1c660be42f482fb1c5d016602c8380833734941e08e2c823b021401e817e810f019496640598e5e1caca10402f8a5647b2002c005005e1f541ed802f800a0724044802d005e0164043808b01da337a043cd7f023a0854043884b10921ed48f3882d000200ac7468cea810f08540438e151bea1a942ea8494810f08549954059806e1cc439585c30cc21abca98402f805a00bc1e080590116337c0748d0a80b3095417f8d1c805f00bc076802d19be095c67b402f805e385202bc02d00ae07bc6cc405784ae09546944037805a0dac13283c10fa100160e480051c22378c01b805701da33ca02bc36b005a09941298d950b6e00e420f8daf03fa47943d98dfd07c24b5201bc1c9000a378c708808904f607240028089006e08840168d95042633cc0fd81fd1b5e50c46ae80671bc638842498b3304aa4b346924037839200146f1802d1b2a16dc01c803701121cc4397872b0442388402b8667085e3e643fa877b03720b2c377879a80af072471085c10f35001601b8089005a1cc43958005011637642db821500ae385c2e8869f00b209f4430819b109610bc33385c103fe386202cc02d011608546ec803904a620b43da884b04fa218202bcdd9005a022c398872b0e5a1abc02b8cef07fe021c129866522ca4db4217826f1c323e643f691710fd2212c3e68058810f0ffc357802d011600e4398872b0e5a45a4416842f0f661ed4049865f0fd2212c13785c10f9a386402cd3350651015e02c802d06d6144427f872b010d001601b8089005a0dac28884ff0e56085c02b80050d5e0164043c4551a2d01661ed92cc800b0fdc01680051b360854139803b010e02146db80631eb6351a002c6a9005a08c400281fb04123614a1887df1a9e367c1eb82211b2500162e883f70b5200b40fb822100b22b24002822b0fee3612118c5d107ee1aa4398872b042a08c40cd8495085e212c3da931f04a6199c2e084531ebe11a2229c5a90e5607fc6974273805a366c1188d2c80af004c04481c9006e085c1fb85a90d5200b4397872b04e603b466f821508a633e435793af191233ec02b923288a700b466f82150b521cc439585d110c2066c425842f0f6a4c7c12986670b8207fc67d4273805a08f413980ed19c109ce1fb86a906d60d841048acd0d5e0a34553827501da33e210bc6a9005a362410b82551a2a09cc22980ed19c9114e6d2802d1b1216ac01d827d2bee4be469e4273805a362410b82551a2a03b420f8ce4842f00b46c482150d52085c6728405005620b43da9232842f0dac016821704ca36242d582150d5209cc6f4841f1b4a37e46ea441f8076021a139c36b005a099401d86af083e021c139441f8076141c395872d01260c8e97c86f084e736940168d890b5609bc6ea827d1bb9) (ReplayFast.packedGroup 6 0x11bc76941fd8b2606ac008801903f601e4041820703fa008469b8e9a840f06ac0d48e911d0e1acc3d14205840a004400c845d03f6020c10342058356004400c81a9065a11740fd8205042208740418e8688bb004400c845d0f2a23b2089c73d02261bbc19683391682256a00fc1a9003d044e0d4878302de044c00fc80f003d044e3c1816f022606823c1c5990b1606b40d486ef116e455c13280bb0cbe1eec2cc858b0dde22dc8ab81ad0352099405d865f0f7e18ac1cc839f0f1e1e0c1ba8a068f1f238c46688c90376149c9cd87e28f0f0e841b64783835637fc09b87e3138a284c89785272b4904de3fb8dfe8047006401195030a1604da093c2b9024d1d6629491ec842707f410a906e840f06ac0d4820703fa084c74946ef8e561e3c377839f0f061bd43ac89868f071cf432991568deb0ad4151892a8ddf067c37a86ef13151df626d84c28eb30a7c49c472385d20d0a37ad35f0e79080e1c58387128902f62a58758803f080c008801f017a1e1c05f4203835a06a4132877c83473a541018ebe8227281c45b8723140e044c3c188b68227068c45b81130e450ede1548b6083470cb40d188b7076e0e241c5838511c6284c3f7896e876f11a44eb41138022008cabc81131051068e45b81a3140e0edc40886ef856a27e21dbc019004604e41db880d0dea0cb419986ef12d11bd61b981af03521e6c41c88c5070e202c37a83a690730dcc0d781a9071237fc40586f58fc61b443cf913d02020bca1dbc023003204e41db879b065a1bbc37a479b8a560dcc46e8389121655dc4a943b7835a06a43cd913d27d2040405188290da23d844448785107209941db48398046006409c81ab065a57640dd89688f371e6c19687828f371e9c4448db50c5606b40d48267076f0edc1c4879a876f0dcc1d387e3225e0edc485879b91ae0aac46047238f361c8ca3f4829835e06a4179469f867e1a7a3c1c1af03521676177862d05d90ede487882913c1068e45b83730b26068c2ce8717107228341c58897140e279c2a0878308d214441db80f110161f842d6888b0e9e4de430c87010df650ea3c1c1ab065a1e0c1934839916e283442083b70fc2222c41c4841866625a241cc9e7268625a2408c76127dd20362a593988fef1f84895888b0fed0d4e197837528661cda16cc75306a60b62405d13b074d11a61b984688fef38ac4c2938e8feb3b6480481411f9d1fbe1cd81ab035e04cc71b47ed8a3a15823efc53d0e9d1f3626a83c88e7b1f344c547238e461cf23eac11729f91f36154891e8f7f0e843ddc1ab035a34aa3dcc53702fd1df63be8987055a240a37ac6f512920ce44b147a584ee09d47b9479b8f36256a3d1c2091d1d1e6e36e89d08f2b22fcab7478f835a06bc3c4c93b06d91e1e32e91568f0706ac00c8023035e04e4aad813c8efb0aa415a89188ef71c143c7477986721dce15c82d88ee30e2c3a9c71126ed1cf64578103129d1c8e082810711450dde1bb95768e2322243c284908deb0cc4199894a8ddf164c0d5859d035e0c84193839d0e2d1b863b691728d4b1a043ad469f83ba46ca344ce4f0e7a399c0738eea8d0b1a1473f8fe9029a3e7a342c6851ce2051c7d84685828605047504231852208c4145467985224d940654667802a002c05f46659b62061a330c529015247b2322c7250a461f5a320c529020a05cc1dd87a30f42202c40d843f09ea12720bbc373111e224c3cf87af02ee03747154445888a124223bc4770ac918d612784670bf3046c33594988beb16ec8bc45d3899e15822e6c53b0791172e3878709036116be2678d208b4f14dc32e80bb2611168632e94288b3714f428c877d26ed165e94e849e8a270e2c24840cf848e02bc067938c8a230e2c283c36f0a5655da262c52f25e912ae2a5852f0eae0f5c3ac4469a29a54da230c121239d01563458685036100ae015820100aa144c94b44538bca1b2c0d8441fa2a2492a1edc3eb08fa204474643d78bd245cc30f8118806b00d48be43c98a3215821c6c3c9016e11521c0c3972256222c715874f018e19aca0b42f1808e4a041ea85c70e8d004e00982f086c3004ca2743298026518a18ac01329290c2e00991aa8613004ca3a4305802655ca17fc0130e210bf6009868883db004c0f642fb8026550217cc01328390b56009950e85a3004ca40427d802649f213dc0131085032e00980ca84e7004c9914271802651b211fc013280108c60098a1c8443004c9bd421f8026191210cc0130cf1085e00993ca83ff004c9e141e5802619020e7c013278106de00993628367004c90a4119802604620d8c0130b41009e00980268113174c2d385f480b300fc0e7404d8a3a14f40264043808641c2002c0892532001201bc523110500c602083ce800b00c410f8221006e17c400281fb2a1a019c4384031844200c402c850d0a2200b428384ff1b1606c411881b30df212f464041b38026088401880590a1a1444016850709fe362c0d88037046206ac398872f1b3e17b42d085a3240106c601684a3094a129c6cf81b11ad101660098005006e088410f8231035600b4398872f0a0e1cb41b3850d0b5606cc2e390d30b420bb42e785ed0bf212f442587b500b22abc5ed8bd50372079401a8bbb0e0a358a02cc013006e16ac002822104621cbc39881ab043e06cc2e385a121a617b40188059036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1912143c2b511b106264c6852b0312151c27b800307560ec446f8a0f13a60414a9c87a10f3e206c3f184a10dba25741d1829f037624f44b5871329660af49fe8133050e0caa0c4c0030c8a27a44e984cd03110f2e52e94a9049e120c24286b108260be41e5827a89ef20bc2a086ab0f26274c0af816f09ed20be4f4898d0716000c3c989d308d20ccc14f896b127a569c46f479380061912355c0030a56148c458819711a1191646f8517832e22e20c4c52b07560ec408287f12811000e00181890a2e225c41789988a2f000c44b882f0a2d18d61d583af1a1214a435545178312000c44b852f25ea1d8c15a8a00831315141cb80030a5e1cac44b818125ea1d8c0c4819902ce191471587af11261d3c31a85170cda27ea322c0c90a2e18d64bf82b513c5145ea7b896b13f6263449e859112ba0aac8a089208007000c50489e913a6150c0b083b1075e133432288aa897314c497a40038006225c50487250a8e15cc27d851714ba046c25c83970a8a0e0225cc897000612e431a89da8973151c25c46358006225c2a38573111a031c27d8a5d023614c450488b928121e748958183072624f48bd8a0e89ef1c941d883af0fb21e74a0488b8870305841d883af09ee1ec40c341898a8a0e5c085c635018e062468787af0df2224ca8e8007a5d6540a001ca091146000c2a28a0e8007228c45a80031172001c0b0810b075e0ec432289d282170e2444b87ab0fc606240c388b7029605e41d690d901be3caa003c99902c20ec41d788a7072e042a001c8a30e4a05841d883af000626641cb80070fae042e44787ab2816061c9fc86f902361df44bf40078a4625e2001c8a30006225c08583890e4a05841d883af0fb21f5c3f087ab116e001c0c3410b8a46274a003c3ad02963f02001c8b502c215fc0038003076215e41d78381115e1eac3d6912b0f5e19143bf87e1112625e41ba83890376199424881510216221c3c9886d0e0e4de44ed438182862634392816107620ebc1ba8dff0fc21f8c3ec86450a4e276c1c089b6916f0dd46ff48b58e4a05841d883af0a560dfc3ec87d70f3a1f843d5913d2a6e22bc0a18dff12f122be95b818707122662455c81f110d228e451898c914f19144bc48a38ec21a9615a89fa89734bd48bd84b909f61a9244fc48300a922660638634912f136c26489e9112e22645078543110e20943d8801907064fe244cc543110e20943d8817a912f136c44b89e90992150c44388250f6239a44bc816107620ebc3228992912f136c44b854313d1225e40f84c9110e27a2444c39d0031221e1d883ad024212c2442c07906760572441c0cb032907e60fc876e90f7091c161826722aa0114013413787320774146813706c60cb4a4d4337866e0ed243ac6530eba4d5a439c527046521c61cc939689e30dbc0818171a29a05c201bc4d526ee00dc44384f1104e1f32433c33106662f32432cbf319521b74664440f8082103c8a148618a3608ca426c4a9094a3f9a421c35b22b121062a492ac90733f9c7f984a51fd520a64148103020e28ca414ca25020a2f4a3fbc61f28bd1fbea5c81b88f7f08d4a2342158b8218840d841ab842a06e2008c0110355015600880548b9700442e543d780220f5a00cc011003114060088500839b00440e64271802209c23ddc011287d0c26008830886530044194430580220c1217fc01105fd0bf600882fc83db00440f642fb80220bea17cc01105f10b5600882d485a30044168427d802209f213dc01104f5032e00880ca86d700441b5445d8022117211fc011047d08860088220843f004410f42198022086210bc011042d07fe00881fe83cb00440f241cf8022073a0dbc011036d04660088118836300440d840278022009a3d3d2d30e851e8e0fc93ee8f3753c4830902904023ab23cac47b2bad02f61d080bc8f1f070433e478386ea072239fc6bb0c3e1af218ac1c506291cf6120803f04751bd639d91fa8ddf0b0c9c046a5911a211c25f44418c721102188c5bb0b721cfa186c311061a03fa324c26d2062115a2cccfb302823a8a1c6c535071916461b7859082e714940b943c587ee0f12229c33129cd06be0d784528b2700f4985458b87421a920cdc411033515ee1f5857a8a1316dcaed41fd86ba07f202cc5bf00b112ae3248f6488bb05a469a42d1816a0b421b5c72b294d08fea0d823e86531cacadf430386b60c0a0c9cc2503250b06a71850884e30be4194421d86ca0b02108c36f27a1081e2dc9596840b16e49a34203805a51020fec36b04e106ae2a885cb0ead06a6224865d017650d489c826c8047091ca15401f91d2158200cc75f0955004639e9157003e1cf44c58023070607f40d4862b0356004400c86530caa0a7c4a0893106ea149c39c82af111223ac3c283a7065a1e5411c4023804607f614f86f5127106b6395836c804718ac329865500460a7c4984023927606b40d7802306d9044e05493e680471cb40028203053e25041ba8527055e1ce447588890c161e14a2c956e803f044c39e81ad0352008c0b7801f132207f43d38889288636d20fec1ad03524fa4051826480471bbc089873d0b32162c0d581ad0352229c8ab8265017625cc32f87bf132e08140fe88ed040e08dc6c886af051e0a34ac380c7073e258c46594f71a1e25f437c854f0045081e0d581a9047a182c359897100f6) (ReplayFast.packedGroup 6 0x10a421391d90cb60c2c036845c8523091c1cf816928365154a938219052219e4086913f057e143480e475d817652b23abc19f18b21d5c15a8cbe8eb710b4a90475798b20aa414f8b4f29b22ea2388d3610cd64aca355c47b08e6325213bc27701dd1a9619994488d3744ac9c494c507323012322c2a924c918d608f8c208b3b088443d457f8f9e47422bec1bd057a16722bcc7e303750c6e3ae831a8abf194c2ab8169089214cc212946f0abb47742e382f9256514e68c8953289ef0cb4a4544dd857a0cfca4d437b8a561e7443e837b1b69000e001816f0c8912c61b994ba895f0e74389845083f318848b94003800607e44f8449b884a540a228c5550ead001e4458006887b062c23343c9814604043dc43b18aa6059c21293070a2a0e34242827a875f0ce416c43ad8a824f1a1d5c553042e06521abc21705a90d5638895a4800f1d3c3a6866b0df2001a1a8c5e505ca183a1a7c3ad25e612c43dc40b1816202dc01342e58b7616e45c742878a6a1094983838d2a0601a40138055012a47fa0fcc1f909aa274a0fcc1f906a21aac143898d0a3a0ec429e8561107a1e141d7872726620d3c026835527ea4d842bf857903761c1c437885d0d3615e42be829f0ce90a1e50483510d5614f445c828702020d5c1d582e50b4e13da1d6c04b21a64dac5c743ab820214f439383ab07620eb41d784510792146c2ae883110661f64404843d0c562e3c9a98dd088a3040429e847307930b944db4357850e04041a886ab0a7a0b944bc428791720d44355853d0f72028c1ab83c913120a1c4ba9435055a24121e4c35711721aac1a884dd286a1ee429e872707560ec41d783c90ac24cc4419881908a22e3c368849b095e2732228c3ab075a11446e844dd86a21aac26e88b886af22e41a886ab06ae137629e872707560ec41d683af0a720bc46e8933086af14f41ab43c98a32157ca1a84f685cb0eac1d8851905ca0f22258d281171d0d4645c81f9000612c41a889f513be27dc00189830c6a000c4c1855110ea1d749c98913052e24da1a8c8b909622824507898d13a6137446f83890a7e14641d583b1275a0d441e488331032050c24e44dd931a0c6c3ae86a48963283c3ed84dd131a1f6c46f875b12ba12c44e9475b87460ad447089fa8eaf1d5c3ad867f0edd1f6e001817d12aa12c44e44793890a04ac086923889bb14fc26e4645800606822afc0030a72272429089ba8a73146428d89b689bb05841d783b10e4a14743eb88330fd912c6291853886af0eac1d895570da2274c28c92a50ac10d461d883af0ac20d5c4188351069e1f621abc3b1075e007c1aa835726610a1e1d583af0a3611cc14341f983f2274a257c2ab121907e60fc86aa85e314dc17887b900964d4c1ea85c3171d10fe1b7810706721f920fcc1f907560eb421f8dd103f210fc2518003075a12bc26e8df6895f07e421f85190a820eb4257856107560ec41d688311066207440c84b102821272257cdf7081a339a21fc5190a821c9c1d883af26610a1e2af843e83f30a1c00181a10c8a07e4291853907560ec4257849d103220cc2e6800312aa000c0be44af8d5614ec25783c88d57000c4f844af8a461c941d883ad075e20c441e881d0fb21e142588355069e050c1d3898c83f3000c1d583b1075a27d450a88e50a7614641e488311066207440c84af093a1be408393f103f22582322c6450a76128c28c853700060eac1d883af0792137c41888331032127424d81010da205fc5c792811bbe376c3ec4645800627dc46a831b0eba260c31ac2b513dd0a1e00183b1075e058414385430242221c412877f0f62061c1ab87db0a32260a2a6d2cd25fe1ee2001c00313191496a82860c8a2f1094a504381808e49aa001c003070226ac0cb85170a490e063528381137e066482482a91241145e26b89d28943152448843818d4a0e043b085170a9615cc29893ef033110263ba912129f90e061c08409094114e61d583b126ee1b748fa44a18a2e10bc00183ab07620ebc0cb85390a42128431a846f00f615344008809103210f421f849b093a18ac05586d10202041c44e88a5284a0b040468eb28813000c20483810a73000c4cf81970c6a22c21c0c38113a6000c204c4d713550e06507838b0e4e0ad429c89cd11b215141d5852107620ebc0b087d9102e12743ff8003134a0eb41c0814108de102229cc5170a72000c4cf846f075a436229cc521141e1c9c28b83ab07620ebc46f81610a8a1f6440b887d0936127436881010a4a14e450493772b4a4e144ae862b1242509415788fa8a7314c40b0800307560ec41d7876325121b44979849b1bbe205c3ec85390ae518d623786348a9b0eac1d6807b0811145e28b800309c1145e28b8a0f0d4a151c3b09393053e24f228bc54d0a2d128625088a88a2f000c46f89ab08de18d428b454d89921534292c525117115362a6852113a515362a2838b0e4e0e044e983af076205843ec8817100e14c426480030756126c24e86d10202050ca7e854d0ae2028c3a1843f08de26ba2a6c16107620ebc2939395116d0a1e2a18887239a39a20c4c3a10031000e322818900061534472852f25ea26340018763050d15362a686450d5614bc2b987630d4a2632355c189141119164c684c90f26149625089d289ef0aa448644a187560ec429281050fe254e20c4c0030312)) (q (ReplayFast.packedGroup 6 0x121409584c6865f156c1aa823327fa1f241a193bd0e0e228c15dc117113a1ee433580af26c20e0c1d5423386aa16149de85370e56154c0b3818b112e121428a845f098e12fc08c82bb09ca50bc3b641f38a7a156c0cf825309460e2c43681f30ed208cc09993fd065e197c19b886f0fc21f9c445882727221d3ca0186f90cd613249d89502865f04cc2a98485114908ce19782b50465197e334838b0a7a06440c5827b0d9e197c37c93911126209c430856308f632745f08753191d197e33486cf071614f4a57887306c6092c315865f0f4a0c9419693d510ee13242614877803e0ad41b78bf68f4b0d0c10346cf8a7a52bc4398363049618ac32786cf0df24e444478893225e209cad288610f9a324a367c6cf03620be430086ba8d9f120c36741f38ab6067c436855310ee229c19b83490ab60d542c293bd033e22a49fe81f311561db434990b30f4a0abc15a8aaa91574ff48ea81670ca622ac098818d035a06cc05a87b9009209b2455c7fd06ba2452454c55b033e09ec06980b50f724bbc02488a90eda56f2454c65304d921de2ad819f0aa621dc453c4850256229652e84c709921be442948778ab6067c1aa8585277a21b41c5889727fa1f24452888710ed229608b889d0f7219ac0579361042e1324127489786aa16149de853704f6225c443876d0231228e00580b5037e462ca1c87b8913b045c3dc80af042e4aea44bc3550aa6062c13d88870eda4d5c32c86f3111b120c26348878ca621ce05a81bf04d921b62ad870710da0cdc43787e10fce222c413939128061be426480d7083d21be1c582af074e0dbc1ba8ab290db091ca57886d073e032c06783aa8e0f091c1cf816706aa1c1c0d691d510db04aca024869a642297242ec36f28ad196e057865a8e0f059c12383990fb61c1c3b6928926ae1e4632c86f28e0f194c4078b8f0b921bca36dc2c3035918be37c866b2575166e64f8c8b077632c2222c49114c50d569448b8f0ca61db21a9c59b18990cbe364832f053e2daa197c38b0a7a13543e6885326c220cc41e85d9225e1e1414f8b7116d20dd439b873903761b64369862f12521c1a119c36f071614f43648445046626d46088b9519260cbc1a98355278e1b6c36a8790888b0dbc1c5853d0672135400f42338716111411948578a7a21842b084d5187520be36e8a629037099413685b926651dce1988772900b09ec098875b842e06cc3ad47dd802e002c08b475982823ee207ac01d01ea44023abcf3301ba3e32372d5d319711916aa69310884f191405486e5084e4d7c3ac46458152109c372876326be14bc2a485730c8a1d5c3418abf0d76182c27047d9889202ec32e93b48dcb32f415a8c568abb030c79d42fb884a477417d44298ca22e3c0b38533084a155c2ae9310884f1f74213819f29b210a2355c2c306551a6e18d819e8cb702d40134427884e196a0acc10702b1109e2138c53056a32da213c427048e1b94054872b10361a6c15a8cc107161aac52083730a3e0ddc3ec8bf128ca452c60f80a3066647b2355ccc1015216843558c950a362184a9988310cd6222cac3880527211a6e0d0881b18b6109c12380a90e56059c29b85a1187a2184418869b14e60e7c3b693570f4e196406b82308cf30e841238167035a1caca9393ed227e515432c81ed0cf1206e0cf9181084d201e32c86470361092619f81bd057a0924a32480182d20cfc0de82bd261e0926a67936929de092408680268d57169c3554757855e0a9c592465b8eae196a322c645100120166609349183d14ae295817728151b963728abf05663152401c31d0d964c52400caff053e2c923ffd51f22da21ca3abc2a9055a315232dc65b1649109e21387571705109e14f84268f9f145436684888f2319c433787cf25c516063c88580801300242c047f18a3a158c8b59384815302a466147e5811a088a054c0a90fbb315c3acc2a9169919d629195a4800719d442e80028dcb0ad41578ae281530b6462b842901522c9c3ac819905b210a425080a88d0316b437288690d011f6e39791b48eb3065c01187da8153315c05482d908521d641578a8d198a1f74ac48ae48fbb0dd40e48c208fb70dd43ecc2b5055e33045458ae30392562460f47078e0e20143404759901a0ad465e40a98852091c8c282d90852315c0cb918101ae0e7c12382b5055e0a2c64a8cc114822b8c0ee80a90716307c19987588c7b18f43e7c85700051d5e15a8ba48e3b03a4680400380061f722c0c0030b011a3600192ce8d03000c401400980060022214c42918ad1906a09936b232d162e054846f09ae190222ec39f02d21954123941b22aa51543e880b9043244fc33c439d81d63bba16fc39d0ec2523216cc2df1976314c0be8bef06720b6465142df8342067c62b82df055211742144539848e0e7c0b4872d0ab2162c340868d06da4584365831d0e39117606b9405292e536434182af0d6a2a740ef81dd027a064c079950b02fd10a614f8ba685bf1d5c62b81a1033e117423d8473192a0b7c1548b4a85bf0dd4a6094350c56040465284d5006e01345f88cc105be10a222ecc570552315c3ab819f08ba035c1cf851d0f9e0ad45a58cc1048e14e23e7d1810cb70ad45a5445d856a10a614f8ba4884f0a8c62a42df873e1cb489f824702d25154987836d0ab202eca1a853527660b7c10e80cb04d6) (ReplayFast.packedGroup 6 0x43fc34b9102816709ec059420d82d655920fac6f30d8a12f2008c01126dd02ce10680b3004d07162de83d4834f1cb4123878680df01bca1a40ef8a6a0ec2049c8f321f501be29a80bb084a024a008c55b033e0044037887501de200457340ef80de004443a91810b4e03bc23d847308aa0a7c5cb40ef838a004403780ef23b24ff40fa865f00aa0d0c1a9868681df159441b878b0022169c178806f038a092c2a8855b018e034c0c581a7014602d432d80ef0956121403884c7251e0b942e541a780de071400884ed0f72062c1d1855129661c4ca9d868b098e069c2418049100e09b2276c06f0316169c178824b0aa2156c02a834309da50f4263868b09061e940d8908f06a60b9494744ed8e121c3c2e58807171e1724136424b8c8e16145c741c58ab6067c008806f07461e4c2d382f1034e02d40e2810f06a6013a0d3c80505a901562768867181500462ad819f10da0154573885900de0044a5884ec802321bc037885900220e8c436866900aa218c34a84c90e92156c12991810cfe52c422894b706861c2438782710b46119c0d3824b18e1069e84b9093212a416c30c85db034e19cc42d88550d1a18ec36a86d317d121ce26a8b9e90df21649f7806e90db2164037855b0f46067a431d04910b120be4178a8690b3156c0cf805515ce01bc400d1810f7b0ad43dbc29f17611896364911089db219c27641c7826a04b401340558ab6067c037855b0746189402a81c710ce114438984ed86722efa0e3c0550c4a01bc1d1855b056a4604228871309da41240e387e7104e1594239875b993e2f8c01b8c90838f0a7c0e344ed8746156c22887130686154439681670ede031485284b50976476422f909b0a2a11cc29a8be1193a00dc64741c796f606ec5d940558c4a01bc3ad805523020a7c0e34357866630b20e3c33316f50156037875b0f2618941d1855b056a114447087090ede30ac062838500aa0d5c0e38ccd09da4f523adc3a30aa252cc38993fd100204cc27182108c4b18945e68c6b006e3132364cbcd18d61b74626462580de0e8c8c088e109fd0d5e05780b506ad13fe5c482a318c9115623d8473188100461d186430c9e172c00886af28790eae44c8d0e8497062c1e5423386c6507a108c2bd06550836108802683e716ac6fc41e78cba11243de826a80df01bc0f3930683e3039406e8f3a83cf07cc03793b30ab6067c3c9827a812711549f1845880df156c0cf81f30f26154c119809302f202bc05a802704f60b549fe835b06ba079c1aa86e90dd607c403781bd1c264d5c3b682f908cd07c627293c9097e218c99041e7a7fa154c0f88347037a079a0f8d477110222320f3d3fd0aa60bccab380dba2a2131a037c2ed068e01fc03781e7100e099a049c2330ab6067c0f987930aa6036c3dc817f0ed213ec0f887b7032209ec0e284c709f217a4049820d06c60bcc8bc85f50b821af2106c16728aa51ec13841f182fe13fc3dc8167052218943179141038a092c13640db8466156c0cf81f30f26154c08786250eb6139413d82d527fa0d741c1938d061221643648769075632842398f911e76036c769841100fe07c41a3909b290a41b487f820d157521663c983550f7a09923adc55b033e07cc3c9810f04f6156c0cf855304664ff426184bf2642120c43147539f9a401c0a1909a8e3b00b4a7a4279a74e0f1447890b6849747ecae242338ab6067c0c582790ab607cc0cf818b0465024e3498093049509161c5824484f307d40bf84fd0aa61192122c39516e508ce087875a83eb02bc3a941f38ab6067c0f985350176169c0fa90490ed613941d8919527b634c4206871c83e707cc2ad819f048a07d41198279280a215a119c19f0aa60bc41aa8859098e1f2438693fd07361bcc11982e5251e0d4ca64485986aa142c24184850de60b94a43928f06a609ea0fac1f30ab6067c122940503ea09e442bc29f176907d60f9855b033e0914a02853706aa4ef442b93fd0736034c2558233016a0d240fa817f06420124a8048578ab60d543e484c2848b156c099818b06861d6c05a824504f21da41a28f81007a1eda122c12b04891d6e098812b0eb512ae255827a8f4b13ec24288588f3746c401e84188c4b0e7c44144efa14a3fd40a48eac868b0ccc19c8bc284f32f446288c6f006f041c01b42458262062c15d80b506a61a220f9c55b033e154c0b381f30a6a02eca1a9049068a501413c8485048a126ca9586928957121452e4345825609e68d89194848b18942554211836636320f9c53d0e4e156c0cf81f309de146428d927717ba0e2c1b7833909224f1c3f0866b0f36046c099818d0316304415c8211068a074c1228279052a2e523cdd405053e2e5232fc131025606cc32f4753816a085a383cab3067a21ba32fc12b042e045c057817f09fa0282317c247295d0eae29e83ab10ae20c4445874f0c5e1d321d5d151114900ae2db802a86a702d4197c03d0f710aee08b8027015e1ee2125c24b04d507ce0f982bb15ce2f341a98c6a857707cc573855b033e154c1aa8707065e1d4c9fe87c90cbe0eac15d465f8016197a3a9c34906aa4ef40cf87070aa606440c580d303ea197c13d8485098e1f2416183208cbf0d549de81f5069214dc05a87b925de012432f93590f362b0c367c2a31549197e39d826c865f156c1aa855304664ff43e4832f0757))) (q (q (ReplayFast.packedGroup 6 0x4514a99883d0e0a19ac3c2851303b20aaa158d5871565076602d8861107a1e1428982a903b22c54430883d0f0a144c27984270a3611cc8a28705177e194c430883d0f0a144c419879f1a1213cc213851b08e622b414f8a2914c601e45b741d980b6218441e87850a2620cc897851b08e654cc33584f3084e451438286f9099e0aa41c5853d03b21a34583829f065a0cf457b887111c5076602d8861107a1e14289851b08e654cc33584f3084e451438281d906ea2f0414f8b712b0e1c1a0ecc05b10c220f43c285130a3611cc2798427099e0e2c29e801f053e0cb421391450e0a1be426788ad07162fec5df8445066e07645b742ab8a362fd45df847106fa0aac1588b6f162a561c55842c5855a2cba02dcc6d09e6109c267855b00b60d541e484330589113e1568b1a88671cac3b684df033e068447693570b2a1634311871728ca181488943c986aa016c2798427277e156c3b683c926de4a2490f93568793133c2398244877f0af419f94a5060a48da162c47309e6109c267805b05890d56279842700b64c6cae488611062222c9a18c0b16560a9c9ce8ac4858b4efc122cb2b09d631aa091c24700f21f6c327822104325392049c805022d01e6123839b02ce45543e880af058a0db414580d110f5016e9b7825309e6109c267855b08e621844188833111644bc03c876d12060b2c122853706aa4d5c21986e92a5a201c26f8093219e067c82785cf07be14243d991e721d2482c091805b2012062c7ca42458ab61db421393430a36133c122827718121814606892f27e909de0b3914109be38a2122c8cd171101e643088370f1611cc9b784f3084e133c28d855b2636240c1488245120a1cac1aa82490da22e245628c4d072a01e422783bf079209da482c55b0ed22412122c605048a4fd2482c427099e156c26f847321f5240e9b7855b12060d5436884f3084e218441988190a362f34acd8c4c92072f34279842718d601f462649018df21a7a47fc4391cb9208638288208c0b181460548fd987e1aea47bc2a9163913ce27988f7002223ee1548b3e8d4b0e2435248f789e6310a47ad25b2b663002465ca3922c62f8a0acc33102b113ce98d88cb09e61a44a3044f389e60aa427988f5002223da47cc2b5185523de15a8b588fef0ce45fe44f388e623d4279936f263600442a988cb0ab61db494493570b82198c06b87f689e723dc05584f318d523de0088b2a8513154c14448f5a6364f4c46548f3809208f2478c38b152923be0ee902f1fc123b629b9357092e073a475c02d05891bde9c28c2c876b2fec9c28b1486770ed419d86f691d314fc26a88b28137026c892944491cf147464f4007800e1e72279c51b09e523965d993851605238e54b938515651bbe09986ef05a9216626c88588b6f0a641518b5c814306cc05044f1867213c201ac5b70069236602f88d891930a7c46445518c9e1542470c1330b91173626585cc835716ac0d5407d899a01f23bdc3910ef50c5e18b95b0870b0e241c248df8022109a46ec06325b1236e1238fe08d3f0e6434f480b86e6202a332c3890cc923662f08d4a889f133c22742d184c60b423bdc1250ef522b62a188ac91af031c990940e91ab194c3a3444586ea14f400f9403067a11123f8c51d06ea007a39bc33906de007a06dc54f01b5073e0e78742888b111452644f78d5e2e3a222c375106620f489787852b4a1cdc22284f7074d13ce3f893850c7213cc99e48d1837630aa466cc6506fa31b2465c0112b920044ae848c985460a6459448c7853e2c0a462d44d1719230e18487b88aeb15d43de88c185462e220e8c1d1009201143dc432f80760cba45fc54f269922f6a8288b48d1b04fc00f42c5848e0b120eac68d03a922ee01f88ba802706f49ee88bb0476019c00980af0f4922ee01e94cf29d1024e2ad84e5012522e602083d4916f1134a068266916b0b943064269a86a02ec134489da9f2119a2e8c89d0985017688290071e7643fc836808b19da174413a805c9163153c5218f36915f181c0d8461f8c3e178c35686929157170417948779f9a401c0a08ed2873b560c07680e51cd507c60f8839d10ed1e2616795de858b07a416287888b3b01a48c442c5858a07ac2ce41d58e5a0752454c5e50985229e1b180ff036522967bc80dd1e2d228e2de887e8c2b161c30a40e19ef20384750489d89061c62446c65b02f21bbe09686ee88cb153c233846525d610ac4464899848208e42df9220912f08f495e918a911b17a490948838986120c911488180f2545243bc1f11f2121be2f1950290db578475695e521491d663ac8ff490c7091c9ae915490b7160c7ac450f8a1e1a3242cc4d518f9215610b84c2900b05ac8cd4801a67609b23d2c1bd28d6452a3c3c66725991c3e3878e6b01ce3bba3a4ced901c23e52387c0e101ba397a36ac1790d0912369168069098509a6132826909191a5eada95d5022d09a613485c504c91a36286958b06d90286013865b01411a2e20383fb1d611a1e0c6824e8ce704ac16445f38be61f3232fc4130082106a324c2f9255918ee2f2841a85830f342e382c08bb70ad414f82af15550e161c5838514dd0dae1dc845683f307e41b545c98e26130a2d1c4fb09061d0c3c891728aa3181c35b44ed853e4ddc5b744558172553c32443b18a9e0f2c10b80cd29950d4e020918e8497) (ReplayFast.packedGroup 6 0x13549b0958d0ac24cc433786710cda20cc48b879f103204140b9849f093a029436085b30b010bee17d836b802216da17dc0110a3e14f417d80070be60d861d48b42800f14f49db84c9072a14f400342fb8022147c1d48b5b072a4eec3ce888b0ca50bae0b7819d04620bac17d80a906c20dacab18c5086d7147c5b184cf0b5e1954419879f103232d4240810502e61274051836a833b155c0b4855f03390d8605483950aae147c26793610cd64ab217dc55702de05a4129819d015214ec26793b685d70044175829916c10bae0b4855702de00440ce853d072a0bac5af85f316890bae29e93b70a7a1324003c007277509262d6863c84630a7c5b7823104910ba63d18574849b14645d0424984921e8c3de4249853e2ecc2ad8769176a0ad45d8824914465574824805a84930e2c29e82b517620aa43ff8b0317320abc95f951b037a19aca4493248467169c2ba4231a6de079e17d85750852016a0d4c2310a6e1cac0b4865d08924f8405d943503521b8437486eb2752043411982e905d609242ac836103ce52dca82824d03650bee2d3805a833b14cc3a294cd2aae067417d803b247d194e29e874f0cd6126a31bc1bd0eb918b6086937488ef136423b41fd83fa0a321dac62d0d160ed2316c3f50802100c75a46239d9a226c1f78eba8ba7219485a45678bd206c229cd4790dc909de2a0827683b31dec09284cd03b1125e24b93168a370b9443f45098e96107a27ac39911dd074629b938703a113ce19f82ee89db178c45a44eb8c9e1af2274cb7d01e1130e0de914b0f4a18b4a6744b38dd207fa238c52f039d111626d8414888712fc2618483244655d21e4c6590b761d1a1dad0c121e60ff476643458cb21e3a18fc24707321b6a16cd0831e4210dc84d42b790020d8c45540cb91b618bc13e405b852e0adc065936f00b6156c34d819f1886110c15a82af053e2b5433c8b9681970adc14b805b068a032c62282b50f463272065c05b052e0ed42ad84f305b20c7c28e80cb107a1e140dd8c42863f133c29d8c1718021fb4418883d22561e1418f829f16ea3004275853911ed0d162ad84f309660b6218fc4cf079211141a28567037629a215bc4e9056e0a5c02d847106360c7a275c8f9180113a602d875a89670ed402d84cf1502305447395b288e721749e7882a88e3016c1da84f300aa11c45f18c430b222a02238cc1314fe2f7c61e811f0a7e0dbc3324445824a048453443c991ea29c21dac05b07920ed418f444385520ad459e44338a3a56921e4d31b26de0a5c02d855b188610cc9ff83c88867310c1e48c43024623ea1e4c29f17310ed64698296870b030499f8138856f016c2798a390a3e0adc64b437d820604145ee4345950639a462242d7899e14f41c8870505ae13a49fa431f98860ad464d4297aa8a0a5a16bd343024a208214bc05b1942016c16b831f0556133c065885310661be43828819182a32441578ad70d3e0df45cc8297167d0c7e16b805b09e6325c065883d0f0a144c5f142d780b6310a15bc0cb10661e7c46542ab89e6016c64b4293861205fa148c1250242299a13bc1250e0a451a0ecd4dd02b1064e244801d002e0304461413f8dba566a091c39b02d2048a065c53b0ba5016e9b7805b09e64c6c09f94bf019615d4a0286bf01ae0a4c18f883b03261ee2065c05b2636460409f94bf0f7a032a09fc05b0ab609dc09f876f22f615d209fc2770196016c98d83a30ab6114428d84f3084e133c29d8561107a1e14419912f0f4604fca5d83b509220e1c47286b5280a0c7c37b81d884ef032c02d931b0a3646043de918109e6109c267853b0ac220cc89787a3053e2ecc2768b9e848b0cfca8941d996be06ec59040cb8196016c98d84730a3613cc21395cf0a7615944188833103a20249b781d906360914a0286bf02361be425993f309ea2c8c05584430c6e312a122c4f300b64c6c065936f084e573c0ec831b0ae90766239853b048906b61568b2a8197032c02d931b0ab607640d64231801a002c05a88c283b321d40d040cba636016c27980cb035b460427f40cb88e61e8c46f84cf0ab61b2426f866921ed01e68918cae80b7016c0ec83b700b613cc213847327ee20f43c282af0a764dbc0ec807910ae06b498d82910556091c0b3839f28aa0a4415a8aef19a218bc0de872b04ce44fc32c80cb046106b6123847327ee20f43c288330f8e146c4568167068a0ad413b839f070a06b415b8bfd0a6e0dbc42e8c2b101e0b5c46a4385870a2f0c0dd8bfe870b2174a6c8c2a84ef0e142488a6480f3016c279842708e64fdc1578833225e146c456936f03b20f2428d84332afa0ad4577807904ee18acad28af48867293cac382b50d062a421e4c05b03b2215a1bec2bd067e06f4176955f26b509de329807883b3016c28d84f303b211cc213914505521c149b78277164213cc02d81d926de09dc157851b08e6451437c82a9053e0d561aa8b0284ef2184157851b08e654cc3358427228a1c144568277053e0df43958b7b14da2ae41cf862f22fe44fc065437d907a1e1429e8c2d16f629b414882aa84ef0abc213851b08e622b414f82770e56059c8a08a5f04922ab213bc2af053e109c267855b0ed20df413b87bc86fb1da40cf8291155a137c714824886ab1a7c5514337837a21aa155c3752be623420ecc05b0a3613cc2398861084e)) (q (ReplayFast.packedGroup 6 0x569c058413f806e007c15a8cce825f060498d4037806e001c00f8297009b525c98d4037825e08c401b853d009a133c46f847718950136118853d025e14742b0883310320de4026862b006e1ccc0c7801f052e001c62587951646237c12380bb286a09ac229813f009200b41cc8092825f31ac00f8297025e555c0ac8427003e0a5c0c7855482b31b442658c4c825f04bc118853d000e080c213821f18ce30344488c4f0ba211ec2b184d502b229e210fc18f003e0a5c003931b0163154c1cf872b0a6a059c21280ef280a0a241068515069e04c410f91d50162120c22d85c104e5080e0978231003e0a5c0038453181a30ac2d0844e825f001c98d82032636007c0c7855b0946133c097876b0b6d04be003801f052e04a606b9405060e04bc094830501620cbc3444231846200dc00f8cb28463007c11882970ca631ba118c01f046231ba0acc8350f3254a40ac4231803e31a400f8297000e168416240038c32000a101d5a7084d07ae0b381ea80b7091c1cc87db0432016a0f5c0cf0d06016e12383990fb645840f588eb0442099a003d36f2636007c14b805b08520a84003824d04060dbc19c823110e614ca118c2a12636001c00f853e80b7016c29e823305424c6c003825d046220cc3cf93cd071908c615087cd0462158a1c6c2a1144508ce11988df0ae908ce98d805b0a7a0a8400384cf04660934101838b0e6d08ce00f8233052d016e02d82a18ab606842e6853d0766007c14b83952636001c1508561256619ac3ef88950f0a144c57342a1803e0a5c98d82a10852412414c84508543007c14b84252636165c26484cf084e0a840779503260e0e3439886930bd2033442a42a189a60a8442c45978b9a14f41d987cd0aca11ec14f8c4a87674c6c00f82970766412421485cd2636001c41e87850a262cb401b829916450ece2e6883111164c6c003883d0f0a144c1d9801f052e312c01b859718cd17362e6931b000e00dc00f829f18a117362ad81a1003e1734669801f052e194e214931a8997041c26545cd803e173463782b519a1173600f82970b2f169c464453f976e00dc5d1420384062e2c01b8b8080b72ed400fc01f2636016c003453b8d220e849be45198d7e1a44329405b8fa6016a265c5190b9a1204265859688ef1e5459143bf85522d6200fc55b0342016c98d801f0636169c3e98574803f007c98d805b0fa600dc6268387853e2e7a00fc05b0a7e2a4c1df8c6b06de0ce41c383a70fce209c9b7853f1526007c02d872d08ee03bc645401f80b6007c1dfc7d31765007e6358cc3099e14ec1c383bf003d14fe635836f0ab614fc2c886a5198612bc616465382c6210a321c54f10d21a3c17d463f8cee4b3231ec7a10f322212312c065027117ce393872519a50a76303829c8ba330344748c4e8b5b16b4636413f981a04fc60145b78cd2137c31245ad89461812282cb05118907e628281f882c7058c2d64539aba614e2144c68f051104fe291813e8b6b0e6c37745b398fe30d21c9c38907250c7e0b5831e8353080c5b6417581fa06a202ec17500b916be3cd811689fb501445841f989fa07e22d6c363100503d60b580f48b4b16d43f7436b8e5e1e9a0e6c36b03991606385808a8abf2fac3ca8be68ab3156412c8f0c8ab31694826442380d6108a299c53d0a651556aab86510a6a059c212855527720f1caee4557856a2c4a2aac425117d14ce1c5801e87270e5c1c98b8c826f19ac09b451f9f8a0b4c87b44bfa00a43e425390e288d714dc9ab863f039d114628e8519168d0c0e35f86910df20c0a224c6832a05108e3f985e70835063e0c7931a877f146465842139d9212b47704175842605d21dac3b5253508fe12393eb0c8608fa1d4c3ed21cd0d8688e90eb095a402a1acc2a91541067601f946882bf06740af41c383865382155cfff095a43620c7c05b031e0b2ca4b8202831f0b2c10180d70596080c1ac936f031e508c1df418f80b60d8415584a32ba6156c26f82cb04064dbca02818f1c5205a429a84250a2a03eca75874886d7180c30481b086b30d641658203280a0b2c101836122f64dbc1b082ab0946156c26f95d3052e4ecc985874886c3016c16582030ab61f4c3b642ab8556109c165898104050d6616580d704050bee2e884be85d7246c74042c985922a22174c72d0aaa11aa164ca8506b2295214ec64d0d7907160e2841a84bb147c28c8a20849b1474126423188f62e72101c0072635079e12f825d08ad001e0038231171106a636682c8800f001c1188bcc833b1d640a681471f4905ce11d873d2b71057e7428ead028639da052d4450405023ea048b44800f001c17480110f46156c0d0805b0ab20e8c3968169084a06a429a943508a2145408692c4800f001c118805b011e079c151819d1459023e636936f011e1e4c008839500b62b9c596851d27664d84335827b2a95023eae7805b11220e543884007852e08c41758007011e0a8c634408f884a155c217851f02be05a4393853d072a029417d87330e5614ccae9851526c256342b0847f0cde19b441993310f3e20641b086fb195a04140b993a1093a023c2d9829d08450d8646f8b4a85f70e5429e851f0152133c9b085610cda20cc3cf8ccd281232b2052c53d2ba64eda003c55702d2109417d872b0a66145423f836b002210bc28f815f0e4e14f41ca800706c2) (q (ReplayFast.packedGroup 6 0x8ec18e922881b706840be805f0a6e02c49fe80db08ce1f2427b83d6844b068429b841508260cbc30595692aa204c4127412f89ca0684077805f05e214dc0be865d016204bc1128b8f11aa1abc359824d068604cca54424d8d9a09cc154837c844b04bc2d984e5034203bc02f82f10cba02c439d93bd044a41e484f824d04ba04c41d9807b0a9a3a8a12ec55305f509360d080ef0cba4ff409984ab1fd60cbc751859900f605e4214843b1e31089605884e50342017c0be83430692569c9fe81330956221c119412f8b6613940d0805f0a6e05f432e80b10aa605a494490a526ae4ef42c283430c960ca4099824c80bf05f432e80b10ed2001c334825d06860d2417b81332026017c27285b30b6d017e0fd869509460f7c30590ef2236017c6ba85d5092a41cc112905681df0684058812f01de1cac38f80070c3904be0d080b10b920d0c29a865d0aa605a427285b31b8604bc241834f04e616243e9821e869f10940be85b70c920d3a2e4c425034202c409984e50b6617240be85b70ca20d3e1a7946e8b6f1da4003937e8ab716dc2ad46498c9a19220d4c6e103511b8e23b82a308b51b8614f85008db705e4abd830884eb417c13a90b084bb1da412e46cd8d9a41dc83c840120f51b36366908f07ee4272366c3fb07ea424215bc26d056e099219ec33f0f01086e20a8612841f0cf46324201841e419c1009038841f086c10790188d6b188c1f58ed485c7022c17195af1d2d188e20383a908020fa475f43a9880a100c1d444078c46226c20383f121b51a6e34d8ac48d1f23643d943c5909a422a13cc52f079100963478279078a009219ac33d066a302a34fd07d212610dc78e469b867a0ccc55c468f84f21a3c1fc83e11d7d1a3e75a83ed21751a3688f91190d46441231ec38b240d14fe5c8829f186d0c1618294d7004d113e289844f0a7e114c26a46058c0a16b462d4187820618f489e410b89b6042a0adc545072e056c0c344c58ec61312322c52d0c8a504a345c52d262119e6800909102863f1a0a6c6791f463fbc0a68e828cf319e47db81411d4d19e60a381431ce919de7e8900b028642a2338cfd52b5a42ba337cfd72022050c85942eb8cde0bac0a981511cd919be73d8feb029e3e72336c071034a0fb41fc90bc8ccf41a47f284ad20e91996090812514d50bb61b3802d05d916de2e885b70ee606a232ec2730672196605884d88ca716f4320c5c30d790296a2d80a5047912568dc8494800f001c43243db800e0f6a2e9c007155117460038bae8b9b001c66445b7800e2de22cbc007177915960038c068ac7001c6144561800e30622afc0071891156e0038b9a8aaf001c6544555800e32aa29fc007169114f60038c528a67001c53a451d800e3182289c007162114060038bc889b3001c5f944d5800e2c7a269c00716a9133e0038a568997001c5a9447d800e2baa23dc00708f911de0038bac88b7001c6634451800e318a227c00716ad10ce0038c828853001c63943b3800e32121c6c00717ad0df60038b34869b119c031854c860f0bec33d94a88217151408543018a8a0e24199811f039247441a68300858b019420b4045808a561c05f82c4848b0df451e8a2b1476289c3b88a3680b73f1c1f28fbe808b236c04a804502ce091416b878f00b5091692e8399008a091c0b387db0c5e236c04a958703ba07ec17b83070ece0914182806902720b0c17e836d0f1e170c70f8e0b1be236ec1f091a6848b07741cc8245008a0c1c05495870cd605f40cb838d07660dbc19c8591075a0ad454843b391b6031c1d98c6f18d229ec623915b0f5206121d9d58914ed0e365e68bfd2b120ad45304307808a236c06a888c8593035c0cc40bf8d06561a017c38b005d011646d8095048e0b2416b8267008a02fa16bc64f1276016a164d58711b6077412380950cce55fc90d95190a0206fc1ec85b904790b16123959122a90ac63ba804b0c810a862dc83d8852f1cbc39881b0835b04fc0d68c648513001c54f4273800e317a12ec0070cd2174a126d3b1117d08ce0038b008463001c56040e181c203940768e62836706cc32d8264843f001c5d54203905e2a4a0c7c007184d05f60038c5c82b31a0c06a8466827f0ad41df41298a921452058c00702f9013600386e2806f1c14536401f8ec6233a008c07f0479001e9b7801f052e001c98d9497263600dc0c7801f052e004426784d509b2237c2138bed17a62c3c29e855f0e5603ba008c0b1006e063c154804d0022155a026c1290a7a02c41c5804d1062222c3a7866b05520abc419912f006e063c21382d70aae00dc0c7801f052e001c12385a1017604fc9a58432827f0ac45e041298162007c01b818f056a2fe2058c037031e02c426a8bc68163063c01b813f0a7a007c2ad8bcb08f602c43b58bcf2bae2c2400885b68163063c98d8007003e0a5c058818f006e001c00f8297263604fc21382d702522ee209fc01f17a104be21292a6809b00dc0c787cd0aca11ec5f34037803e0a5c01b804d000d00de097803706de0ce400f8297000e04fc29e8513278e1f8c3f3866b225e209c3e681590022080c16480d72921080e0ac818f003e0a5c003855b0162067a0acc13f0a7a00dc28987e7104e1f341c5812f0672007c14b8007084e133c22993f70fe2080c0ac847b195d080e23d8c1a82b311ec0948a848163) (ReplayFast.packedGroup 6 0xce41c4836f02c2001c36e86d70dbe041c502829f176620342f98cd30a8a02fc61682b9298a22cc08f81550afe1eac3d6848b091e1ca403980770e061e343eb80910c36002205fc0030dba1b2414f8bb305520abc5af80bf15e106c66588003000e1b242888cb3101a0e1a001c003040606c43648177853e0aa45b794d91629000e00381b117f61b240018a2902ee2ff43b0917b053e2dba0bbc37503920a7c5df8b6f03d60aa458a40038d921a545fd8be90db21b4c291837512b2001c154829f162a2dbc0df880d177e2ff4a0381770a564e3c6da85d9000506fe36481bf03622dbc15780bf026106fe14f86c883631b240d4c2b517e906765fa8ccd0dba32b20c7c4510aca06742af404d837e17341e9845b034201340d882330162063ca5181a9055214cc06284508353133c02f844e831f14041548512809b067c02694d9016206a2026d4d905960d0c43a865d00be109c026871b1efe21147f98125031d06fe0df85cc813f027c1b641bf833e116c0df831b034106fe02f80b101ca1974026871b068642620d8c565055213520d7c289046106961d081ed03f906760ec805f0a79061e203862307521ad475e417f999e4d24615413182522bc2095c5870b3d04a656f86dd156104662968425025103d628e817d05520abc26980bf08f90316229805f084d026e04d814f028a394a04dcef10292394200cc4670322006202ec29f1725006621e801900be21042a98169280a1ff409580d3032e031423194a90136142c26d820b00ba3f742f281f901ea18342df881b2b6e03e45bf40f581ea1ae207cc66d034a3ae41f08ec881eb17d42f284db06c618ac2fd85b9044249bc3868fdd01ea268c07c82d9249e560207ccc3318f213a451840f5ab024bfc11b8085033a1d4c02a81ae80bb1aec27c855308c6142c105805f2952136ca02809b224a034c42080f900ba0f3ca71804101ea14fc03d81d11da503d6346824b0d321a7488b405d81ea45cc08c825f0bf617b402e40f58262061c08a88a7037e05fc966880101ea08ac02ec05d03a22dfa0c3c1bd02fe4b3497f82b682ff08f4121831327c904c60468025084103e60fd808d09fa2202052d2cd23c10066a988018809f1804457401982d20db402f855302fe15c42338463224a031406680d301ae062c285820b0d960064187834727ca0d0c38c830b0bca0294a7486bb0ae900660b4836d00be05fc233818b0aa6118c285820b0d96035c06980cd0ae2031426d84c9032e0064420804f28ca0c2c37393e50e32559c2f28131011a00940af871d01f22af2027c6cb08ce035c06980c500be21042518115009e48949f280550e321854007957f0bca0f340428685004a39e44148faf1de63ed42fe8fac809f0454365846701ae034c0628553224a017c42084a305ee16d438a8319036203d4027818716ce0a7c5e24187822a061c19d86070d75061e0d78752809f19a408a804f030e01ec0d78ea11f62425c0468041007e0b4c3038498830f04544148faf1f5235d451a8187191506be237807b048a3ebc73783e100823eb2027c339009e30e207ac1150cde057c3a992cd008206bc5fa8c9b01ea0b620d7c69d0d3219dc2dc867081eb0ce402780f482ff119c0c594a88263070c8984019a8c2006207acc3900b70ad4643404f945e31342c58c42803305a41b680f5057e5154a32805f003221042a984a3009e094c9af846708c6449406680d3031609ec2858315025652a4014820b26ce1d0423884db2a9206bc8ce82dd0582173c07c81311346074433c805b02fd07462378479193505fe7dd81431fed016e1f283f700b6050c7fd4131826242340bf907720fe40840f9905882ff0f948f487f90f6a20b48144131a1223fb4844907b20ba40941f0868f263d03e60fd87e4809f519402f8019009e017c29788410aa6119c23191250316142c095820b22e61854331404f80be065c42080c302d20db415f945528ca006429785530ec615cc2338463224a4d9c8b984db031609ec28586eb233a0b7417094e30416013caa481af250903d602f852f02d20db42a980f501f215d43b184630e8645cc1b5821481f3017c2a9852f02d204bc098813301f2143c2b884bc826304ac02f412f8e8645cc1b5879081eb017c297858f277a1d0c07a812b8ae252a207ac1330ce503be19983390b2d036e14f85d0812f0a7c23b405f8cba02c402f8097095e05f40038669068619fc9e994b704ea156a04bc05f074603bc0d0865d0162154ca5f82f1012e13942d988bd11c20d0c366908f085211d42194097834203bc178853700be0e8c39680b102d2036c099812b026203d409784b703aa10642d7832f02fe025c013412f885a085c197841681eb06840c594bf0a6e09cc17280f50856172c35f821e81eb1cb42a981690a2a227c23640db80be52fc1399405043d017e07781a10162154c0be805f0e5614dc178812f27a6074406d80f506860d241cd860b082e0cbc13d85b5041a2014215845f11fa51120e8c22527a6068429b872b02d2062c25b8467085a085c19784172a12187c9ab40f5834205f409793d301de017c17880f5082e182c2e940f581b606840be805f01de0bc4097822527a614dc39580b10aa605a4197841104f65544242820d041610ac22f81d10f921b0c1cd85b50de6154407a41d18a6e1cac46a81d10136))))) (q (q (q (ReplayFast.packedGroup 6 0x129c7a943d3aa124a4a1e2c0e501ba0f121e7c3cf07a63e3c1528f8887a708c416c8f84879f3e347c382b91f250f3676c8edb05b23b221e2cf231e6a0c5479941fd83fa0f1407682a121c10f1676282611da10f0e25981cc877b0d644068af8877704c415786c8876b1524378924924050ece365871685330a64154829f15f90a66591829917010ea63de84fe84eb176c13a419d833a0ad4364435986b20abc15982a716510d661ac82ad056a2a621acc35915850e8e55c870515e50e4e0e18776822305e4088438f90720e3c84384ad21450e3e25383c482e30dcc0b8438d84ae012c03940bf817e095a1c3c4db25250df63af93e0865309bc0eb87c30ff60ca21bbc6c30acd0dae8958185018e411a1b4c11f18990d967948f33094e3bfa1b1c4a91df9082e2c08559054a082a13ac36304ea1b3a1b1c27515850d3e1ef85f6869b0f7c1e1433587be47aa194c3df24150c761ef847a80b70ff402d431987fe016a18ac3fb00b50c4e237805a862311e402d430f87f2016a185c3f700b50c161de805a80eb01d402d43038806016a180c4d100b50bce1f9805a85d70fc402d42d987de016a160c3ed00b50ae61f5805a854b0fa402d42a187ce016a14dc3e500b509de1f1805a84c30f8402d425f880a016a118c40100b507ce1b2851880d701ac0e7400187d600020e9c39b0609058e1b28162839f1ab415041cda6ce02c20ddc2310e8d060e14b87ba824f0fd402d411f89ae016a03dcc6500f6333409383750666047c1c781bb0d4a242c3f087e309ce32f489587cb225e060cad281cd148a031c0e78b590c724c1c64d41cf82ce031c1c780c917620c0c0d341cd88d232b2093cc6500f633341ba81cc80f73194199811f024e073c66794c522561f841548b5900f6396ca4c8301055e29143de866b03a62bb42d09129048e0a3c0de914b06b6499c17986f504cd01eea6287ad0efe116c2978cad04ee32f403d92f4839f073c632412798ca2fd41b781f3024e333c8bd87bc824f2fd46328333024e32f422d85470a8a15fc37c836f03e606b42d1807b097907ce22d875f0399073e0e7845a80f70ccc22d811f0992136c02d807b02b6333c0e7c1890f6d07360e48cce836f05ac08c419380f6016a0a6d497033101ce039825e828f039473040f983e60da2039c14705d501ae2f192b9100e1b143a140358ae24a249ab852f062215a439580f907be136c208829b039a180c01a8663243e165431081930a2900d621393570c564a240cb852f0c8e201c0e786c50d8e00d4123862f025e0e641a18055027601ac0bc814d01fe077c15d406b83e64cb473d40358a5e4d5c32381cf03f6065c15282c10a5e4a249ab880723ba191c19481cf04a60bc40cb82b902f20984097803508ce1a4c0db834300aa038201ac42708be2114916875500d60e9417b803500e6469c7d581411fc501ce07690e2806b01cc01a82d90bbe4a5c3e087b501da022c98f90b685b303b48324035a34e17742568fdf1f36482c7ed80350ff10a969449357054a0b0613182b9a9fa0ade34b8688854b0adc6868ed301d60ae402a824d1112187c15242b981c2564c72a42b783f608e41a188890c3e3b7c74d8f4f1d910a963508ede839b183c24b8d23277a54b4a8881cc84eb0abc13a41cd958a183c2c6858f056a073214dc5ff0c1611ac19d83491d5a03b484d40f98ae24d5c14d834d01f10a6e35684ec81f3016c178857101f10a267a581451ea109d6159829b170d04160828c4c84bf0bac2cc8145029239ba10dc21b04ad0966a558259028a053c73f414d8472098c0a6425d8bce009212ccfc51f3e05247384257876a107402d4215842a315a107c20f15d9051e0a1814b028e39ca126cbf506723192125c3932b85091621c9492848704ec0af4233a442119a118c52f016108962e191f0800311ec1ed8813000237ca10fc65307a908562668c4c83cb193410a81e483db1c6c0f68605042f0abc1548aa2842b0a5cad0420b84163c2412b8f2c8417095412c903a83fb3adc07690c683f33c7c075909883e703b40738f1683db42640768eaa83b30cd434d41d5914a074607280eb1dcd061e20d818700b506c634f8f13086a3c5a012c417004a016a0b4c3bb00b50446abf811082ab195435e4077867e15f202ec33307160dd4283846901e2202c31e8077278d016e61c805b1872055461c81b102d230e40ec8a3500ba0ecc9af8c8b18720754646845d0a222f620b4c16903b228d40ea8c8d187231dc0e8829f17260abc154839f159e08fc59c41d9987207640aac15514f907660cb83b283ab30e40f683b303e61d843af8c871916075463b943703b107ce02d93ef03db29f40aa8c3883ab075464387d305462e4a0ecc1971469075661c83b3101a01720e8c37327be1e7c3f1838b055e0ad4154829f0a5212c46078377071a2fd45b38aaf16164d7c02241c389f6140a0dfc09b1ded05867748ee3094e3bb20aac15500b60ecc0b082df191906c61548b3882c30aa414f8b39172656241578ace82ab0ecc607829f17260ad41548c87167220349af8c8d0f06322a094c5711d5902fe209808c8123091c29d40778d821864381868080131b241c4800306de001c19c8009196206c451f829f173e203465985450d4a12449e38c1d0fc219ac8958e2b018e07ac9d18b45054a04a2004c6c90006) (ReplayFast.packedGroup 6 0x10e464d4061835e000c910405b812a1784030832901b100e618882488007000c01c8217213616fc01c8217000616ec88785bd219216e4881860702221a2c978808b00f206c40fb805b264e3cea03cc6070b7616e401c8003022216f434592f10c62015412682a3008a0ad45b2405b83621572001c1110ae2016c08885bb0b7200e410b85bf0b7a181c304826900f20594045908f21ee0b3c318800282cb06ac9a240798d1609a40b29345193643d485f816900f10596045819302ca06ae15a836882cb43d485f8ecb0362567c79941118c0e116c0d585b90c0e1e3c371405b8c12016c27281ba80b7044401c82170b7a16e43049093218615c487a814b02a2016c8018fc9261a3b3a088c609253216fc10b808b048a16ec30485bd022206ec2dc868b04b609d487b82cf217e166c01c8003040a059213ac11f196218cc648425b8b7216f40dd868b0b7e085c04582450b7607ec39982e504f2030c12d90bf03623cca12dc0c3224e3ce42bb8f228377085c2df85b90b76181c304876503760b9404581150b66147c32c42458072085c2de860920ee423c13b9084836310ec12d8b3e822300e410b85bf0b7a16e42dd86070c1207ec13a811117ea0bbc15e861508b6022c345909720ee426464d8169060a0912088c2cb0c0e116c01c82170b7e16f42dc85bb01161a2c84b8c9b0f1204440d842758c0e16e42dd827517ea06ec3b342758c0e16ec2dc85bd0b7e085c22d82cb01161a2c16782cd1936431c7e5843b02223ce20aac155219108b611682eb00b642f2116cec904ee3ae2104c2a121d100e601c8217046e16f4304807580ea42fc75882eb216d01d603a805b0542436203acebb04ee3b2a01cc5bf042e022c0fd82370b7a00e430485b9041216c43d991e709ca01d4270420984ea430a03ac4a3045a08dc10b85bd0c1201d475d8e9700c2082203ac4a30c12085c11b85bd045a01d4104857121c909d686e82a11d9d09a63af92f0848b1b042d24217842e181c304824504930c4c64d42458b7216f430382170d16116a10bc609062108261ee85e11d2e0a8483141f9841207e4187830b1d49082683b8ea1063242420fcce9d04be41ea0f6cead21060c3c84d41d18ae2095a0e5c1cb04c20b0475c41cb9d920c3c85e409f813e14520e2d0f521fa0b6486e40398116558401c8eb083631a7c12281b0836f3b2c47f8ed6820b041451741af8d62184a0d5c2ad099506962f584c282ab3b4c15090e4829b3d846da93ab049104a612383992282024a083c4252a06136c3be8751282903ee2e188b881df03bc2b283310a0103860f1801081ab03eca8340d18732091ca9a40b98a8e44ac46b8e2a8123085c56282a71655010e1eb8f8c807712fc15584a9094a3fea014c03b01720ef402180e1012209d43b0867f10220d1c0ec951b29a603e401486d52a7902e62e98091035d010e01d83bd012200ec13a867f1022227201dc043068e076406885d304ea053401d94db29f2041c213871b01723dfc07290988077053406882750ba6010c0aa80d5034a04a40cb803b0769069626d868682ab05340688af90ba6010c069955111ba3d8c094826d09b6197c30f8018829b034413a85d303b20d1c02180e10052211c08384270e3602e484c412983b20d1c213871b017207e2083c54909b60c1a06ac7fd25964c2c26d83d30cbd034606893d30c4e091c1ac40d181a20664411810706b24a1c34180d52ad207641a3804301f207b4222849b2b45041e06881070332091c41181d9068e010c1ef80d52ad203e4750815524ce3ec4342814f0276136c847410783b20d1c083802881a305f49e9819e81730e8c15785ac816f05e403940298052076407c4029805204a405c81d90052010ca5a841500860f1c07680b71d46338c0708423012a034401381b7090e03ec2428e7b084e12a4755863b034a1c82068c0ed1d46038403480d11cf6061c74f8199094e02ec21383bd0a8e22a417d40b983b200a405c8129993206ba05cc0ed025102de05c80b715f205341ac4107805210bc0758043020e104420682091e363c4c78a86a90001041e07281ab11ba041c7bd41ab81d6041c78c402983b2010c01484c9020e038407c926700e6062c0cf813b24aa0714222410781ca03ac08381d12aa200f477981451df6062ca6d410791ba4b64032928b051100a607280eb008609a40148f7b11ba3c62014c0eb0822103410481d11e263c5478d955100c63d8c2d48029007a3c1c77981cb109645c43da834d020e06aa104c40d0822039446e803b25b23dd47bb8f7d0dfe01442ea86a90b523dbc1049419069d09a60768ea301da038409495a90ba5010e04681d90086064c1a380f91d42448474e82611d3d010e02185d3035e091c313819e8087010c1ac8275048e076404681550c4e06620aac269017603e2021c155077a0234070852d03b20f84326865112760d1c0f680f90a8e0f042258e1303ca163c376804303fa0bd41dd43e1868e055457c808d0a5a076407c9497033202dc1f083e30d790f868a1931082ab076404681550682195422a81931d423a7c15c82611d4a450c74e4155811a05541f083e38ae2061a1f0c1550d6221020aac1552a36178c308834704090f7e0cf80e11ef2037478b819902f23ec48228fe9028a423c2b88752828f051c73f40e1868e076407043d79f0a)) (q (ReplayFast.packedGroup 6 0x65ca7e8051005500560038009048e059c0ee8015101a00f4aa4872f0d96017a01ec007002a4d7c00481df0c5e00f433495850cb61f5201ec1e1044219f4114878f04321ada015d2c700e50056003800903be07743178247032e059c02a8343002a00ac01e850b0a1a0db414180a1090a02ba01ec0070012091c0158167002a07740cb862f03be078401e95490e5e017e1b68283050a119a01ec0070686015401e813b230e151ca7e9435097a001c26d91e32242000c012403d800e02bc2a384c68057001c00a800903ba0d0c02a81e103be091c0cb835b06ce05d418b802b100a033c083402b800e18bc0cb94fd286a196c1638719015e151c26084db017e021400181f8802b001c00481dd032e059c0d38175062e1afc0b18691017a15c452e4009801200ac014400980560d0c0348015007a091c12080090c16017c43680b70ecd017e003802b0686005412080090c1608e4016862f00d2065c298805f015a15cc2a3813a80bf00f4123913301250026003802b06860054120805500d200f412381970012032c44c828d22661acc02f40cb9d5a4294181909a8013001c0cb802b00d200541a18239286a113401e824710da226414691330cd200240fe40ada9da13bc0a995e681071fd4041945d1d09020e0a781491f4901a600380150056091c0cb80550686020ca1a857100d2001c2b8834309b6090a04bc0e71cf5020e003802b0686015400a8197258e03e2034c8b703d9017e963915480b315c400340518ae2057a00ac00700be14c400a808d2b5615c401e866909b6109cab4806300a21044206802b032e536c1a0824704a609bca9a80590742076c056871b012d0056003805f007a00ac12381970c5e005426d841100aa0d0c213813b0cd208ec01681c100b2020c08b880507421c6cac285ef04e201a2041c007005a00f43348197005604ec213834300aa091c02c8117100a0e8438d9585043201a202cc00706860154a7e82630ae21af4334819d1fe2425c85586a70cc90056317805f007a00ac97c808523c60a3c041943500b20d0c00a409786c2199c2eb81d70f821ed498f80971f7a0b4c86b4015800e15c4a1a8677002a0ae43a94083802e18bc08b405980b2073c33e405f800e00f40158247032e14c4041862f016e017ca83806501e60214a7e943525ea02fc209860b0ecd02fe94088510cf9017e02f8a5d00be091c01580b7010618bc242827d0c85017e0158247016e0d0c02f40b787420a0202fc0070056065c02f4083800e00ac01e82470a6255a429d92f502b21d9a02fc055010500f6003803d032e00ac2d08189016e02fc1a180d101960d14003950701e60d0c05f80d1065e048c08d935f00be1be40948a77075631b2094c2b5185611cc5fa41238972001a068c007065e059c26d8085002e1f74a7e80350ae20b449ab40cb800e065c2d08189016e02fc2a3832f01964be43bb84430b45032e197807f000e048c15d40bf800e151c04694db09b60bec45482f1017d02de003834300aa06249af8197015f109c034c71b027601a47f98291056a1992034c605056a05fa01ec5a1007a001c0b382f1006a009201ec00700560d0c02a85a10312065c2988083007a01a41e4862f047202bc0038547246253f41318b8f0f9207d2057c0070246045c0394083884e04ec38d838e80d3001c9af80b6807b0bc412b402b805600f418f80ca807b001c015831f0732091c2d0935f0a6200f405794fd2b2a196c9858069052a146c04140af800e059c015803d0b424d7c2c980af006a02de178821a815f00f42c9802b0b42091c1cc8083800e14c40b3812f05e2074201ec007069200ac9af8399048e14c40b3832706a200f4197812f0ae20e3201ec02b0e56059c094800700560d2418f8247073253f432d80d1000e53f42988167016e15c4097402b805650d40228247073200f4a4e81cf051900f60038531005650d40229595007a0344041403d805650d401280452062001c123819729fa50d40578267008a0e641238e1305ae0a34145815507b2170c012402b82ce091c1cc87db00560114ac3915d05f900ae0038167048e0e643ed82f704a6068405a8049007a012c0c7826b232e19a41a4885b06764c5c111813120be409c8408ea9214e175c01541aba32e001a0d0c3490732059c094923106ce0c820cfc3e3000d063e8b082190c9e4552001c613000618320bec60709d50596212854f03c905568eb88dd04c9001e003817c81cf01c407380ed0daa3bfa083c62f03be009a069c09d012a45da059c19709b64c1c06980d70316041c091868b2826191402380b2828314bc3b18572824712143bb411d8ab2006c59f40f586060a940938eae8013002410140ef8c26000c8af40db8396055200ac01503263b2200ad08d002a3f0c0a18ffd00ca4b3479880eb21c9005601e92ff25f200547c592d701ba3cc206ad29f25fd031629280030c2502c60a08f00812f16ac0da405fa496107c242848301aa09f424682ff0f721d9a026d2cd0239001e32c82730342067c00382a9012e048c2654007800e1a54026805f0162001c0cf8695009a017c3bc80c50aa902c62b187710ac1017e0cf818f000f067c02f800703420c6c058851d01ea036a058c0b109b2109c03e8556800f02c434a804d0e66017c077834309be14e400390a08223195cae688b880f3) (q (ReplayFast.packedGroup 6 0x12c065405b80b6070c742825f061e402c7ee8ff88387016c035cffd009a0ae432b900a80b7360c0d48ff901da10448058ffd0d52000421b8f0501ca3d5cadb8063012a237492f80930cb607ec06c805b001244fc1418fe48097012c0414003816e1a546c08d830d4e1a848079011039e178c024800300e601ac20885151d0a117c0718f568353103480380ed81da3a120c2c1ef0105039eae08184817f02fc05e80e68337066c11a9329261a0c9a0b2cfdd10f205949844151851205440a58f46834705e431f417b88be060a023c20501a5006e213817b008e023418081a309c2034c11a81af00c64b3400d84f90d5a04720d1c17b0062011a0bdc047016e1bc403192f9008208a2023c04702f600f405b92ad084a1ab422c8879038505ee0bd820b00e905ee7ee804680370c0407c80390035011e2708186804307ec097802103864c640d440218042016409481fb04fe04bc01081fb030e1ac44514021927607ec068817b025e097402393190352089487682e3034608b415c80211d1d011e06881fb04ba1384094817b084a02dc01e93090386011c46e887921da0e04108822305c60d241188119041a12d413d81f5258e51f212ec12901a205ec01e81fb04ba4c240e188dd0816220212ec0d1025e05ec0fd93190352103444041a9825200f48ca88dd004905ee0fd812909c604ba05cd12b02f602e4213417782ee06a203ac41500e9096e05e81ba84b31124423409b84b203ac04d424d88220622124ca2f18d61b24a3f4247a1da099a06fc11f168a0aa41b440a189061382019c411081a037c02c8033014203ac7a140a181d63cc4433805503f61a542ea8f270b520d3c42588490f6a1fa48f390430af63c4477781dd044e1a5c78793031df100ce06f886703320164206841121fe3cec87290c90baa07ec34a85a900660d3c425884922e21ed43f48335208602ac98f808b044e53540b980dd002a02847b840df817a0cec5a886252b56109c208805903321ee406f8d9129f1037e33480df216a04841014245810223ca0ecc07f030d058e4508d050e2d028634b80f2812f054c0838163048a0d1c0ec867f014202f40df813b113a025c0cc42458cfe02b4ab540a1815a028403980510487054c0cc41bfa65a18d454640df9df63fa406f8f5082c3208c039404380860d940728160808703740758042816302c40df86291e5506fe252836281633c0c7a084a71e5d026e04d81bf01623972100c38911e100de2a080370c79068e10081a2847300f4984812f0d5e03420dcc1b9234a0d3a119c12b02c651420e0c3c3038108c611882c104be37f2118ccf3057233aa0d1c1a31d1508b61608200841307e48f8820584120812114d2cd0355081602c82048437062c094404d809a3ff210cc0bf017a01ca10bc44729c5084610892f700b207e2104c0590412098418590ea840b055410290fe84234724012420b80b2036a0fcc21103f2082c1608eda842343fc87282f31da5082e15c81f88413055485e82b921a1081614d90e48337066cafa932883fb20fc76e41f9a1d6097c76441f798da05ec53b41f5869208441a341df871603c20dbc5e3000503be11690cf04123b62026cff904c2401a01cc059036e00e435980ee8073016401c94e300e900e60db85b903ea1acc03680590072109c119803b00c6062c0268198836f01640698353033d006e02c81df003606dc018819e83bf07e40ef81fd00b21d5c3df81f683fb077c0fc805901a6010497c875683bf07e402c81df01a601040fe80df25f20f3a0fecf2b05723cf20fbc55903ed077e0fc80590cae04740ef80eb007e08d4a478eec83f3016403a844d03f106de32b8059032606da0fcc20b03ef09b459f41f58d66457a0f6c169023e42fa0ebc4f901f1034e0eb80d283d34be4094405f81a2017c03092ac81eb047c1808ca680eb01d407a807503d23acc1308ebc83d301d4160830f217107864418a5c83bf031c0728756823b09b408e41d783be08c40eb41df83be0a9409390ba83bf430413b90da83af034c16c8315216d074601e816d22a503be07780030a1621ba077c0bf01de12f205cc88b271e19ac05c40d381a642fc85c82b92195034e06990d9053643ca069c2610616439a003c0d3000d02ce05980068283050400341c38d16001a0e0d175000d06ee1c98006836b0dac00341b1870e001a05cc0b9000d06be1e9800683431314003419d86fa001a01ac035000d065e9558006831f4d9c0034189a526001a0bfc1c3000d05d6901800682330464003410b8216001a0b1c2df000d057e1588006803f007c00341598312001a0aac6fd000d054e4088006829f128400341318812001a097c841000d04a6823800682471df40034107901a001a07cd2f5000d03cea7e800681cf4fec00340d1a82a001a067d35f000d032e9138006817f151c00340bd89b6001a05bc549000d02be3b18006815b1d8400340a18a96001a049c197000d01ce2b9800680db15bc00340698ada001a02fc56b000d01462988006809314bc003403d8a5a001a015ccd30e0a30b2004c0070a62059c1238009002a00acab4803d29fa50d4aca865b00920e64161836d0a1a0c3419d80071aa2338c0a78dc30ae2373a024c7f30b060f5412e403d800e00540cb8247258e0994024886280571f74003800900ce01b400a81e90682) (ReplayFast.packedGroup 6 0x1c046404780520a7400a810b0d7601ac17c40418376005201fc015021600a414e893b0e7e1aec00d8069006a43c405b8015021643ac8728029053a10bc49d86bb003601a40fd8695084a0be418e91dd102a43bc4278088806b02dc2f48425030500c61ed9108805f02dc1b387ce803702dc00a807302da005408584130cbe406a00cc25b002b00640cc801b015e064c00c8199003600540178031007e21e401a403f80b201d2018c0190332006c017818b00b2026c0af8074805f018c01892f8802b02dc00c81990036016400a802f032a0d741cf803f01aa010402382650531011e014823521da57ec1e28134808318fc3c38655048e034a01fc0b7003206640ca83830036016400a82db0d12051c1b4814b028a028c0b88a3e805f00640cc801b00b202b400a803f05b61a2407a8369014604cc51f8cb319623074199802e807f00640cc801b00ca478c018c041007e011c96680590d6605fc04280de8037000c0c581f1010e0e7200cc193009e00540188cb3002a024c54383890032017c00d805901721f841548491002a00a45a28be9053e06f433e8b9e80bf02dc002801501262a1c028893b00521acc0b080030992138408d84b70976056c10b832d06720ccc06d8be903363072018c0151899006e00185f90d71006600a80190d6e313400a829f0d062e7a00cc019008e4dac0208186803301640a08641008d005600d80610062024402f8069002a109405b8067032d005602f805900c2036c02f80150f0e006402f805903e10066034801b0062024406580151276066400c845f0155017e0308031002a00a402f8075046a1e1c08f81af02fe013c16481d70c3e04720bfc6b30239059610d819880c300c47ee803d081e024449d816500c1050602c8208806300d40188046815702dc14b95a105f100c605b803100820c8a01ac19f03f1005605b8015015e007c0a0812726ae00d42e08208802b013c00a8c6b02fe2cac0e48c43015605a41898440839303b4ae5417f82fe4124621414daa3e05320b2c10b02c9047622b811c831311940c441c3817a0ec20e0c029041d06ee0858d908373042c7a441b7847e00a20d4d4250051068e3ec82f0834302f42094185807a0ba20b6d4d5005105ae05e8a5c82a752f4014413180522bb2035c16b00d503de36280f6820f02bc0e040cb8c0e00a2048c6010051020e32a954f0051013e33f80ad206a02dc0a98161012e090c27084670a2e04c489280290e12013c08380cb24890056154829f023e02440b68193005210fc00a817f030a18dc5b08b5f06ea07240414185993e00a41ba8ca11732072426e8c14802b00a458a801516dd024604981850122024c543817f15021d74a1590ed03cd05fe2178169062604c40bf4185812629da0bfc15503d905b6049816d14ee024c100416d872e0e2463640d380be034a0a8c33917f505261d78591150d050e9ee8028826b054409a8f4d02863dea09ac1511ea904be4638b2a824f02bc9444119858a48d2085c60b0051027e0b6809e81f7046c05e8002804f0b54013827b06ba4e32068c2130351018609784e101a201840c340f982420002005c0291172087c428800b112d03be485809185522962014c0ef033252d404881eb005103be9e994b481db1a0c09740e980a20a4a072c50908cd038e1e581ba81bb02dca548467248a04d442340a58186560201ac93b0069028605e824e810b0294042408d810201fc013408b872e042a041cb2109ba2c0a03cc3990d5501ae39784870231019e49d81e480b70b9c0e6404d8b5606e2024c85101f609b2001c049000602340268235045e016c97f806300ce4bfc03190e52192022c8368f912bfa094c12a81a31e75019e03380e51f05019e1308f8b01ba4a2c798405b800602340268237009200043a9805b02863f0c1308fbc80b742341309082809b0124023404b8fd630aa024c04900064bb4020808d010a4be4033804d046e012c02d8041010a005c97c8d2701264b1c0f8404b800601042e3804b07a1016e02d903d1f8641a47c590ef00d643aa02dc05b05723e447e6906d220e022c035c1fd237d016e88d8f9720de41447e88edd0bc23f4a026c00300820214033808d0092103c11d404b83d2000a024c003089a01040f44003800617c40fc400380963b6c0018ed31fba072a001c04b1db6000c67f8ed3000a072c2de80488097000c02590ff01b64abc43b404b83f2036c1608003000a16f47ee8e09009304bc08c81b701420be2001c003000201240a483cc80933b6488582f321d1000e0c280ee8003401c0008ff90006012c024804d00023fe40d4817f14ba061c7fe90090006068445c80a90466129480a404d80023fe402481a90cbe061c805800301f2062407d805124363c1480786a300f1012602480030002012c7fc400380023fe4001804d0b7a3ff415282c1201247c4742404d8006012680582b91ff9000e0008ff903520342000c00107720132000c0ed0006000420880d080070004041805b082201ac00180f91936012427c8435039e403a035c0830002016c12680630822402430592ef25b23e947828493086e324202dc06b0105000602d80008197018c012405b8d52402a000c05b085e402c0008ffc80b7016c80481270772104a041ce8501d23c140718f5724ce016c041404b80b602dc03986570b7a)))) (q (q (ReplayFast.packedGroup 6 0x40058427015e00540858029148e024c54994f7185a0aa419f8b5f02860cf403f810d008d007600080af002a025c669401b801a00040578015012e00a41b980130f3a1e7c44587e329760a7c00d8bb7186201141548b6280370034000800b084e02bc014854107161d345d989011859004e0068001015e342464f400d80360034000800b084e02bc00a810b012e00a46368c6b072a00746218527003e28bc04981f714ee1eac06494f7225e4d44605866b0d6e18ac39c873506f21b445e6833f0025007e00584270a820054085837f27be044c3ce862b11164e0c35b401d801a000400a809718da0e5400584270a8202bc635801b037219ac3a7888f11261e7c3d781f7012628bc082913c8037571c006cb89001a000405780291656006c605804502a6008c5e68a2f0206092200dc015012e31b40058427127653dc2298a77179a00661cf81b6801b00040058427015e005408580971712410431580ed188631ac9c2811310fa28bc895809303ed002e05b800d0016000402c8015012e0c1c42382590d06109400d400d8016003400c80950002016400a810b003a106c0d082390092005404b8a510116141200ec00b001a033400c401b8002016400a810b082604440c340198032000402c801501b2062c071400d802a0034242812d02d5003601481dd0016006413e800100b200540858029001a020412b91a9047900660008059002a042c0ec802880174a1c0054017866e0022005c00b0126000402c8015021600a420d80a10342037420f8175260e197c216808d038e217c9114011800202bc7b6400b8016003e00a810b0002016420d400b8002066400a80290102070a003c0a716bd000602080070016005402882190126000408580cf003e0bc41c2800e8017001c005801500a20864000884503e1003e08c80f28017002c000800701260054028821906e204ec0858029258e0e1419e816d0d76087c33493d9058a490409c9585005205f417c400b8002005400380510432211409440078016001c0008199031a24ec00a810b0052003c1628011018655fc0be813d02da1aec2fd87db05f100460b28000801f0054940816c801700040cc818b03e1001e0008199031606c400a40018022002c00b800f003a001c00a816d1276042c39f86bb003601a400c81bb0cf600940138001005e066405b8015012e074c93c812b02f500be00a810b0052081cab895588003009c00a816d0016004408586bb0cf600940dd8029067e0002013c01502da002c008810b0d7619ec01281bb002e003c00e893b0e7e006404b8029022a19a4013934f05f208842e28251005e143407e80312ab2074c0cc40318332509c1a1402f816e005408586bb0016004408a80072afe24ec00d806901fe0d9c28a845f03e1009e2189584804b041c0ff8115090e476a008c007002a002c007821f002e0074085801b0992006404b8093084e009c067812701821b4407980e9020206ec012807100220cb4125815d150e1e5c2408819093e148459f82a914e1004608080930992005404b803f0021009e049800b002e007400d8015004e06ec01780d901d2024c00a868900660752013c027005f00a4003800b018205f404992c7002a042c35d82f90062121c9064027800e0054005800f043e042c012800b002e00740748343065a00642138093000e00540b6801b0992025c0148071045600bc0b1802700f256d2017c093002a025c014804501e60404125815d150e080c54087970a4253ca013c019084e024c003801502da006c26480970052058c27a80f3020200461258a508017006400580110082109c04980f914a1004600a80070016030c014801100fe020401381988023001c052800b816e002c00a893b02161aec00d8069003200a4008819924f20e6c22f802f006a0d7c28a92c5064a0cac1159580806b001c00a816d02164a04adb80248023002c00a816d021600a4008865b04c60382008c02902fa002c00a810b0e7e1aec0b68019012e03cc0268011006a0ddc2f483b3037a13ca026c0f3012600a4005804103c6013419f822b0d2e1c3a026c0f30126010400d80470d2e00fc0ea4047802a042c01493dd117606f40d9403f802a00cc15b4011802a042c0148327067e00d407993d90022196a01ac015021600a412281168017010400580cf000300640548001024a2dec14f8c0a806300640df800080170104003801502da042c39f86bb0036132400c8029001602a445091c1245e55642e1832d006208f40388081011a10b40ba80c704f6039c5284031802a042c01a400b8082001c00a810b0d7605b4325800b006200d669980248063001c00a810b0d7601040b6864b0016025c00c871b005207ec34a8031031e109c1d280930322030c01a83430e460b2c083805b0b9e00940ed8ef5009a0d8201ac0070062005404b8041074a024c061810b0052090439e807f004d00c600a816d0082042c35d801b00d2006401887fd016e1cac49d8015021600a40cc8127006a05cc11d82410dd20b840468489013d00d6093872b06860b74391836d0f8a1ee2018c01502161aec020872b12761cfc00d80690032511422f802f06d9001e05b8047007e00642138029053a10bc00a893b02161cfc35d801b00d21a543788035000e1034068800106c2014c2568030800f00540858029004a) (ReplayFast.packedGroup 5 0x460008181103e209489787b1285a39a49fc8b8918ca310c0fb834b02b24e2c635400f82b20ea2006d1410011002e0b48155217d001e05b80bf017a00f42129307093602cc106955303c100060068013001e000400e82a90021000600780930002003400383750016109c00a8097065a242c54a40118002005404b8b60801f003c0098029037a0004003800d002a025c5248077291215e4617400f8002003400a8097076d00060098019002a00a4007807f003e0c2421680b70022002c00c80930036003c00f94110026043400e800d000e0dd40008427127601b4014821d01de0bbc199802d044e1454962832705522c82008c0b70046004c00a80290036003c03f8019003e0c240bc801d0002002c49d806d01ee06ac36d842d002204bc02b8514804702dc00580190126006c007801f2822004c00a802900fe0c240bc810d000224ec03680af004a294c01140258002002c2138059013a010a011c0b70002002c213893b00b201b410e82ef005a145496280b101d600ea00fc0130032006c00f80f3002a00a40468099016e0bb4000893b00da1454005821d2906122200fc0f3003a000405780c1057e01aca3b401d802a042c01481bd0286020403f862d0365006e00c80930026003400383750016109c014832d067e242c01b4019801a0e2c0098007002a042c0148019003619ac00f801d0d6e18ac078832d0349007e154800c803b001c006800b084e1504009891d00ba2c84047800d0716002c2138541005207ec3ce888b0e9a0a7c37c83548037001c00c800d0016109c1c5854100261d3c447888b0f3e44bc1bd9409227a3d846da81010da218ac0d48b448033004c0cc800d12760aa450f829f0032288a009c00d000e002c21380130036007400f851100fa28fa00fc00d000e0dd41c583a70fc644bc3cf800b084e150431e86fb0e020eb434a8a2912b2077c30c814c803b006c0cc800d067205da00dc00d000e0dd40058427002600a4049801b06720154531829f02422dbc09b94988037024c006800706ea002c213890b0292298a009c00d000e0dd40058427002a025c00d890b0026024c0a48a648037003400a80970fed004e0038015012e29245fe81091965001e00080af002a025c669801b001a00040058427015e00542a0838b17f605442c8849106de2a4c3f193c701261e7c3358a47002606e400384f08037000400a8097015e334c006801d06e600040058427015e005404b854100360d5c015863c8037003400e800102de066400d80af003e0aa45af401f816e00a415e833f26d2002c000801526b60cf40dc8655010603dc94887d103a2074a00ec01d001a)) (q (ReplayFast.packedGroup 4 0x291403d8c2b000a333c3968007001a0ea2003c001027d001600083bf0002001c43e80050b4e5304666862b0cea32b2003d12b017239a495b805901f6109a002c001193601ec61583890fc2205c157849102622fd419f82bd067a4d6c08093530da232b429093a1084e022c1898014800700046328a77000206b40008003001e00146218475000631ac3198007016e000400883a122f6031402c80390389001e0cc80030e5a059c00380b5001600441d081a7001244fc13e81f2802300041d4400b8332000c3968167017a230434881a7001a119c2ce94a8800f0664002800301e6001c05e800b021a043c460869104fa119a005c00100121a5c0c44007884e004400084270242150c62691470df21afc1d44005800606640b38019017650d40ce810118d6061403781ab08fe00141dc8c4d042a109c291849d036a205a002c0b702ce0614212872d00a2001c389820d09060a1c09140038002066463694df1712000c6218021158a06b405d80168007000423a819918da537c5c4800b0ece006400d80050326000c006925523c63b4a00dcc6d072e022c70f8427189a00342d684608017000423a819918da537c5c4800b0359006600081ac80171cac0068c0b29ee109c04581a306d2002c626400d82ce003200ac11f0015004e00087b718c9) (q (ReplayFast.packedGroup 3 0x40028003056a003c8c082a900150006002838b0022000415a80068003000c06b8005056a19840008015038100160088003012604140018093000a00345178c430326501408d95230f421e641b48156801b000c0068093145e0014621943718d6056463680d7002e569c05e8c0b0722041407295472a45005e0018093145e00146218427002e0414a914017800600340498a2f000a310ca1b8c6b02b231b43ce888b2686302c00180d7001a0acc562801591b60062002c003029e0042001c003056a0012000c0010095003e0008cce801b0004632400b80022d62004c0011489001e0008c9a800b00040018a8f0c2e) (ReplayFast.packedGroup 1 0x6024c0028001056a0022000c0110002053c0014001800a000415a80128003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31735 : (runProg 6 (evenMask 217) (s31735,get4 s31735 0) p31735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h96 h99 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R Z7371 u104 104),(R u1 Z3 1)⟩,⟨Z992,Z4719,Z992,Z992⟩,⟨Z1835,(R Z5654 u96 96),Z1835,Z1835⟩,⟨Z2661,(R Z6584 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z183,Z3875,Z7694,Z183⟩,⟨Z1190,(R (R Z5282 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6772,Z2822,Z2822⟩⟩,⟨⟨Z459,Z4316,(R Z7810 u104 104),Z459⟩,⟨Z1381,Z5426,Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z6028 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3016,Z6925,Z3016,Z3016⟩⟩,⟨⟨Z724,(R Z4534 u96 96),Z724,Z724⟩,⟨Z1526,(R (R Z5535 u96 96) u106 106),Z1526,Z1526⟩,⟨(R u49 Z2505 49),(R Z6290 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7127 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7512,(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),(R Z5108 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1880 45),(R (R Z5695 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z4136,Z7715,Z244⟩,⟨(R u24 Z1210 24),Z5323,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2161,(R (R Z5815 u60 60) u124 124),Z2161,Z2161⟩,⟨(R u24 Z2850 24),(R Z6831 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4359 u60 60) u124 124),Z7846,(R u12 Z519 12)⟩,⟨Z1407,(R (R Z5451 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z6076,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,(R Z6991 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4566,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),(R Z5570 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z6400 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z7181,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7540 u104 104),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),Z5179,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1947,(R Z5721 u96 96),Z1947,Z1947⟩,⟨Z2763,(R Z6688 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R Z296 u72 72),Z4194,(R Z7742 u104 104),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5368 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,⟨(R u49 Z2895 49),(R Z6851 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),Z4414,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5489 u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2394 45),Z6148,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3206 u94 94),Z7020,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z922,(R (R Z4612 u60 60) u124 124),Z922,Z922⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6504 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7258 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R Z7587 u64 64),(R u1 Z104 1)⟩,⟨Z1131,Z5243,Z1131,Z1131⟩,⟨(R u103 Z2023 103),(R Z5745 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2782,Z6732,Z2782,Z2782⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4244 u60 60) u124 124),(R (R Z7773 u99 99) u104 104),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1342,(R Z5401 u106 106),Z1342,Z1342⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5980,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z2968 u60 60),(R Z6883 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4463,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6224,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3298,(R Z7087 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z969,Z4678,Z969,Z969⟩,⟨Z1819,Z5621,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6544,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R Z7323 u99 99),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7382 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z996 24),(R (R Z4723 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1840,(R Z5659 u96 96),Z1840,Z1840⟩,⟨Z2670,(R (R Z6598 u64 64) u99 99),Z2670,Z2670⟩⟩,⟨⟨(R Z191 u76 76),Z3879,(R Z7699 u99 99),(R Z191 u76 76)⟩,⟨Z1194,(R Z5296 u106 106),Z1194,Z1194⟩,⟨(R Z2133 u106 106),Z5784,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2829 103),Z6795,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z478,Z4334,(R (R Z7817 u64 64) u104 104),Z478⟩,⟨Z1385,(R Z5432 u96 96),Z1385,Z1385⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,(R Z6950 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z748 u16 16),(R Z4539 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6364,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3368,(R Z7139 u99 99),Z3368,Z3368⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7521 u64 64),Z35⟩,⟨Z1019,(R (R Z5124 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u109 Z1906 109),Z5701,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z6652 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z262 8),Z4151,(R Z7722 u64 64),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5335,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2199,(R (R (R Z5844 u60 60) u106 106) u124 124),Z2199,Z2199⟩,⟨(R u24 Z2859 24),Z6836,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z550,Z4373,Z550,Z550⟩,⟨Z1411,(R Z5460 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6084,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7001 u99 99) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4578 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z6418 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z7216,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R Z7544 u104 104),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R (R Z5733 u96 96) u106 106),Z1957,Z1957⟩,⟨Z2770,(R Z6706 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z308 8),Z4206,(R (R Z7747 u64 64) u104 104),(R u8 Z308 8)⟩,⟨Z1304,(R Z5375 u106 106),Z1304,Z1304⟩,⟨Z2242,(R (R Z5866 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2933 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4422,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5494,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6160,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3211,Z7039,Z3211,Z3211⟩⟩,⟨⟨Z930,(R Z4655 u106 106),Z930,Z930⟩,⟨Z1751,(R Z5603 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7267 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R (R Z7604 u64 64) u99 99),(R u65 Z125 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5249,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5749 u96 96),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2786,Z6741,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z366 8),Z4252,(R (R Z7781 u64 64) u99 99),(R u8 Z366 8)⟩,⟨Z1349,(R (R Z5409 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u45 Z2298 45),(R Z5994 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R Z6892 u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4502 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5512,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),Z6240,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7092,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z979,(R (R Z4683 u60 60) u124 124),Z979,Z979⟩,⟨Z1823,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,(R Z7345 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7394 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),(R (R Z4728 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1864,(R Z5673 u106 106),Z1864,Z1864⟩,⟨(R Z2678 u124 124),(R Z6608 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R Z7706 u104 104),(R u1 Z213 1)⟩,⟨(R Z1198 u88 88),Z5309,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R (R (R Z5799 u60 60) u106 106) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2833 103),(R Z6805 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4350,(R Z7831 u64 64),(R Z506 u76 76)⟩,⟨Z1394,Z5438,Z1394,Z1394⟩,⟨(R u109 Z2325 109),Z6060,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R Z6970 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z758 80),(R Z4546 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),Z5547,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z6372 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3405,(R (R Z7151 u64 64) u104 104),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,Z7525,(R u1 Z41 1)⟩,⟨Z1029,Z5148,Z1029,Z1029⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨Z2743,Z6664,Z2743,Z2743⟩⟩,⟨⟨Z282,(R Z4163 u106 106),Z7727,Z282⟩,⟨(R u24 Z1219 24),(R (R Z5349 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2211,(R (R (R Z5850 u60 60) u106 106) u124 124),Z2211,Z2211⟩,⟨Z2871,(R Z6840 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z556,Z4386,Z556,Z556⟩,⟨(R u12 Z1416 12),Z5464,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2359 109),(R Z6100 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7008 u64 64) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4584,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5581 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R Z7240 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R Z7556 u64 64),Z88⟩,⟨Z1091,Z5208,Z1091,Z1091⟩,⟨Z1969,(R (R Z5737 u96 96) u106 106),Z1969,Z1969⟩,⟨Z2774,Z6714,Z2774,Z2774⟩⟩,⟨⟨Z343,(R Z4227 u106 106),(R Z7758 u64 64),Z343⟩,⟨Z1323,Z5380,Z1323,Z1323⟩,⟨(R u12 Z2251 12),Z5871,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,(R Z6860 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z581 12),(R Z4444 u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1472 29),Z5499,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,Z7057,Z3242,Z3242⟩⟩,⟨⟨Z934,(R (R (R Z4662 u60 60) u106 106) u124 124),Z934,Z934⟩,⟨Z1761,(R Z5607 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z6533 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R Z7282 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7625,Z141⟩,⟨(R u24 Z1149 24),(R Z5259 u96 96),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2044,(R Z5754 u106 106),Z2044,Z2044⟩,⟨Z2805,(R Z6756 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z429,Z4276,(R (R Z7796 u64 64) u99 99),Z429⟩,⟨(R Z1356 u94 94),(R (R Z5415 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2302 45),Z6004,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6901,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4514 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z5519,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),(R Z6260 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3318,(R Z7099 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z983,(R (R Z4699 u60 60) u124 124),Z983,Z983⟩,⟨Z1827,Z5639,Z1827,Z1827⟩,⟨Z2628,(R Z6568 u64 64),Z2628,Z2628⟩,⟨Z3635,Z7350,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7492 u99 99),(R u65 Z26 65)⟩,⟨Z1004,Z5079,Z1004,Z1004⟩,⟨(R Z1868 u99 99),(R Z5688 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2682 49),(R Z6620 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4124,(R Z7710 u104 104),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5316 u96 96),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2156,Z5807,Z2156,Z2156⟩,⟨Z2843,Z6812,Z2843,Z2843⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4354,(R Z7839 u64 64),(R (R Z511 u76 76) u106 106)⟩,⟨Z1401,Z5442,Z1401,Z1401⟩,⟨(R u45 Z2330 45),(R Z6068 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3047 u124 124),Z6985,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z4551 u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1590 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7533 u99 99),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1940,Z1940⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨Z292,(R (R Z4179 u60 60) u124 124),(R Z7734 u99 99),Z292⟩,⟨(R u29 Z1255 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2222,(R (R Z5854 u60 60) u124 124),Z2222,Z2222⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6847 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z560 u76 76),Z4406,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5470 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R Z7013 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z907,(R Z4596 u106 106),Z907,Z907⟩,⟨Z1712,(R Z5587 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6444,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R Z7247 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7578,(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1974 u104 104),(R Z5741 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2778,(R Z6722 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R Z347 u72 72),Z4239,(R (R Z7769 u99 99) u104 104),(R Z347 u72 72)⟩,⟨Z1330,Z5388,Z1330,Z1330⟩,⟨(R u12 Z2260 12),Z5956,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2963,(R Z6868 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4457 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),(R Z6204 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3261,Z7082,Z3261,Z3261⟩⟩,⟨⟨Z960,(R Z4668 u106 106),Z960,Z960⟩,⟨(R Z1788 u39 39),(R (R Z5614 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6540 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3593,(R Z7291 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3866,Z7690,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1161,(R Z5266 u96 96),Z1161,Z1161⟩,⟨(R u8 Z2049 8),Z5759,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2817,Z6766,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z4296,(R Z7801 u104 104),(R u65 Z446 65)⟩,⟨Z1368,(R Z5420 u96 96),Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6016,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4527 u96 96) u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6276,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z7120 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z988,(R (R Z4710 u60 60) u124 124),Z988,Z988⟩,⟨Z1831,Z5649,Z1831,Z1831⟩,⟨(R Z2652 u60 60),(R Z6574 u99 99),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3644,(R Z7361 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R Z7372 u104 104),(R u1 Z7 1)⟩,⟨Z993,Z4720,Z993,Z993⟩,⟨Z1836,(R (R Z5656 u96 96) u106 106),Z1836,Z1836⟩,⟨Z2664,(R Z6588 u99 99),Z2664,Z2664⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3876,(R Z7696 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨(R u109 Z2121 109),Z5779,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6774,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4326 u96 96),(R (R Z7811 u64 64) u104 104),(R u12 Z471 12)⟩,⟨Z1382,(R (R Z5428 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z6030,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3017,Z6930,Z3017,Z3017⟩⟩,⟨⟨(R Z745 u16 16),(R Z4535 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,(R Z5536 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6292 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7136 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7514 u104 104),(R u65 Z31 65)⟩,⟨Z1009,(R (R Z5112 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1894 u39 39),Z5697,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2714 113),Z6636,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4138,Z7716,Z247⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5324 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2189,(R Z5838 u106 106),Z2189,Z2189⟩,⟨Z2852,Z6832,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4360 u60 60) u124 124),(R Z7847 u64 64),(R u12 Z521 12)⟩,⟨Z1408,(R (R Z5457 u96 96) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,(R Z6993 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z830,Z4568,Z830,Z830⟩,⟨(R u93 Z1595 93),(R Z5571 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z6408,Z2522,Z2522⟩,⟨Z3455,Z7183,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z7541 u104 104),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z5183,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1948,Z1948⟩,⟨Z2764,Z6696,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u72 72),Z4196,(R Z7743 u104 104),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5369 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u99 99),(R (R Z5860 u60 60) u124 124),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2921 113),(R Z6852 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4416,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5490 u106 106),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u94 94),(R Z7026 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z923,Z4616,Z923,Z923⟩,⟨Z1736,Z5597,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,(R (R Z7264 u64 64) u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7589 u104 104),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5244 u60 60) u124 124),Z1140,Z1140⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5746 u96 96),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2783,Z6737,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z360 8),Z4246,(R (R Z7774 u99 99) u104 104),(R u8 Z360 8)⟩,⟨Z1343,Z5404,Z1343,Z1343⟩,⟨(R (R Z2293 u76 76) u124 124),Z5988,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2969 u60 60),Z6885,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4470 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5508,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6228,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3304,Z7088,Z3304,Z3304⟩⟩,⟨⟨Z970,Z4679,Z970,Z970⟩,⟨Z1820,(R (R Z5622 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z7330,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7387 u64 64),(R u65 Z19 65)⟩,⟨Z997,(R (R Z4724 u60 60) u124 124),Z997,Z997⟩,⟨Z1858,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1858,Z1858⟩,⟨Z2673,(R (R Z6600 u64 64) u99 99),Z2673,Z2673⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3880,(R Z7703 u99 99),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1195 u88 88),Z5299,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2139,(R (R Z5786 u60 60) u124 124),Z2139,Z2139⟩,⟨(R u103 Z2830 103),(R Z6797 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z484,Z4336,(R Z7822 u64 64),Z484⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨(R u109 Z2322 109),Z6048,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R Z6951 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),(R Z5540 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R Z6366 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,(R (R Z7144 u64 64) u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7522 u99 99),(R u1 Z38 1)⟩,⟨Z1023,(R Z5139 u96 96),Z1023,Z1023⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5702 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6654,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z263 8),Z4152,Z7724,(R u8 Z263 8)⟩,⟨(R u24 Z1216 24),Z5336,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2206,(R Z5846 u106 106),Z2206,Z2206⟩,⟨(R Z2861 u64 64),Z6837,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z551,(R Z4378 u96 96),Z551,Z551⟩,⟨Z1412,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6086,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7002 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4579 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5577,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6420 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z7225,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R (R Z7545 u64 64) u104 104),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z5198,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z5734 u96 96) u106 106),Z1960,Z1960⟩,⟨Z2771,(R Z6708 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z340,(R Z4210 u96 96),Z7748,Z340⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨Z2243,(R (R Z5867 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u113 Z2934 113),(R Z6856 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4426 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),Z5495,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6164,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z931,(R Z4656 u106 106),Z931,Z931⟩,⟨Z1754,(R Z5604 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6524,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R Z7269 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7606 u104 104),(R u65 Z126 65)⟩,⟨(R Z1146 u94 94),Z5254,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R (R Z5750 u60 60) u96 96) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2787,(R Z6747 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4258,(R (R Z7786 u64 64) u99 99),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1353,Z5410,Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z5996 u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R Z6893 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4503 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5514 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2471 80),Z6244,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3314 u96 96),Z7093,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z980,(R (R Z4684 u60 60) u124 124),Z980,Z980⟩,⟨Z1824,(R Z5636 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z7346,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7396 u64 64),(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),Z4730,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5674,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2679 u124 124),(R Z6610 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z218,Z3885,(R Z7707 u104 104),Z218⟩,⟨(R Z1199 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R Z5800 u106 106),Z2151,Z2151⟩,⟨Z2835,Z6807,Z2835,Z2835⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4351,(R Z7832 u64 64),(R (R Z507 u76 76) u106 106)⟩,⟨Z1395,Z5439,Z1395,Z1395⟩,⟨(R u109 Z2326 109),Z6062,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,Z6982,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z759 80),(R Z4547 u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6376,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3412,Z7152,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7530 u64 64),(R u1 Z42 1)⟩,⟨Z1030,(R Z5150 u106 106),Z1030,Z1030⟩,⟨Z1935,(R Z5708 u96 96),Z1935,Z1935⟩,⟨Z2748,Z6668,Z2748,Z2748⟩⟩,⟨⟨Z283,(R Z4164 u106 106),(R Z7729 u64 64),Z283⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5350,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2212,(R (R (R Z5851 u60 60) u106 106) u124 124),Z2212,Z2212⟩,⟨Z2877,Z6841,Z2877,Z2877⟩⟩,⟨⟨Z557,Z4388,Z557,Z557⟩,⟨(R u12 Z1419 12),(R Z5466 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2363 109),Z6113,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z7009 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z904,Z4588,Z904,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5584 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7241,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,Z7559,(R u1 Z90 1)⟩,⟨Z1095,(R Z5211 u96 96),Z1095,Z1095⟩,⟨(R Z1971 u104 104),(R Z5738 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z6715,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z344 103),(R Z4228 u106 106),Z7761,(R u103 Z344 103)⟩,⟨Z1327,(R Z5383 u106 106),Z1327,Z1327⟩,⟨Z2253,(R (R Z5872 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2952,(R (R Z6862 u64 64) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z585 12),Z4446,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1473 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z6196,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3245,(R Z7060 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z936,(R (R (R Z4663 u60 60) u106 106) u124 124),Z936,Z936⟩,⟨(R Z1762 u106 106),(R Z5610 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2577 49),(R Z6534 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3579,Z7285,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3855,(R Z7631 u64 64),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 Z1154 24),(R Z5262 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u8 Z2045 8),Z5756,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2808 u39 39),Z6757,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4277,(R Z7797 u104 104),(R u65 Z434 65)⟩,⟨(R Z1358 u94 94),(R (R Z5416 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2303 45),Z6008,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6906,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4518 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5521 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),(R Z6264 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3319,(R Z7106 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z984,(R (R Z4700 u60 60) u124 124),Z984,Z984⟩,⟨Z1828,(R (R Z5644 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2649 u60 60),(R (R Z6570 u99 99) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3639,Z7351,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7493 u104 104),(R u65 Z27 65)⟩,⟨Z1005,Z5089,Z1005,Z1005⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5689 u106 106),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u49 Z2700 49),(R Z6624 u104 104),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4130,(R (R Z7711 u64 64) u104 104),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5317,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2157,(R (R Z5811 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u24 Z2844 24),(R Z6817 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z512,Z4356,(R Z7841 u64 64),Z512⟩,⟨Z1402,(R Z5443 u96 96),Z1402,Z1402⟩,⟨(R u45 Z2331 45),(R Z6070 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3048 u124 124),Z6986,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4552 u96 96),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5567 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6388,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,Z7175,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7534 u99 99),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),Z5163,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,(R (R Z5718 u96 96) u106 106),Z1943,Z1943⟩,⟨Z2756,Z6680,Z2756,Z2756⟩⟩,⟨⟨Z293,(R (R Z4180 u60 60) u124 124),(R Z7735 u99 99),Z293⟩,⟨(R u29 Z1267 29),Z5362,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2225,Z5855,Z2225,Z2225⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6848 u99 99) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z561 u76 76),Z4408,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5474 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2383 45),Z6128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3195,(R (R Z7015 u64 64) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z908,Z4603,Z908,Z908⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z6448 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7249 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R Z7580 u104 104),(R u1 Z101 1)⟩,⟨Z1114,Z5223,Z1114,Z1114⟩,⟨Z1975,(R Z5742 u96 96),Z1975,Z1975⟩,⟨Z2779,(R Z6723 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z354 8),Z4240,(R (R Z7770 u99 99) u104 104),(R u8 Z354 8)⟩,⟨Z1335,Z5389,Z1335,Z1335⟩,⟨Z2273,Z5960,Z2273,Z2273⟩,⟨Z2964,(R Z6873 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4458 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5504,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6208,Z2435,Z2435⟩,⟨Z3263,Z7084,Z3263,Z3263⟩⟩,⟨⟨Z962,(R Z4671 u106 106),Z962,Z962⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6541,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,Z7307,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3868,Z7691,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1167,(R Z5267 u96 96),Z1167,Z1167⟩,⟨(R u8 Z2050 8),(R Z5768 u106 106),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2819 103),Z6768,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4303 u60 60) u124 124),(R (R Z7802 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1369,Z5421,Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6020,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,Z6921,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4528 u96 96) u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1508 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),Z6280,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,Z7121,Z3328,Z3328⟩⟩,⟨⟨Z989,(R (R Z4711 u60 60) u124 124),Z989,Z989⟩,⟨Z1832,(R (R Z5650 u60 60) u124 124),Z1832,Z1832⟩,⟨(R Z2653 u60 60),(R Z6576 u99 99),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3649,(R (R Z7362 u99 99) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R Z7375 u104 104),(R u1 Z11 1)⟩,⟨(R u24 Z994 24),(R (R Z4721 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,(R Z5657 u96 96),Z1837,Z1837⟩,⟨Z2666,(R Z6592 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R (R Z7697 u99 99) u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1192,(R Z5294 u106 106),Z1192,Z1192⟩,⟨(R u109 Z2122 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),(R Z6778 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4327 u96 96),(R (R Z7814 u64 64) u104 104),(R u12 Z472 12)⟩,⟨Z1383,Z5430,Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R Z6931 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z746 u16 16),(R Z4536 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5537 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7137 u99 99) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,Z7516,(R u65 Z32 65)⟩,⟨Z1017,Z5117,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5698,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4139,(R Z7717 u64 64),(R u8 Z249 8)⟩,⟨(R u24 Z1212 24),(R Z5329 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2197,(R Z5839 u106 106),Z2197,Z2197⟩,⟨(R u24 Z2853 24),Z6833,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z522 12),Z4364,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1409,(R Z5458 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z6080,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6994,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4575,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u96 96),Z5573,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2523 49),Z6412,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,(R Z7187 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R Z7542 u104 104),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z5187 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1950,(R Z5723 u96 96),Z1950,Z1950⟩,⟨Z2768,(R Z6700 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z299 u72 72),Z4198,(R Z7744 u104 104),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u99 99),(R (R Z5861 u60 60) u124 124),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2927 113),(R Z6853 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4418,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z5491 u60 60) u106 106) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3208 u94 94),Z7029,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z926,Z4618,Z926,Z926⟩,⟨Z1737,(R Z5598 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,(R Z7265 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R (R Z7597 u99 99) u104 104),(R u65 Z116 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5246,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R (R Z5747 u60 60) u96 96) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2784,(R Z6739 u99 99),Z2784,Z2784⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4247,(R (R (R Z7775 u64 64) u99 99) u104 104),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1347,(R (R Z5405 u60 60) u124 124),Z1347,Z1347⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5992,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z2970 u60 60),Z6887,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4476,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5510 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6230 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3311 u124 124),Z7089,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z971,Z4680,Z971,Z971⟩,⟨Z1821,Z5623,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,(R Z7331 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7390,(R u65 Z20 65)⟩,⟨Z998,(R (R Z4726 u60 60) u124 124),Z998,Z998⟩,⟨Z1859,(R Z5661 u96 96),Z1859,Z1859⟩,⟨(R Z2675 u124 124),(R Z6602 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3881,(R (R Z7704 u64 64) u99 99),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1196 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2144,(R (R Z5787 u60 60) u124 124),Z2144,Z2144⟩,⟨Z2831,(R Z6798 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z491,(R Z4343 u106 106),Z7825,Z491⟩,⟨Z1388,Z5434,Z1388,Z1388⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,Z6952,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),(R Z5541 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R Z6368 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3401,(R Z7145 u104 104),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7523 u104 104),(R u1 Z39 1)⟩,⟨Z1024,(R Z5144 u96 96),Z1024,Z1024⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5705 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2736,Z6656,Z2736,Z2736⟩⟩,⟨⟨Z267,Z4156,Z7725,Z267⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5337 u60 60) u124 124),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2209,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2209,Z2209⟩,⟨Z2867,(R Z6838 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z554,(R Z4380 u96 96),Z554,Z554⟩,⟨Z1413,(R Z5462 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7004 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4580 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5578 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6424,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,Z7238,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,Z7547,(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),Z1967,Z1967⟩,⟨Z2772,(R Z6712 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z341 103),Z4218,Z7749,(R u103 Z341 103)⟩,⟨Z1321,Z5378,Z1321,Z1321⟩,⟨(R u12 Z2246 12),(R (R Z5869 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2939 113),(R Z6857 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4436,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1469 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),(R Z6168 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3234 u64 64),Z7046,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,(R Z4659 u106 106),Z932,Z932⟩,⟨(R Z1759 u106 106),(R (R (R Z5605 u60 60) u96 96) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2574,Z6528,Z2574,Z2574⟩,⟨Z3574,(R (R Z7271 u64 64) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R (R Z7611 u64 64) u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5255 u60 60) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2796,Z6748,Z2796,Z2796⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4270 u96 96),(R Z7789 u99 99),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1354 u94 94),(R (R Z5412 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2300 45),(R Z5998 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6894,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4504 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5516,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u80 Z2474 80),Z6252,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7094 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z981,Z4692,Z981,Z981⟩,⟨Z1825,(R Z5637 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,Z7347,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R Z7397 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),Z4731,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5677 u60 60) u124 124),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2680 u124 124),(R Z6612 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R Z7708 u104 104),(R u65 Z221 65)⟩,⟨Z1200,(R (R Z5311 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2152,Z5803,Z2152,Z2152⟩,⟨Z2840,(R Z6809 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4352,Z7835,(R (R Z508 u76 76) u106 106)⟩,⟨Z1396,(R (R Z5440 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2328 109),Z6064,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,(R Z6983 u99 99),Z3045,Z3045⟩⟩,⟨⟨Z776,(R Z4548 u96 96),Z776,Z776⟩,⟨(R u29 Z1568 29),(R Z5552 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,(R Z7157 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R (R Z7531 u99 99) u104 104),(R u1 Z43 1)⟩,⟨Z1031,(R (R Z5154 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1936,(R Z5712 u96 96),Z1936,Z1936⟩,⟨Z2749,(R Z6672 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z290,Z4176,(R Z7731 u64 64),Z290⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5353,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2218,(R Z5852 u106 106),Z2218,Z2218⟩,⟨(R Z2888 u88 88),Z6842,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z558,(R Z4396 u106 106),Z558,Z558⟩,⟨(R u12 Z1421 12),Z5468,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2364 109),Z6115,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3179 u64 64),(R Z7010 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z905,(R Z4593 u106 106),Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5585 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7242,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R Z7560 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1107 24),(R Z5215 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1972 u104 104),(R Z5739 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,Z6720,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z345 103),Z4235,(R Z7762 u64 64),(R u103 Z345 103)⟩,⟨Z1328,Z5386,Z1328,Z1328⟩,⟨(R u12 Z2255 12),Z5902,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2953,Z6863,Z2953,Z2953⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4451,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1475 29),Z5501,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6200 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3258,Z7061,Z3258,Z3258⟩⟩,⟨⟨Z958,(R (R (R Z4664 u60 60) u106 106) u124 124),Z958,Z958⟩,⟨(R Z1763 u106 106),Z5611,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6536 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R Z7286 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3856,(R Z7632 u64 64),(R u12 Z150 12)⟩,⟨(R u24 Z1155 24),(R Z5263 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u8 Z2046 8),Z5757,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2810 u39 39),Z6759,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4280,(R Z7798 u104 104),(R u65 Z440 65)⟩,⟨(R Z1359 u94 94),Z5417,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2306 45),Z6010,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u106 106),Z6907,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4519 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z6268,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩,⟨⟨Z985,Z4703,Z985,Z985⟩,⟨Z1829,(R (R Z5647 u60 60) u124 124),Z1829,Z1829⟩,⟨(R Z2650 u60 60),(R (R Z6572 u99 99) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3641,(R Z7352 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7495,(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z5093,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1870 u104 104),(R (R (R Z5690 u60 60) u106 106) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2705,(R (R Z6626 u64 64) u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z233 65),Z4131,Z7712,(R u65 Z233 65)⟩,⟨(R u24 Z1208 24),Z5321,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2158,Z5812,Z2158,Z2158⟩,⟨Z2846,Z6829,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4357 u60 60) u124 124),(R Z7842 u64 64),(R u12 Z515 12)⟩,⟨Z1404,Z5445,Z1404,Z1404⟩,⟨(R u45 Z2332 45),(R Z6072 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3049 u124 124),Z6987,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4554,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1592 93),(R Z5568 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6392,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z7177,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R (R Z7538 u64 64) u99 99),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5164,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1945,(R Z5719 u96 96),Z1945,Z1945⟩,⟨Z2757,Z6682,Z2757,Z2757⟩⟩,⟨⟨(R Z294 u72 72),Z4184,(R (R Z7740 u64 64) u99 99),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5363 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u99 99),(R (R Z5857 u60 60) u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6849 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4411 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1430 12),Z5477,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2385 45),Z6132,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3196,Z7016,Z3196,Z3196⟩⟩,⟨⟨Z920,Z4608,Z920,Z920⟩,⟨Z1725,Z5593,Z1725,Z1725⟩,⟨(R u113 Z2551 113),Z6496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7256 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,Z7582,(R u1 Z102 1)⟩,⟨Z1127,(R Z5224 u96 96),Z1127,Z1127⟩,⟨(R Z1976 u104 104),(R Z5743 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2780,Z6724,Z2780,Z2780⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4242 u60 60) u124 124),(R (R Z7771 u99 99) u104 104),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1337,(R Z5399 u106 106),Z1337,Z1337⟩,⟨(R (R Z2290 u76 76) u106 106),Z5968,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2965,Z6876,Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4459 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5505,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),Z6212,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3292,Z7085,Z3292,Z3292⟩⟩,⟨⟨Z967,(R Z4672 u106 106),Z967,Z967⟩,⟨(R Z1791 u39 39),(R Z5618 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6542,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3602,(R Z7312 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3873,Z7692,(R u12 Z161 12)⟩,⟨Z1186,(R (R Z5274 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2051 u39 39),(R Z5770 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2820,(R Z6770 u99 99),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4304 u60 60) u124 124),(R Z7803 u104 104),(R u65 Z452 65)⟩,⟨Z1370,(R Z5424 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z6024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,(R Z6923 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z712 80),(R Z4530 u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),Z5531,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2500 49),Z6284,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3331,Z7122,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4712 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1833,(R (R Z5651 u60 60) u124 124),Z1833,Z1833⟩,⟨(R Z2654 u60 60),(R Z6580 u99 99),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3651,(R (R Z7369 u64 64) u99 99),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R (R Z7376 u64 64) u104 104),(R u1 Z16 1)⟩,⟨(R u24 Z995 24),(R (R Z4722 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1838,(R Z5658 u96 96),Z1838,Z1838⟩,⟨Z2667,(R Z6596 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R Z7698 u99 99),(R Z190 u72 72)⟩,⟨Z1193,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,Z6793,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z475 12),(R Z4328 u96 96),(R (R Z7816 u64 64) u104 104),(R u12 Z475 12)⟩,⟨Z1384,Z5431,Z1384,Z1384⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),Z6948,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4538 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5538 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3361,(R Z7138 u99 99),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7519,(R u65 Z34 65)⟩,⟨Z1018,Z5118,Z1018,Z1018⟩,⟨(R u109 Z1905 109),(R (R Z5699 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6648,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4146 u96 96),Z7720,(R u8 Z261 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5330,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2198,(R (R (R Z5840 u60 60) u106 106) u124 124),Z2198,Z2198⟩,⟨(R u24 Z2856 24),Z6834,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z531,Z4368,Z531,Z531⟩,⟨Z1410,(R Z5459 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z6082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7000 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4576,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5574 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6416 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7207 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7543 u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R Z5724 u96 96),Z1956,Z1956⟩,⟨Z2769,Z6704,Z2769,Z2769⟩⟩,⟨⟨Z300,Z4200,(R Z7745 u104 104),Z300⟩,⟨(R u93 Z1299 93),Z5373,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2241 u99 99),(R (R Z5863 u60 60) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2928 113),(R Z6854 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4420,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5492 u106 106),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3209 u94 94),Z7037,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨Z1750,(R (R Z5601 u96 96) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6516,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7266 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R Z7599 u99 99),(R u65 Z117 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5247 u96 96),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z5748 u96 96),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2785,(R Z6740 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4248,(R Z7776 u99 99),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1348,Z5408,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R Z5993 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2972 u60 60),Z6890,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4492,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5511,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6232 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7090,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z972,(R (R Z4682 u60 60) u124 124),Z972,Z972⟩,⟨Z1822,(R Z5634 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,(R Z7344 u99 99),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R Z7391 u64 64),(R u65 Z21 65)⟩,⟨Z999,(R (R Z4727 u60 60) u124 124),Z999,Z999⟩,⟨Z1860,(R (R Z5669 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2676 u124 124),(R Z6604 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R Z7705 u104 104),(R u1 Z201 1)⟩,⟨(R Z1197 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2148,(R Z5798 u106 106),Z2148,Z2148⟩,⟨(R u103 Z2832 103),Z6800,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z502,Z4346,(R Z7826 u64 64),Z502⟩,⟨Z1390,(R Z5436 u106 106),Z1390,Z1390⟩,⟨(R u109 Z2324 109),Z6058,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R Z6958 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),Z5542,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R Z6370 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3403,(R Z7146 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z7524,(R u1 Z40 1)⟩,⟨Z1025,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1025,Z1025⟩,⟨Z1924,(R (R Z5706 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2742,Z6660,Z2742,Z2742⟩⟩,⟨⟨Z281,(R Z4162 u106 106),(R Z7726 u64 64),Z281⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5342,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2210,(R Z5848 u106 106),Z2210,Z2210⟩,⟨Z2868,(R Z6839 u99 99),Z2868,Z2868⟩⟩,⟨⟨Z555,Z4384,Z555,Z555⟩,⟨Z1414,(R Z5463 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6092,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7007 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4583,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R Z7239 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3799,(R Z7551 u64 64),Z87⟩,⟨(R u93 Z1083 93),Z5207,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,(R (R Z5736 u96 96) u106 106),Z1968,Z1968⟩,⟨Z2773,Z6713,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z342 103),Z4220,(R Z7753 u64 64),(R u103 Z342 103)⟩,⟨Z1322,(R (R Z5379 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u12 Z2249 12),(R (R Z5870 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,(R Z6858 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z580 12),(R Z4442 u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1471 29),Z5497,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6180,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),Z7054,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z933,(R Z4660 u106 106),Z933,Z933⟩,⟨(R Z1760 u106 106),(R Z5606 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,(R Z6532 u64 64),Z2575,Z2575⟩,⟨Z3575,(R Z7277 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3853,(R Z7622 u64 64),(R Z139 u99 99)⟩,⟨Z1148,Z5257,Z1148,Z1148⟩,⟨(R u8 Z2043 8),(R Z5752 u96 96),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2802,Z6753,Z2802,Z2802⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4273,(R (R Z7795 u64 64) u99 99),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1355 u94 94),Z5414,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6000 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2994 u124 124),(R Z6900 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z6256,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7096,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z982,Z4695,Z982,Z982⟩,⟨Z1826,Z5638,Z1826,Z1826⟩,⟨(R Z2626 u99 99),(R Z6566 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3633,Z7348,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z7490,(R u65 Z25 65)⟩,⟨Z1003,Z4732,Z1003,Z1003⟩,⟨(R (R Z1867 u99 99) u104 104),Z5678,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2681,(R Z6616 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3963 u60 60) u124 124),(R Z7709 u104 104),(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),Z5314,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2153,(R (R Z5804 u60 60) u124 124),Z2153,Z2153⟩,⟨Z2841,(R Z6810 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4353,(R Z7836 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,Z5441,Z1400,Z1400⟩,⟨Z2329,(R Z6066 u99 99),Z2329,Z2329⟩,⟨(R Z3046 u124 124),(R Z6984 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4550 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1569 29),Z5555,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,(R Z7162 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7532 u99 99),(R u1 Z44 1)⟩,⟨Z1035,(R Z5158 u106 106),Z1035,Z1035⟩,⟨Z1937,(R Z5713 u96 96),Z1937,Z1937⟩,⟨Z2750,Z6674,Z2750,Z2750⟩⟩,⟨⟨Z291,(R (R Z4178 u60 60) u124 124),(R (R Z7733 u99 99) u104 104),Z291⟩,⟨Z1254,Z5357,Z1254,Z1254⟩,⟨Z2219,Z5853,Z2219,Z2219⟩,⟨(R (R Z2889 u88 88) u104 104),Z6845,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z559 u76 76),Z4403,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1424,Z5469,Z1424,Z1424⟩,⟨(R u109 Z2365 109),Z6118,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3181 u64 64),(R Z7011 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z906,(R Z4595 u106 106),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,Z7243,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7565 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),Z5217,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1973 u104 104),(R (R (R Z5740 u60 60) u96 96) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2777,Z6721,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z346 103),Z4238,(R Z7767 u64 64),(R u103 Z346 103)⟩,⟨Z1329,(R (R Z5387 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u12 Z2257 12),Z5954,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2956,Z6864,Z2956,Z2956⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4452,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1476 29),Z5502,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6202 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3260,(R Z7067 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z959,(R Z4666 u106 106),Z959,Z959⟩,⟨(R Z1786 u39 39),Z5612,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6538 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,(R Z7289 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3861,(R Z7689 u104 104),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u24 Z1158 24),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2048 8),(R (R Z5758 u60 60) u124 124),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2816 103),(R Z6763 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4288 u106 106),(R Z7800 u104 104),(R u65 Z441 65)⟩,⟨Z1360,Z5418,Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z6012,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6910,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4520 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z5526,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z6272,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,(R Z7119 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z986,Z4707,Z986,Z986⟩,⟨Z1830,Z5648,Z1830,Z1830⟩,⟨Z2651,(R Z6573 u99 99),Z2651,Z2651⟩,⟨Z3642,(R Z7354 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7500 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1879 45),Z5694,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4132,Z7713,(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5322,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2159,(R (R Z5814 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u24 Z2847 24),(R Z6830 u99 99),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4358 u60 60) u124 124),(R Z7845 u64 64),(R u12 Z518 12)⟩,⟨Z1406,Z5449,Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z6074,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3050 u124 124),Z6990,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4563 u106 106),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1593 93),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2520 113),Z6396,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3452,(R Z7180 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z7539 u104 104),(R u65 Z64 65)⟩,⟨Z1039,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1039,Z1039⟩,⟨Z1946,(R Z5720 u96 96),Z1946,Z1946⟩,⟨Z2762,Z6684,Z2762,Z2762⟩⟩,⟨⟨(R Z295 u72 72),Z4188,(R Z7741 u104 104),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5367 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u99 99),Z5858,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2893,(R Z6850 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4412 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,(R (R Z5478 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2386 45),(R Z6136 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3205,Z7017,Z3205,Z3205⟩⟩,⟨⟨Z921,(R (R Z4611 u60 60) u124 124),Z921,Z921⟩,⟨Z1733,(R (R Z5595 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R Z6500 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R (R Z7257 u99 99) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,Z7585,(R u1 Z103 1)⟩,⟨Z1128,(R (R Z5232 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u103 Z2019 103),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2781,(R Z6730 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4243 u60 60) u124 124),(R (R Z7772 u99 99) u104 104),(R u8 Z357 8)⟩,⟨Z1341,(R (R (R Z5400 u60 60) u106 106) u124 124),Z1341,Z1341⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5976,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z2966,(R Z6880 u64 64),Z2966,Z2966⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4460 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2457 u16 16),Z6216,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3293,(R Z7086 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z968,Z4675,Z968,Z968⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6543,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,Z7322,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3874,Z7693,Z177⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨Z2083,(R (R (R Z5771 u60 60) u106 106) u124 124),Z2083,Z2083⟩,⟨(R u103 Z2821 103),(R Z6771 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z455,Z4314,(R (R Z7807 u64 64) u104 104),Z455⟩,⟨Z1380,Z5425,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3015,(R Z6924 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R Z722 u94 94),(R Z4531 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1510 29),(R Z5532 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2502 49),Z6288,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3333,Z7126,Z3333,Z3333⟩⟩,⟨⟨Z991,Z4716,Z991,Z991⟩,⟨Z1834,Z5652,Z1834,Z1834⟩,⟨Z2660,(R Z6582 u99 99),Z2660,Z2660⟩,⟨Z3652,(R Z7370 u104 104),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31735 ok31735)
