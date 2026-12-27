import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s28657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228003) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 810734797835272222) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 7084369478396991160372) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 90169885884436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900803497552822404) (lf 783713199668355102) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92487031301390908245950482) (lf 9371864810638310735902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 8855401025763917086774) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 129754720993336) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 1080973869248479299) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 13690830888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 131955757547606) (lf 123709622493337) (lf 123709622493337)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847))) (node (node (lf 972861642219094152) (lf 963853888912687128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 680003) (lf 8855355984270085161004) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 8781532959386884407304) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 8707836094666878156880) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 7527046288075924013086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 7896107282434980642868) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 108861583835156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11610988683) (lf 1335336) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 810742494416699432) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 123158187999296) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 129756331606096) (lf 16577880247) (lf 16577880247))) (node (node (lf 47830836371475) (lf 1080976068271767619) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511056563710483300376) (lf 1080987063388209192) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122060556353738) (lf 7969633025762309292040) (lf 122060556353738) (lf 122060556353738)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765))) (node (node (lf 122058542669974) (lf 7822203197156533583896) (lf 122058542669974) (lf 122058542669974)) (node (lf 117111747289221) (lf 98967723868206) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8707908112678497615880) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 134156257230956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7084360459103108497438) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8855401024664405458996) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 8560172038198548529174) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745353871) (lf 954858784151683107) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 1080959575597105192) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 9371864833728054919240) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 7969741127546529169444) (lf 16577798361) (lf 16577798361))) (node (node (lf 100615985488007) (lf 17046683715) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 193520556769360) (lf 118756383326216) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 134152767569976) (lf 3490077) (lf 3490077))) (node (node (lf 88255274378863047984037892) (lf 105563317338136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 105564793733166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8707601870102859120652) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 900803493190197272) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 105563719991326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 112162400469046) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 129753378816036) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 1080963977066709046) (lf 12013723795) (lf 12013723795)) (node (lf 11437233557518980268054) (lf 1080963973643681832) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48933972287513) (lf 123158993305676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3113068) (lf 8707908128071660404772) (lf 3113068) (lf 3113068))) (node (node (lf 48932092846103) (lf 6715326495137909162008) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 129755526299716) (lf 3375405) (lf 3375405))) (node (node (lf 56628003266567) (lf 116558433779736) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745221) (lf 8855355985369596788782) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 91268994875406) (lf 16040960235) (lf 16040960235)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 918821190502776862) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8560262138234951729288) (lf 8264961099116549947444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497500845) (lf 127553281785876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5033287691) (lf 900806791725080606) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 131951999451166) (lf 12282388627) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 109964048269376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1103514964915290292) (lf 114362363281476) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 13691543628) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 1080976068271767592) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 139654083887216) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 8560262118987189125158) (lf 3318163) (lf 3318163))) (node (node (lf 972878684850651272) (lf 6715389545532692463640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1728707) (lf 123156845821996) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549)) (node (lf 3309881) (lf 8781713142954398154832) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 8264916051025648255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531337228) (lf 112162266251316) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203907735783) (lf 9003074038853966594068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472325) (lf 864785690750451747) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 918828887084204072) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 8265096213702441074752) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 129756868477016) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 14228414548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 7084333445201925619756) (lf 106115288719513) (lf 106115288719513)) (node (lf 123160135106764) (lf 7305577260705321746440) (lf 123160135106764) (lf 123160135106764)) (node (lf 3178773) (lf 9002902921859335503928) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9371756733043346669614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 1360147563759878182) (lf 7822230222052832739358) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 62128917192777) (lf 7527136373262611120182) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 8560226081394077073430) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171593) (lf 12080021539) (lf 1171593) (lf 1171593)) (node (lf 9002839869819446395028) (lf 12080021544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 131954818023496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580601) (lf 7305739405685070168100) (lf 16443580601) (lf 16443580601))) (node (node (lf 6715326495144419672198) (lf 1080980469741125716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466222563498) (lf 9371756731943835041836) (lf 104466222563498) (lf 104466222563498)) (node (lf 1013431976714764496) (lf 1114120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440927) (lf 8560181070686570725444) (lf 3440927) (lf 3440927))) (node (node (lf 125906229502117) (lf 8855301930079440338968) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 8855301942174068244526) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 9002839847275296391180) (lf 57731139051561) (lf 57731139051561)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (node (lf 16174817455) (lf 9371810767442782191646) (lf 16174817455) (lf 16174817455)) (node (lf 5839167571) (lf 8855355989767643299894) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 107763280150566) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893651) (lf 12885426211) (lf 1677893651) (lf 1677893651)) (node (lf 11437512780695877238806) (lf 954868679756480552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 8855392030659290234956) (lf 123709622509781) (lf 123709622509781)) (node (lf 210015244697710) (lf 130852890460196) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48932092846089) (lf 7822131139562495524888) (lf 48932092846089) (lf 48932092846089)) (node (lf 21475369016) (lf 9371810775139363586092) (lf 21475369016) (lf 21475369016)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 8560226107782356140102) (lf 3359023) (lf 3359023))) (node (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 123156980039726) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458493610) (lf 130851414065166) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 7181033515) (lf 1008893184392364062) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 8707601874500905631764) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155085) (lf 954849988058832926) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 8855392005370522796062) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 9371846814931498893376) (lf 119311307415701) (lf 119311307415701)) (node (lf 65428660084791) (lf 130855037943876) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 954862087250813074) (lf 954875276826345539) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558569) (lf 15033172008) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 8855446078252865290324) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 8707908129171172032550) (lf 3449251) (lf 3449251))) (node (node (lf 19059081228) (lf 7822194189957278826520) (lf 19059081228) (lf 19059081228)) (node (lf 97926681115941660810297348) (lf 8265096202707324796972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 108860778528776) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 8707908156658962727000) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 7084333437505344225310) (lf 11611234469) (lf 11611234469)) (node (lf 130306960629957) (lf 8855355988668131672116) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374758) (lf 118757322850326) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171471) (lf 954857689941966892) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1008900880973791272) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713788950) (lf 8855401031261475225664) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204310421687) (lf 130857453863016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 7822203208151649861676) (lf 12953526453) (lf 12953526453)) (node (lf 17114587351) (lf 82472499068936) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 114361557975096) (lf 3277079) (lf 3277079))) (node (node (lf 1368227) (lf 7527091320773662916632) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631)) (lf 3375433))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 7379517371482252951582) (lf 16040452267) (lf 16040452267)) (node (lf 1513271053890756680) (lf 8265006136212335362102) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194349) (lf 129752439291926) (lf 16175194349) (lf 16175194349))) (node (node (lf 14026907785) (lf 963869287243235380) (lf 14026907785) (lf 14026907785)) (node (lf 31339772796967) (lf 1080962874132037672) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 9371900862525073948744) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306679992) (lf 7305793448880598712356) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7896026205551489900678) (lf 1008923970718318627) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565801316524) (lf 100067101294636) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709823844560) (lf 8560027915313891016712) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178789) (lf 8560226106682844512324) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 7896107267041817853976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 7822320302841473335342) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145191) (lf 108861046964236) (lf 16175145191) (lf 16175145191)) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 963859940656201752) (lf 40134926082057) (lf 40134926082057)) (node (lf 1974445) (lf 7896107270340352737310) (lf 1974445) (lf 1974445)) (node (lf 16309199059) (lf 123157516910646) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 129753513033766) (lf 2007157) (lf 2007157))) (node (node (lf 3556974613) (lf 13422362659) (lf 3556974613) (lf 3556974613)) (node (lf 135802505339063) (lf 1144019866924613672) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 8855446073854818779212) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204243271902) (lf 8707691956389057855526) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10330573028832560971784) (lf 783709901133512728) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 21475369016) (lf 7896107278036934131756) (lf 21475369016) (lf 21475369016)) (node (lf 1990891) (lf 8707691939896383438856) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 8707836089169320017990) (lf 3277107) (lf 3277107))) (node (node (lf 1035927981061849222) (lf 8265105198911463276568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 8265096203806836424750) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742765) (lf 101164599672846) (lf 7315742765) (lf 7315742765)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 6641602572536254922782) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 9371810779537410097204) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 7674728321559367811092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5167489029) (lf 94568939094056) (lf 5167489029) (lf 5167489029)) (node (lf 64324987412501) (lf 9371909846634584522782) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 8855355995265201438784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 65427854778423) (lf 129755660517446) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 30238650343447) (lf 963882476215304259) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 1008922871206674472) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 9372026971011221946454) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 129753513033766) (lf 3178761) (lf 3178761))) (node (node (lf 19193389070) (lf 6715398552731947221016) (lf 19193389070) (lf 19193389070)) (node (lf 112713432342661) (lf 9371909854331165917228) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 8560262102494514708488) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 8781713156148537688168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 7895990176750040891422) (lf 15906218149) (lf 15906218149)) (node (lf 8707800064226900869260) (lf 123157382692916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788341934) (lf 90170020102166) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671480971) (lf 1008913530458210348) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025317) (lf 11677319208) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 112163608428616) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 1949806) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879239) (lf 16107462768) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 9371729710346070769708) (lf 417835) (lf 417835)) (node (lf 193520556769360) (lf 101164197019656) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375389) (lf 8707908139066776682552) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 8855256894083166552088) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 8855256906177794457646) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (lf 3293515))) (node (node (node (lf 2617434119) (lf 810731500307120152) (lf 2617434119) (lf 2617434119)) (node (lf 16040452239) (lf 8855256897381701435422) (lf 16040452239) (lf 16040452239)) (node (lf 132506252353741) (lf 7896107283534492270646) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 107763145932836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 900819985864613942) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 12214255656) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 9371954905720602493000) (lf 53332287348761) (lf 53332287348761)) (node (lf 134155989614776) (lf 108862657576996) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 31337759301653) (lf 1080987066810892384) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114341567) (lf 9371765739143089799212) (lf 17114341567) (lf 17114341567)) (node (lf 876579) (lf 6789149491433807593480) (lf 876579) (lf 876579)) (node (lf 3326245) (lf 8781623064364780814404) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 7822338305145354944536) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145161) (lf 8781713105571002810380) (lf 16175145161) (lf 16175145161)) (lf 3539287))) (node (node (node (lf 10268778631) (lf 1080971123154092056) (lf 10268778631) (lf 10268778631)) (node (lf 3691421747) (lf 7822338308443889827870) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 8265096208204882935862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852564533) (lf 108863999754296) (lf 7852564533) (lf 7852564533))) (node (node (lf 5704425477) (lf 954873077803057219) (lf 5704425477) (lf 5704425477)) (node (lf 135801968418967) (lf 963880277192015912) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 123159530176596) (lf 119311441666201) (lf 119311441666201)) (node (lf 1148553160883421374) (lf 8781532975879558823974) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119307280507017) (lf 900803493189976088) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 112161729380396) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 7674728314962298044424) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 129755660517446) (lf 3408183) (lf 3408183))) (node (node (lf 57727112241189) (lf 9371954879332323426328) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 8855401021365870575662) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 82473304375316) (lf 62129722466349) (lf 62129722466349)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3260771) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 819741997224230942) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 7379517383576880857140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873101) (lf 101165002326036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 810734798842003486) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 116558836432926) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 9371909859828724056118) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547861) (lf 130854232637496) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 1144024264971190307) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 954875276826345512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 139652339056726) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 8560226090190170095654) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850667668) (lf 1008889885857480728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1614019) (lf 9371864818334892130348) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 107761266884616) (lf 7047258149) (lf 7047258149)) (node (lf 3178809) (lf 118761215164496) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 8265042163909842763828) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584177088541573222) (lf 8560226080294565445652) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758472331) (lf 123151745089571) (lf 13758472331) (lf 13758472331)) (node (lf 11363446580124630417428) (lf 819749693805658152) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 131954281152576) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 130855843250256) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650327047) (lf 1080976073842098252) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288719541) (lf 1144037459110920232) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 8707502788712033533960) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 107764488110136) (lf 3244301) (lf 3244301))) (node (node (lf 122058542669966) (lf 7895990173451506008088) (lf 122058542669966) (lf 122058542669966)) (node (lf 8412670172896167502018) (lf 7896017207143898185774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 134156391448686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 7379508364282998194206) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 8855446060660679245876) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 107762206408726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206178758790) (lf 819754099167117364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 1144009971319816232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 116561655005256) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 8560036937906308562980) (lf 16577798329) (lf 16577798329))) (node (node (lf 118208171532423) (lf 963886874261880899) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7822230229749414133804) (lf 1564851) (lf 1564851)) (node (lf 123710025179345) (lf 127552476479496) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 135252279214136) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414891845003001860) (lf 7822284261949826400280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 7822284274044454305838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 90169349013516) (lf 16577781959) (lf 16577781959)) (lf 3342673))) (node (node (node (lf 10134610055) (lf 918817891968114712) (lf 10134610055) (lf 10134610055)) (node (lf 12953444525) (lf 7822284265248361283614) (lf 12953444525) (lf 12953444525)) (node (lf 16174948553) (lf 7822338321638029361206) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 130852890460196) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 1144014369366499382) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695334) (lf 900825483422728232) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332287234073) (lf 131955086458956) (lf 53332287234073) (lf 53332287234073)) (node (lf 25502318700) (lf 127554355527716) (lf 25502318700) (lf 25502318700))) (node (node (lf 31337759285257) (lf 7379409281792660979736) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325167) (lf 7896071249239915102252) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 130855037943876) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120682653817520134) (lf 117657945423896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 9371864819434403758126) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 114358739402766) (lf 15906726091) (lf 15906726091)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440740) (lf 10603528222) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8560262142083443769480) (lf 8855256909476329340980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152652) (lf 129752305074196) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476787339) (lf 918821190502998046) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 12544308436063486623764) (lf 7896107289032050409536) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 13690830915) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 1144026463994478632) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 8265105231896812109908) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 8707836071577133973542) (lf 3326211) (lf 3326211))) (node (node (lf 19059081228) (lf 7379472332187444281368) (lf 19059081228) (lf 19059081228)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 8707754990291166740488) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 129756331606096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 8855211861385427648542) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 7822338320538517733428) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735727) (lf 130851816718356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758734477) (lf 918828892922937388) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740181) (lf 11543085096) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 8855392024062220468288) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 130856380121176) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301523) (lf 14227767363) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 7379481350381815316524) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 7674512142180183867400) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 98966247473176) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 7084369475098456277038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 134149546344456) (lf 7986864231) (lf 7986864231)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1360147563759878158) (lf 7896017198347805163550) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1513262256791060552) (lf 105565330604086) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1657386792662171728) (lf 114359276273686) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14026924169) (lf 12080930868) (lf 14026924169) (lf 14026924169)) (node (lf 9002857884217955877012) (lf 954862082686615592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 139651399532616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443449529) (lf 8560118002699601379364) (lf 16443449529) (lf 16443449529))) (node (node (lf 7895918115861830975622) (lf 1080980466318344259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 7084369473998944649260) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 6125057697579801018376) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473695) (lf 8707755023276515573828) (lf 3473695) (lf 3473695))) (node (node (lf 125906229436549) (lf 7527172385566955733016) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 9371810776238875213870) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121)) (lf 3424597))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (node (lf 1974447) (lf 7527172388865490616350) (lf 1974447) (lf 1974447)) (node (lf 7718232147) (lf 9371864823832450269238) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941843) (lf 12886237248) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957927) (lf 963875879145439272) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764553) (lf 9371900864724097204300) (lf 119311441764553) (lf 119311441764553)) (node (lf 25636626550) (lf 134151425392676) (lf 25636626550) (lf 25636626550))) (node (node (lf 10330428896601853558792) (lf 7895918115857467949080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 21475369016) (lf 7527172396562072010796) (lf 21475369016) (lf 21475369016)) (node (lf 1990887) (lf 7231952413996934955016) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 9002947965552190685254) (lf 3408175) (lf 3408175))) (node (node (lf 819750800901554310) (lf 8265096191712208519192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 131953073193006) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1163278) (lf 1941613) (lf 1941613)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1080950779504033822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 7896071253637961613364) (lf 13758980235) (lf 13758980235)) (node (lf 1080994217999302828) (lf 91269397528596) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3020005387) (lf 963859941058854942) (lf 3020005387) (lf 3020005387)) (node (lf 64325255864371) (lf 9371900839435329765406) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 112163071557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 1605700) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 16107044904) (lf 35737953558553) (lf 35737953558553)) (node (lf 23220338762) (lf 9371954912317672259668) (lf 23220338762) (lf 23220338762)) (node (lf 3482023) (lf 8781695105466144456742) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 7895981166252251250712) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 8855392013067104190508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 7969930263337716285448) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 129756868477016) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 7379481342685233922078) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 9371864822732938641460) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017710) (lf 127553416003606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603750411) (lf 963864889196724268) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 1080958476085461032) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 8855446067257749012544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310323415) (lf 1900648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615985504407) (lf 15033720928) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 7895990184446622285868) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 8707836081472738623544) (lf 3326231) (lf 3326231))) (node (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 7822239238048180518958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 107761535320076) (lf 6912794663) (lf 6912794663)) (lf 3457353))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 12819226791) (lf 7527091324072197799966) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078755400) (lf 8855301946572114755638) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074449) (lf 130851950936086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1712269) (lf 1080962874132037667) (lf 1712269) (lf 1712269)) (node (lf 31339772796951) (lf 864791188308672552) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 8855401035659521736776) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306548920) (lf 8707745998485074772004) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7896026205551422750854) (lf 1008923977362178134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 7822239236948668891180) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 8707601867903835865096) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 114362363281476) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682161262724) (lf 8855337958876459368472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 7896107279136445759534) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 8707836057283482812428) (lf 15638257865) (lf 15638257865)) (lf 3424599))) (node (node (node (lf 9740205143286557491204) (lf 963853888912908312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974465) (lf 8855337962174994251806) (lf 1974465) (lf 1974465)) (node (lf 14295916691) (lf 131953610063926) (lf 14295916691) (lf 14295916691)) (node (lf 7852679253) (lf 130853024677926) (lf 7852679253) (lf 7852679253))) (node (node (lf 5704458261) (lf 13423108168) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 918844280247222312) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 9371954907919625748556) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271870) (lf 101166210285606) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84122774184073) (lf 810731499300388888) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575609) (lf 8265042159511796252716) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 9002839845076273135624) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 118760544075846) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707295297670) (lf 8855401009271242670104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 8855392014166615818286) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194661) (lf 7969876223440722624526) (lf 7584194661) (lf 7584194661)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 6715389548831227346974) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 7527172400960118521908) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 8560172037099036901396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217674757) (lf 95660598951971) (lf 42334217674757) (lf 42334217674757)) (node (lf 31339638464533) (lf 8855446048566051340318) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 9371864829330008408128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13798700558169410289718) (lf 130855172161606) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836387863) (lf 1008918477656555596) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638497305) (lf 1080980466318344232) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 130853024677926) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 7379481339386699038744) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377215173) (lf 8855446056262632734764) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 8707836055084459556872) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 129757942218856) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 8264925058224903012382) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 131953475846196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 9076626829067826954262) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222795) (lf 1080958479508570156) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 954858784151683112) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 7896125307828606435400) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896681) (lf 1998964) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782161559) (lf 16107044931) (lf 118209782161559) (lf 118209782161559)) (node (lf 21072592938) (lf 7084360466799689891884) (lf 21072592938) (lf 21072592938)) (node (lf 193520556769360) (lf 107761266884616) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 9003074058645175894072) (lf 3391773) (lf 3391773))) (node (node (lf 55528357437477) (lf 9371765728147973521432) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789314) (lf 9371765740242601426990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 4765048839) (lf 819738698689306648) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 9371765731446508404766) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 8265042165009354391606) (lf 15101206733) (lf 15101206733)) (node (lf 16175177961) (lf 114360215797796) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 918834384642531382) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 954863182198259752) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 9372026963314640552008) (lf 48934106505241) (lf 48934106505241)) (node (lf 25502318700) (lf 8560262117887677497380) (lf 25502318700) (lf 25502318700))) (node (node (lf 48929945346069) (lf 1080987068958376032) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292335) (lf 7379562415175108132908) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 7305658325498614562824) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 118760409858116) (lf 3162407) (lf 3162407))) (node (node (lf 56628003282983) (lf 7896125281440327368728) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 112161863598126) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461640) (lf 129751768203276) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178841))) (node (node (node (lf 10268778629) (lf 1143997876691820568) (lf 10268778629) (lf 10268778629)) (node (lf 7717953587) (lf 7896125284738862252062) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 114361557975096) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704687637) (lf 963880277192015907) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 1008916274136809512) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 131955623329876) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 918817891967893528) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7969876220142187741192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 130855172161606) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174537) (lf 9372026936926361485336) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 7231799298206673846292) (lf 7315693645) (lf 7315693645)) (lf 3539297))))) (node (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 57727112224777) (lf 864777994169024542) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 7527091336166825705524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900154029) (lf 107762072190996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 819744752982736926) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 9371954895824997842998) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 1507384) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 1144024264971190339) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 963882476215304232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307448473) (lf 131956428636256) (lf 119311307448473) (lf 119311307448473)) (node (lf 3260675) (lf 8707800042780114944038) (lf 3260675) (lf 3260675))) (node (node (lf 7969822186296669536392) (lf 1080947480969150488) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 7674737322161552801800) (lf 7852630117) (lf 7852630117)) (node (lf 3211577) (lf 8707908152260916215888) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 7822194193255813709854) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8855337974269622157364) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666995246) (lf 114359142055956) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835723) (lf 810742494416699427) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530132) (lf 864785690750451752) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 65426915254295) (lf 139650862661696) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783959) (lf 1704016) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836371463) (lf 1144026463994478659) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974297) (lf 1144046255204073512) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 81372987424776) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7969885253729721565240) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552427150) (lf 8264925054926368129048) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 8781713103371979554824) (lf 7449944167) (lf 7449944167)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418185) (lf 9371954894725486215220) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 7674737329858134196246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171597) (lf 900818886352986164) (lf 1171597) (lf 1171597)) (node (lf 9002857885867424759972) (lf 900818886352863272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 117661166649416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577667257) (lf 8707610890496253411364) (lf 16577667257) (lf 16577667257))) (node (node (lf 118209782210711) (lf 1008922871206674467) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 7896017206044386557996) (lf 1564843) (lf 1564843)) (node (lf 123709890961617) (lf 129751499767816) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359007) (lf 7674737355146901635140) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044026257412) (lf 7896071238244798824472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 7896071250339426730030) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 11208351879) (lf 11208351879)) (node (lf 1433773) (lf 8265006123018195828766) (lf 1433773) (lf 1433773)) (node (lf 16175079633) (lf 7896125297933001785398) (lf 16175079633) (lf 16175079633)) (node (lf 7986896947) (lf 1343524) (lf 7986896947) (lf 7986896947))) (node (node (lf 945853788350218387) (lf 918839882200645667) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437512781245968695318) (lf 918839882200645672) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12691760790363645214744) (lf 139651667968076) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 8781397851398063046664) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 134153572876356) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 127552879132686) (lf 16040943819) (lf 16040943819)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440712) (lf 954849988058611742) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560262142083443753096) (lf 7379562419573154644020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218402152620) (lf 130851816718356) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 7896161313535881281566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308434414017740820) (lf 8265042170506912530496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975260759) (lf 127556503011396) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 810731505810817156) (lf 13691805772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 14227767336) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564270233) (lf 8855401042256591503444) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 8781623047872106397734) (lf 3350935) (lf 3350935))) (node (node (lf 2326548) (lf 7527046284777389129752) (lf 2326548) (lf 2326548)) (node (lf 46734412161093) (lf 139649520484396) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 8781541966586139164680) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 130855843250256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (node (lf 1351139264859291684) (lf 9371720695450234617886) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 134150351650836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 954857684640038952) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 9371900858127027437632) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 1769560) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 7527055302971760164908) (lf 12416639129) (lf 12416639129)) (node (lf 17114603743) (lf 8559955857719852957704) (lf 17114603743) (lf 17114603743)) (node (lf 3326229) (lf 8707800052675719594040) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 8855247886883911794712) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 7379517380278345973806) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 78074720927756) (lf 7449927751) (lf 7449927751)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1360147563759845390) (lf 8855247890182446678046) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1513271052884082760) (lf 7822284278442500816950) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1657386792662138960) (lf 118757322850326) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1712271) (lf 12080144436) (lf 1712271) (lf 1712271)) (node (lf 9002857885867424645268) (lf 963869282075574312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 7896161336625625464904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 15638143161) (lf 8707691955289546227748) (lf 15638143161) (lf 15638143161))) (node (node (lf 7896026205551489900690) (lf 1080980471888609364) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559213) (lf 7379517379178834346028) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 6789140484234552836104) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 8781541999571487998020) (lf 3490079) (lf 3490079))) (node (node (lf 810742502000967812) (lf 109961363914776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 8707745985290935238668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539285))) (node (node (node (lf 13356032135) (lf 954846689523949592) (lf 13356032135) (lf 13356032135)) (node (lf 1581229) (lf 109961766567966) (lf 1581229) (lf 1581229)) (node (lf 102158438002440724053245970) (lf 116560447045686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 118758396592166) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425491) (lf 12885450816) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669491) (lf 1008911876090232872) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384981) (lf 8855401037858544992332) (lf 14564384981) (lf 14564384981)) (node (lf 25636626542) (lf 7674674288259443916838) (lf 25636626542) (lf 25636626542))) (node (node (lf 10330573028832560988180) (lf 8855148807692109463576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 21475369016) (lf 109962706092076) (lf 21475369016) (lf 21475369016)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 114362497499206) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981531652258) (lf 8855392002071987912728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 139649654702126) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194667) (lf 8707601871202370748430) (lf 7584194667) (lf 7584194667)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 1144001175226744862) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 8265006135112823734324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 8707691946493453205524) (lf 1957999) (lf 1957999))) (node (node (lf 5167489035) (lf 1144003926154002462) (lf 5167489035) (lf 5167489035)) (node (lf 29140480991253) (lf 8265105202209998159902) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 7896125303430559924288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975162423) (lf 114362497499206) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 954862087250813060) (lf 963882476215304227) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 17046683688) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 9372026969911710318676) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795))) (node (node (lf 157232243326990) (lf 8855211858086892765208) (lf 157232243326990) (lf 157232243326990)) (node (lf 117111747322053) (lf 9371900847131911159852) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 95668115193886) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132676) (lf 116560312827956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 129752439291926) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603750407) (lf 1008900880973791267) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447573) (lf 1144008871808172072) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 9371954901322555981888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310323383) (lf 130857722298476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 17114587295) (lf 90169080578056) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 9002983986652628320312) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 7822239225953552613400) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 7896026214343152943150) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 108861046964236) (lf 16040927463) (lf 16040927463)) (lf 3162443))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 11745419407) (lf 100066161770526) (lf 11745419407) (lf 11745419407)) (node (lf 132505178579145) (lf 9371810780636921724982) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194345) (lf 91270471270436) (lf 16175194345) (lf 16175194345))) (node (node (lf 1712265) (lf 1080962877555081268) (lf 1712265) (lf 1712265)) (node (lf 31339772698647) (lf 900819985864507432) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 9371909869724328706120) (lf 48934106603545) (lf 48934106603545)) (node (lf 1108019664322756792) (lf 107763145932836) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1253401) (lf 1080981565829988419) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 9002749773083725561864) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 8560262135479863541828) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113556504708) (lf 9371846792941266337816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 8265042160611307880494) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145189) (lf 118756651761676) (lf 16175145189) (lf 16175145189)) (lf 3473751))) (node (node (node (lf 9740205152082650513412) (lf 1008913529116033048) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131954281660588) (lf 9371846796239801221150) (lf 131954281660588) (lf 131954281660588)) (node (lf 16309215443) (lf 139650191573046) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 1359910) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 13422362664) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 9372026965513663807564) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204243140798) (lf 7969876236634862157862) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119307280507029) (lf 819738698689347608) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559225) (lf 8855337969871575646252) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283)) (node (lf 3522869) (lf 8707908146763358076998) (lf 3522869) (lf 3522869))) (node (node (lf 31338833174565) (lf 9371909843336049639448) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013063) (lf 9371900848231422787630) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584194637) (lf 107761669537806) (lf 7584194637) (lf 7584194637)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 7084324430306089467934) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 109963242962996) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 7674737328758622568468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5167751181) (lf 98966985670696) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 9371954882630858309662) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 116561118134336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 1622086) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832447000599) (lf 1008918479804039244) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953443865) (lf 1008923970718318632) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 8707493781512778776584) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 134151559610406) (lf 3293449) (lf 3293449))) (node (node (lf 104464276177038) (lf 7527055291976643887128) (lf 104464276177038) (lf 104464276177038)) (node (lf 117111478853765) (lf 9371954890327439704108) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8781623031379431981064) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 130857453863016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 8855220868584682405918) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 7305793441184017317910) (lf 1974385) (lf 1974385))) (node (node (lf 10671480967) (lf 819750793317302307) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460773) (lf 963865983540641832) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 8265060189303468556360) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896665) (lf 2015350) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615985488019) (lf 16107724912) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 23623114840) (lf 108860778528776) (lf 23623114840) (lf 23623114840)) (node (lf 3440925) (lf 129754720993336) (lf 3440925) (lf 3440925))) (node (node (lf 29139809902597) (lf 7379562404179991855128) (lf 29139809902597) (lf 29139809902597)) (node (lf 963880284776317062) (lf 7379562416274619760686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 819744752580083736) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 7379562407478526738462) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948557) (lf 8855337975369133785142) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 118758262374436) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 963870381587218472) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 116561923440716) (lf 53332287332425) (lf 53332287332425)) (node (lf 25502318700) (lf 8707836070477622345764) (lf 25502318700) (lf 25502318700))) (node (node (lf 31337759301641) (lf 711652306692849688) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 7674593206973476683784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457321) (lf 8707908145663846449220) (lf 3457321) (lf 3457321))) (node (node (lf 56628540153895) (lf 8855355973274968883224) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 7822338317239982850094) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 130851279847436) (lf 7449976939) (lf 7449976939)) (lf 3211609))) (node (node (node (lf 110511187370117) (lf 1144003925751349272) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691405331) (lf 8265060166213724373022) (lf 3691405331) (lf 3691405331)) (node (lf 64327403610195) (lf 9371900852629469298742) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724904574675183108148) (lf 118759604551736) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 963880277192015939) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 1080973869248479272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 139652204838996) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 7969885243834116915238) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007049) (lf 10200875032) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 134153707094086) (lf 3473719) (lf 3473719))) (node (node (lf 57728185999399) (lf 774706000279437342) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 9371954891426951331886) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 7674521155976508391444) (lf 7315693613) (lf 7315693613)) (lf 3162467))))) (node (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (node (lf 57728185999369) (lf 900806791724859422) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 100067638165556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823949) (lf 118757188632596) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885804043) (lf 819741998096760862) (lf 2885804043) (lf 2885804043)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623812) (lf 9372026953419035902006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 108864805060676) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235077) (lf 13690830883) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 1008918473160097832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 139653010145376) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 114360350015526) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 6420241640352802766872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1663171) (lf 117659287601196) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 7969885227341442498568) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 127557308317776) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 7895981169550786134046) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124497688531386436) (lf 9371846808334429126708) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203907735787) (lf 118757188632596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 819749701120606252) (lf 11610988677) (lf 11610988677)) (node (lf 11363716797751741415444) (lf 900814488306286632) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 65426781003847) (lf 7896161332227578953792) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783927) (lf 127557845188696) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447049751) (lf 14227767331) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 6715398563727063498796) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 7231790284410349322248) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 8707755016679445807160) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 8855220865286147522584) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 8855247898978539700270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 129751499767816) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 1360112928808026126) (lf 98966650126366) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 62128917192781) (lf 9372026952319524274228) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 8560181045397803286550) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026924173) (lf 918833290969448500) (lf 14026924173) (lf 14026924173)) (node (lf 9002857885867424759956) (lf 918833285130780712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 123158724870216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 91270471270436) (lf 16443580633) (lf 16443580633))) (node (node (lf 118209782145159) (lf 1008922877850550356) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 1013431976714764496) (lf 130851011411976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 7969885260326791331908) (lf 3408159) (lf 3408159))) (node (node (lf 99517413499013) (lf 8265006119719660945432) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 8265006131814288850990) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (node (lf 1581231) (lf 8855301933377975222302) (lf 1581231) (lf 1581231)) (node (lf 1080987069898653896) (lf 8265060179407863906358) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 918839882200670272) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968597014) (lf 12885426216) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12691792317210438467608) (lf 7896161338824648720460) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244697710) (lf 129753378816036) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48932092846101) (lf 86871619387416) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 9002758780282980319240) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 7969930297422576746566) (lf 3506477) (lf 3506477))) (node (node (lf 100617059360903) (lf 131951596797976) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 117659421818926) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943787) (lf 129751902421006) (lf 16040943787) (lf 16040943787)) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 963857187447570462) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 7527136372163099492404) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080994218401956012) (lf 1212436) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 909820592747806859) (lf 10603749406) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1482805) (lf 8265096195010743402526) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 8855337980866691924032) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975260727) (lf 129755526299716) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 954846693886673028) (lf 954875282128011340) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 14362001448) (lf 31339772813337) (lf 31339772813337)) (node (lf 8265118743802991411352) (lf 9371909876321398472788) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3416479) (lf 118758396592166) (lf 3416479) (lf 3416479))) (node (node (lf 2326540) (lf 94568200896536) (lf 2326540) (lf 2326540)) (node (lf 97926681079912863791333380) (lf 7896161321232462676012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 9002902895471056437256) (lf 15906709733) (lf 15906709733)) (node (lf 3473723) (lf 134154378182736) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3211639) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264859291660) (lf 6715398556030482104350) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 114912724033677) (lf 8265060178308352278580) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 101165136543766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828891447050372) (lf 954857684640038947) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 963864884028997672) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617969311018801217558) (lf 8265105220901695832128) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140204310421719) (lf 129757942218856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 95669054717996) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321375) (lf 81372987424776) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 9002947957855609290808) (lf 3162391) (lf 3162391))) (node (node (lf 1351843) (lf 7379517368183718068248) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 7527091332868290822190) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 5534689831825006821388) (lf 7449927719) (lf 7449927719)) (lf 3227975))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 7084369466302363254814) (lf 11745452199) (lf 11745452199)) (node (lf 1513271053890756684) (lf 7896071254737473241142) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1657386792527921232) (lf 127553416003606) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1155209) (lf 963869282075574307) (lf 1155209) (lf 1155209)) (node (lf 1499191) (lf 1008905279020367912) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8855392028460266979400) (lf 1777753) (lf 1777753)) (node (lf 135256306680024) (lf 101166076067876) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7896026202252887867526) (lf 1144030862041055299) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 7527091331768779194412) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062288) (lf 7969732104954111623176) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522847) (lf 108864805060676) (lf 3522847) (lf 3522847))) (node (node (lf 1026919682631049378) (lf 7822320290746845429784) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 109962840309806) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 107761535320076) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359063))) (node (node (node (lf 1122313) (lf 963853888912646168) (lf 1122313) (lf 1122313)) (node (lf 16174817453) (lf 7822320294045380313118) (lf 16174817453) (lf 16174817453)) (node (lf 14430150867) (lf 117659958689846) (lf 14430150867) (lf 14430150867)) (node (lf 1108019665060905138) (lf 127554489745446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1677893637) (lf 918844280247222339) (lf 1677893637) (lf 1677893637)) (node (lf 105015777091751) (lf 1080969471201902632) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764505) (lf 9371909871923351961676) (lf 119311441764505) (lf 119311441764505)) (node (lf 210015244697710) (lf 8560118003799113007142) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10330573028832560988168) (lf 9371657641756916432920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2621505) (lf 7822320301741961707564) (lf 2621505) (lf 2621505)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 8560262136579375169606) (lf 3506479) (lf 3506479))) (node (node (lf 1035923583015338118) (lf 9371900836136794882072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135164195684672269221896) (lf 7896161322331974303790) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742797) (lf 90169483231246) (lf 7315742797) (lf 7315742797)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 6420241643651337650206) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 7305793440084505690132) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3020005381) (lf 1144001175226966046) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412517) (lf 8855401012569777553438) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 8265060184905422045248) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975031351) (lf 127556637229126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 963882481382768716) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 963886874261880872) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 9371954913417183887446) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 8781713119864653971494) (lf 3547567) (lf 3547567))) (node (node (lf 19193389078) (lf 9371720692151699734552) (lf 19193389078) (lf 19193389078)) (node (lf 125907840344261) (lf 8855401020266358947884) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 114358336749576) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 134154915053656) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 7822203200455068467230) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 117659824472116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 1228822) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1215997189164187654) (lf 1008900885470511148) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973625493) (lf 918829986595848232) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 9372026958916594040896) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 1933420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 8855220876281263800364) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 118759604551736) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 8264961095818015064110) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 114358605185036) (lf 16577798375) (lf 16577798375)) (lf 3244363))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 8264961087021922041886) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 109963377180726) (lf 14027432137) (lf 14027432137)) (node (lf 16175194321) (lf 101166076067876) (lf 16175194321) (lf 16175194321))) (node (node (lf 114358739894408) (lf 1080962874132160564) (lf 114358739894408) (lf 114358739894408)) (node (lf 65424767508519) (lf 918834384642424872) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 8855446071655795523656) (lf 53332287348809) (lf 53332287348809)) (node (lf 135255501242552) (lf 9002902910864219226148) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 13745439023113) (lf 1144031961552699459) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 8855256905078282829868) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 90169080578056) (lf 843811) (lf 843811)) (node (lf 3309861) (lf 8707836088069808390212) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 8855337970971087274030) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 8707908114877520871436) (lf 15638241481) (lf 15638241481)) (lf 3490135))) (node (node (node (lf 79791760605869319544422404) (lf 1080953530968047640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 112160789856286) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7896161326730020814902) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 107764488110136) (lf 7852564565) (lf 7852564565))) (node (node (lf 3556941829) (lf 13423370312) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669463) (lf 954873077803057192) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 117661971955796) (lf 14564384969) (lf 14564384969)) (node (lf 140203706269886) (lf 8707745999584586399782) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715094462601) (lf 864774695634141208) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 9371846803936382615596) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 127556637229126) (lf 3359031) (lf 3359031))) (node (node (lf 22542605918217) (lf 8855446045267516456984) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8265105211006091182126) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194605) (lf 129751902421006) (lf 7584194605) (lf 7584194605)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 15771984011) (lf 7379472335485979164702) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 8560181044298291658772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 109962102112296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864341) (lf 9372026940224896368670) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 117660629778496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 127557308317776) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650327059) (lf 1080976071694614604) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511025036863824265240) (lf 1080981565829988392) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728715) (lf 7305550239107557474312) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217))) (node (node (lf 122056462221454) (lf 95667712540696) (lf 122056462221454) (lf 122056462221454)) (node (lf 125908377247941) (lf 9372026947921477763116) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 118756383326216) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 130857722298476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 9371729702649489375262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 8855392017465150701620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 7674728322658879438870) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 1008901980485435432) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 8855355999663247949896) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896633) (lf 6789149506826970382372) (lf 16577896633) (lf 16577896633))) (node (node (lf 118208171532435) (lf 17046683683) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 23623114832) (lf 114358336749576) (lf 23623114832) (lf 23623114832)) (node (lf 3473693) (lf 130854232637496) (lf 3473693) (lf 3473693))) (node (node (lf 55528894308389) (lf 7527136356769936703512) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 7527136368864564609070) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1146892) (lf 16040911047) (lf 16040911047)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 819738699561877528) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 7527136360068471586846) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 9371846809433940754486) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 127554355527716) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 963870386754863158) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 1008906378532012072) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 117661435084876) (lf 53332287332377) (lf 53332287332377)) (node (lf 3113076) (lf 118758262374436) (lf 3113076) (lf 3113076))) (node (node (lf 48929945346057) (lf 6346391613663047041048) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 7969741112153366380552) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 127556503011396) (lf 3162411) (lf 3162411))) (node (node (lf 56628540203047) (lf 9371864807339775852568) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 7896125293534955274286) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 90169483231246) (lf 7449960523) (lf 7449960523)) (lf 3293529))) (node (node (node (lf 13490135177) (lf 1143997876692082712) (lf 13490135177) (lf 13490135177)) (node (lf 7717969971) (lf 8855355976573503766558) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610181) (lf 8265105215404137693238) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 127555697705016) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190675) (lf 1080973869248479267) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1144024264971190312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 123159664394326) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 9002902911963730853926) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 954846689523728408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8707745983091911983112) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 8560262142076933308496) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241161) (lf 783713199668396062) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9372026949020989390894) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 8559964871516177481748) (lf 7315497005) (lf 7315497005)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p28657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff48534ff78a62409a17dc1b105f6401217ac1b105ea17140f644bd8b8612f241cc4870fe21f2641f87c890671d7c1b4480d80da3fda1c8c37b0721078e0d481e2875f169c1d741f380d206c417d81f28b9b1c7c40685cc905f03640ad8128902f0e1403584c307811ffe2ee86250aba205c41c87fe8e67149c24c469b8b720efe1c28061077d001e2d585dd0d3620bc41988390f2a1ffc399855d000e04a2865c6550bb516c60b1829f0b611e0e2c484850cf916c60fd82d70f0616c2392c8370e49432600e80c2a18f14b42a6478b90961e2c19d50c5869e0b2a3d7c7af20d515c62b88634a1870e142dc83f9077d3fce0d88ff2893f1ab4181449b8936145c24f50c18d5a132a1d4c383075142fe1d787af816e1c9c3d750bd8ac218d285dc51f0a3a1312397c8370e5d42e616c869a85570ad415583488b6306a42d844338bba180212ac255203510b6219842d0a4141ae2d683ae8d3b1a742bd47a990721ffc2ae47098e121ea2416c825106e20b22d8c5b120d542de2f08634a16b1cec3a350b3843a0d22858c5bb204107c60d881f0a15f0d94856c535034142ae28e8434899b0dec2c4847f0721132e265851b099942a6024817ea00301b4800508389de1c7623784c88c730e0c31c4077a106014c40580770fda1c72853c179214b017404043058b8601841e0430386060d0c182472790621c9a0a4c00f00160522851c00b02950eee1c283ba8e63206439842cd80ce0efa164c2cd067e0b22850c6eb213f3eb40cb509d8a46426e29585489fe701b47f95099826a14cc26444bd897a0eea84bc35f0de942560a88e0302ca39f20a8c16302d2381a0a6c151002e053280fc6a7203d424e84990951cbe080473f5095840a081c72b50939a8634e41018d34a1233aec73282a11c1d423e0d78043039942368468e071cfa0564718508da11a380c0b08df8a11b059c0ad8e2ea1170374086508988be421e284854e8c27148c27e85488c1f184c2b0860ea10b210c3b2c8230ec9420e2d385cea10316840ea507f867a0bc629781a285db0bc41768348a0fb0d6c17e507b81ba052a83bc55f0ac218ca7decfbd049520363ca880c8ec741dc3b150798b323faa82cc33b20b220ea83bc83f10993f667ec852083e717140f945518706148c29283aa8a9f154428a854ea0eb21543c9c33b0f461e4a839c84f0ef720d43bd50718a5e1522837c4710cdd41b60d98217004d1eb602987aca0d70b5c0f15069803215ea833c5b3075d41962e08634875f0df41d741c1805607021d8c37d00b60ec2831c75510532064414506185060d223a9c1b10b8215ea25cc0e3097211e20e0c1a707a607dc02881c10e3701d43a988390e35417e82a87bc8f5b0df41d780750f5a20dc38c505d90821f2e41a87caa0b70e0c1fe803f07514166425878a907b069c7f681c48e1f20f438790578fe214f21c7c37b071d415641b87aca0a703cc7025051834e0702334c6690a411e0e18f875b8eb620dc3c1504f81ba043a826c53506ca1bda7e1c35d1f85412e81e853ca093149c1ca8436a08f14c435b86f4a08b04640cb504386b21a7437a50418bfe1b8281fc53f207b0dbc81dc7f70ff21e7a81cc52d206940de26e85389f6f17d47db503586b21bda819c7110e9140c629e811589060632088c111001e0452380c04907491bfe00487010dfd0f0e03583c2a05f1a7437a851b0cdd40b629f902b8dda40a67d587ee8e6f20d439b43c3870a130c2e183c2a04f0d8c37c50258b260e8a0f7c1b103dd40860d89020a04706c42e381eea0430bcc0f8501f86be1bca80ec6570c6d406e0d885bb03dd4066293843aa02f1a1c36a478585060bfa1fac3f50f091e1e40c878683d706c40f543bd870a0ef280ac46f0a4120ae1f98758902b20dc40a47098e1220aa809c5a100960e9a808c7ed0f510fd641c8752877b12fc1fa83bca01f0fdc3acc5b9200d1c3638687588e5b1c34396500d870a0ef2803c385077d40061c290068e8b40043a2500b8fde14fa804c1f30b82171437c50078b8e0efa802c5c503e1400e06e8148a003212c3f74fff8202041c0134ffd8a4e125a7fdc38507853fe63eb853e9fef0e142e383c29feb06c42e381f28e4720c4391472b90321caa408c83110211dd629284368e2f1c5c3ba4ff38b8e07c23e7c84b0f9d3fc639d87f09fdf20fc3b147d79f661fc23e9c7f90fad1c4638887d29fdb1ea43f687569fd71784306464b903a192a7f4c773106a21027f3c1b9184918c62b585710c613f962af85610c61212638a8844903b2124425881c9fc7042c1d0849e90433f342fb88430c961c4e38988209fc33eac41d4fdf860e0d1c1304fdd836606d41a44fdb8eb620dc3d2475f8f321cee41f873a8dfb3f241b542138dfa1d7c1094fd981c606827ebc387071214827eac46909613f4e073867109313f461c285bf00d60efa7e7c5f7045d3f362fb86e09f970a0c10ac215069e0d227e4cfb30f313f1e125833905c93f1608481889f8704cc0d046398b3a0ea231bc6370ad218e27e0c8551f7f0dac3d0c7170f411ff637e87fd0ab93ef637688510edb208c3b6476990961da27ddc0dd004d3ee623784989f6f192c7dac6e1103e3ece41f883c9f631e5c7d7c84b0e893eb6429874d8ff21d327d5c84b10913ea61b78fa79092212c3cb47158e2a1d027d2c31306e1) (ReplayFast.packedGroup 6 0xa9a8bfc7430f9945f6232854ea2f70cd41bb51798bd61b828bbc671058d45d60ec82e2a2e7153c214c465085145c6425843aa2df039c164516d82120b1a325c61d0c9545ae42287950a71192e32586ec8c6316f431851698a5e3f0a8b3c5f71f9a4596842822c8ee309e40ec877122c71db412451558d2e09e48aa516186a60cac1bb514f86c2453a8afc6eb1f5b3eb40cc515d8b860eea214c26d0851456e078818ca27b3fa41524dd38292429a6e6c46f092910a622d842919c53476296914c885310a41a5845b1a3a148c2308dcd099e152c28d833106ee0d0c34382c5202612526e6c45b1a3a034c30784ff171617fc89e8dd29a3b116c671845b08c210a4307833101aa034c67d8d1d0bfe2e2a68eccc9171644f4589838d1a3a404c6e65159a1262c4a8abc52b09e6152a8aad0750ddd10a622d842919c5451634b86ea9b8309e43c544299716116c2308441199230ec2ff8dc119f60e3433d86e310861eec89e84289b8337045c5845b088230ec6398279227a45128a5c52b2295451629185ff229a13fc28d91450ce21b8c41d82670f16083c5f55145892a12641c580e7228a10a28a9c09d22a303ec0c8514d89fe45328a7c0c105e14536291854aa28b45140c8514b89d2152a8a4cfe5224d451e2dd81eca28b1eec39f51438fa6214a39ac73b0e69450602381cca277045c34583009baf02745154dc181a609b406a845b2276375c069826d01aa0d4c22d832b06ee0d2c3078b13227e2e2c6718d1d813a17fc68e8dc10402371a89fc595039d44f65c5809d19c5375e3078b8b19c602742ff8dd6a2770cac3078b131716338c04e85ff1b8e081c68e5139839e07342af800b03dd44de035900ca26b0d4c1948376a26705cc83d51318b2a208e01e81d087f30fe441143f5a22a0a741fa44cd806e44547f684cc9f77018c7dd50c980c643240a9480b80ce409a15bc2b702210e46242839084bf019412f45cf901616a62d485cea25f1e2c3b0822e8ae315ac2b8512d8ca6176a895c04303a144a62cf81cea24f16d42ed511b8b42446a892c5330345074e00581d28cd719ac14651238082044a256c7d10959448602283a4898313047fd511f8b42012c1d545cd8b4e0f6401585830b9944762f381b2a237012c1d445cd8b9a01d225dc4bb096e1482217c4910e010fee2c983fb085d20d60248834885f0114217482b80da20aa88ac29d222944660358758a22f16341c743f78b720fda88ac58b0385444e32e83fb0bb5444620885e8a21f16e42ed510d85060c021fac3f5063d0fde1fb82cca21708c41a451098df6441e390809ea20b1f04226510385060d6c18051018a2a132287fc0ab087143f609780e4a1f701740bb8080a1f316540e845498a36152287bc687093543d67f086eca1e716840e94401880243c632e85daa1a316840e850c3807a073221fc061218510e621c8519087d1fae06e90d120f5097e12f87eaa1df0d7418050ed8a7a1e443f850eb8b8a07ba82fc34b0589124e24983aa889715a4305405b80b6417c22550e98a4a151a318c6310d71439e39d818ca1cb1edc39c50e38b7e3fea870c1210df5437e1b290dd8a6a068a86dc5250869436608180e4872316241c850d794a229c408c8c5894a3047408d8a508e071c0c05b50cb807e164c1d3509d8876402628e854c9fc72f9c0938bb08e4f0a2407247038e4e1c0a7efc4970a3e10da425c51d0a9120fe02f87ec906f1f043d34835892618e2418c0612019208e03087e8903314d40d248078826023a402c35b1fbd114682f84508ccf1b6433386d6900716641d3480186ba0bc23fcc52d0a4a15323fbc51b09311fb612b87eb8b8207ba395c72b0011171e2e383c08fd316e41e0407787b201da3f3c1b1201110be1c1842e8b6316d4865405180a216c23d1c5271fc507160d381c48387069c0e1439386f60e4a0f2c1a903c90ece1be83b28f031e8c3c0474f8f461d3a3a1c7a30e851ed63fc87b48f2b1fe43fb470b8f2a1c2a38fc7950e3d11b63f6846c8f1b1fb43c647078fda1c1a3efc7ed0fbd1eee41187ba8f67208c3d9475d90461d723b9c8350ee51e4641f87908e0b20fc38247b790961eda3bbc84b0eed0a0640c8280881f20c420747c190621f023c7c8370f1d1bee41b86fa8abb201c2ae47e5900a15723f1c8030ab91f16400855c8a271fac28947b98fce144a3dbc7e30a251ed63f485128f231f94289446d8f8a11b2207c7b7081d1e3e3da840e8f1b1ee4207433b8f220cea3b8c78f06751c163c6833a85031dc414040098e0a0022381c70300111bee37d80088e0f1c1c004470b8e160022840c5bf077541ae02b906aa0cf13a484e4305870a0c12166c385059940960d7908089730e2425c405b80b6419a380c3830e010ef603583bca0430e0c812422180d240820d9c1b3044107b60d881ec882b0e1c20a41d5835e07520e9c1af03a5073e0d781ce83a306bc0e843a587060e921d5c38307550f061c283c0851b06d41464479871211e20e6c1af03990e9e1c183a687470e0c1d142fb80d20bea40bc5c3102d42c603490b084ab019412a504786be411a7fac06d1fe9404e1c19012885f10bc1d350d5868e0d1417f50d38256009a868c0b9004d433e1588348a19b0184813c5bf200d40162f0860a9f970d6c7e547418e820cec3fc879085d70bac1a443fd807e)) (q (ReplayFast.packedGroup 6 0xb2295fc79906dd4af60da929684b30d8c29a904d04b2068a95dc849031d466628a919880cb01940f7421984320d2295cc34f03921a141625249a492092295bc343067a0b1a95ac83b108e4ace9288fbea537176494d50d38262434a958c5f7041e08b2957d29d03194ab60e492ab8d0a0b22954c12b23013ec67d88196a52b1ddc3b481d906224a52953c09120314a9613b878aa53f4a7c0c652a38bae1a1436a52a1838e04141644e4b9e0e392c16a8f30a53f212436f473f8eca1cfa94ad1750672091a8eec5351f8540be1b7820f23ba1e5a3a9c35f05061764817901f0d4e4a5436b90470c4e18a491e82ff060214348348753004a052a94ec75f06dd437616490d109351f9e3f3806521b942f62af90bc9fb3170463fc06903dd295e1a383410589256e0d08fd9029d1c264db8c7f0236295a03bc2870cdd00d63848034805300a40b1820700ed22e616282c7008e074245bc8b7117215ea4acc95912b615ea5bfc5f716fd40be1438681205d4a6e28686d49fef1a947fb5299a1262c4294bc285004d4a5634286d0a4e3140c36c4de18a4e0e5493884948d6b19c416546b18d6a1ac26efcde11bbe07e46f25293808643e2948c06503e14a3e93182caa217489482242a9869e0aa4885401d803a053a946c5f51d6d4a2e02f81eaa5130ce41245287a47a48ac8265285872a141424d528385520d22940c53506ca1be293fc62f0af51ac6358857aa4fb0864888526b8a0649aa93dc6df01ce19c424d52798c2a413293bc35d069149d608b8182a4e7049c0cb52718a3e10d2937c5f50dc149b6084849aa4d70e5424d5269863a0dc2933c57b0d4207a417f52658bee3ada931c347047d1aae156823e8d431a84355857aa1df0a0c87751178eca08ba3d7c0570f5d444e2c9911280a70814029446d870211b2140c1ad0501084e0d58212881f0dfc207478d86fe1e323c7c37f0f1d0e4601b9116806b00d41c844c18b7e1302899c05d226512f61c284bc85630d5c17840df8562037a249c59d0925434602590d0a1970ffc86545c780da171a812c04b2049497e7d78fab24bd49861ab9202a4bf1bac0cb868b022e132292ec4470a7d140629785010a95496e1b6875f2425496642392578f420dba8bbc73b1f6606348bb86dea4ab03cc0c650978a5a425a929c52508b2151a928cfaf1f56065c16c86eaa49f1a1c24c524d8d4e0c02925c62b209949267d586e905ba1e2a395c083005e1caa923c11b032d491626c8540a48714f4920d0290dd548fe2688fd4a47b14d41b286f4a3131a1c8c4523b82660d7417e52398d4a1b4a40cc3630c561bca34ec6a30d3919ae1b28535209a1bd4314869c88630d9440c42d1841e0da419d82d1048d10ae21584310a41160e015858300ed037e06f866a89270124249523787fe1a6a90ec6512439163603180c2871f163401b838ea0a300dc2c69050a0d3006c834438f871e3fb482852358b020e3a7fccff90dc148ce1938333029908f6021823ca463194491847838186035a384c7090f0548c62e08257216d47ce32d85bb23e508f62cd823d03a1443e32d858f221d48be08782caa45b11245e7522b8b7a18d2914c5db0ad315a4306471b8b1a00dc38d905085e701a417981eaa44f002c0614837906e0e3a912cfb106d9408e0369022a4471e641b452218eca1e7290fc0f317c91cae39580fca43b16fc85b51f38b1e176a2e6c0f523e5112e2c7844b0bb5075602381d480a7014c2e650bf80ae42fa845c049211518462b48610a43719642ed42b98b3e0ae290cc83d071d485e041809ea42b17d45a342b98572073a909c09d031d180e30186070af5484629986ad028a1322907c5e50a4143de08590f6858304fc0a1802683ab0b040ea520d87060e1c21a520b86ba14cc0a281a0a413103420285b91ff5481e1ae8133033948162998135033d480e2998135034148061ae8141033947fe7f8853ea3fb147c28e84c8a3f706648fcc7450a7947de7a88d95079a3da28fac049232947ce33d86e320ba47c623484d509153fa627f854e8a23354c77081ff1d890a9e7f482a683ab167c0ea44198a22106424451ef86c647b635285310de947ae2ce86cea3d3024406b51e58c5647928f3c31715e947961b186f6a3c73e9c37551e18a1645f28efc35923b147763b48246a3b717140f640e588ee03928ecc34b065e0dda8ebc06503d5475610785f9013a08ba8e9c20f03b209228d3d1a71081474622d854ea39f0d641bb51cd8bee46cc370517781ce45da8e5d1530cf61d0c42391aea393083c89751c7a0e61bba3b0c78b0ec208b28e2c33106ed470e03481eaa383166c0e751bf8d4e1bd28dec1d9048d46ee1a59134a3730a540c851b7a35e21240c851b588b21fe28a5c523229546ce107883b10861da43b28713049208b40fc86488ecf1d9c38a8190a363083c11751af8bfe1b8a89ec67b227946b6285854ea35714ac2a651a989fe45f28d3c7cb091541f60f3907ca34b19c436f51a38cf61b7a8a1d143096143a622d90e8a33b029c8ce51a1862e0daa8cfc61d0dd946760508026a3370a0c16351998a3a10ea8cbc437232b16641d451938dfa1b7a8c8c68b022e0c0a8c7c36b1f933f24370518d8932462e28f843aa313042424c51878a5a152a89ed13d0dbd46163bd8748a30717040f6518188e603923e6c7cd0e2e) (ReplayFast.packedGroup 6 0x166c4114eef850a43f2308c55f0c213b6e98e8e569d9739c475781f91cc13b0e9408365102e0682760c73b2425364e7b38f7f07b2364a75fc599074535be082804c8e8b1d140cb4d51a3f2065a159c2b32505352e6a88ebf1ade07e41028d4a9d7f354410381fd1a9535be6a681ff1d7d35466a88d6f03ea08046a54d6f9dde07dc6b74d519d963b0c0fd8d509a9f3b6c6a781f9040a357a6a7cd4f03fe3b0276dcedb1b3207dc7844045869e0114024928ea52f3f7494b8348a7931e5429f53c7a4b21b7a9e2c53f0e8a06629e1c9ff062228ba9e0d2250331007600a801ca77f4d9c85a9272a77b005c0058112a6bf19fc9af51b1a53a484a3b1d1b10ec6467a9a2c33d0de94a267f7822c8e9741143a5876d0c3a07649449344a77718748e951cd8c3a47329dcd0d12382423c21c53b78a0e3ffc0c453b596420c6c4fb534582324d129d9d19f27633f849375345a68a41129d7cfe10dc14eb613c939283cf04dc0f38302952b30e45c481b916211c2654a8708a75703841a44c0998122b7c567830b15d90be61b292e723da053a070c2f901c119b69b58e64851b0a341a440e181c219b414650738d2e1bbc8399174a75307ac945806902fd4e9e7e09144a74b1bf48d153a38d0e45b28aac20f22a94e869858fcca73f20ec7e6539d8a661c729cdd1292382423c812914126ad41be0dc8e64844b089414e829120dd4e6630e8771841e1dc29cbc13303054e5620f8cbea3e303d48f85393841e1c12152c30f054933c67f78705052e08b25bfccf10bea2dfa678ccf117354e4656f927316394e3e18c883322b52a5654a89e4a71b0c2c912536ba6d60632915c41124554e2e00783a4a7130e8402653298d4a4ca29c3c34d22c1471e18782e4a1071adc84142e9a38e0ba29c2d37f0dd94e0e18782a288e3063436f80e708e14dce36f868b26e54e069b3884923454dfe42688551f7f4dc47df537da6e24afa9bdcd0717d21874682533d85120c02994c4ed0e394c86113878aa5af0d7c96b530f867e0c0291dc35d264108ae14a822a88e319c49944247a67a1cf20ebc20f048e1c140eb82772475097623984710519022e12e808aa2ab18748aa470b81d603dc385506f8f264c3a032d2070266019491d428b851619fc83750d5849e43529bcc6ad0276127c8119316a6ef190437053758bd610e29a5d34b0a3e41229b9c6710da54dc639d8fb3031a0a7c36f536f8d0619fc316536d8b221a229b5c2a10dbd4da632a904ca6cf03ec0c6536581f644f29b1d1db23061be29b0c5b70d7143ce02590f2a30b1cf43b982a2982b049c1729185032d302660a8c09062e314260ac30d062230529afc6830af535666ac818ea63b4c7473f527f8a3a10da316c62d24fd4d76005810ea6b70b1c02382c4a6b30e840858ffca6af149c21e851f09394d563a187d88b3f1434206403d8b3e00f416149b7936e31444e3831515d94d4e18a8e2ea6a3146c0d2534f84ae407a678c5ff19e145be338916ea453163c914534da1a210e254ac11d02322a52275c4eb08de4d2e1ca8ffca0fb050483e53498b2e18329a3cfc10dd94d168c282e09f5b3eb4376459f8586167c0e852cf8a1a4b3a377c6970ddd499e14186850d02499a9a1c46f09d6149c1ca8494a683050409e8026a67f149c99442df8dd60b7c0cb40438082010c164511d8b8207c280ac5272029022e045911ca67b1cdc0b652e386ba4b8a48dc91b123a009a99dc697228a1354234811d228544ae2cf912b05854b3633892cca2773ebc7d5913aa37f0d7c8df459f8586167c163533986ba0bfa99bc22f266b42143715277850649da999c5f50dc54cc63a6833aa65f00ec087532d8e7e08ba924c76924914b06960822aa657083c115532989da3ee2960c0e725814c9e29981a4a64b14342ec86d88497187412553238a4e10d2990c533028a069298fc11703ae4c4a6b0c71510a535663a1930e80cb01941804d4b9ab2352c1018d60a5ff4c4c87583008e6b4bfc69c8e6703fe39fa0b8c73502e14c760fc8e66a60b06dc982531b81e647c2988c34306ed11d6988874880ef11d434f868100ed427e84f86ec85af39d416b8e84a6330884948819ca62f13ec265531587963612989c28305f94c4639b816ea5eb024497a530f908e1b8a986c1a100c6068a985c83b26133eac8a252dda5ba35a2032c5c500c94c1e4269144a60b039c161530388f21482980d145024e427a69bcd37040207ec72a4d379a6e34d60fa8d34a5ff4bfc0fe81fb1a854bfe73782071a6d0ab61568348a5fb13ec96f52fb81ce061297ccef31ad2080476352f78406395297ac715031d4bce18a8e66a5e30a0c35382fea5df01740a752ed8ef60b9a975d18323b61bca974c05f03e14b9e353923ca5cb11fc7914fd589aa3f52971c6ad028a0c02970c4230dc14b7e8ed8ff503d601a426552dd9aae07e46d146b581ce1ad296dc143033d4636293918ca5b3091c19c82e0936f26dc18e831315bd26de4db83111305418e831867c9f8f14d4826923d0342068c30a868b022e02c47e352d78d6e1be296ac6371d714b4e343810905914b462de86b8a4c70d3c93182c2a59f1764205466ba09a189c33552cd836e0b123f3c3650a6a1f9a965c345047d4b260bd81a0a58f04e41db84caa2771bac89d8196a58b145c28f843ca58714340c252c1836e))) (q (q (ReplayFast.packedGroup 6 0x3e846e68ccf160a344426b84e31a1a27b4352818724c2345408b90a115213e867f6826d04ce2b1ca068f81997e17fc5ba4f3388824c8c1ed93949e3f50046c14ed187c60f5c78f82011da13b7676e8d5703ea35d276ed2f91b06171c1e48d90807713345a685930b1e17542ca85d70ace159436186bb0d823ccc06a8edd0076153c6884f33899a2d341a685930b1e17542ca85d70ace159436186bb0d823b7401d8ccf13da138c79b8315063631ec61f828320bd00ee24d803b0102005ca04810c9dbb035403c826d0192033c21c8dcd09363ffc769808f068a0d041bb4ed38a3e146424a4dcd972617fc67444cd969a0d342c9858f0baa16542eb86c30d761b042664ab7956e3e824d6c9dd013a2652266c26d099a50246e69413135a3ccc7c089d31dba3b4c1f18d52935b30944d6807122f6367a7c0cf3303722652799d17b06363cca6e6d40904ce09b406a854f1b9a3cf49da8f81063627744ca89d30372110c72d4f81986230944d6844309c63e029dad3b51885373603c93fa899b13346e69413830e0bec9ffd3ff1aa635c40fa8d62a7ff4ffc10081fb1d894ffe76681f71de113365638b05099a27dc9ff80d522f54ffe21c80cf22f735140b48e8093ef27b44fb84dd13a52d361a685930b1e165436193ff169a45ec6e68da69ca3033c21c4b4da7fe39441a685930b1e16542eb857d0d861aec36085f716993c7601b81f528263c743ab847f20220e4aa09c1c503ea0a7478e4b71a7f23c040fa8f2a969b105c1368b05158e2e241338b4d0892503406a940a969b2d345b784d116e12d3659586ad25be2d34a08c1d91ce9503e2938494907b00dc23f829d10795036a0683e328033b541008f22a7ff50049ff540d9b06355c6ba83c903ea36448118d68a80317dc2fa9400a817396c7a98f8f280e00dc23f883d907a0e4aa03ce5b1f1e0a74798540184da2de29ffc58f1d6d4fee875935d9e7a3b9c0fa8f18a2f73b9c1008f3ca017171c3568ff29ca30d342ca86c30d8239447f6cf371dbe08046cf4e519dbe3cdc0fa8f0f00be099c87544cd899a389e6cf8dcd819e035421c4b0b9dbe080479b44cd9dba0804799434d8b26163c2ea85950bae158436186bb0b6e1b041a684cd160b116c9ff4633802e4d72266c6c10b6e1aec36185610bae16542ea858f0b260d341b3857d0c662c1426685f71616373426e826d154d37361b384cd0bee2c2c1368aa7155a135c2938dcd155d2c1620b8f5b1f2e2c145044b0b84da2ac2582c47b1eb619ec2428f371dbe105c1b3803703861d543ab878720220e4419081551c4e2c0c6cf803b0102005c0874b03879a05747b988171c9918ce36085b70d761b0c2b085d70b2a17542c78593069a2bf45908633158e2c6c7cb867b28122b42563c527092a147c99180d30879282676f8f971e6e00dc88a897b9fda0e4a319c4dd09ae2c6c9fd8b1e869b0d34319897b14122bf458d8b2108862b1c27184d7130a2c7c93086a508de284c8058b24958f28244bd8f930bfe09b45594a0992f617d47c985f506ce13367d08f3d1dce3d8414e8037099a0f2488a8f790eaa205c3c38e5102c20c824bdc63315e62c245838b0308922b1c27184d712f62c1493086a508de2824585900ba0161252563cb091f2617dc1368aa88c6718cc33d917b28122b1a8bdd17b0bea2ade7c9847f1ec118ce3198ab722f72bf45908fa3871a13747ad4ab78bea3e82319caf3160e13747cb434da80e4ff4a059401281a2b1c5848b030cf63e842fb8aa9069a098c8bd8ab706b22c2c319861d1f4550368d693fd2802503458d8acb0bea3cf4773829d1f4150361c694050851502e57e928d15e5501ea038afd15e617d47c98f611e7a3b9c2668fa0a8130d2c9e88376a80f4ff45809407251a2c6aa03c38d1eb613844c294058bea3d82a01c9851636136c291849508de2c7aa00d3d123b14ff629193fca0171454805453b9fe214ea9ffc5252156151a9fec4950a36152a9fdc5271b994fe676c83c91da94fde08c8d509f73148c2748fb8a7eb0cd499250b5831a42d40cb53f38a7e1fbc3f887fb1f563ecc3d086eb0dbe0db4345867106121b528b6c283064a45b29f8c5f71f933f241b753ef8b720eea83ac20f20ea467a9f6d1a30cf6469a0e9c1ed03d6157c0e953eb839a073c005855f03e14bc619392f08ea70c9c3a94583840a160a954c101255114062918500898301ac260476f8056396a168c76f05a11fae03187eaa05740ac29e53e993aa135c4fa43f38b260fcc1d44d7b9e8e364c6bd83dd1b314f9e162883505854f960e38d6ea5a70ccc96953e3802a002c05753e1a4262d2a9efc833031d3bbe07f8eeea7bb2124820507b80d241ea9edc4d11915402e92f900a8e8b1d1429f53d996964c045b153d7a27620ea9eac99709c62dda022c04507494c767a38d7b263a36629e9c51f0a321262920d2410a7d4f461a1833d05894f3e2128db6a79b141420548238a1a102a1cbc40707060e5c2bd447388e6208a9e5d11b046e10e27aac091031d3d1e7a38f55079a3dba98ec3cb1b0d3d1e1ec83e51e8d3bbe23b8eeea51f404c1d187010b3a0b22941c5910b2a0b128fcd1f91386136465351f989be13444e240458096011287ec3330311436608b8d5080a734fc74f8e9500a6396a7b3c3a7002215ea784c0a9004d208e14290d88b37) (ReplayFast.packedGroup 6 0xe443cb87a51f561ff430c86e883bb2b541858f231e7a3b3c2fa85f7071d06f604385c70b6e1aec36185d70b2a163c2c9803b191215f418b8f231e823cf4767837b0cea17d42f681a707221e9482a87fd052e3bcc0ee81bd09422c2a14bd2911fe6476c6f88f2b04ae41ac79f41bd83ee16cc6ba83f91e55021e2e386c10d761b0c2eb85950b1e164c01d8d5519121a9c60e808715fe0c5c79b8f3d1aba17d46688ac71981021e34586bb0d8615f42eb85950b1e164c2e3803b1aaa32243568c1d010e2be447d88fd062e46847918f411e7a3b3c3cb86750bea17b47d583910dd21e9430c87fc810f1b0435d86c30bae16542c785930076171c6aa8c890d16021c60e86eb109a214c42a8fb30f2a1e848d1926f23422bdc5798ed327fa149c9918afb092a1104922851b1f8625e2043c6a70d761b0c2eb859500763554644868b010e261461340878bae1a9c16786bb0d8616542c785930076171c644868b130a2bfc5858905120629d418b83711e463d0479e8ecf0f2e1e642fa81bd052e3ebc1c88705032e06643d28087024a43826b3c67b278d35566598c8899af453c31a4cd59e463cf476785f50bee00dc90c4cb38592316607392ae96172c2c35686a719a92c2e62c86a518bd2b86268853c930b478c1b745c7807617542ca85d70d861aec3458b0b0592039c65985c715fa323c1888c5d0d4e335c66d45c78b263a4c65986c30b2a1aec2eb8593130a2b842e383db07920f8c23f8dcb1b1e355476e81f50d5a3fcc6b34dcb9b96017c0308eff03ea3b5a6e5c75901aa3daa6b9c52522ad171e58586bb0d86165436085b70bae32cc5708d730d5a0a0c16285c71ee63fb46e4c3c701aa3e0a6b9cedf1fda07d49748f0e964314948c34ae18baa2c4a504cf73102e3fcc72682d51e1d261658585930baa165435d86c1130a0f6c1e483e314122c6c9698b2094131b0435d86c30bae16542ea859300762c2c6598d730622282463d92d315c1282635d86c30bae165458586ad05060b142e38f6d01aa36424c2c6c10d761b0c2eb85950baa163c2c9803b161632cc6b982c901ce1a2c4c292d316360c4463d86ad0d4e0a0c68a92b917263cbc7c986eb0452213439d8190930b1b0435d86c30bae16542ea858f0b2600ec5858cb31ae615f44c28ae10d5a0a0c95c8a09063a26547978f9304523fb40678dd494132acc7c985ff14112616188831313092b86570831d137135ce9e88aef19564b4c87b89c900e20c5462986ad1962136c6cf808100ba017c9894cb39a22175c2ea803b1966323a6aed2e51e81344636185d70b261b046e54b21930a500c2718b2099672c2c35d86c30b2a0b24073875f86da1d7c0c64b4d9f821baa585c6c10d7617542c9803b169a305c5688b0b1966126c073868b0622302c3538c4719af1bac873884c99671b0435d859316163b4c2ea85d7169a3094361858f1e6e3c8c1ed83e31e7a3cc46e48d7501a230c4293843c961717545a68ad10076305c36086c30bae16542c78593187e32cc58592e51e6d2c2e61f8c250622302c3568c4109a63d6c5858e271a2132ce2ea85d7169a3094568803b182e1b0435d8cb30622302c3568f29188132ce2ea85d7169a35746124b4d8d821aec36185d70b2a17542c7859300762d3457e8c8f062e32cc667867b1e8132ce18b8f411da60c5c79b8d6b19ae3ccc24d80e7196647fc0c64cd7862e3cf2659d3fd19ad2d3636086bb0d8617542c7859300762d347288f3519661b0c2ca85930d82175c6b585b71da21b042ea803b061a0a7462986ad1e5d35ae791829d1da932ce6b5830d18a61ab46588f9709ae4ff46594d6b9da63cdc6b58f2119320f8c29393231ae6034421e4f358d821b0c2eb85931ca20c5c6e5cf370b6e372a728c6c10b261b0c2eb85d5007616dc5778e511e762b841858f349e771b0436185d70b2616dc3568f2f053a3cd679b8dcb9b963c8a797c5930b2a3b7c76a93f907c60fe46ab4e518baa00ec577868b1aba0c2c57086a7164a1b7c7f086ea9abb164c36186bb1ca12d3636086bb0d8617542c9803b169a2bbc58d867b1aba2b841858e519e421b043618f3707920f8c7284d5d8d5a3ca458f4b4d8d821aec36185d70baa164c01d85b71aba3cbc655867b169a0c3462986ad19623ca62698f96969b3cdc1e483e31e520efc5a64f2f8d821aec36185d50b2600ec2eb8d5d0b6e0c5c768cf371b970f241f18dca9ca31aec36185d70b6e3ca41df8d729b9735d41df8f2a9abb357465583171e4537262128d751e6203446e54d6b9e763cd479083db07c610947978d7301a237226aec67b1eb63c842698317061a32c43568c529a2330fc1c68c308b8f0cf419f88170b8e0bf25a6cd6b08fe35ca4fbc523092913360fa8d5c869b039c24d403b869a164c2c785d50b2a175c36186bb0b6e1b045a684cd007611ec6888e5122e63b447c084e113ed3e0679b8edf03ea3c3c02f826703dd3b4613680d500f2099c06790eb08722dfc26e8f371dbe07d47874e518d821aec36185d70b2a17542c78593069a2d34266803b1a2203541368b750bfe394465f4d119fda09b4688917316fe13747c04d1184da3fb423d8b051a22335c5cd84e113ee061ca04881718863b440dc8d569a231374a049381184900ee2668b4d069a164c2c785d50b2a175c36186bb0d821a2c01d8fed04da)) (q (ReplayFast.packedGroup 6 0x6c0098577070600844ac887505de182c48d861928090bbe2b9856d0aca15dc1c182ef128e49543a188470dc23f342f590ff116d1c362208383070a01fc202469b8c320e0c34d86e988463a3a34dc3831b65194e2208383070a101432987f10e763ecc32c8661031e1b8404885eb0872244c92a807f10c9198639d8fb325c2063a329c44107060e142018653125a0bbc2ec890d088e24f232cc73b1f6649ec0c646538a7a11041c18385080a137c03f886a8c33108420f84808b8f1cec7d9818d090a1b7a1c4c3830712148c2e384970c0719c4073929e8b8f0e0c1c489f68a87150c2a28fd6870f0e1c1c1920d086e17ac2dac09109034aec370447f88fe120494f45b387063a4a177c38707060e242938495264610dc33885eb01223562175c2ef05d516be56580f312e516562238cb88b1f141c24d4587a02602ac86844bf8886112467144bb864e405a251caf70cf62b12229cccb0c3a33221fdc5b52259001633e8825104e1ff43918005013d0fe606e8175029d0fde25f913687eb1aa426243af883e161c41b845280af015c1d743c18a8a12ea1d9c4470bea3fe201ac29f00690ec696e820503fe3952123c0f3048e49521c9c61d20590e3e2fb8ff8807700ec2db85da863f1e643cf821d8e763ecc3ca8215a0621b7a0f2c36523b10716079818d1fe22b820aec3590de905462978357034103461a78215043218d202fc1c502ba3642015c3c500c21aec2db86c10bb600ac009800b0022017c024803f01a2402c0f781f103c61a8432c8653043a44442f493d320410346360806d0056017c024803f0d761b0c025800b0b6e0344889815105920f140f183ad102e0f040c286ad12e625d4a038a0907d236ac14e8d5683c7078c0f28f7307a63e0a0f2c3d707d23db20f1cd9f1b2e0f3c6c8415182a2367c0b38d2e81a34be40fd8d3480bf00ac00585b7078a1b0402f900701a23db47a783db1ee5017e03085b7078a43c202cc29b053a38b2015c0610b6e0f142ed86c100be00ac32e805882bb3d3c1f18f7280b301646c18d9f07b6365a02cc05907d20f8c7a940599eb60f7c7c1402b8d8216dc35d806100da017c1c983c50bb60ea41d3852700b2367c7cb8f731056205c7878e4d03f6057416a865b03c611041c781e51dbe00ac1fa4059878a018436085b700da017c1c9805907d205a40f1c06107520e9c29385b70bb601b436186bb2226196c7b68f8f071e205c41581e51c963c1c3b78e5b03f60fd202cc06107520e9c29385b70bb601b435d8dab1b2220ac40b8d691a66058402c82d52226443c32a838f1b5207942d78d57053a07d418f875b03c50e4e1e285db038a0e9c1c983cf07ae444c6cb43939b3e0f4c22e8f82838b07146cf83cd1eb507161e483d71b05017e360805f038a3ab41e48e9281a303447ad83c71f0503461d683cf01a107162db83c5077e3a7202fc0610b6e0f142ed83a9074e149c0e280cf08ba09c402f865b071d017e35d8f7d00c216dc2ed83a708ba0ea41c1806d22620e4c1d881f500be3c021d8c29d0b163744018852708f644543aa88290cfa19841d892d3010200648348603082210ea1d8c89d1542180c1148f78872748dc76c41c5838a0e4c1e783fb1d490e4e3608eac838b0f1403083a7082e16dc2ed863d00da1aec36083931f2e37542d8865b1f2a3e4c2ee858507621804409870d038a3b7c1389130838b00c414e81c48763088c11491311dbd0e4e1e283cf00c20e9c2db85db08ba3a9202fc05f04d643aa1c8d1db1de50e3e03085b7087645743ac84110d3e41a20f2c23721a1077611b9292834f16cc1d8406d8d863a12030c593007600b4030806d034e035406841a787b60f3c7a740d19ea60f247b6406d8b6e00b42eb83be80c300b40ee80610d823dca030c6c10b2600ec0168dc91eb500b62c986c100da3d6c360806d1b3e1b0436185d7007601b479b80610b2a1aec01683cd1dbe2c0c7cb83f5059e2822036c0610076171c2c9858f0b2a175c2be86c30d7601b46d383e31ec101b603683d707c63c8c0b48f4f1eca3b5440b802b1c860fd416782d51fe63bea036c5f70bea355c6d58d8308fe414401b897a80c300ec2c985950bae1b0c2db86c1071e018478f8fed07c60f2476e8d570d5a07d497c8d9100da07c2030c6c10d76163c2c980611eb60dec1c785c70b2a15f42db8edf1f2e3e4c0d381f5006e0a742fa85ed0bee3c3c0e2883f25d21d443ab8f950d5a40441fc83931ee619cc2d687fc80c30e3c2e385930b2a15f436186bb0b6e0e442fb80611eca3b546b581f51df60954067883f05f64ba46fa8dcf1ec6390c356805500620fe40e28f4f0ea2128c2d69055076501862e383910bee17d41c7803b0b2616542eb857d0d861aec2db86c107b60f24a0586190d5a4ba45b88f1d1d8e205c03080d107ee409c0de8dc31bde38e402c8ee900660b5412285af07263f6c0f24619879215f41fc8f2f107a3df21c8c03b0b26163c2ca86c30b6e3d849ae83c900be07c47bc86ad07f10e3e688803a852f34dc72b8e6703ee34e20eec5d70d3506f676a8eeb08fe3b7a043c365034100ee2e3803b0b26163c2ca85d70afa1b0c35d8d551912021c0de8ac519aa0c4460141bd810e1aec36185d70b2a163c2c9803b0b8e32242be868b03ba0c5c0de8f231e823cf4767837b0cea17d42f681a72342) (ReplayFast.packedGroup 6 0x46b400884610ace116c1d3856f0032401c28080590a16017c44f405980b206f419a88ea837b06f4280c0d5235906f68f0856f0ace06c40d78d4b0bb611848d640598cda223428591e122d215d42b38011004615e40d7854f1ca21404230860b074e1a2408988d512522adc0de85f5118e01649d248d591aa23844a488d184f20c2c9b2466d86de1e643369371119519b63368e84918749d40cb466d8f323ecc3cb8faf0a160cb48f0866d11862354939926f11a2231c29590e88cdb1e6439d8fb3035e19b2783cfb30e764dc49b58ece9e030d8c31a4eff853a4a7a77dc52309fe151a694cd291df638741ef8e169df70f341e98e189a5334a469383c71a55127e09d849e9dd714241c44edd8e0a488a76cc53126513b5e279917c9dab004401181b5035e0b141618687021d22fe12288be9da309e48e34ec193ce111c4eb4d7b82362c7a201c1a31af6100c6bbc0cb1aed3a8691281969c971d5480992d2802b00540058e4a858f0a0c19282c69ca314bc6dd4e4d86c203040ce4e4b8a5e360c05e819e802702e400946b388ee04fc26446af8d661abc2bd4e4389b214f271cc333030538b6296815c9c4f1cec7d98470892b126484584949c0b3ebc0cb4dfb8a621bc2245c73b1f6606347e986de847703ec2454233846608ec1a44df58a5a18da6f8c6ad02764c5a2cdd0d10b3610e26ead0d126ad374635390969b9f019c8064dcb8872409472d472b831a1cac0c74dc988d212ba6e1c52b08de0fd26ddc52508b615323fbd14d09fe1fda6d7c12d026e2c0a009c0131f7536ae0098f669b47004c95e4d9f80264eda6cbc013252d3646009935e9b1f004c9a04d838026434a6b5c01324cd18b6009862c9abb004c9b7466b802619aa358c0130d611a76009869c8d43004c35042c180260b026acc0131ffd355e009919c8fd7004c3f54d55802641b22bdc0130af5009e009802688a314c435286f080af0f4422880569a6f11a49f64d35807e0e92699c83b108a3eac3ca86ed0c8614fa688c30b06d9335666a9215167d33562ff85f718613306189910a997f340c5f3861d1a01309e2298bce980711bc274849496e302748db4b0b868e0d04161402d8b6e00b42ed4b038026028c78445af81e216ba4bfc97f16062c6426c8b169607137c26a8b1c92ff25fc4c184d113012b2e8fc8aca800342fc00087ac8b2b003c85144bf897e165465f4afb882e110c2ca8cc8959732a465784d5138d2b1e1929102941312a43db49f78182481a412c8250a7925ee87387f092eb0c641b64973864e44ea4acc4490a86467a4a9c5330035253629686f0928f0d7c37b493786a624da49ec3230f0924de191910c8b6716cc732492d9b7a398c1148eb492470d64379491d9b2e07dc783491b8e1e1b82489c3d107d635da486c46901ea4fb2481c46901e610643db48fd818248ea210cdaf084237ea44ecd83113a364200dc0c1003523de9d786ec916f108420f8dba8b07160c732489d8796368a43cce89279e3a8243ad225248d21ae7448e9507963a7a146c1b30519219629d9366907b0f646bc48378d8248f20b8d25501e605c2043c2f9010d20ae26c811b1aa1209681d836c90273b043f847a59fe249523b7c36523d91d6e1ae813322191d56343850724d9122e9b3917f09151d4610791668c330d2c30c470d86ca480a34dc28306be493232cc3cd1a85194e03f81888c330a0c19182c685fb0a0c191835305f9171e1ab91c48b6735240fb8e748b13195c826457786960cc48e7457386220db22b6c35f25e1159608b81968a8740a429c44ab8d121b621c2c35722490e0e1b0920286f31b0c91e41a39e8e0f5c1f683e31e91032e1e483d51af900861f08d8880370d840d140138b66008400d83cb0706004c759401b870a3a72009c3851d3a16cc1e2856d0aca0de400d8013079a0f247528ead1a9200ac36386cd1d7a3aec74285890cc60fec90d8081214e3ae475b80cb02aa38dc6f5805505b212ac003438380420e141c18e93078e3a7227ec0f31c0d11fe1f2931488070f6c1e48d84875f4f749094387835606b43824021870e24dc01083af0a863a921d7c8f7071311842a74387804214fc1c483870b660e0c3f8873b1f66171c0c6818f0dbe1b8407380910ce217ac9ab892c871316cc1c487f10e763ecc0c784250dc10e26010853e870f008429f85b311ee0e0c3f885c71226140c32c40378e2a0096073818c804323dc0108025006e133c27b85090a1a140c4a98875128e11a4177d25501e61cf43e58488806f008426780370cc2415a01bc021099e415c22083830e76063c0488fb30dc217ac21c8021071249542868864804b23dc0108619088200941778037070e1fc47d986e107061cec0c780910bd610e41c4c50312250e1e267853c85df008422084fd0712244a01bc947123a149c1c340258c3223dc01084cf088215cc2b68565004a004c2bb838308f6171c3f882ef0a1a14f4087891d10ea49540798743108e1b842f590ff116e17dc1d7803703a23802177c509004311041c283830806176432984410e1a008417783898a4a0e1a177c02500260e2408785730aca0e0c30582ef1246253443c861920a50bbe01280130712043c1c182ef0e86211c937891310ca03cc702847f1c0d0bbe0c7809105de495434d886485df1a6c4894021888215cc2b68565004a)))) (q (q (q (ReplayFast.packedGroup 6 0x165c2f1802680230044365469d8022247a009c0110025005600880148cd700446d7463b80221aba316c01116050e5e00883968c1b00446cf457b802236422bcc0111b1d15d60088d828adf00444334567802218b22a6c0111ab90dce008866a85af004435842c180221a720fac0110d4106c600882c0835f00446ac410f8022355a061c0110fd5009e008857a803f004401340198d4a4a02008c8a1002209c445680110a9a006416b8f0905ae004413585750ade032486f863b03e9006616b801104d6006400f80c30ace379c0d88579019e159c00881af06e61954087892c8363159c16b81b11ce115e62b3801104d6006400f80c305ae06c473882d7002215e432a860d03ee348c0878da48c1b06c40d78ec51bda043c7724579836206bc27e45678022153632d8f0e86e70b5c1b944fd8a2207e60fc8f1103ee36820fcc20503f2358a1b9c1b1035e3b2a16bc01105ae0dcc32a8f0e86e7004413881af1dd23b5406788df1bb90b5e2a680c905ae033c2f5801104e206bc1b98dad119622b21b9c01104e206c40878dc511590b5e0d881af1d8e37bc087c01104d622fa008c5750ade159c0d881af0022099c13686351272043c450829b1daa18342ed8f09113e190422b891d1cb5043e49c85750ade0044133863504da159c064860d03ea043c44c41f583623e7c6fb88bf1e31043e008826d036206bc0fa837306a613f416b810f0af239920fac011036206bc7ee83751d0a39940fa8e74919737dc1148dee802324e4475801112660dbc3cc873b031e024481f83b308820c7c49492af01ce242481f904b1196133c9a588f29e37096413a424b841e092a6d9c8b71b653c5618b925a8dd321e445b86e89e1f06c40d78e651d6607e473a4f09836206bc78c8ee703ee369a780c1f51e293b560d881af1e363ba40fb8da89d8741042ff91649b8b08a46e24e2989a2412a44cc5f7113115360d881af0b65116629784590a9937267d78fab032e46443754dc388de13a42644047a1a2011c24d4daba306476c3784d6b838e368a66bc0d900aa1bea381c05501061c0a2d4c5810b51300e28681889023204441347ad87a61eb257dc6870da5256e005900c80571b4c01586d8829f003c005814e92930c749a3493d89b240aa043c08722b52236298888c923f141c80f832d0d4e189c3148d910da5245e7d7890f8f2e0dba459c7970f323ebc39d819702b60632433c32710cd22c62688dc8912b13fc6e144bf95f612fa2e3c34b0b8d032e1eb80ca88ff0f7423f488d8276420a24fc32d093d1ace29986b290fb0d4c49e469b864e1a6a43bc60524f90896114822490e34c344ad42d18f3e0b42433c35b1ad5011675f804490bb08e49e548578a0e462237ec5351d851bd619993a28d9714c435786f48d7f0d648f64303a0460c0a009d0ad0026437a35ad2d30c1743443aa457983f207d40368eb2890b4e34939445f864e0b12165c32d26f10ad630e909e836b13446a8410f836239d2043c73b0fe2390a02cc4d70a79004604384f3111a0b2c043830910fa004402c40239c4e488a008c3090a56159c0088023056a494c22f83ab021e06d43af91930af212142418f5a8af3243c1d788b0856b0c242bc83090d6a0db455b834f056a1e647dc8fb312923f3445845798d6a0d3c42b45478dfa3f3222fc5750ade159c2bc85231806151c22f8daa85970164199888c836b06d40d790c4810f21742968011004606d40d780591166182c37a8871010e0c2435f914d021e0b2c1a7891f10ad021e011801910ba14b48df808702a621c402c86cb10cd215e42b93f110ed219e0088023229a043c846886690e32174296808700b21b2c0118019237e054c199854f01aa061a305c059067a182c19988708c170cf402c852d0022008c0da81af1daa182c35f82cb229a043a305c52d0c151b2e296850b112a4d1436548df845222b244ac011004606bc2858894916721744598058912b13fc08788948d973b540088023036a06bc27f86cb245d22ce8f0852d0022008c0da81af229a45f408788950dea0cf416586cb0585225636286bd0591021e42e889523c2021a44ac85d0ade41342ba8cd690bb2174184888c9127116c1d8488d80b206bc442d3c70ce232ca438c1b5035e0b1430182c290bb21c442e487d8ce2464a438c059066621c242ec0590ade15e442e86b9064e21c602c81af1c51217602c885d069e1ad402c485d80b2008c00c888d029e21c4449885d10fa21d444a485d86da1e5c7d5914510ba21d444248938a5e01640d0833d0d6b06d40d791930d6a1d7a438c059111a237c43888b324b6442c48b8e51112538a68c9916f0ebd22360d88327111a0c0a70ac465218d229e29691e485af0b5c75e44fd89fa229a278c4f10a9d384639d915a956f20cc92a45478a5613a42a3491f86da1e6439d925512512386362923c91ab137c29e48cb889224ca45dc1191c6d22ae10790588e831d048a9489f913e22ec2fa88aa8c27118430948c78dda190429f489f8bfe17dc48f44fd8bee238214ece151c520a74708423b88d208ea086c4df09f9016601180590022043470788cb01e2219a446c1b10032008c0da814b2672053a336c5090751182e2ba856f0c15021e00c80230a5e021a305c6f51e021bc21d8c52522e10a6e1d892dd1cde07dc72f41bd9cca3a1414d8efe80b3) (ReplayFast.packedGroup 6 0xdfc1c087b5108a1b841c0837f0f6a21148d2837d10fe21a419a82ef07020dfc87684cf0f6a211443087430f221fc4441880b27ea00ac10a88f891070bbc1c0837f0f221fc429f884d0c821bb2405c37f07020bbc3da884510c21d0c3c887f1042a252a1bec87f10d20cd40aa82ef07020dfc3c887f10a7e110487684cf0f6a21144308743109a1b940c6818f01ce024436f86e125c219c42f593d311064064405888b12324e5c1be488386fe0e04177887f10d20cd44308743031a039c3c890ed099e1d1c4614869910621a2443c6ad126d220e177838106fe43b427187910fe214fc3da8845109a1bb4441888726ee2402443c883110e0e041bf82ef0f22213437690ed09be21843a1915b0fe2390c29f87b5108a4ddc4aa88d71242252c444c6872685220e1c0837f0f222134375868b0f6a2114441488787020dfc3c8884d0dd61a2c3da8845110e220e8d28882910f0bbc1c0837f0f221fc492e893a91070bbc1c0837f21da138c430874322b621fc26786d30d9e0cc42ec88c490ff23cc476486d8d0e1862430c38106fe144a42fcffb0786019c218428b8af61b442ea828b004d0b0628383330eaa4b4c34385a10da64c941608e4b0c4e21dc868469f8d521a7c013485987020dfc44b42c781ce19c416347c7824e3a823ddc45726951ee629981b1034918ee6a5845584e243421b1c39508a9004631d80111bf60d8c2df86348f630e5422b8ed3086d004e1b280128aab0ccc164448da0ba123216cc2d906d9154e1078fbc896b18a422844af817a12ba259d207090e12be05c801e895b15d48574487817a48021f7c38106fe43b21bec925228a236a1bdd23d06fa42bc1e18e9c85df0bbc49a42e783b20b9a177c55307de0dec24384ad095e0bbc08d887e85df0bbc1f7837b090e12b4257812711c60d4c08b8329226a0cfc4488300895b0bbc4488e2c890f0bbc2aa8eeb09a61354482886123be374446293bf11b10dee1778eeb090e2224158837b099e03342a744878aaa134c447837b87de2504177855506fa054408b837b070238b434584b30fa21f2424480f301f621a48ef88cc87df0bbc2aa837b0702154c3dd87c707de12d426984af095a122424381170d2e039c07d867102a2221c30c8882896b22fc3e882ef0aaa3bac4448151022e12bc25a84d511b245a443043ef8aa6155445f87470f761ce41778eeb248e0fbc430927326ce23648dd88c487df154c2aa88bf0e8e491c3dd87c70f621ee4177837b07020df426983ef095e12b4244806f022e049c34580e710b20cd40bf47b99dd623d4220886d218e250422085530a9e133c8d682ef0aaa1ee425684af06a60cac8b0868b022e4c3a3dcc37b07020dfc3dc84ad0f961a5c24480f310bd2166177855510be03ec49b885891231a2c256486d8a4a242c177844504e624ea3ddc38106fe1eda2aac555125634744a044ad87020df425645538aa624ba2aac55505de0cd4285838106fe1e443da884d108a4dcc375455585de154c7758911128623e443685550f7622440a88117095d24468a6852f111e154c1c0837f0f221d1c4349247125d23ae22d90708aa713cc2a942ef85de23b22a9c37b1dd6154c20b88eb1d5a3a4c8a59021074a3acc01f83ed1a91154e29585530a9523be2088026912f43940c6480b9116498443144af87020df425746fda1be202c37e48738a56370a213c1af003e0e8424b42ef884e0bba2a9c5251215109e2858d570a9d0bbe43485531dd60bbc213852508b646ac8638957120a307c44b4427884e3bac47789250a5a45344d442ef884e3bac2978873124a1dbc8a68d5905de2442439c52f0a4a116c83890c71df6133c4a745538aa614946ae8d831aae154c29291ab10e6223a6c1ce510aa7355c2138eeb11de154c445852f1df626a64d489109abb355c267909b1dd635722a9c38106fe1edc2a9873924a9357647a84db125d356647784db1231355e213845b1215348e25286ea929f0bbc4a748738f7624ba416c3bb201a156e2af800b074d15562aa84e109b6250a2aac86d09a621ca2a9c37f07021ed442286df0f221d1c3cf855b0aa6491c4ba8555105a19f260fc4db0f752c0e84c84c70d520b32213cb03084e45f449d44ad917e12b2581c4ff09e6105c775837b06fa3a744ad8e9291d73bac47a47bb91d640cc92344279dd60dec1bf85f524de210c3dd8b03084d256e4ad83a49607111447a49a989c20bbe1bd838105dd22b614192e28b6b0e5445686711bc23b4c2f585b5209112be45f87d1095d24e633886e10bd6378222cc52508b112d61c0837d0d2e12d23a7c38106fe144c3a78196926717d47e4492d894a2612494c07f030115562ad8555109a1d1c3cc86eb032e42e41b6491f86120622484c07f030923ce1c0837f24ae144a475c38106fa046c25748df86964182465c20f1db9231e4638f5f079a3dda463c3e507b23d3a45fc37f07021e42456c527253e1b7c073884525ea3f7a22ac5d908aa103240ed1a3108a1e5446a464d8c9a207437646e99cee39fc1e58e788aff1ba46d940298afe00a2450c52f0af2068244fc22711334a740c7453ba4aa137c29d4867829e43ea3f5c0cf0d97086c04746b1861a1abe13c913c8d431e7c3ca87971f56231c7e445b78b6e03c407d89ce8b6f26a40798c1e880316dc03084008bc70a8483181c28b2f)) (q (ReplayFast.packedGroup 6 0xaee25a8dae855b0aec15646ab869e1aaa46fc35311bd22861ae88a0921b13544864f2186ca3f1a3a5c3150e951fde29187f68b5f05542d7494981623ef23d4c18d0e3b059c1b6453b9e6e275c29d8cb909c6412c798453b9e523cec1e28f310a762f6c4eb890714ee13dc38e8ce3089a17647a787bf19ca412c92c8cc109be1b8436f8c6119ba161435684bb18522c0433a89490c42187c3d4471d8e9e3c8448b904b19ca1ab40cb84df0a62045c38e8cdc9e533d047988f3b0a763ca47a2904a9e9f176427b85310d4a1bc436786d7208e12d43138ecb066d3ca62238a8923623ca27a3d04b09be2a0c330938f109a1e6452386eb06da1a2c18490169e8b1984459836d0e8e05840cb4f419e6214ec76091b104e2263a79dcf371e6214ec27b83c50ede2f6c4eb890719ca1d3c226904b0f7e137c66e846f242231841898fa523264d1c8c787970b0a188430f8fab0f521a3c3754f378a763cc433092be9e6b324c2218c889dc741047714f3381e242d2798c53b1e56324c797c3af1dc53cae6518447192514ee81f8bc1207e14ea794c2711445204e0c6815906d914ee29d8c9310263b8e1388b5e8a773b8c81f853a9e433304630453ba08e14ea78fd15b148114ee29d89c10a7e1fbc7d78c4b208a298278ec5ff1d6d1d0610787409e1f484c8ad8b3a8a7740fc29d4f099f4a31ca780d2af01e633f2776d25519f53ba64f3839313d13b96189925a8a7727045e088e90ede329481692410a7e14ec30f86210fe21cec7d9915b0dbe1b842c2866310513b8e651839319493b760f58d4a8e8309e43a04edb8bea2e7a76ac61d19453b2e03b8685004d3b1e16592fc9d8b00fc1d54e7b8c3a40aa738c515215537ee29892d6898f07cc2634d6d9bf613221fac5170a2a0fd2266ce5b099a35b40fb8eec899b08042664e399db638e40fe92f69c733c047714dfba23213126fbce9f1cf607f47354d39a12a349469c81671a81199e2b585da842b1d1c7d7873b1f661fbc10a44ab8cce12aa030c40b080a01841d546698cd24db26f7c3931511074e39a81d3212537b68228bb09af3137443242a584f203c4152471787da0f846bc42a385461c5c3fd4daf8af636ba1d6c3ad08093776655925513911aa622383928773145c28a86a907ea1b3c1da83b90eb10876426821d10a51e963d288d49b8b0a0c19391769b871a142ea86d8808b0e8c2ce80449b6711bc262806b0e3936be27686a50d9e17646d64603a686180c2754dad89da11bc29886a51db2367e6fd8fd1098936469b38c109b1f13242628139204d360e276939d0d3f13b4354869e815b0e8405684389abb4dc43f84b03826a14cc5814d3d927214fa561c3171585231e1ce84088c7f3e1c31f8f8a8cb3231c1e58658918f3a5c1f28d3c882b00fc0248180814b231c052801e811b17940468414860f097c1834d599be2400424f4d578fde4acc3fd48ad864e22b2699c5172201343e2f480268d570d1c355430785060c1a302c6090c0a009a463cd0f003d20f68fb847f107a3d122ebc5d30bae009a44ec8c711391a7e237857b0d3e0e7ca074d0f9aaa201a678c61d19c52b1e09d8ac699af3eac3758faf032e1b7c370836d0cc616149288006997713e49634c1f889240da566c1d905c1215e237852710ad18ae3158ff693eb13ec71c49a99f56255e8cf89e692ab27d426f8d0e929f27cc26f8d0c84573fbc107822b2725252e09489438e6200224a0c31d155d24ee9b8836c92731fc47df87fa926b4bb4427492f8a4a225a200c6d30db21004016492b8da600ac01d86d8924b17ac96249218c3a083c924883a923333142e58b0e92230e6421c490ba10a3f3a484d19f120b3f848d149018e0e1f92409c8130a7d23e628285b491eb08c411a834891e71614414c67d10521f8a23cc4790751060e0c18cd68e07060c381472b83061caa385c1830e1500260c180088df7060c37d40078306001a3e2c1830f891f960c187e48f53060c3d4455d830615723f1c1830fc51ff60c187fc8e0f060c38346ff83061bfa476c2170af121e61898c6e8aff15fc43c46dd8cf61b72473c11911c703cc85a48db82be38da46ccfb319e21b7246bc31d06322b32408c27922e910ce21988110cf9233649c86de90bf16d464543238646217a462c5d9197522fe1418064912f142c8c34891926e41ec43e4479801e11e2447c3332559222e7d4919e8c933ed469986489107133c2da487f80aa21a605988638e763ecc0c1818d031e49bc06c802f221121867d78fab05be1e2a42fc34b10170a0c8bb83ee8fff1a2c33886d4808f073489480468d43060c1b787971f561bb437585ab278e3f2435086750cf21ffa3a7c6a106dd170e409925c8a270cf489d43ef8e8e213437581970d16045c49b43818eee1da40ec92d886ff0e64904437d8a4e18b41d08fde86f7170c42f418386fa060c4a041cb83964aaa177c7390fde20ec0c792e10a7d060e1bd888f05de0fbc177838106fe060c28987b5117e1d0c42287f10dbe40c4495418387020dfc3da8845101646940c1837f07021ed4422917883070bbc1bf83810a261d0c0c78091099e4f4c45f87f10a7e11043da884520321b84177837f0702144c3a1818f117e1fc429f842311e6239c1bf83810a261d0c0c684cf0e9e045c0ad8863066a060a42cc5051211202e073885886fb) (ReplayFast.packedGroup 6 0x3a72154c16d06060aa413884d90a7a1fec3d092691e810aa613889331a0105b616b816d055213647c9853c85af0c0c0b68c9f055309cc30782a904e64a3426c853d0fe23ecc7a742a9860609cc10bc975155e1fc20e4c3af170d05b60e482170db60d3c236830305ae09c437384d90a7a1fc43f98fb30e6e1c7408e90af003a053c13287e70fc60c540b7816d00de039c154887911db08c458548798a6a0d949868d9685530d94154923d00da0a6a3f1d26f15dd1c769378c528dcf0ecc65842d78606053464f8f7305ad1b6e2bb846c842f0724236830304da085a16bc82b149d085e64f84d90a7a1fc439d82170fde1ddc38e811d247a1a2c7688c10842f456c60041c984da1b9c1818c9f08da09c426c853d0fe23ecc39d8283069e1f8c93b81c9042e0b5c6ee85f50db619c422f42d785060b5c19382c28fc749bc4158a6685af042c0818579095e10c20e4c34f24ee085c1af8283043207240e382d70af24a0418384308dcf11b4373938725ce1c7626c853d0fe21cec4158f1e8dcf0c0c9c38c9e8bf70c4c26c882488db11b438e83030bf61b9c3f18e430fe21fec39d87a11f4a3ba23f1cc831dca2e62373c46d0e3a0c0c2fd8d030e3a136429e87f10e76063c0c680e708da484c3738fb30dbe1b8433884250fc60c7455a47e3864e0b248688f228bf717ec4678c8306260db43cc8fb324de09c468c45fb8bf6340c26c82830a7a1fc41a78825061245da2fdcd0309b214f43f8873b22b630f2236c46d09b214f43f88fb320821c742fd846d09b214f43fd87a106da0c7455547a981d217be14087e288db17ec38e830308da25fc43c836c88db11b438e83030bde1ea43cc879f0e761e5492e9213172d1ea693489410f521cec3f888ec928314f43f8873b06da484c4a045ef8bde0db44bfcaaf0f3117be29b831d12fe138c2f7868b0dd62134557cfb31ed525fe29e87f11f6641045574975a4ba3402476d25d163d17ee38e830304e217ec47684d90a7a1fec3d083b31e1123b67b6831306da1e643cf87950cc214fa2fdc46d0e3a09c418188cf0bf5235e47690ee919f136482545fb86de1e5c3cf8fab0f2a1bac29e925d0d16133c4a7832715f517be267897f19ae2be2236c71d060611b426c85ef0a7a1fec3d089750fe23ecc9378825063a2b422f7c71d060611b426c853d0ff61e844ba87f11f6609c4412831d1e7511b623686610f32235c1b6446da48214fc81687f10ff616ac39d8fb30f4225d4467818d24aa063c37086df01d210742f785fb0cc611b27c9c7f11b5f3ecc6d744198f961062566c31515993e3e34b91429ef301a480d4f77a6121fba771c4d90d2e490a5cfd041172d1c767718f770e3a329426c853d0fe21cec7b2921304da2e7a38ecf771dc63de426c853d0fe23ecc38e4f7989b214f43f78fab228a3de463982670a7a1fbc7d58f81a33e3df68a28bb09ef33de426c853d1eca1fc27bcc4d90a7a1fc439d9213270e2e2a7bbc3031a063b8c1818f771962111c2e1839316c609945e24f779dc60c0c68084470726099c5f34f73823a38da7b6c3b319013dae8208b869dc70c0c1398c9f09b214f43f88fb31dc53d9e8a28c4a9e631b5c18082ff0ba231fa44fc90f256a218444f86e08a8311242a04813a7ee3122181c3031e62204c315826519c63d1e9f88b7888db1f9423687909e633cc43158c92981f456c6074cd78bb212ea3ebc7d71f99237e8ad8c0485fb456c522425b91be096c17e462b8c5614cc00d83028c57335c315896699af3d1c409862b19ae0ecc4fd4f659f6649ba66bc8130c563b043158f3109424f1429f87ef1f5e065c02a87fb0f421fc47d9902d19ae27027afc5ff14553d1e8f783029e1f17d45c54dafa0822d7a05fc0bb017e007a459cfb319463f345af481384d60c0a315cf3106063d1c409862b11661fc439d8fb324de36ba315c3031e623d1c4098f0f0c561fc43fd873b0f42484c1b6831d13f93c3e1d78a1c902709ac78781619026058429e48138fde1fc43fd8faf0e761e844094f0f9e1e49746514f0f8fde1fc47d7873b208a4f841ad87f10e761fbc787921305060c9c89d904716d138161d78b5e91674974544471da4de328a0b0c71d11660db439c81611c093d1e13283028c5718ac29e853f099e138c5458a6d0bb23d1a38ec18d11661c72787c7fb0f421fc439d87ef1f5e3c3c409c813032d3d161d78a229e63099c1814defa2b6484c50c46e7a2b6484c5a445438a861b9a6f6d213013a4cb2678c117216914ee22189cc85cf0c54173430399e20c0c6f6853a99e30c0c5ed83031ebe33c437292d49bdb1afc67243038606088c7af860f1e390fd61da83f486073d7c18184470a7609b45c543039bda0c0c29d8def146937b61818f650a761afc6f68def870a03347524ded8a7e1fc47d98def1e89219e8208a2a86073cc429d853f0fde3ebc43384f7032e045c1818ded133d219e29f87ef1f5e3d94798853b032e045c35f84f710ce41141818c75072631ca181c6ad06560c0c8604f659e62118c7524a7592de138c53a4f6189c629b2798cf311ebf09cc29d4f5b903a2a0a7a7d04117153d169378a9e9e831fc47d9926f16253cee8208aa09e6f16bc7074f318a6e3ca62338ea49dd3484c5ac44c7898e13126d7d2131455219e774899e87030c441c047b18a4e1ec20bbc17710cd))) (q (q (ReplayFast.packedGroup 6 0x7ae13582711a1e118c32b80d5203e11440f54f41978e083c7614d0f84d609c468781cd21861e0e006800b0f05343e13888a3952a3992379c00d244d156e14d8b1083d732340f5809b204a073c44e855f077507ae81181ed03d6156c44e466f8cbe1b2436185d10baa1bcc3788343068a146c28e866f1a1d026e14d8ab115da2c1c5088abf11462b7c04d9390991b2dcc6118c5b17aa23946464f3ba3ae4a2c06b4ebf818a437a45dcebf11753c8e03481869e3f481477784ae9e3b060c883494b8f2e1e647d7873b0332065c0c7818d00aa025c049894a9e1300f40bf4ee9865a0192768c2890202460272fd0c31cc9240605a80b31201363e316822a848f0c541234acf959e09e456f4763841e3ef4058864b1b1e1d8a6f7c44101ad378622b8399086d363e22091e882770cb409d4cd799ae341a5fecbfd190a07645914d779cc60fec72f4cdf88ae14146f04cd78c3a2fa264cd025238210f2641c07f08ae035a115c43908760e84209801e83171cec115818a98934d0c6c7494b81da252a601c0b317d12c0e107836f244208b24a4c4d5048d22fe18993a68fcb0c941ae88be8e332c0c902470786ba0192377c949240d17260dc8c2e85d3300c67041bf824e1a5c37782e910a20ce48b1413b827606fa140c135037f13ec0c3409986da1e641c38c48812b0dbc94e87970f321e740c7818d1f5e3eac3ae80950132065c0cc86ed0dd6036402a81830c42187c12182450e0e002438c870510c219943f28281037e0c5c10582090b9201ca624c36d27be3a843af8797013203647d78c0f8e060662601cca11f9217d46824c018a0e194a204c80d08112e7e188918e95f701e400f4aef9c961e16283833300fe3f1237cc35f0f0a44347ec86f895cb0ccc557c07f18052a0607f8105003d294e08b92fa909319ec9b38849266506b60d581ad0f1525fe140800892834c2c820491586d61e5c3b487771e4123de30e88f6920727a41fcc9b30d2e278a0e1c1c304e60fe23abc52f2299162e94a87970ae5070e1fc827103850b4614c878a8387275c4c791b11381026e47285ff041e1d1c7d7874d1fde3ecc382879705a208bc11691af04fa0dac05a80b30136162c38383110eae070a419d367062e20ca472c30b04f2232a46fd27313e522ee88f823e90273d447bf83e31b291b9e31b8eb90bc7178c4cf4699a63a068c6bb440d881a16e420245e38c3a27a21fcc3f904da183c2f189dd24ca26322f1c3f904da183c9468f1d13291706279854e87f30fe44eb446b81b21caa1fcc9c11266279a17ec31112e105b6188895c82bb1a944a640af97c23f3459640059206030c17e816d1c861fbc3fd8faf0f4205741fc811d1c861fec3d087f11f661cec3f787770ed202bc14782e702da3e9447281c5031e063437086df01de16142358c990b8217dc2f68265177e0014572446ba09a492c1388615177e2d748e98ae487f305b417e80c31206390c3fd87a118920dc418e8ad682bb136437387f3032e3e9452940c3815e15dc17340af85ce1a6417e816d0606030c26c8e430fde1fc43fd87cf0e761e840578c0f1f4a237a057c53506ca006c0ae87e721be42bc986868b04da3ab405c8117029e0fe47ea84b1039a20dc36286bd015e383c2358e651c723aec6df802f0b16178a061c30302da0bf434c82e7185a03c486f90af1c1e053c061469985fa0c0c0a6816d0d3238dc3f9c11d0236294a373c81314bd1a6663288bb14f51a4607880f31855170664c8fcd16b90bf617392e7060605b466f8e430fe21cec7d987ef1f5e0bf437085c10d2217dc6e2834f248e2882348d24714fd170617383030dcd034635392810ada1704141835f01a10b9e0b687f319c9001617386910d320012481c16d0606337a3f9c30302da1fcc66f8e430fde3eac8a287f109b2240c48a8c490e9e31a248acfb30e7624548cf8fcd0e9e303c5df8fcb16b924568258c9892070c0c0b687f319be390c3f78fab228a1fc47d9890318d23f348cf8b4f04c62eba481c16d0fe60c0c66f8e430fe23ecc39d87ef1f56240c8cf8fcd270e099c59649038f4a456c0c68ce91862039c43648d78c3a46ca462c7390e761d0c7d587f1108e1bb49bb853e90f3451408e8f8e9033137c82547f38fe605b418188cf122a33bc9c787a5103231941898fa523264d1c8c787970b0a17747d586eb0d1e1a544144819a71e30b43d28ce7121e3eac375868b2096133c27188c509751fce40c816d0fe6171c6494793a4861e4c34686930bdd1fce3f98e430fe21cec0b68273181d20663f9816d1c861fbc3f88faf1f561cec17e882b14be2a041a58dc5228a294a17ed24705f91fce181816d04e632523f1d21317191e46027871a88db1ce4236873c8ef3407c2b68fd90d351d4e1a591608e3b17fc1078dec8dcf14dc145462986b21a9c8b0832b261d0a2e141835f0d4e407c3a983271032189c314828b0a1e3cc236dc11d0d2e3f52253c20f04f206e456692890ef111b63e58902883319ec8f842d78e721cf420c87b6855b0d3c1ae83270506466c9ad82c504324ae415681f511ad0aa63439270839349bc5cf416d855205b4236830303920b5c72187f10e761fec3d092131f4a49a49738aa285af072472187fb0f423e943f8873b031e484c7d981611bde286c370926f0d4e1a6c20e8a2b1d7a1e443a984a7226e) (ReplayFast.packedGroup 6 0x17ac2aa93f11a1211749a6455d86de1e5c7d5820f0dda187c31087971f561bac3cc873b02aa4abc0c783870f1600bc06d8665278e3f2418f858501fa1cb42ae466b9e3e04d403d81808bcf19ac33e85e7171a222c5c545e78cde1b0c2f389fa8d870dbc4d487968cdf19bc1b787971f56467c2cf467d800a0dbc3cc873b031e26b43a785e68cd719ac002898f2362275a335c45d0cd6263c22e866b0cfa1e945ca8687255e412c073926b27a919f620b863d0f4a2e142938b8506de10cc3cc8e27170d19ae1b7866b0cf91a8e267918c8cfb1e6439d818f01221e7c3ca92af01ce14f426793c71f920c7c33885eb231a2782335c66b0cdf0dbc3cf87951c864abc07980e71a06172467e466b8c7a167e8d8859e8caf0c449d34651a7e22d02308c21d228917ce1a7833306ba0a0c3ad92b9043207d22f6c3330a0e1a1c37a916d0db21b4c143936088670dbc9e38fc90f2e3eac2c289850dda1a3421945e7a7e2265a2d2c3270b491726343933e8b4f235467d45a58d4e1be22cfc36f0f2e1e7c9e38fc90a9b3eac3ca854c8b132ecc4448bac8ab7149c713454d8b0a1bac29e853f11aa198c271867d220a209a288c53109de3fdc352854d1891022e1b2904d247a437c04590ae899b02747619041107621143c587152371113e952913a884f118c2cf41d58312075436c4411921e463c99093de8807118c41143db8a4e109a176c66b1da218b2174c45d27710a9e8478c988523468c33d80fb054d003661c8b1105220034136826717d22e24168c20f1f9a06e42fb9164852742dc2af8fea852300341398d04851b0d7c353832d04f704b499e400d801a328212ac67b0dba11a426991a6810b140c1ca8085209100360068c3883b70dbc3cb87991f5e066443f8196815b141c1968184810b104421c93490f610036006808504aa02ac0568309062e0c646048983240e3f0c09980b9017a033406485150a3a061c0bf81af233210dc28691f4815b0dc43cc873b22b60dc43cc8fb30e7600340ed808504aa0994056918f26d617ac73290f321fe40749bd8eb8815b0dc43cc8fb323461e5c0068265215e07e408b89e523ba04ac86f84af0162463c2f580ad16322fc41c08c7884ab4df40ed83710f323ecc39d879704aa151c5c4425597361b8436f818f031a089c1684225841e17dc0fe8291044a4722109c35b227507862f592a6810b09540ed800d06de1e647d9873b0f2e1da41118417070e341437086df031e06342f685f30cea00bc07582990f16021404f87210df61ff410981e10c36093405a8a8684ab076c68293f11711076e61c8ca103b62c420fec7610526074a0edc27117120c5c138836b0f3a1d743cc8fef0f2e1da4006845d0c7a105c0dc81fd041e4cac46c80910bd617c42fe8dcb03b60e1c9c9827b089e1f043e241db83b609242d2820a83fb09ac5f441d3a66a08b2070c43920320e7c477400d96220034070826d1711038607082e8801b038400682230c1e2dfc174826703a607f46178ba51886311446b904083fb088c5bf860f03723b9a0e9c1cf20ee4dec89f90c322723e646d281ff1e2d03861388b11171230e4138827304d6338478a8b6503722d947a08c9680a7003c0058152801b03840298057001a42bc0e9826d04b2183c5bf90df162207f489f825527fd07f60f5809b18fe157c0e741d380a6015c00682e881c3014c02b800d01c209b417440e180a6074c07041f9819a437a0e9d0af06ca0dd486f923d209a022e04593aa81c3014c02b800d1e35015e06490de801b014c9b481d3247a1624135827304e23afc857805705f607f40fc80e105f60d946a581cf039a158400681b306a20d220fec1eb15622afc107876f25ce3024567837b1b8e3cb47938f391ae21d8401885a70f59074e328904c80af014c857923d05f61624135827304e20bdc36283370ede413436186a302623fec30a86510816015c0e98403204a0a6c0fccab10bfe2c1a0e9cb730bfe32f202bcb1109fa353481283db16e62f54611877118b5014e029826d1622015c86188a280af014c13681d3227e015c139860f16fe099c9ff85bb03da31fc31441eb9a4a07ac0fe82071ac507ae78881fb1b41026e04d81eb0402080c6d041eb9ae2081479c41d380ae014c139826d16fe183c1338b11152a026c0e7855f0ac218d449186a703a5026e7668ee1040e354a02bc05304e609b45bf860f152a015c89f8e6080af014c136826704e62a54588837516fe183c72f835900ae026c27e81cf039a157c2b0800d0c6a06cc176892281370bd417589230bce419202bd2eb03f214440e781cd0ac61584006800f0519014e174805303d609c4847826b019e034c02b865b0caa17642e8901f08a2323460481ed07762c446ca84cd07762e2430885c90cad015e02981eb04e2423c067929880a707ac138908f04d618f406780d3018a026c19b901f0caa19442ad8ce12046014c3088de71d5e015c74c46118bfe2e2204dc1eb01a6033c138826b211e0cb404d43db87b61c5c40943db87b60f9c1f48d7c8137026c33786552306156a04dc6510cb6184422881ed013536566b88f2d07a63c9a692cf391ae207fc77841eb83d60ba20afce071bf2057c6924d859b2a364c1ea8d849d9301241d34d4d9b363e440ff8f0a9a1f15c485e868883d707ac138913f1145195e6a683d31d91)) (q (ReplayFast.packedGroup 6 0x32943358555043e09c419987e5189632745af8697228a083c426884f0e0a1c4491f82db05a60e447a1466b8aaa327a332c35723b118d64eb9041131d1846655855b1961162e00e858b05ce18422c5c01d0b1618462e389c08b1700742c585c70be6171c343861f193e3b8c3088c4b055a2d7a30fc5271c4e22243f881411911184626c80da8be71e9464e45e7a416327a2c5c5c719490b7626c84d113dd093626784d909ae16d44ea40db841e14f4815924312361fbc3f887fb0c3e1a5c2fe878b0e760e1c3c980db0319007600e8ba1003a093416e90df0162477491e868b180e162c564454184e20d461a8808a8867301c73a81d915910b7616e801d07f330f44458c3a85bb0074126827105ba232461e8c371682083c4878985255e3f243c586970d1a1a4c2fe85f101b617ba16ec01d24164814058827105b90bf605e80b9255206bc1be84ae85bb30f46038b41041e243c8178fab0f160b74375424d803a09344d5836f0f3e1e547218c36849b1dbc00e89ab187a1d3c61d859f04e22d020d2c7f10283138c29e401d803a05040d282fd04990fd657783650a6a437c857930d017204ac540801f036641342948571011a4c0a17ecaef17ca38a45f3424d800a267412683af04e2261a126c3b3134d06962aa8302828300740a087e5034a0d9429a90df215e1f9c98680b90aea2a0403d8333031220dc39a8ab8834b15540d286371d7232fc10f8e2917c9087e35a820d869e17b20d2c7e504e21ad48258be709a22fd45d98fa92289050600e820d0282069421983f50a79069629a85a50206093429e41038206115c0d285411345069626c82fc8283087c0a081a487eb0fe43f841418d0e0fd419382ad0282133c29e87f108631cec7d9818f031a024407382c90dc217ac6ea41418d0e0fd419381410056110422b8c27205a2f621fac3f5031a039c935824d0a7a267c72182fd89c62f4a10fc45d043e05040d2c43320950506081853d0fe21cec7d9818f01220c1c17e83070a4e0d7437085eb2332363c0a081a485fb14f43f8873b031e02447d98527017a45e4115421f8bce10cc29e82fd0ff61cec3d0818d06da10c410f8998886710cc26c84df17dd179e8258103899e040c4d185b50a83135c4cd4103899e136427185b517a5038e239810301c61cca219c9a109a2268a1fcc73b07f20632218c0f31f4a2eca1fcd21f133d09363fd87a104990fd639d82fd8f3209364cf8fa517610836456801d049a083429e424d8fe21fec39d87a1031a0db407385c9043e2ecc0798998843f0c4c17e420d933e2ec426f8fa517ca156c3cc41b192ea33b200ec3f90a6a0d9400e81b121be42bc98680b9150215d403d83330312083495086bd247908361b38274836300740d88005041a24cc4eb420d8c1627720d8c21f003a03440d8820d06de4abc9e3879f01ce19c43ca824d063e2782126d26b13c601644e6420d849a0dbc95793c70f3a1e7c07380f30ce21d743ca8e4319ee49ac5878c6f1232331418e81d900e20832126c36f0f3e1e547218d00836314d43528019039609344f3836f1f921e7c2f587950362273460f89e0849b14d400c86a5039609341b792af1f921e7c07985eb0f2a06c466184e30a81093600c86150a6a1a940e580d1255e0dbc079879718f61da43bb8b1b03b2093412480b1067210c408b8acc843f007410f800508660dbc3cc8fb324de4fc44c6421f843e0fd43438fc9255e0dbc825903f0bd6039c3cc84cf08824f4c39d8f55203114ee22b85b487eb0fd49e392af2096120c27bc99127e227b21fac7a5209613644a793f1171d087e29a86a50032072c10f839b131e4fc44f3439b81e64aba10fccfb27e22e120d8c0190d4a115c27b86b3073610c40a1862d08720e640d88413100e087c21d83f50c690e6e22b80bd095e18b448841cba02a22242768db3204e42ea00ec2710a6a0d9400e90df215e4c3405c8a810aea06ce1b98333039500762f3836f0f32001481f8441003a198418f89d8803b4b9c1b9923d06060dec2b08365215e00740a781b30736133c825439b8d0a370c18482ab06da126c3cf839b0f2a43ec29f81e30a76272a2f3c5370bcd0c1e09e8472828b0d9491d8dfb0d6e051418345e788ba4b9c1b9876f0fce158c2af85610baa1a14303923d06f63afc02b83970872038428790d10db2078c14d830915ee2adc4bc4433800a26b444c43f988660fe42f38271066617cc74286370c223ae22f3c2710bcd1846308903f0c823f22308cc8706222c922f3c6371d720d3c30e85550be617b465f8c730c2233ea1fcc3f90bce00144ef860b91323f24211903e8bcf0fe421982710c6e21dc30585e713d20dbc3cf87951c86340a305cf0113d1179e299868709da360c23788890d3e1b3c0a1875909891536293847087f310cc2a680050bce0c0c1a789d705de3eac37583f9055a371434387f115c227822f3c30313c51536219888b069e153413886371d7232fc4f38e431dc61fc46e28c728a9b10cc4458417241609c463989e71f4a0c4c3cb879f231e15348c9455d8a0623322aac4fb0c4110ce2f384330aaa412c2678621170e0ccc26888850c162e122aac55d23623392219c555171a179c2aa84172096133c310888b06de0c7c2198b868c433c7c082866a8aab179c1b787990e761574957818f01ce02449e38fc90ce2) (ReplayFast.packedGroup 6 0x2a0a123c2470766324a123c01301862984123868f10ae327465286b3843a467a347c68f111227046528c8909c639ea347c9c1193a3294302c4df1cf5091e03b86a50c0a3bbc19984fb10ae23a464e83ef09ba322422b807f197618b43428fcd0dbe2d7c2418cf1048d1a1641d88451f5e1c540cb8a53031918162f685f3138117b629886a51db2222423784ed0b9236cc26290030eb212ea2f4c5f711ed0fbe6a891fb0a7a015405987f11f660fba2d1d3f103b50fbe7e68862872f24cc53b42879512089e2248a6c8187001c5d0406d89ae112429485391eee2c9a01bc4dd0a51001e0618013000e01b401b41a59b8a0fba01bc26d04e60ccc14381a5006e1ad45f98b3107660e5c5ee41a58666087401b86ed034a089c59b83b31659089e19983af044e2f84320844912362f342678588834b0ccc01b85a3166e23140c7818d0122039c0d28aaf1f5e2cac3f78c1e8b470ccc01b83970b46133c26e858917ad168e342853d08662ee22c4c65300fe100e0738cf1030d0e5e2fb8fcd118a120441d818d01223ebc1afc0e70349089e29f838f0fde1fc4219873b1f662ee40c786e1044e218201bcb3917fe162c7e6803717b10a1e1998a17147a162c7e68a33006f211428680370ca5047e26884dd17a501b62bb80078186001c1af8bc100da09c408f4123894a065a08fc3f3069e047c2f68bf50e9e2fca08fc2cb17662ee442b83b3175d01b600382710186001c1af8bc1050e0fcc0368bff08060e5a036c0c317820a1c82584cf07e60ccc0aa92b50dbe19c436986d90d1601b4850915f0622494408f812311361ce4395440397fe2fd41d9885717c50a1e1af80130186001c5e0834f110228fc2018a370212141c34386f527a6223c8b68347050e28bc9e1918f23260db49a385eb0bba16143cb86150bd23eac01386eb0b461a3c4144403a0960c7c268836d14720b2c9e1435f8026030c1998a351782100c160835e8a830c443e34435863e15ca201c013018628d45e0815508060fcc21a88bd122e065c0cc929d08d510d60618013000e28d45e083f3086a0e5c1da8bf8872f0ccc1d98917032e0664939811701622fbc5ef84730212141c34387a3072e061221ac0c3002628d45e083f302aa245c0cb8199022e047c0918ed911824a7439544038d36045c48b8196876b245c939424789f647f4699931708760ed4302400781861ad42c480c3002615045e08333086a1acc0038bf517de4c045d98283121e3ebc7d5913b032e1bac19e84a5048d001e0038e291665001e061833302aa38a45fd800709ba2f4c03f85d90806243c44f8bb5101a3722359c2cb07e62cc45fa889f1765001e29e91fb1aa2246c921902b0fe2355c02a85fd1f66001c33986de8d0b246c29e87ef0fe2218439d8607844e063a2c4c013018628c41f986b5146d150635a8a3517820ccc21a835f8a820d7c2c48bef1766049c750831115750d7e141869b0d4e0d7c08b8f31099e35422c4ce29176a0ccc7428311157910d65e0843507e62f0221acb3127e22fca1f9c31f06dd010e19986a5262e1b548fe8d33087610d402183f28ab717642014541866612d42a084510aa7189c765454189f648e2294cfcd089245aa27cc46b033111e627c865288d70154235818c872f01e40524385950206220d2c32f0696065c0cc8117016205fc784807900f60d1c4038da282073ebc928819703324f7c3af811f0709030e5d08013034a09cc4cf80c30aee28d41cb84d909be11e40818bee88f3137c27180c30a52137c27180c306620d2c23c880b0b1114a65fa860317b111e626f90450e8e156c5f243978a7a0e5c219c7f107eb0d2c6e2439784da4fdc29e8b270fae2ee21c2c02f0e0506964cf8013146a058400287a51786149c4158bc5070a389c0d2428ba08e0a2a1c2cbc5177a22245e142479b8a415a10fc31d1571007671387f0802700742e3801317410076009801d1781079688d8a56811b42bc095853506ca4c3486f9043066a40d4306808d0a524c0a0a2c2730a81004e0a28535002646fc3f38432828b004c61e814504da004c0f2821f18762d0430e919f041e2144377876d180e4eec564421f828a004c0f2826d187a087c0588385135630ec61b861d1279087e61d8b41043318742a941e584e60516009801d1821038614b8019a27e1cd2009c21f0026079400c40d186f6438c94040198a6e006485790df017215d403d81c702560d9429a930d021e35bc540920306660fd4969888f2542498c1cc868108f210aa00cd0af21be02e42ba83650a6a4c3454081b304e9004e10f801d0aee2704070834f0aee42bc86f80b906ca14d49868019002603440a78da304324a1a00cc577215e045c18181450032312c64e8ae709be091a070c577138215dc3b7801301c2327a086d04d247a48ac43840e19c8622cc3f84013800a0d9429a930d215e14dc1b992e7209a11742b1855f0ac2175430387e7029e438c0098ebf00ae10e407083970b422b2c2878d4f021a2ba233ec4491911072e65881c51955006629a80190d4a072a337d255189919ae0c786e1012224922c5c449071d087e00e858b0cca087a2a1ccfb161a4eec5c2439196a231cc8e68ad8843f087c65242db89a23272169d19f228a314a10fc555043e0b4c3f286371896327c6518c9d0d2e187426885431f2a11242868c8885a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c10b847b05be0aa416e853f088214f41a5925d034a09344ef42178696085c14582dd834a27ea145c34b034a21ec16e83ee842f25b44b786b312d1045608a82df0516133c26b82f50a76085c17783b31f5e49cc4dc42f593aa4c044d742df92da25bc35483931cf625942208449099e16d44b14115822a2b8426887ef05163eac4b6919f12dd0aa63f787f11f5e44ec39d8197033221ec09281210e55045608a8968851714f46a887ef024e3eac4dc919f137509be021882b02da0d2c8b0816d0026030c021833109b20d2c2bb828b04de0aa450d80db14b50aa672187950fe23b8c516820f22ee09dc19d428b9c861fc43f7877709b20d2c1458e7b14b604748bb8277159a2852145ca591dc62a7a0b6c62b07e2010c0b6828b20960aa41b7892d1f610aa643d82de8517010c009835f07e218ac0b68537051612840a68e37024e216c16f416d8c560fc41af8043002605b44b78e2912d2412c26784d712c617649f984410b6a182c4b2416d87e2004c315835f0086030c29b828b12c21b0c4b4868702da133c26b89630bb20aa436782f528222572361c4d102db05b4412462b87e22702263cd6108d50fc602180131c861fec3d0836f105629821afc04300260d7c4e083f120961344197c36f122e1e640cc832f032d0fc64b683f106de412c81f83b30f32135c22089651f6615744b143f19c5225a21afc8cf09b200144158e4314ce1fc43fa81c50e763ecc3d98a63031a063c37086df01ce02442f5867126ae28141c5839514ba112403885cb07e10cbe39d838708d5085e4d8930113bd04564da930113dd010e0218273008609b418182170026030c0218303150a0454197834b06be33b42d28b7c86bf0cbc263835f0a7a133c2c48cd309ba1ad468644c7970e0cbc1a585a4822b030c0218303022a2e1c1a584c7099e0cc42d289f3129e138c29d8cd28b4b083c7e6883b108621143c587650e2a09dc95893050319131e68084798fae14f21fac76523a90c0e021827301860fd4021830308f209b420b862b065e131c27d86b5075e2e4c2c485a516e9131e354925d0fe21cec3f144798d7e010a1fac30300260ecc5444303808609cc0218303065e131c06186bf07ea1b0c08484791c951b0e35f83f519c633943598cdc87eb215c19786c319f61bec13683f48df7133c26e858919911b0e13684fb065e1b0c30e919f213e213408b873b004a27d2361cb8d19fa00dc2c48cca87eb14f41afc7f10e761fbc7d7818f031a02441af43038086131c13980c30d7e0fd426783030d8611bc29386fb0dce122c42646fb89c61bec0cb90451112045c4438c568d871b0c4f0821d0dcd1b0e26f86c319f633f40cb815b0e5b23140c646fb8e8e133c361846f0df3149c24546c38e9a214c3a3873b09be1b0c347d19f19f50fd629e87ef0fe23eac1fa868f27ee1b9e4ab89e88d87495467e468f98e623741f744c78086030c009868f098d17462e886550cb64444013468f8d1e29da35bc07b15f51a3e42b82730d7e09b421a8a8b0dda21347d9821d0be71b8454885f7144910d621a8a8a898f010c061801304e6131a27cc0e70b91131e35f8303098e2a2473d919f072621347d98fcd09f2222411344f984da1be2263c30312de131c53a84df11122a4a263c7a51526149c71390568987083c4858fcc886b1874544404380861b0a16fc36f121e1e6418f8faf0e7613e40cb4115800a276a021c2df0086030c0098435098e09c418184c3022a412a263c30309861ada21acf2f19260c0c26182cb19ba318421a8b0089870ccc3438e4b0212176403f846310b24a6c26193cc88ab3fd426342df80861bec16f8c9f0be61a3c96984550ea917ce1f98cf68b3f1764286807f10461b5c1e1818488fb083c8de42df85be010c37d80c30b3e11f442b8271022b055426786e7059617cc92c929d0dbe1cb408a8b848e5b083c1b787970f3221841c3894b18d917ce1f98cfc88fb010c2cf84cf0dce0b7c37d84170c7a09c423e8c590b91167e82582de88fb11f45c28cfd0b3e278223ed04b09be13744c7836f207e4f1c3cb879f1f92113423e8faf0f6a17c43de819901121e3a16fc04301861bec2f9833309f6215c3738c9d05be13746528c89043a1bac30fc68b0da619c434286de85bf13ec37391fb0a7a0b2c3f787f1194a312c7d78fab0dda0b7c12187048be7270430f85f28e2f47ec29e8d510fe223a439d846a8df7004c54280130df6172407392af14c11bee00986b714c11be64af84df14491b9e03b86a5096a11443138ecb004e1754367404380861b0e0098a85193e412c267868f06664abc1b780e70f2e3ebc461468f82c2278a342c07f0d090e5e2678537138a2b2c271885e8087004c0218ca3072e0c0c27d8a8906661596957903f06de039c25f879700fe3ebc2b281848b4b4a3c7d143978026010c6518a89072e215c123c24706dd0e5e0b089e6848f0c7c67d40438186004c1238043072e1694111903f088e241c0ed45a5a07e111c7a34453888e29da021c68f08a6215c02183f30ddd010e42b84fb207e4f1c7e48917088219c42f58197022e010a229c68f0b4a18dc36186ef111213b43738ead1d72138c22946ef8e9e33f2361c74f2096137c4f445a58a6217b41f989e119821694636468f8d1e215c35bc3f315051a3e347874f15151a3e2f689671032) (ReplayFast.packedGroup 6 0x2dc392872884a312fc7944029805209441f98b8484a300a41338b5e849b115c1bf402984d600a2034c53d0fe21fbc6a891fb070e1e2c02a897e805300a429e87f11f66412c7e68267194500a61358069005209342f9884704ce1e841b78a62849b01a41338029063e089e1b78a60821742848af84c70dd501a6135826700d200041998227193a4fc44878d15113e042c63d422780020ccc26784dd044e3f349f886851911089e18f836f194501a613384cf0002089c9f8890f1f5e065c08b869b00d20934686927318f50936268831f190215cc58f406986661a947fb8069099618bc1df8186844f000419984cf193a134426e8c8900d2327a109d34f0ad9042e141821280ef1ab4563406980ee1a947fb92a30acd0186607819680a33fcc03481f0806b123c08540298002085c35a83331c9a04c400d851d06c203040148189020a2a0410d80a3011e09ac0e880d312561b4c1e180608053000410b83331c9a27dc1b080c102aa14340ba83f71a923a7401486c700a2160c75940299c1e3a1475d803500523af43608eb2842f393400d851d018201ec3f5857480a337ac12082bd055e43441a4912b01ae36fc12886c7077a020c75c889d0f5e3a7201ace0f1d0a3aec164866300a2434473a8e931fe600d41e68e9c82f305e485741d1857e433a0e5cae108d220e20e2d2731365068e0a68e3680030a3c08a8265000105de4b584d712c5050629e87ef1f5e1fc481592430332065c1c385dd0b561a3425487c521da0224207400185be000209fc5ab1f661b7c3318fb30dc21b7c1c3878b0b0a17742f740018002001409f89dd075e265209fc00102ee00141d9898d27e226fa068d257189502ee114820880030004147811502ee02ec068896d132a27244878faf032e045c09f89fb0d3626e446f81170d4a3b6475e89ed063e0b6209fc90f113e068c4dc40d1817605dc09f814102c2072c658868709b2390c9fb87f101a2314a0a0c00102ee04fc05d8a67152e1e942fd8e43152229640e887f0827f02ec0bb813f094205843d28cab0c221a1c9a187f10282323a09fc001151102ee05d8177131e4fc44e040bb82ee02ec0e2813e8407245c92341c582c21e940e28b6316c21364721868727ee1fc40688b4a838b3f341c7884508821e5472183970a7904fe0008177017604fc5138a1d1c8607142fd87f1144a286c0e8c68701a30c9c21840bb82ee02ec068800102c21e940e88b690bda2d820e8c7a51f9a211438a818d01ce172464e40d1817605dc147811502c21cb43d280e70b9203445b0835b05060c9c9eb8fcc83470d6c1418972817700040bb87a5017621147e685f3143a1a1c9a18227207d02ee00087150f2a063427c80ba82ef0a3c1338114827f3f341c7858b108a11043ca88d51c8614f4546888314e104f6224853e81a3034446a8161193903463f787f10ff63ebc39d87a1208a0dbc33740bb91aa2a0a051c21b0176104c051808e8197115c82440698b8a132a000c28f022a0994147811504d603441478115027a1a1c1b08069000207e475f904d11c20944155849b27a641e480c4001851e04541b0813d0d0e030409f8069064e0cec184826703a2032c0bb800121f2068c2d990b11c99068e10181a309ae0bd2000c28f022a04f409f8069064e0d8434381d1019605dc1478115027a04fc1b08687064e074406586cf22ba18c406082411bd63acc7568eb91d3a096c6a485ad07aa00020e8c28f022a04f409f83610d0e0304193833b0612099c26786cd0a06068c72690a704b5068e101853d042e0bd2034c28f022a0964034410ba1a212441644069851e045409e8687021604fc1b080691256032e2938395281e3b4c28d887080d30a3c08a8361027a1a1c060810b0a06032c1549149049a09840f880691c99042e29382dd0742042c24e851b0035032e09e8503051e045409f80c10d0e0d8419d80cb214e3932065c28f022a0d8409e8687018204fc19d85030da2069425e81d105921244849889d0405008698e86990346032c010417782ee393219dc5270742042c0a7935109390c1e66284491a010bd64c08aeb09c62092101c20315f10b760608283060e41f416e801e827f13b40b6813e827b04f4147811504d60994068413d827a0b7e147826b02290ace1e98f6e84b70d846a48eb303fe081473a8e65049e0aca10bc7fb0f420dc45698af11dc625da101cad515fe3b8c4bc41438a2e462a09ec28f022a096414781150a6e080c7e58283115a0c9c83e825b0182393400d813d0a2a14743168143042e3ab42bc8de10a1d080e14781150a6e171c101830904ca254c0a18ead0a7a1b3428787f10ff63acc22b873b1f661e8475283711bba19143704203851e04541328e850b8e0a3c08a85371c9a254c0a7904f02863ab429e850f0fe2115c39d82df04063acc87c86c70591080e10182071cca3524177c0cf0b350b7e586925512f9050e29b8acb028625543a7894e828714dc56584d109b213da09fc0c106c24c9c0a1813f0f720b76316821685530d1c1a0828ba50622e212dc32705060d841a590b30ade18649ad904f04b60672137c44913cd09362e991490b760982068c0051d8214fc3f88fb30c6901ae03580d0842f086c403416d88de4d6208ac16d04e604520d2c5630abe1ae208ac0130186010c0b6826f0aee0cc41a5811506a6)) (q (ReplayFast.packedGroup 6 0x7c0d7807b2711047e293801b1c9a085c051811f0a3a04c4095857502ea18b41d08c990099075e901920506860bf20d5c46f0e31051663a8c5709ae2564639411f80363934051851b026204ac1ed40e1823e03840d5811f193a05145c281b5a36233720a2c2590026437c05c90af0aea01ec386806b23ba001c0a28be5036a40fc22084492096330c2678399080906d663d88e5172506ae08f82590581047e0da811f240e04cc0d5832900ca133c29e87f10e76063407380c902fd01961ae80648357047c0da81ab193a2f9490380b1170a0dbc3cb87990ed20cb40eb424d9f86147428a8133090e12cc316807b215210da08fc1b5035609349308cf7035633f408f8cdd18da1a5c8a292410cc2213208fc1ab036a0934139811e85eb01ec1bf424d85ea327400980e5061631b2072d203068604d4902875f104a039c26780e5049a060217ac013193a0bd463b8b8f11ca2fba17accfd18da0b7e8a28fa71a2106d60d58383042e393406089f7026204ac1338007036a30d416f8c7719ce2e3c16c8ca685bf327400382df05ea14f429f84cf0882035c0489123123e4f7a17ac7ef0fe23eac39d9145031e2d4c04e8c6285bf2e5463e8ceb05b30c2c92d41b58c5a035c220853f0fde3eac81f8cad036a31320d5c1ab05834e04009424d80f612ba0d5c2671c9a04ac098838313ee030410b81ab049a38a416093670e761e646888c6e835718b464180d7088240fc0d542d7841e1332160c007186d093612682d70bce001c1608c9316be312c3a08bc085af0e0c64f42c180260e0c609424d800e304407d846909a209346498b5f05ae454a126c5390fe2324c5af873b22a5038612691dd04ce1f9c85790df017215d403d8007066a0384586424da15e437c05c857500f649848ee82670fce0934003833501c22c3a126c2670026092e07d82aa823f047c160824a80cb04cc0c3806500f60a24259424b99fa093490380b119f6467c428876d04962e12126ccfd049a33ea160c11f04ce004c93082c085a70a2425742c181f60b0416989091a0203ec69b42c18582134468142c1a7da11a4681424da33e21443b6854318d9047e133801324c20d5c16c853521be42bc98680b90aea01ec5f282c1099e093408f42d984ce2f941338273002649845f682c105a7134465f90f523450b0607d8d3717cd0aae2688d368553312c64f82a3a75a4c1a113c2d3233e34020d5c1ab044e1fbc29c903727b5089e7d580da836b451464f41ab800e30645788c5519222da413c80fb03720c3415190368217138c26b89c481b73d9c64f40d1888629da03ec10500fa0622034c935228900a616f8a7f108617fc6eb9116800f01a41478001066600a4021801301a2042c0d584d709a206d41478029008606ac26b84cf01b6042c00380d1041e01a4009800102121a1c96993d3058206dc113836f207e2c0c1a38799088217ac0488fb320324fc416f422794ba3b0c9428a5e836b298c53792af207e4fc407384410b3e2a420d5c10b051e00a403480130a7a1fec3d0822681b7042c0688069051e000419980290086004c00380db0d6a13440d540db851e14f43fd87a106de036c53441ab89ae133c0d58a63152629bc4c293c70bb21ffa085c0d100d20a3c01480430026001c00082730aee1ad408581ab894213440818a930be617dc30e8648821714f43f88fb31f9a036c54f40d180d20a3c0148013000203442bb8a1d021628940848687058228ac1d9903f144211249358a1e821701a41478029002603442bb8a1d1c52010a068c069051e00a40218013000228b40688a1d1c521ad451240d180d20a3c01480430026001c00082730d6a28ac51284d11cf501a60d582a9035601a414780290086354429e8117024e1fec34d80d080d3042c1478029000e010c0008155035606d4167806905530a3c014804309a200040aa832f00021ad464e4121923617f40a040698a7a1fc47d9873b0fde354409091fb0166083c0c7831f012e1b7c3398068836b0a3c0148043000e042c0d582a909a200040aa86b5065e06d2154cd510a7a049c3fd87a106de036c62a41ab83560d2c89a8000835709cc1478029008606ac26884d7099e042c0008333000e1ad41a580010b4a162466741ab84e60a3c01480430a7a1fc46a8812705ea042e01481ab0ef20a3c01480010666010c25082a909ae134435a84cf02aa0aac5b788af0c3e042a154c1ab05520004199853d20961fc43f7828316d20abe2898dc485530a0c14780010052010c250834b0dea10cc29e8323055506ae0d5828f0052010c00082af05b21ad426884a105520ed45a942d99aa214f409387fb24ae2d2a157d1df000106ae14780290086128400082d903561ad4157904a85b309cc14780290086001c00086b509420abc16c834886bf0d0c9e8935b21f106d60da8c4c855f128415782aa86932d5c73d8b58868f0dbc910932a867720ec4228faf0e2a065c18fcfaf033206b423542f59f663f34639402980021ad401442df90ce29fa16ec18902fe133c86c41b5a602049c0da8cac85b34c0409382ab1aa10afe76d8b82857b3ebc9398c4a855f13449808b5285572e542688b9885532d842688b6284b749745bc41aba7b22da2081ca9109a22a5a07ec1030356218205bc36f255e1e5c3cc8faf0e76065c0cc818f00aa036404b809301fa) (ReplayFast.packedGroup 6 0x338a080c4d7099e14ec66440b7816e412c00493f104b6133c0f3827b051a2db45c3807f08ae0e54202846f0a6213ac1db810101bd0a36224903e84f7133c1a441e7965e222c5c6411f97b6222c67240b784f6412c00480b7023e2e2c0f382b9051a0b8c1a8888d1a010b8e1858ea124b6045c76c8cec851b133c15c824105c60c2c07e925b19e9079e267800703ce12141468351875e31a2183ccf51e2a2c92171cc73051b0cb42b241e7a36230c208fc0b704f6412c00482e3023e0cbc680411f8572133c29d848509ae028c2678c5d12721a9c146832d0a7e047c0f38441020e0df2171c4cf0a760b8c15c82411a1203f41838d5918e50c1e1838d3c85c70ae426784d70a76090466d88ff0d4102de13d800908f60b8c05b825ba07a096a1a3cea1094a2d3205bc24102aa02dc8d8836f255e1e5c3cc80f701d63ebc39d81970332063c483870285c709ec825800902aa133c12082e3068e06d42248d3c8693135c1a3c53b16d90ca62248b6c85c711ec05b836f207e4abc3cb87990882112407380f701d63ebc39d81970332063c0488703269623c2153c07f072a115c2758405076e06ba13dd04b001201b4153827b099e149c29d8a7309ae2a5c237848b257d0a9e153800920960b8c267858b06510cbe2378510865301b429d8a6c8647290c26b8a4a863f01b453b42fd8a0a1eea171c06d1445002600482e319390bb67d78fab1a46065a171c009000e0b5e9c08c108583454c39f91d48013086c160800905ae06d60038b4080130b8c9c08009036904a6094836f253a1e5c957818f1f5e3eac0d680f701d6024c0cb81990dd6129405a8943105d04a647280fd9a2203f43cb4009882e412c9c0863d02aa09ac5f2836f0f2e1e6481f92af1f5e062c07b80eb032e066404980b5124e1c2c00487c30e62113426b812905cb09e417642e3800e0b8c1f983af18550b8e0038c35082e18f482584dd09a20b8c1b7820f0f2e40fc957844d1f5e1da407680f90f7e1ef40cb81990e5e205402a80b3105e1bfc43081a90ab2155c311824885c709ac06142d7a7022e12160c21b05824e041b787970f324abc7d7873b01ee03ac0cb8199031e09d412089270e050b060038b41000e4fc461d42b9800e30ea154d1a114150a9e036827b94ee09768d88a22843701b40eb806d27022a0a0efca19075e29120ebc007148d047e19681e706b609ec00f40e5873a126c894804c81c34b147fe40df8a4e148420983da815f097406f8ffc811b041c1d0858e80db01b485790df017215d403d80e10356001c29b80af011a0d42057c06d215e437c05c857500f60d9429a930d01c206bc095862d074201340d7860d0572163a036c0e5015e01b4070850700ca047c0eb8c6103be2d2c593827327662d5a0efc01303be09cc5d893b318e5077e16b8baa83af01b405780e501c2141c032801303ae0ebc5a841d7975e2d3c107890f0f164abc14c93c6823f2d641d78c6a81cb27dc05782671896038403689f704d602bc0ef83af27e231a2057c0e1035601b4057811f0026075c0728b7d16664ecc5cb82730c162d8a072c01304f2039410d9041099a20ec1078fab178a1bb41398cbe843732545ef827320ea33b20ebcb9919de0b5c5fd411f803602bc03680e10a0e09ac0eb860f0a2a146c003821a815f047c00982a9228a21347d986e104f20a9c0579041058209cc78742c1823e004c1549145109a0a9c13c8daf015f01b47d98705058209cc057820f16f10b065ae9393177d0aa608f8013054e01b4154827319ca2e3404e8d0909862fb2154cb6919360b5c5e5411f823e0a9c1338ca4854f01b4153801305be0c2c13c8d1108224f7c8c7879f1706108c9e442a781c2141c03680070036146c28a826b0c1e086e2458eb70f32344466a42118616463a0d5d205017a02e40d7813509de24a40d541df8a0e2d44032c9f700c9075e4a98267193d039618580e511ca4f7c92d903d01222f7c29f80c1042e37ba08fc11f04f24514427877b109a1cec34b80e10a0e006c72680c1042e147408b813105ca0c240c4860d01ce086c04780910321047e8a288550f42001c009826706de3042032c32d00c901b600380e1054e141c03681d718de077c00380e1023e004c036850703ae08441398b8711ca327a108c1df000e038408f801300da141c0eb8d03197e1bb442693ad170d077e070850703ae01b4003811f17cd075e0d5845703ad01b600380e1054e047c00982c100da0bf413981df054608445a842a38a0e01fc1b1421198ae128426b904b0551077e139863d082e09e434b9145109a213c7d9877b0dc21b7c33c867505460e1c38282110c02203c3fe81df05c60c2c1868aa485fb01b416082fd01c2001c153839085fb0384003811f00260b040368279228a21347d993ad0dbe1b8433885eb19be0bf426b8c27154e0c3483942fd96da25645c5406d85820384003811f00260a9c036827317620b7c5e0406d81c2001c08f82a705823df44268fb30dbe1b8433885eb19be2fac2fb806d16550b060708507000e0a9c08f801305820bf4139831f18aa14ec82584d718bd0c7e652830b11ca14ec41284d716ed0bf600380e1054e31d407080070582047c0098b8d04f2083c3c5883b1f9a3422176c30b08210b0600380e1023e2fb2153c5271f86481c24381330a3a02e41768ed1054e))) (q (q (ReplayFast.packedGroup 6 0x1b60038155003211ec020806d01ca141c023906e81cb309419d8fcc80db00640038507008e41bc2c58c3a808303e4004801900da001c020850500fe039419a81df18023a1473280e71dfd01060768009003201b400383350a0e1afc75681030646399402081b909ae283a076c0ed00da2a22072c1cd211e450407240ed801200640368007066a141c081814100fe061c13381df01da03f414b8f792125077e29d81de8283050410a826701da162c8e68a32842b162c50341418b16290a07ec9ff0bee03f2076ca3f05a2285200cc0ed00322e12076c0ed01f309cc00440ed8032086c9c08007168e001c452800901da2d2435f8b4509a2099c1f780c281db087410a872d233e23140cc819701da03e4381818e820745048618188803300241398018806f100c16e40198282040c01b82ab0012001c19a86bf0546006412e8aaf01ce09ee0c68743108e3f3200ccc7b163606e41868e5727d6430c00c425d8b163344075c5f71f9a1cb42f480eb090105069c082aa820701b4541806d055603ec01b82a3020629643588a12820701b400480370d7e0aac151814101f6099c13d8a0313fe08943574041a0de281a01bc103055600dc004806d000e4e04267804104ba33342c58d0c84bb135c661404180fe0cd412e8aaf030e039c08b812d022601040c687390e763ebc3f881950a7e02c46f74103855600dc004806d0206099c15c84d1141a0b4451b42b9941e0b4451c42ab806e00240368007148e133c19a82ab187e13742c48c2485570cd47e6858b108a1c540c680e7155e3072154c2ed10750a9e4bd853c854704ec24f8df100fe400213dc1b904f60a8c8e68a2e854706e41869399052228da13dca9114b20c3414841419526296c50a80fb0d6100de01b84fb1d5900de01b870f208103f630e8762806f0024139803700120cd429e8d5d1d0900de01b8009066a001c07e835906ee0cfc0a086a7203e18a417f81370fd9050613380c306b20cd49758e851aa239d40d482d507de302a07ec037000e14f43f88fb31f9a1b7c3708c41188e050433b8c3e806f002419a82a706a600dc353901f0c5244d409b833f0fda0bfa01bc03700120cd4036827b05462abc07380fd10763eac15482ab15222a4c8cf8267146d0aa654b8a99233e099c51c427b80da09ec01bc009066a01b40038a451496292401b846901fa2abc22b850d00fe20ec42080e7030e1f3c3e58489022e0e2c1d688b0854f0024036800704ba00dc151827b8a5209ea151d38114dd09ee54b824b152100de5248a4d006e290a12ec335155e143403f93bd030e03740a941d780fe1764213418ba3f612948af413d862e0c2c50141298bbe18943c6881a8247211c3d082a8820310d451a40fd800e3f3436f85f30cf6293207bc73b1b223272068c44111f219f205bc0c326ce2f0a051c4d71049024e0968ed08013024c07e80d101ee024c0518009082e02dc1518dad02022d8c09e82a6820311ec0aa82a30d3a36b40808bc11896327c107812184f24cc49394101800e30340eb871681ef024c07b80fd9c0a324a07bc06d0012028c04980b714c20a8c2938417194a2f045af8c89041e03dc64f8d591896218439c883b08e103de26b812081a301b453080938146002408080b701a203f43058b79024618f4003836f207e4abc3cb87991852241c07b8faf0316065c0cc809303061ef422683c50571048e0618b2d0d3a0b945d740fd81fa01b412e40fd82020c7a068c0b70202028c004800701a201fc28284630bb24b3c21390252046048c30580fd1602353c5ed8ce502522de2091c06d1e8a29da07ec0071851034605b810100da034407e8123236209ea091c00723622d0207ec12316f23394825812901f9048e003904b02462cfa13dc9390a7e110c5b641239866306c44f84d7180a356461640d1944640fc06883af14d504060518009020202dc151812304f60ae66d6869d05720b8c662848518ad0b8e26b8be718de23945c342b9927214f213dd04b000e36b460e81d789ae30da091c2a300da36b434e82b9000e0c8c82541018146002405b81d70546149c003827b01fa4a748258123020204a45c3925908e1048e26b834723ce307207ec0c301fa048c5f38d591761048e061904b26fe243c3758faf024509ee8258ccb09ae340c12dc25b06dd075e03680b703ae002405182a304f62a146ac82b9944628d44728a5484f7075c53681e789ae01646ae8824820330dc5a08c3d113e356460340b784d6028e05b8ca3014602dc13d40a3816e328c05b8b5f014602dc00484cf03cd028e20b80a3020202dc153847919450a9e29e87f10e7622a4594818f031a00bc8fd8d5101663c7204bc53d1cf6025a051c0b70146328a146c4cf09ae14ec64740a3816e028c13dcb5f0b86324a051c0b701462d7a09ec4d716b5028e13d8101016e0024051832f0279079e29d81e6827b327c26784d70a763222051c0a3099e0904003828d027a135c29d8c1119221cb47e688c5031e03ae01780eb00c220ea146c2a703cf19f41c7413d8a76322c09e80978fde3ebc0cb87f10e7606340c7809703cd09ee05b8101048214f400387f10e76063c0c6802f0fde3044075806083cf0364030cfaf035a01820c2c32d026e0612080c06d14c202de05b8b8b0012412c05b81e70202149c1b78d0104b7389c3cc41e7a362) (ReplayFast.packedGroup 6 0x1fc439d8fb3016e063436f8c9d090606b41f78ca2806f002401b80ab0086141c06f40438012006401b82710a4e00740218ca5011a02b43f7805501460af2056c01d0a7e14f4068828d1961028e29385070fe2122c28d91be8087002429386e5191218dc43b804318964c0402a853f01a2328a02ac7f11c4e327a021c507065a00ac33886830af61b7c0fa883b0dae16ec6e44037803a002402180ad003a006401b853f278a1fbc3f88faf0e7602dc05980b5032e06b402a88631945024e07b87f08087010c00e80090146024c056c2711e55024e286807f003a0064004853f0fde1fc47d7873b1f6606340c786df01ce024433893d309360e74652809318961d1493981171db2327a049c093015a061408b801f1aaa0654058808e81470074097805584e20022021c01d0032002479a853f0fde1fc47d787c900aa324c6448c9d09ba0e346bc8c11069e010c2349273036a12241638c4a80ab007479a853f0fe23ecc39d80090a6e141c72586df031a19c4073849b202609c42338e5b05423042017cc47062e2c9200ec01d0032015420b8037005d01ce22085b501c101560048265001200dc138904b255e0dbc26787970aca3ebc1968197022e028c02a8ed900e5028e1b787970c1606b40ed8ce280e70dbc3cb8faf1fc6065a02ac0c301f62f9200ec00904ca0072026c4ab0cce1a2200ec01d003200dc0268417005f4abc1b787970f323ebc39d81970332063c041802f242e1c841c38182809b002481f822704e2091a011c07f258500760048265009a1284004804300aa149c138863710ee1a7c00e80a300e60c2401140738a0e1b5c369867f0af6175c2dc8cc920960f3c74e401d803a14fa02ac019009a032c03f83c50942141c23d800902aa09c482592af0aca3b1c27283090fba1f8475093c127be1c7c02a80d9010600bc03986ff035235a2065d03f001209c425f404d8012013410682650147002405180ab0c7a141c81f84410892036c03f80ca81b7309c60e93851995028e0048265044e40fa026c00904ca002402680ab255e028c07382fc8147002405180c304e208341fc40a3801209c466481e71a0101362838019001209c4825856506de0c24196879f0f2a06c41a387c718e90066004826504e2036c00c8a61001202ac81f8287255e0dbc286821b01ce1e7c52382fd0f2a010c5708a828033002406d80ab04ca0064147804d021e028c86f90af06ca015c05c81df0ae9043e196835d240e3ba406682890499037e03f845701970e543d880cb0872103433f85968147002413882650c6e2f0410a8eb8809b036c0048019051e02ac13280a321be42bc386836523ba07e402b80b1017202f406f8117009a043c28682f4821f002413282711a7a0384957836f01f61e5c08784491985043e58d838118f503869168bea8147002400c8271255e03ec05186ef19f5028e0048265255e039c06d8271015606ac17e80a281b7043c530800904e2043c79582650032051403f80db21be42bc38680b9017a01ac09980de81b7043c0a2850d00ca01fc004801904e23cac132817f01b6481476380e1050203340738309193a0a44357891d15a5036e79580db039a072a0bfc00904e2043c13281450a1a019479581ab01b6073429f4145801200641388f2b04ca14dc233817f035e1c340a241af8c6e06bc7c682159daa32920bfc00904e2141c0d5853708ce3cac0bf8f82821f002413882150012099400c821d00fe1434087822b21be42bc38681f9017202f406f806b2412208c88f80490ca61b24848422b801200641328271255e03ec81f8cfb044f111c08f410f8356143403f8009207e4abc22080e7030204c40959209021e0e7425780d6843b0024138853704a1086e9c0853b150508565448453207d077e0269381193906be5de8d79178504ce0998145837a219464e41338a1a06bc306839d118e1b242c740a38012006431b813301463ae46138cbf09ae0514185882481472f9c0ef8bbb17b20c2c05141df85be2ec20e6c7ef0fe23eac7d98c93044e49bc65b40db97962efc5e493b101b5072e29c81bd85b6327a0bfcc8909ae327a099c32d00ca481c09984cf0a7a1fc439d818d01ce05fc03d82d30e0d04be795902d020f3b545e040e1826a060206fc5750b1902be220855c811b141c298846f1db204bc09c80de809b141c08383a1011a013407080af046501a634b8068836b13440e541b38baa17420a0c10503650456293822a8207448445d40418016010207ec27105d103e6250830281db27dc3f24037844600da075c15500010396147811480870a3c021406d82aa0b9a002c15500090106007837c803309940094009801209cc00c80410c1e00dc7878eb6803300640368505006e00240208007167e0cd408181bc80db00241398009006e006407280eb16ea110c03640eb8a6e010407284471e51039601b8009003201045c08b6b089201b629f87f11f661b7c3388507066a00aa020c009066a00642838273006e14ec5c58007036a01043f883290a7d010629380e4806f00240208335003201b4282807f006d025e7e682a9012d039639d8fb31e0e122c812866a80db0024139800900da006400383350a0e1afc0238ead1cca039407584d71fce2bf2075c1bd188103962c581bd183901b6020800700da03945628afd01d62bfa072c58b1625)) (q (ReplayFast.packedGroup 6 0x45c44037800231c200ec001150d006633d841b083a123436e40138bee17d45ae400980022fa2003c0011a0d00166508001800a00740004005806e00241338059000a001c00480190f4a004c60b8c3f0a4e233c62088fd1c4e302c3cc8fa4802702bc3a7801280b3001c5238019015e0164003800904c630ec3d28005000e0024120872d118a039c07780e9031e018404887ef107614f429f8fcd099e138c2208b4326962cf202cc0070032291c00381611821006600380fc80273044003c00904d6001402c84cf0026138c07880190a76001c3968cc8800f001c665401980264e0400c80f10e5a33ea009d381000a007402c84cf00e6149c29d801308de122c3f8810d04de14fa009c01d0012004c26b89f30892162c81f899304c6042a009c01d010a00244e989d100da05dc0098097137a098c4c54085800e4fa2039d381019501b626c80b680b30024133853d0fe21cec9b3915b1f66001400e800726e2016441289c30a9a2712021c50701d6397201bc26b0011004e3a789d28013010c1398007010a01b401b80090026456c39d87f111aa14f429f84cf00e62f92021c0850012004c9c78042810b00dc0464043978200de0218273008600dc0048013271e021c042800700da02b429e84e3193e180c6444087810a23549c78c9c810b38443f84043800e00dc036810f0012004c021808522b61ce439d8fab0fe2467c29e8d0109c6180c664408581a20022021c0070c6e00dc0aa810f0012004c147811122b603c439d8e0d0fe218742d34037806e09cc087801d008600144ab884d10a61cec7d98795031e063436f86e10a7e14f404880e70ce217ac22086a28087007401b810f0012004c139812112ad00de0048013000e028c00e80430a7a133c01b8059010a278c4c7846f242223944d940858012004c0038271016900de0048013014600740424019800e33f2004c009003a03945238009010e00dc002801908ba456c39d87430fe2211c29e855d1ec1006601b80190012001c08086ed1c222132043c037001200740728f5b148d00de0048036803302cc004c0050012030c046882b003203c41538be709c6180c5e74019811a030c40e8be4801300740728005021e00244158019010e30dc3018c1d09c60a9c815853d27ee490c8fd80e90fde1fc4121813e810f043c004801902c200148ad80f10e7242d41538faf1f56046426784e303321bb429d8c570486021c6444019803a039409782730125002600e80e5000a26ac9c089e10a4e002405689e31c4e1e641b7827313810026002801d13564e044f08527000e1b9c4f3884d072600644628fb3088211c4002801d10de27cc1f78393099e1124004410f803a0394057c005000e043c3d2813322b603c439d8743054e1fc442384e30a7e332c0578cfc8267001c61e409382c2327404988d4825f04bc0998c350c0a30ea099d15b01e20a9c39c84df1f561a3a097c9571356048648289e0821f007400389e881f30d1c73e40878656021a059c0071515021e1a9844e8033467c30e85e9109a427c1c3812510d2062a003c007010e02cc07c80188167021c523810f003202b400e80871356330461b9047180d00660598007800e006400040b3810e30ec08780870ca20994059410f810e001c60840b3810e00740728013148e02cc043801d01ca058407ec01d135502ce0438007003a0394608408781664e3c059808701fa001c3b78c9e81fb02cc8ad87391f5e021c059800714c2327c8229047189502ce07e801d021e02cc13889e3208e11444d9862727020b9415d8990821f007407e9381127214f429f84cf04de0436002801d13c214ec4e640fd800e028a042cd6713c1015622b8084800f099c003815501ca015400986bf186e09cc4158e43149a1fc47d98fcd04da286202ac6bf000e456c3a1884700aa09cc6808fcd0d7e09b45c34055810e001a004c5b513a1001e13681210012001c0098055016e03f435f899281fb02dc7e6820f107637044f1920b136501560048273016e1afc4f940078012001c4d58273001203f409086bf13c60154107810f021a0a4c19589e70bee089479e410f82421afc491901f0d16043a090c009133d043e00480fd13c6071408687470672083c9b88c151311043609089b281fb00244b340f9a496004a075c28f036e43cc1a680ea81ef0c3440840eba30a0632070c4cf0475019e806913700ce067206fc1b722364dd411640db86f648f206cc12d0e4d034605b8087002502de00e80b7002626ac1328006816f016412c80b70496032e00e89e0816f0014293805906ca14d405684a1003a0434973805980b202dc13380a2816f0164056801d016e27044cf86e7109a3ecc7e6826d131d02de056801d13cd016600e80590e9e27a202cc24b015a001400e89ed127214f402c84cf0a76274a05ac9e926fe255c4cf40ad815a02cc05a80b7015a02cc05a80eb105609cc52040b789b214f43f78faf01d6491c412831d140102d6059826b002502ce04380ad84e6007400089ab04d609c402a801d0002001407e80ad1382083c1b78797255e1e2c14a8e64815b00748378970814700744e0408d803a267a02ac01d131d010e3f887fb0f4224ec4e04005803a00140e1403792ce0076004826d003300241328037003a00640048271008614f464e81bd270203e416b40438fde) (ReplayFast.packedGroup 6 0x34a457b8aa723962bca044d14f0c7a18dc15880b10032171c3ab8e5104da02bc044821916f1022630e863d0c1e02247878f9e811317e404440af99fa33945c682c11879022604e80c51bb100663ab914f17ca02bc728863d04da183c8a7829f0032070c158819305a61b9416886371f3e32fc0448b2f0b8202740638dda85a702bc1368e51229e0b4c2e382d705b21dbc59991cb17450b6659c91cb17510b5e5f1876f17bd0b4e8a78e51015e09b414f8019038617345f6857717410b46169846909aa21e4057914f176224343a98ba0815f1d5c05742c78a5e184a057c0af05a5087e22d87f8815f02bc00c914f133e087c55b40afa29e2f0200cc0af229e2fb415f82d122d2453c5d8914f058e00645e082d717ce13d431088d117410b5e8a7916927623e0200cd26117ce00642e38ba085a7453c5f240af815e453c7758bce85a3064c04440af815e064c7288088815f02bc163d14f0a5e45345f240af882e0f1431e90af0256437c05c86b70e1a01ac8a7847b071a17d4285904d250e15842f083a31e9602bc7ab42bf8a16024a15ec33307090aee1b782af864e0a0c3cb82af0f3107c69748f2303e10ae61338008845f1d9c11742aba272470489f90c303d50aa62bb800c854f0a5c80d90928547157c2b442a1853e2cdc2ff8be0853f17dc2fa8b2c853338ac72981591e7d0a5615f85f70bfe33d2148c5f50bee2882146cf5f14fd058e7408d4502c6382a144c27901e24e0a143c2c901224d32140c065066d032e2bf80ca84df03e40ec81de830b0614937819483cf079c18880fc84bb0ffc01f83a884ab046c471400180024dea128c00119ad09360008bfc84970004384424780022dfa121c001136d016e000805a847700044a84233800222d2115c0011669089e0008a3a844b00044d2421d8002338210dc00109cd08460008944841b000468541f580022eda0f3c00118cd077e0008c50839b000464241cb80022a3a0e2c00113d506f60008c78836b000465441b180022fc20d7c0011a2506a60008cfe833b000465741998002345a0cac00114f9062e0008a64830b000454d41838002271a0bfc001192d05de00089f082c300044fc414580022d5209fc001145104f60008b64826700045c8412f8002260a094c001163904960008abe8247000455841218002284208fc00115bd043e0008aec821b0004591410b80022c6207ec001160d03ee000893081f300045e340ef80022792075c001196903a60008a9c81cb000467940e180022e72068c00119b1032e0008cbc818700045b940b79c32388c1e58e1c816b352446d8eac81674b040c840af87ae35fa056c697062a38ea051c06500090266000836d0f2e06b40ed8bf700023a841b681250f2e1e644318faf1806066204bc0011a090036000800c80cb0004014800c805f000458840298a1600a444b8dd10a4a148c2a7802f03f2019461488d118c101966158ce714f21214631402f805e142c014854f112e148c6e881f90a16153c2308065012e2a145238a6d0bea03ec12a4097949204f42fa918e80cb01944248ead186e134c60e406599ee30d42428c6c805f00a444b85231ba247846398cfb11a230ea014c04300524fc428591e11a32311c0178a9f00ca453c0498c8717fe33d413c820f013a17fc897402fa3c2311c1118307164a00bc22d81b92772121472b832d190d00a602193f1005102265ed914f14ed00a628591e1005231040448a9700ca024c64082d919d902268f08c410446227c1d79381163e32046768d0d03720c5c196939b1cad00a604491e10052453c54440298112142c8f080990052024c54440298a1647840148a3d17c201944a08bb88053088c8f0820f0052133404b40998a16478452680650126302c4a08c3081130264120890f075e3ebc7d5819703321bac376869309521edc04481288133088c8f082748087010c6818099170e47844458265197e4e145d14099a3c23402021c50b23c2026461e8043014628b4032809316b20afc10840a3987a142c242938116b22e54196804706de3c1c3cc40438086026461e80a30a16024c67285f50159028e1328c3d0a16028c05588930bd602b637088470f42468458a40a381462f8c2fa8ac3231d028e545893f03b5026602180990146142c032914f1f02213442a8fb30f4249bc8d082df0a16024c0328ad6814702642858093229e2e849d98c288133142c04c80a3144602ac44985eb148e048c37040a38a16026498080a316822aac18b80f9065a2d42051c88b0a1602ac44985eb014609940568317231d028e1328ba08133028c51180af11162aac18b809916f102be8f08cd51f91028e0518a47024649bc53b40a38146099444580ad062e026408f40ad91162ae2051c9331851010e28591d100850256589883319f5010e8f08043012a342204bc50b00ca4784634865716110256285806523c231cc32b8b1280874784684809523c2025c53f9381008633a204bc09523c22a249bf86eb26fa0db48c793df1d421e5c20e8a088087496494e836f0dbe4dac0c687970ce20a6414f82ed008502568f08a4d18622d1c04a8265174d02568f088d302aa025456840938a4a23aa046c67b01c1006607d8469234620ec42287b70e2a00648a840878b962b9a042c001198d01ce98586de80db37342fb85f516f501860008cf880b3)))) (q (q (q (ReplayFast.packedGroup 6 0xa40e1845b0a4a02ac0ba80a5086d06ae4f08833135505d601481ab02e9071e06483fd033d06ae72881c282eb00a40e1826502ea116c05581790a9d05ee12f883f01ad05e627f850920b61e0c1d441758052070c22d85250156182484e4165867a4b2a0afc595214d031e063883d08fe244a0adc11105363cda0abce351a8a055c70541539c66055c70441359c92391c1e38e408263349c69583dd1a5904ae098812b140a2ba412a8aea82570c4c095413195b62b7412a8a02825704ac55b8a0c82570db443a87991eca2c7a08fc31d062a293c62684f304aa313a089ce2f1ba61cd204ac7f3023229ea043c6d3005a1b62020cd6b11e900ae0af802b02ae0594718402b9a82056c6984029810e00a41c4802a805309b400680870052047c002402b805609c41368ca3008200a4043811e808309c4020802b012a30ea015c087005200ac0068113023f0ccc62c8188822700ac1368004821314ac083c4c50a2e455a07fc7592232005c005818703020ccc089405fa17a449a015c02b1266017a01ccce50c3a2f6a015c05f04ca00a40208087002a00e407f8cdd160220cc9e38c290ce20ccc015405f84da2b9c13280290082021c00a803901fe09b42e58c9304ca00a40208087002a00e407f826d193a0e342fa88491822011402f8e8d221e3a3a07fc015010e0104014826504da00e407dcc89126632e201cc45b01560ec401c80d70de64652043c50b010d032e22d80ab1ca2035c3798092818f20f406383df078e3622063cd7d07a63d22043c4fb0a1a021a057cf9f1f3a19147c64087801a0d3c138826504da088c04b8015005e0014043822701320c441b781f51b8a1e62043c01d01f6076a020c5070081010e0838215179501060208109001a148c138826504da088c44b80af0882118406380431912329408380870c99010e11180410212003429188970085031e29188971946010e8a58042815f0104084854f0019010602080c701a6153c05740c7808200a413280c7058e11840c4818120ce035c19690c8818f0104057c7850019010606580af018e03fc22d804081ff09c413680cb015e003c00580c7005206240c080ff065a452c0a940ff802a06ac65140cb8a46031a057c0af018f003401490fc815f152c28d8499092e16748e883a6814b146480440938a4a36ec8cc851d232d022e28c884a8073149493f90e88053140406780d500fe09c401c80970116112c86580cb00523a92045c07f04e2025c042803901aa00a474f85cb005d00e6006834f0192035403f807b00f2029407f828506660b0c37a885c806b1a1c3fb401f877645742df894c8037003400a801b04a20994133800501de0164017831d0a8d006e00d82b9003e001c8e6802e803f09b402c401b803618f496a401b9d720994726801b0982147428a863d1fca00540448feb003e01748a48081007e00e421e8467005221aa00fce4d0036130431e80150112452444e90d1003e078c220825705362084091401fa1a2254c287803506120c9c12b829b021e04a408693a7023d005631e8015003e022c04980ed015e18dc10b8e4d026205ec8a4911d0e6a00ba057c0930cca022c00a80af0182094475c40af8116005404980ed240a3ae4057826504a102be0578005006e06a432b802e815f073408680e101d60c442a34093802a0032045c015001a007c85781750a6a0d94964817904b218f42bb8507209a15c425c90df017212b412c85351d7e09d49f2834f038e23b411f842b251d007e00a801f01160d94049408ba15e04ac86f80b90d6e022c0c480a386660032045d0df017212b438681050145007e31e8089002a022c1c18135240a1c641288637017a02e423b8f950d6e007c6d4841507c63d8a045c01501160d5c049d1d90019022e00a80a301120ccc045809301aa06247e2818701ba041409891370aea12bc316805f100e20d40f24093802a18f40448093042e20c412886371f1a3e541e78f7a811718f400a83330112119c014808b1f05024e0f19137030d022e04480150c7a00a4233808b1f0e0f84725928f1ea5022e04480150c7a00a4233914908963e347c5825104ca091a014c44504390056285863d011201ac0578019018e453c31b8093002a06ac10c900d053e153c06a802906664a3c010901b011607ec15e82c10c3a32fc2698cfc85833d341eb8d80857f187463a42bd9dea3d641228df283f70af40fd83cd1b3a357c1228d2083f7361c79281fb1df90af61f183c91b1a356c1228d1e853f005405c80c9057a00a210cd2050e32033428b9070835706ac7258028818f24bc28590df017242bc09586b7229e1bf41b2852f229a1bdc943854f0ac20e8c1fd8020815f0afc057850b03f2153a057c089015e01ac00c863d042a324c22285f50c8e3d9440f4089810a01ac6448219018e02140448293843e070a10cc085018e374462b80850032031c1898914818f031c665808511160062063c08500d63222044c089010902be04485cb011700642858093162a2c0430e84451f6d02260358c8915ea142c049916918ae32e42fa8b9e80d701ac15880cd0b8101ae15880bd02a2453c297863d011240e4716826d250e394414985bd03e6158477585c7229a343c0e785db074601ac28583350db101ae2e3808b25ce01ac31e81c30222053c04081f906ea352c0b185af19aa) (ReplayFast.packedGroup 6 0xfac70d405f87ca0f7c711405582220534182805f00a902c62108dfc80bf017c05881590dd102c605880b6817314742a540b58b2a4292058c0b11c3e0f1c70d40b187a202c202fc05f1c9238fc1e58e4481630f7470b40af964232e44998cc881573324053d3f116d9027e2db818c8133464c55b9347169a463c33185dd0d2a23ca04ac1bb0cee17f40e940838bd200aa031d18f274e17fc0704027a15e018c86f401fa1be02e40a084ac80333ecc7f786e3259a08b2008c011003e00640138d8680eb0e9c1d2859d0fed017e09a83dd07a238f202dc0950fe6319202ac14d0b6e435c6fc404b9876284c0dc8a2a808b01142fb85f51551011667185ff1565010e09183af01f901060788c3a807f02bc31f86410c863e6a00ac5f712421b82003c63d000e005400dc00304e9005601993f10bee088c00380c1075e3f34240817f108a024438a801b036a49540c18c830029006e12c863d00aa006a003c0070067000c02c4007800e00cc01b4007807e002400390df01624e7c3b4847d005d001e004820f0c7a00040039249273d00fe4a9825903524e84003403385723f3441d8fab233e4b9c003402b8c3a467c84f8fad10fe2132014c5e313cd009e00f83d11b31007e008801907ce0f3c6c4401987d60fa415940119b0a364c1f683d71ed1000e13882650006004400092d480230044001800d04ca437c1b280b9017a010401790df017a42bc02b82a705e60de414d401180060034014827104ca09b41118011000a00bc00e809701de0c749578ab70132039c2e480608023070c0028011063a00ba008c3690f323ecc04b926f0439000e001861500224134008852f0066000c055827104ca09b4021831d229a009c00c861d156e33f2008c26504e202ac0018033003e04041368043063a00ac01f854f08b60042015c4cf0a1213cc6138cbf00e2046c23a9246802300442a780d501a6118461380711a3634ec6a0842507c235142258d42803f00cc0018615015600a4138826504da14b44a3815d229a25347758dab029a007c022804b0a9e0354016802b0e6a0adc14d404b8a8a047c36086c500950116863918701aa1b0436287348067000c13880330c2a413458980190c3a2c52019c003015609c4132826d0066148c27f9187008900ce136826504e2000c0558033008b2b9c08080450a4a116c8d58203197d01165898933002100ce0018615015609c4136852d128e05746dd812b1601009e1b487990e763bb2008c03919c5000e022803f04e2099400184410022009c0198eb1210e00ec4a6403384e2099485e80331d65013e85e80339dd6449a013c3c5004e3a4402f8e8c804f0f141ef83c7004e42f401991271a8500ce2d890cd1d2d009e7588d47087e3a6a008c0450006004475c83dd004e2bd422083dd004e00cc1328271217a1fe48028cb9116e107c11b8d45040a3982019c26504e242f401f80cf016a1fe465c40278882421a008c003088200fc7489087007e09c4132826d002200cc69d802715c62bf43228fc88067099413890bd0882033c41f80b51cd232e487f921d00b63a1a008c3eb07a234ec8668e8680070114296803f04e209940018e911d1242f406a846107f634ec746802715ea0fb444e8e8b210212dc2a2920f0021009e102820703fe396473b80cb1cd1000e01f80a7004e421c1328271217a000c8938e9e8007000c1f283cb1a7e433474a400384ca09c485e8223009e36dc0bd80331cd602d491a87a70f561c8c38f809f0006020c6f180c91a7e07fc03a40b5882e40142bf404f8446033c11b80c51a7e396c6f182050f21009e053845b08c2099413890bd0ae203541fd80290156034c066804f004e09b405a40cb846208d41759182816b118422d80fb1991009e1f2865907c242042df8d4107821794013404f87f6350c6dc8de5009e0f8c32c80b51d4d013e1fd8d43009e088c65c84251d5e08e49188d7705361c6a05ad081204e0fdc274863302a5029e022852d04e23a8c06a80d3019a116c2308d471b7a37a405383e51d6200b437840a7809e088c65c84251d6a08e4731871b03ee081473991f31d610116132827125a900fe022803f0a9d02867558e8302d2351a049c5170a9100fe28484ff007d012e6fb81131cfe39e41e890d6807f011402580cf007e024c1d2404b808a012c13284ff01960e948908782808b0284230845b20260354055802904ca13fc1d183a5008a40842af800b03de056a050c0d5015602d422d84612026034c06a804b015600a40508803074a0e9c291859d0a96452c28d814d09321254355834f08bd02860248595029234e417b914b074640848f5404b805214bc02580d3019a116c23082f1033e41fc809834502ca0d7408188032296053a025c0a10a5e3bec728804b01560994111854f210e071c27986cd07460e94217804512b615f42af800b03de0a6c0ba40a19ca2012c29780ab1df6066c2cc80a7014202e40b282f083373b141d583a30092142469c40a78a5e3bec02580ab04ca088c2be855f0b26167405384871142482c1568ffb03de012401f8d4b02eb16bc7008e131a5e38840e08e24814f1664025852f015600a40ba80a7009200fc0b28d39034213cc0a741758a5e3bec72890870749012e2978237046208d42d0804b21e6154483881c701ae02e405e84af1b2e066c239866c8157)) (q (ReplayFast.packedGroup 6 0x49e40d74011806e000c139824306d61e647d98011024604a492d93a70dc203f408685eb1d7e0402008c00304e609ac121801100c608ec0cc809902ed018e1b5879d0eba1e647d9873b274e018c070824d02c20394370845d0aba063c03880ba80d309ac139800d0006043c0ef81b5033a09bc35a82430306047403480eb002307e4008415382a6077c0da819d03161ad409381a282a7054c35a81598496068a0a9c1cb037a042c2a0820c81b700bc0028311006d0046053826b00ae4da491e87e701b6004403786c50c75052e079822e829309cc00240a382fa028c06a854e8173146405c4147817e1b2a012c3e3004905062e58024826b0f94012413187c20092095c4db0049047e269802482330f64012411787ae0092083c3d50049040e1e9802481f70f3401240f187920092065c3ed0049031e1f58024815b0474056404f8caa013a032c36700c9030e2c9825c80d701ac00340af8b263b22055cc3511ce301a053c0a7001a14c435f80a701560c2419380af23ca114430a8271000a00261b487970ed200dc004802f23a60162060c2470dc102de9f88058815702ac057d1ef0d7e006a055c0af08a247b405592b6816722ac7e640af814e1afc07392af000902ae25a8552814f13cc0ae86a522ae04247758fd11a65026e270802480fb000c03f807d0bb2075c2ad826b204618ec09181250e3a03f203ec0030a1a01fc3078247008601f404d81eb223e102203ec003001a010c123860f00fe369c79e82011dce000c286807d21f10206148828c80bb017497788010295005e0c48d390385003e0078017010102862228024813f03cc656405f82220104012805f0fd234a2046c0770595022686893e680e301c40124011881600440124085a29e001c13580968107161c949806f880e031c012402180420092026c38d004900ee7f7873b016500d6293873b1f66122c0c786e10a3e0782012c0a719120214012803b0156171c3ab809e804b009460e80cb0076456a012c0250aee332a012c0ab139a09cc026875318ae41143a487110232099c372802501560cc401a808301821b6c57b4035810a099c27985c101aa407461380a0804b00ec01280350109013601d80850156258c8ad818d24aa290c073803514dd00ee065808500761ce47d780ab009a491c05787391f5e013492383310b8e12840558a070ea62944060404d807601bc0448c210b8e0132044c08509e602dc1a58331011a315c35682830dae21f449b92830b76051c044901a816f021401d80ab015f290c3ab85b70222383a046c5c7016e1ce2037c03b0e723ebc0c9804d00de411462b406f810a13cc19586ad0dae1b4c2c8806f10fa24dc2dd8c7f011309a42ed406f8d5a021439c8faf032e045c43980c2809b02ac610834b0662458457c90d7018100ee39c8faf00760134065924719890136042803b015601340e189d112c6149429787570a9602344e7404d810a00ec139873d0f9601343ab80af01121064667404d84e61d0c42387391f5629cc0268ccb233e3f345198263143d0136042873d0f9600ec53884191a3a29ba01dc04d18ae02142958273051e1d0c423873d0ee61cdc05584f301f6070c078830f05120a940db86710206047c1ab815105621d5c8ab811702220ee40b58e03059a01bc98c8107094600ec14d411f94e649bc53541038e723ebc82240b79f5e02da07dcd73010901360428273051e13cc19586ad0dae1b4c2c8914b009903466b686d6819702ac4e640c38a560cac27986ad23fa34cc07d40b7a08a29b2055c0ab0a1646b419a80b70da61b6432e803a816f000c06580c3015602dc8d68335225216442ed85bb01aa0a5c57a40cb84ce0cd4055850b0dae46b406a8003030e075457a81f30535030e8f080aa816f02ac28591ad066a47643a98355016e197457a86d723b6030a05bc0ab0a1646b419a84010ea6315c8ec835523be171c34080b71996020c34b8ebd25a2309c75c408391f6334c538808317a502de1a591d906861bd43a98c5706aa02ac28591ad066a128429591570a2e149422a928f016e041c26486d70272403a05bc28f02aa1aec06180b71cfa39fc73b8e67043616043ef85ce816f029c05b83210f121e1c3ef8809043639b42d48e8a8187035439a40b79d4e39bc10d82d50fb638cc82a8817034e3a5a055c0ab04e60ae400680970bd215dc06840af8112334a055c26d0185029e05380cb1996021468e8085020602ac08f81030156333c0428dd118ae02dc05740ab810a374462b846523c204ac4e680ab06262adc1b48bd1199a1e5c43a87690eee3c84537412b8a5a13cc04986a51b3e1322057c9d30a1602ba08fccd309e602ba055c0850206229c08f82230155047e0818085114e029c1328b74814f000c05341039996032e065800316d9032e9f880cb010a3b5c66440cb999202148be808509fe332408180cb023e04ac0e1845912c504ae04284ff099e11940958a0715ee11645798ea508da4952095c08508ca0c749a38e850c2a1b3432f85eb1f91047e4e88af9199a044e18e8ab68197047c065811315f1047e08189cc8227021427f80cb04aa2bda081c08523c23322080c45d08720e7c1b9409986264e3c04c40fb8da619a436b40cb863a0db4660887518ae4e3c1578c2081831d4c62b814d26a502de08e83131291017e098805f1c32) (ReplayFast.packedGroup 6 0x1ca017d155162900ae34b8b8c80470eec037401d800209cc13380030056007429580a70b8236ec069860f054240747cf8039165e02746ed401d84ce2f9c0008eeb04e6099c0018023235a0cd428580d508b610040c486710039008e133899f00023bac133812b004600bc55c80010066099c0018be5174213fc0dc80471dbd00ce1338003165d00be133890d1741008e015806b00023bac133800306961d4c1988577004605341bb8343005219c4343802f1576050451b811b1c9d00be2bb875304ce000c0178b3926762c9a014c0290da100be01585f70dc621043e5931a805700041398267000610a45608b3722e617048d684ff17f2269c5f9802f187615dc015402f83720c6c07a867b0f9a1062015cbff134e2fe4560834b0ea60cc42e3814d17720ddc05683430d7a00a60d288b88047099c13980010696000c775833106ee48a41a1828b011219c4363854f160a035400b801d81ce2f6c5b88b2e8023000400180110c3a00741a5833122e60ddc363835e803f0cc48b986c7281100760018273002218745c58b130002099c027913f187606e4214903922e646b4366802906363b3a008c00104ce013c81c827300062c546848b8d0022083c89f8c3d0372007415f8eeb065648a400681fd1d99007616781d9228e3952008c00104ce013c81c861d162a1d4c63a914703b2000c000863d1dd648a478c800d8bee2e32003d0d121b608f43ba4005813601c40b84001801a001400383250002004423d8003003a09ac03b8097048e0304021807d10860504389864f0142087200ec00d000a001c07680330046000400e85ff0ef2065415d80e4803b3f2401140078002070c0198023000e46c407e4007863a0072002c033000e0004002801d2362079a00ed25b0439001e0008003057209cc04b8007003a025c0c28195027e0fd4421401d800601640088003000209cc123802f0572083c04b86e110861d947e792b1006220ec3c58769035a02548d986170c3600dc004c47d04fa09fc48040018002025c13980050022000404b827304d6117400e801f06de1e6439d802b1f9217ac01d8009087202449ef4009800600441b787990e7600ac01d93c70ce23f242f5826b08f6003486880610192033c0618009064e32ca004c0091e76377c1228e551b6208a402c40618b663a1419391472306197a01dc31d01dd007e09280f90226089200ec0030002025c139845d04d6003400e80f904564abc7e4836f01ce1e64199873b0c0e007a00ec01d01ce4abc011c0010292025a00ec001012e09cc0028003001a000404b845d003a083c0118037064a007a011c01d0002025c1398011001a00ec000809704e6043c00682cf00061174135833300464344030806305de1cd2031c65b03ba10e2030d023228e018a011c00304d60034199802308ba004423d8b0b05921a040d980610c7238e48118063a51601ba030c00b00f63b72011c07f03ae008c2ec90d12386352a01dc2cf041e117423d833315ca00ec3cc80db06d500ee7f78fb30dbe19c4164803b0122037a00fcfc906de4f1c2f587990ce20a1c01d401d801a000c000809704e609ac00f801d0289007e09e877901da038415d813e803b00340018001012e09cc09e8123066609ac167831103b24ea47794001800217dc0194001803e007400186e110763eac000813d233e0aa4070402ba4aa04ba000c01d003e001400686e110763eac120863d0aee00ac00091b28057467c086401f803a001c00193f10466168c09f401d800602dc15c8004802300340018011014e007c1a58331057209cc04b80990d0e1ad4276801d05061ab414584ba803b0ae4139826725be00740868161039a0934979401d812e001c00e802f01de1d2c01b401f80220034001801f00c200ac04288ad0036090c002836b0f32018c02c83af0439018e7d986e10bd614cc23784ed0d0e038c0b6940f08ba12bc21692db022900ae23784ed014e000c01580eb01c20dbc1d787990df20392015c46f09da000c015818b027e0dbc1d787990df20652015c02b0f2e0dbc002402b88de13b492f851504b6001200fc0a7011a1ad42aa81b5026606f40e5889f035d00460158011012e003400180630d6a007c0da406380c6004404b800702b100ae006857705720034198834b00c6004404b80070006026434386b5005606dc162827700d202cc070406984960ad409091cd027d018e0088097000e0034001806304ce0ae43bc8069013304cc2f481ae80d30d2c14183270d0e1ad443682c5112206dc353802b8ea208cc070802b027d018e0068283064e004404b80070006006c1ad8063027a062c7e6883b2276084c0754063812e007c35a8062803f4fc40994011801a0a3c001827304d600441678779003e03b40028069026608440d8810b041a06bc0e2831d231e464c4c2875f119616142f886930cc61ea2034c35d01da018e1b7879b0e6e1e743ae87990e761a1c1938fc9031a063c2f580e701220b240db90d109364d5c26785030386010c038831d04124c7c0b7401f800a1de403186b5003e0dba031c77906de1e5c7d78063033203a4923816080c70abc00e401f835e0abc0e54011800609cc006815300d2004435a801f037a042c1068657035d00461358003001a09cc0a9806904860dac3cb87690022071409981b1037a042c10688bf23a6))) (q (q (ReplayFast.packedGroup 6 0x183c00380d506660a04009802327de0092017cda11f22045c7ba402b8a9e0002014c3890001009e2858000804b352474980fb1d39008e0118d9b1afe04c46d0402380463d5c0658f5c804704d40128f90801b1c04006401fa55e004a006c00d1b16366c0788d7e801b00347ab81171e95003601280fb1ee1002600081c30012003400ec46109e1003600091ad0002001c8f0801b0a1603540c38017027200740f882531fe60034127856b0abe22542dd86d503a21a2200ec0010a1603548f09157010e007435d80d5000600048f0860f0a161cd40228d451d5e032c75440098386000400480d3235900260e180090a020002004c00103860014285818700a6001c8f0801b002e037405f80d708c20004285801723c2021c2498022800b00ac000852f000e000c014846523c2422477d81c30012001400f809d16bd007e0008029211200ac8f081c30a5e001c00184651df600246498005803e0c740028b85013a337200fcb01013a2ab4026801e80132264013802b0011009e000802908ca14bc76b9089005647840e180271df60214003800300620d741788067019203140174031806200cc5a58aa316a600de18e8004806722645b4803716c500c62ff80331dca00c401b809f1796083c1174031978a00c46534037993a03cc36d9355032100ce44c8c4a8063083c0a5402f9b6a36dc0818d1a805739440004029810a00a2013c0010dfa42bc02b81f9004e46d470a93690a460be49c5806e8053001c00d4013800e000c0098b670bee17fc67140239d263ab40128d48803f3a4c75290211a6a3acc0638d48803b145428b80d0802b27a414980ee8023116c7f4400f92fa06ac4e0400d85f60142004cc93000f09cc000826700063bac004842922e6170405284ff001e3944003800d019e02a400890db0752157c2c980150656456200ac1ed05362c4a007c001001210a48d681c304e6338c00185c1171645cc27f8eeb002a033c064800f00ba34d4158932f003a0d2c1989311007900768618c3b00823994058804b037235ea00ac001001210a48d681c322e613fc2e08eeb04e6000c00a912127c64034041806f003e017a00ac001001210a48d681c304e6000c307917309fe1704775826701ae005486883a3074a4084217855f0b3a002c37981ef02a2171c0a78c3b00820cac14e8d4b00890056000826704e63bac004842922e61704001860f01ae008c6e791ad038613fc00e806f002a171c05e805e802b183c04080148047338c27f81930de60e942bf4015809e40e421a8eb4801301ac0008eeb04e6099c001800908b6087c6dd85c10a9e029431b84ff001a033c05480111ce20ea42c9803e80230a8c914919500450036292845b0eea10ec2cc817880130004775801d04e6099c00180090022187431b8015088200340a0864c802b09cc00482670c6e000c30780010a9e0054366803e802b01ac00085c1235a000c1398eeb001200442a7801d0c1e099c31b802900561b0400a814d09fe070c30e81110531005627f91ad06a6458400a833f016a0c02015c00304e6183c00482670c6e00fa014c34b06620ddc1a1803f0d8e0a2a00ac1c30c1e044400a832b0d9a05340ab80450bea050402d86911bfd00563078163008a3354038831b1ae90026000903904ce3744296835926c615dc68e80a71c5a00240358eeb04e6000c02790bd039e0e8c00a80d5235a153c0e186c500a90056307801500330a6c022401589fa2b62008c2730006183c0008eeb04ce0a540088637002a3e240698dd9171a0274672401581423392008c01d001200047758267000631d40088b8d162a1d4c1958141187a0aac0dc8ee080130004775801d04e6099c00182cf001214ac27980a72296170496f8dbb01aa183c31b8015052a00640088039162a33f427e804d03b2434477b40199e2e076458a40158c3a00340a081d91e263c346b29021004a3be2006c61d0c1e01147cf4009801201ac0018a23001201ac505800100d600242fb82cf1dd600740ec800d0142005453b821f151500360008eeb028200340008eeb04e6099c001860f054648a422d81ed1e0500360a0806b003a09cc1338001001a035400c91cd151500662968e2d06b24d8c0168f10801b3e148a38f048013002416780011dd60074139826700062e1c48c8b0f0bee076400a8d03043e14b481c835926c6183c0278f10801300740008003024e002400681d9006600a42fb8001000600a4167801d003246b42a784ff19fa27842bb84a70155006600080030052007422d801880532e1468e8b8c8033083c00c8ded19b900661078d1d1bda3392006cb0d155613fc68e85f70a9e2c54220864a8013049c0008eeb003a09cc1338003023e00246fa8dbb0c2a11a431b8e2d0aee1a2c25887d10faa1f647d9876d0f0200348e980f71681003602286dd1591002600e8003000240e40048b15002a2aaa004c127000240e4015801d03b200cc01b801d0c36185c167802f041e000c0068c3d127e004404a834b06620ddc1a18029003219c43b586e3266e074c41d803100121e2a01bc01d000240e4093802b006600bc107800304921dac0068c3d06960cc49888018806718740df402f80062e32015c46900023bac08f801d000609e4017814103b20c34170877d0efe1d743e9820b096206e4015402f803a000c0178ab50cf6) (ReplayFast.packedGroup 5 0xc74003800b000a00241b487990e76495467b4007800a001c64f800b801600048be800b000214ac00690e90002153c001860f001200042308ead013601b475b400da2960002005c4f300010016004800b001e21d4002800d156e2a0a007c00b00120c64189831d253a4954101800500022a0c50084ff00320632005c00900160054006c00123520024006800f0026006c000801709fe000c008800f0c1e0024006811b094200140aa8e350b2a48cc82781628037000400b85090006003c3078009001a046c2508155000a006c0af8e34802f006c00b8003001e183c75480110006003c3078009001a046c25080051c6a48cc8998e8102ce382a00bc029002d006e007800d0012004e1018012802f1284004800d02360044007812b0006183c0028e31246634e4073801f1d51003e007800d0012080c004800d002b001c12a8c9c8023000c004800d0022491c43a8747063a0c647d98c3b1f9a2a82008c00d0012046c0038003248e1d1c7d98f3318763f3459d400f80220002006c009000a0004006800b002e005407380f31506148c927800f0612001400183710f321cec000818f231e02442f5808108b6050a00cc005001e0c9c50140158032001400180148033002418e875e802f00240018005000213fc2848a8301e600dc00aca1304f627f2007c009000a000c07380f315061a1c86e400d801200140038a61271e291a004c0010012142c0068015130a002400084ff09e600543728017000e240c15d800e802f00144b3400d800e2702004c00123a20022005c005000e2982004c0070002070c0048019001a0074015846101aa1194066801b0276019400580130042400400b40218042200c0124017a2ba420489b88048017002c806802100920cb400b401d8002153c000800708c2035423280cd005a006c1ad8dd1065a452486a826103d2176c2c880868033002400081c30032142c03c80d5019e032400080030126022c00e86b71502036200ec3250506023c3658345068200f40b992fe8033070c0048325001a061c00b8137025a0414540802b000e00040698465003602e40a3400d804e070a004c0010386142c000800d003a0034004800103864784051914b003200b407f8108803300048a591e10666028c001860f0032008c009804519aa20cc03640198146000c30790d10e020e941d181810016157c1109007003200960178025020e04646cd40259b16032c7b8400d8012070c014800100560094416800308ca183c06a8005000e0ccc1408013006200e40068493006500e60c0805300e900ce68e86cf0fee069476440318d9202bc3fb9020804b000c000802b08ca)) (q (ReplayFast.packedGroup 1 0x13fc002800b0006001c1b787991f66003c00080090392004422d803480234fc4671400f8006002c0028b86801b46a4004c00700160014004839b162e) (ReplayFast.packedGroup 0 0x400680090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28657 : (runProg 6 (evenMask 217) (s28657,get4 s28657 0) p28657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h31 h39 h46 h47 h62 h64 h72 h80 h84 h88 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s28657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,(R Z5195 u84 84),Z1003,Z1003⟩,⟨Z1863,Z5587,Z1863,Z1863⟩,⟨Z2757,(R (R Z7188 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z191 u84 84),Z4197,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1278,Z5284,Z1278,Z1278⟩,⟨Z2151,Z5694,Z2151,Z2151⟩,⟨(R u124 Z2976 124),(R (R Z7439 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,Z4575,Z489,Z489⟩,⟨Z1409,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1409,Z1409⟩,⟨Z2281,(R (R Z5824 u39 39) u103 103),Z2281,Z2281⟩,⟨Z3320,(R (R Z7604 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R Z613 u80 80),(R Z4946 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5477,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6844,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z7798,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,Z5213,Z1091,Z1091⟩,⟨Z1937,Z5611,Z1937,Z1937⟩,⟨Z2805,(R (R Z7264 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1327,(R Z5314 u84 84),Z1327,Z1327⟩,⟨Z2189,(R (R Z5727 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u124 Z3029 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z525,Z4607,Z525,Z525⟩,⟨(R Z1439 u60 60),(R Z5408 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6741,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3372,Z7694,Z3372,Z3372⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4972,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1756,(R (R Z5513 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R (R Z7847 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨Z2030,Z5639,Z2030,Z2030⟩,⟨Z2843,Z7356,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z334 72),Z4393,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1353,(R Z5336 u84 84),Z1353,Z1353⟩,⟨Z2233,Z5760,Z2233,Z2233⟩,⟨(R u124 Z3086 124),Z7494,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z555,(R (R Z4647 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6786 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3456,(R (R Z7731 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z906,(R (R Z5004 u39 39) u103 103),Z906,Z906⟩,⟨Z1815,(R (R Z5534 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6954,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z5260 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u72 Z2074 72),(R (R Z5672 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2893,(R (R Z7406 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),Z4498,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u31 31),(R Z5359 u84 84),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2257,(R (R Z5791 u39 39) u103 103),Z2257,Z2257⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7552,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z575,Z4925,Z575,Z575⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,(R (R Z7762 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z955,(R (R Z5029 u39 39) u103 103),Z955,Z955⟩,⟨Z1832,Z5555,Z1832,Z1832⟩,⟨(R u113 Z2708 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1010 u24 24),(R Z5199 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1868,Z5593,Z1868,Z1868⟩,⟨Z2779,(R (R Z7196 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z207 1),Z4215,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2158 u46 46),(R (R Z5709 u39 39) u103 103),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2997 u126 126),(R (R Z7445 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,(R (R Z4590 u39 39) u103 103),Z501,Z501⟩,⟨Z1413,(R Z5386 u84 84),Z1413,Z1413⟩,⟨(R u124 Z2285 124),(R (R Z5834 u39 39) u103 103),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩,⟨⟨(R Z617 u80 80),Z4954,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5483 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3586,Z7808,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5217,Z1114,Z1114⟩,⟨(R Z1950 u46 46),(R (R Z5617 u39 39) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2818,Z7284,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z286 72),Z4325,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1335,(R Z5318 u84 84),Z1335,Z1335⟩,⟨Z2205,Z5733,Z2205,Z2205⟩,⟨(R u124 Z3033 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z536,(R (R Z4622 u39 39) u103 103),Z536,Z536⟩,⟨Z1445,Z5420,Z1445,Z1445⟩,⟨(R (R Z2381 u78 78) u126 126),Z6755,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3412,Z7702,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5520,Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5240,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2047,Z5654,Z2047,Z2047⟩,⟨(R (R Z2862 u24 24) u64 64),Z7371,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4437 u39 39) u103 103),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1357,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1357,Z1357⟩,⟨Z2238,(R (R Z5764 u39 39) u103 103),Z2238,Z2238⟩,⟨(R u124 Z3093 124),Z7513,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z559,Z4658,Z559,Z559⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5442,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R Z2483 u80 80),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3463,Z7735,Z3463,Z3463⟩⟩,⟨⟨Z927,Z5008,Z927,Z927⟩,⟨Z1820,Z5538,Z1820,Z1820⟩,⟨Z2644,Z6989,Z2644,Z2644⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4091 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1236 88),Z5267,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u45 Z2084 45),Z5676,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4521 u39 39) u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1386 u31 31),(R Z5366 u84 84),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2269,Z5798,Z2269,Z2269⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z7563 u64 64) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4930,Z585,Z585⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z5463,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2511 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,Z7770,Z3536,Z3536⟩⟩,⟨⟨Z980,(R (R Z5035 u39 39) u103 103),Z980,Z980⟩,⟨Z1836,(R (R Z5561 u39 39) u103 103),Z1836,Z1836⟩,⟨(R Z2731 u125 125),(R (R Z7078 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1057 29),(R Z5203 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),(R (R Z5600 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2785 u126 126),Z7210,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z247,Z4227,Z247,Z247⟩,⟨Z1309,Z5294,Z1309,Z1309⟩,⟨Z2177,Z5716,Z2177,Z2177⟩,⟨Z3015,(R (R Z7449 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R Z508 u78 78),Z4595,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1418,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z5843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7618,Z3333,Z3333⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4959,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,Z7818,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),Z5224,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1967,Z5621,Z1967,Z1967⟩,⟨(R Z2834 u103 103),(R (R Z7300 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z300,Z4342,Z300,Z300⟩,⟨Z1343,(R Z5322 u84 84),Z1343,Z1343⟩,⟨(R Z2212 u47 47),Z5739,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3038,(R (R Z7475 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z543,(R (R Z4629 u39 39) u103 103),Z543,Z543⟩,⟨(R u124 Z1452 124),Z5424,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2420 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R (R Z7711 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4993,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5524 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1178 88),Z5248,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5658,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u88 Z2870 88),(R (R Z7391 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u72 Z392 72),Z4446,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1362,(R Z5348 u84 84),Z1362,Z1362⟩,⟨Z2243,Z5773,Z2243,Z2243⟩,⟨(R (R u124 Z3100 124) u128 128),Z7522,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z563,Z4673,Z563,Z563⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z5446 u39 39) u103 103),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6800,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3488,Z7742,Z3488,Z3488⟩⟩,⟨⟨(R Z932 u84 84),Z5015,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,Z5544,Z1824,Z1824⟩,⟨(R u124 Z2659 124),(R (R Z7008 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3718⟩⟩,⟨⟨⟨Z161,Z4098,Z161,Z161⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5271,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2115 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R (R Z7418 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4557 u39 39) u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1393,(R Z5372 u84 84),Z1393,Z1393⟩,⟨Z2273,Z5807,Z2273,Z2273⟩,⟨(R (R Z3258 u125 125) u128 128),Z7583,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4938 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5467,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2515 113),Z6834,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,Z7777,Z3559,Z3559⟩⟩,⟨⟨(R Z986 u84 84),Z5042,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1844,Z5567,Z1844,Z1844⟩,⟨(R u62 Z2743 62),(R (R Z7127 u64 64) u128 128),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z5209,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,Z5607,Z1925,Z1925⟩,⟨Z2792,Z7249,Z2792,Z2792⟩⟩,⟨⟨(R u14 Z265 14),(R Z4254 u84 84),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1317,Z5302,Z1317,Z1317⟩,⟨Z2185,Z5721,Z2185,Z2185⟩,⟨Z3019,(R (R Z7456 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z518,Z4599,Z518,Z518⟩,⟨Z1425,(R Z5398 u84 84),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z5859,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R (R Z7626 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),Z4967,(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,⟨Z1751,Z5498,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,Z7833,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),Z5229,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1973,(R (R Z5627 u39 39) u103 103),Z1973,Z1973⟩,⟨(R Z2838 u103 103),(R (R Z7319 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z328 72),Z4352,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1348,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1348,Z1348⟩,⟨Z2219,(R (R Z5753 u39 39) u103 103),Z2219,Z2219⟩,⟨Z3051,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z547,(R (R Z4634 u39 39) u103 103),Z547,Z547⟩,⟨(R u29 Z1477 29),Z5430,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6782 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3451,Z7718,Z3451,Z3451⟩⟩,⟨⟨Z894,Z4998,Z894,Z894⟩,⟨Z1811,Z5528,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1184 88),Z5254,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2070,Z5666,Z2070,Z2070⟩,⟨Z2878,(R (R Z7401 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z408 1),Z4475,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1370,Z1370⟩,⟨Z2249,Z5782,Z2249,Z2249⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7538 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z568,Z4694,Z568,Z568⟩,⟨(R u93 Z1583 93),Z5453,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2501 49),Z6807,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3496,Z7750,Z3496,Z3496⟩⟩,⟨⟨Z941,Z5022,Z941,Z941⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R u124 Z2671 124),Z7027,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3724⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4108,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 Z1255 29),Z5278,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5688,Z2133,Z2133⟩,⟨(R u62 Z2964 62),(R (R Z7435 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u14 Z477 14),Z4563,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1402,(R Z5376 u84 84),Z1402,Z1402⟩,⟨Z2277,(R (R Z5818 u39 39) u103 103),Z2277,Z2277⟩,⟨(R Z3263 u125 125),Z7593,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z600,(R Z4942 u84 84),Z600,Z600⟩,⟨Z1659,(R (R Z5473 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z6840,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R (R Z7790 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z993,Z5050,Z993,Z993⟩,⟨Z1854,Z5573,Z1854,Z1854⟩,⟨Z2750,(R (R Z7173 u16 16) u80 80),Z2750,Z2750⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,(R Z5196 u84 84),Z1004,Z1004⟩,⟨Z1865,Z5588,Z1865,Z1865⟩,⟨Z2763,(R (R Z7191 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),Z4203,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z5697,Z2152,Z2152⟩,⟨(R u124 Z2986 124),(R (R Z7440 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z495,Z4585,Z495,Z495⟩,⟨Z1410,(R Z5383 u84 84),Z1410,Z1410⟩,⟨(R u124 Z2282 124),(R (R Z5827 u39 39) u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩,⟨⟨(R Z614 u80 80),(R Z4947 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5480,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3581,(R (R Z7802 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5214 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1940,Z5612,Z1940,Z1940⟩,⟨(R Z2808 u39 39),Z7266,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4293 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1328 u30 30),(R Z5315 u84 84),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2198,(R (R Z5728 u39 39) u103 103),Z2198,Z2198⟩,⟨(R u124 Z3030 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z529,Z4608,Z529,Z529⟩,⟨Z1440,(R Z5411 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2356 109),Z6743,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,(R (R Z7696 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4973,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1759,Z5515,Z1759,Z1759⟩,⟨Z2575,(R (R Z6873 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3620,(R (R Z7850 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z5237,Z1164,Z1164⟩,⟨Z2041,Z5643,Z2041,Z2041⟩,⟨Z2846,(R (R Z7361 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z352 u103 103),Z4422,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,(R Z5339 u84 84),Z1354,Z1354⟩,⟨Z2235,(R (R Z5761 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z3087 124),Z7495,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z556,Z4651,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5436,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2466,(R (R Z6787 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3458,(R (R Z7732 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z907,Z5005,Z907,Z907⟩,⟨(R Z1817 u103 103),Z5535,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4087,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1229 88),Z5261,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u72 Z2075 72),Z5673,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u49 Z2895 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4511,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1382 u31 31),(R Z5363 u84 84),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2260,(R (R Z5792 u39 39) u103 103),Z2260,Z2260⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7556 u64 64) u128 128),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨(R u93 Z1594 93),Z5458,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,(R (R Z7765 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z960,(R (R Z5030 u39 39) u103 103),Z960,Z960⟩,⟨Z1833,Z5558,Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u24 24),(R (R (R Z5200 u39 39) u84 84) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1869,Z5594,Z1869,Z1869⟩,⟨(R Z2781 u126 126),(R (R Z7197 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4219,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2159 u46 46),Z5711,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,(R (R Z7446 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z505,(R (R Z4591 u39 39) u103 103),Z505,Z505⟩,⟨Z1414,(R Z5389 u84 84),Z1414,Z1414⟩,⟨(R u124 Z2287 124),Z5838,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3327,Z7613,Z3327,Z3327⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4956,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1712,(R (R Z5484 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6851,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3589,(R (R Z7811 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5218,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1956,Z5618,Z1956,Z1956⟩,⟨Z2822,(R (R Z7289 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z289 72),Z4334,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1336,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1336,Z1336⟩,⟨Z2209,Z5734,Z2209,Z2209⟩,⟨(R u124 Z3034 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z539,(R (R Z4623 u39 39) u103 103),Z539,Z539⟩,⟨(R u124 Z1446 124),Z5421,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2409 109),Z6756,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,(R (R Z7704 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4983 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5521,Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5241,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5655 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7376 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4438 u39 39) u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1358,(R Z5345 u84 84),Z1358,Z1358⟩,⟨Z2239,(R (R Z5767 u39 39) u103 103),Z2239,Z2239⟩,⟨(R u124 Z3094 124),Z7516,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z560,Z4659,Z560,Z560⟩,⟨(R u93 Z1527 93),Z5443,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6793,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3464,Z7736,Z3464,Z3464⟩⟩,⟨⟨Z929,Z5012,Z929,Z929⟩,⟨Z1821,Z5541,Z1821,Z1821⟩,⟨Z2647,(R (R Z6991 u64 64) u128 128),Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4092 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5268,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u45 Z2095 45),Z5679,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4522 u39 39) u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1388,(R Z5367 u84 84),Z1388,Z1388⟩,⟨Z2270,Z5801,Z2270,Z2270⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z7565 u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4931,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5464,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),Z6829,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3538,Z7773,Z3538,Z3538⟩⟩,⟨⟨(R Z983 u84 84),Z5037,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1837,(R (R Z5562 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2734,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2734,Z2734⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,(R Z5204 u84 84),Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z5602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u126 126),(R (R Z7226 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u14 Z255 14),Z4230,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1311,Z5297,Z1311,Z1311⟩,⟨Z2182,(R (R Z5717 u39 39) u103 103),Z2182,Z2182⟩,⟨Z3016,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R Z510 u78 78),Z4596,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1419,Z1419⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z5846,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3335,Z7619,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4960,Z724,Z724⟩,⟨Z1737,Z5490,Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6856,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,(R (R Z7826 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,Z5225,Z1128,Z1128⟩,⟨Z1968,Z5624,Z1968,Z1968⟩,⟨Z2835,(R (R Z7301 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z314,Z4346,Z314,Z314⟩,⟨Z1344,(R Z5323 u84 84),Z1344,Z1344⟩,⟨Z2213,Z5743,Z2213,Z2213⟩,⟨Z3042,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z544,(R (R Z4630 u39 39) u103 103),Z544,Z544⟩,⟨(R u124 Z1455 124),Z5425,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2421 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3430,Z7713,Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4994 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),Z5525,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1179 88),Z5249,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2056 u8 8),Z5659,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2872,(R (R Z7394 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4453,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1363,(R Z5352 u84 84),Z1363,Z1363⟩,⟨Z2244,Z5775,Z2244,Z2244⟩,⟨(R (R u124 Z3101 124) u128 128),Z7526,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z564,Z4676,Z564,Z564⟩,⟨(R u93 Z1580 93),Z5447,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z6801,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,(R (R Z7747 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z933 u84 84),Z5017,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,Z5545,Z1825,Z1825⟩,⟨(R u124 Z2662 124),Z7017,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3719⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4099,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5273,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u109 Z2116 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2952 62),(R (R Z7419 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4558 u39 39) u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1394,(R Z5373 u84 84),Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z5810,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z593,(R Z4939 u84 84),Z593,Z593⟩,⟨(R u88 Z1637 88),Z5468,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),Z6836,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,(R (R Z7781 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z988,Z5043,Z988,Z988⟩,⟨Z1847,Z5568,Z1847,Z1847⟩,⟨(R u62 Z2745 62),Z7130,(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z5210,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,Z5608,Z1931,Z1931⟩,⟨Z2794,Z7251,Z2794,Z2794⟩⟩,⟨⟨Z266,(R Z4257 u84 84),Z266,Z266⟩,⟨Z1321,Z5303,Z1321,Z1321⟩,⟨Z2186,Z5724,Z2186,Z2186⟩,⟨(R Z3023 u60 60),(R (R Z7457 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z519,Z4602,Z519,Z519⟩,⟨Z1427,(R Z5399 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2318 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R (R Z7629 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z767,Z4969,Z767,Z767⟩,⟨Z1752,Z5499,Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,(R (R Z7836 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,Z5230,Z1139,Z1139⟩,⟨Z1974,(R (R Z5628 u39 39) u103 103),Z1974,Z1974⟩,⟨(R Z2839 u103 103),Z7351,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4354,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1350,(R Z5333 u84 84),Z1350,Z1350⟩,⟨Z2220,Z5755,Z2220,Z2220⟩,⟨(R u124 Z3080 124),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z548,(R (R Z4635 u39 39) u103 103),Z548,Z548⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),Z5432,(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z6783 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3452,Z7724,Z3452,Z3452⟩⟩,⟨⟨Z896,Z5001,Z896,Z896⟩,⟨(R Z1812 u103 103),Z5531,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5257,Z1186,Z1186⟩,⟨(R u72 Z2071 72),Z5667,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u88 Z2879 88),(R (R Z7403 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4479,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1374,(R Z5356 u84 84),Z1374,Z1374⟩,⟨Z2251,Z5785,Z2251,Z2251⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7546,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z569,Z4696,Z569,Z569⟩,⟨(R u93 Z1590 93),Z5454,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),Z6809,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,(R (R Z7753 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z943,Z5023,Z943,Z943⟩,⟨Z1829,(R (R Z5551 u39 39) u103 103),Z1829,Z1829⟩,⟨(R Z2677 u84 84),(R (R Z7030 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3725⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4117,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u29 Z1261 29),Z5279,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z5689,Z2136,Z2136⟩,⟨(R u62 Z2965 62),(R (R Z7436 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u14 Z478 14),Z4565,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1406,(R Z5377 u84 84),Z1406,Z1406⟩,⟨(R u124 Z2278 124),(R (R Z5819 u39 39) u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3317,(R (R Z7596 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z601,(R Z4943 u84 84),Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5474,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6841,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R (R Z7793 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z997,Z5053,Z997,Z997⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨(R u62 Z2751 62),Z7178,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1005,(R Z5197 u84 84),Z1005,Z1005⟩,⟨Z1866,Z5589,Z1866,Z1866⟩,⟨Z2770,(R (R Z7192 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5701,Z2156,Z2156⟩,⟨(R u124 Z2987 124),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,Z4587,Z499,Z499⟩,⟨Z1411,(R Z5384 u84 84),Z1411,Z1411⟩,⟨Z2283,(R (R Z5828 u39 39) u103 103),Z2283,Z2283⟩,⟨Z3323,Z7607,Z3323,Z3323⟩⟩,⟨⟨Z615,(R Z4948 u84 84),Z615,Z615⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5481 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6848,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3582,Z7803,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z5215,Z1101,Z1101⟩,⟨Z1943,Z5613,Z1943,Z1943⟩,⟨(R Z2810 u39 39),(R (R Z7271 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z283,Z4317,Z283,Z283⟩,⟨(R Z1330 u30 30),(R Z5316 u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2199,(R (R Z5731 u39 39) u103 103),Z2199,Z2199⟩,⟨(R u124 Z3031 124),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z530,Z4619,Z530,Z530⟩,⟨Z1442,(R Z5414 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2357 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,Z7698,Z3382,Z3382⟩⟩,⟨⟨(R Z776 u77 77),Z4974,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R u49 Z2576 49),Z6874,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z5238,Z1167,Z1167⟩,⟨Z2042,Z5646,Z2042,Z2042⟩,⟨Z2852,Z7362,Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4431,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1355,(R Z5342 u84 84),Z1355,Z1355⟩,⟨Z2236,(R (R Z5762 u39 39) u103 103),Z2236,Z2236⟩,⟨(R u124 Z3088 124),Z7496,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z557,Z4653,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5437,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2472,(R (R Z6788 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3460,Z7733,Z3460,Z3460⟩⟩,⟨⟨Z908,Z5006,Z908,Z908⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5263,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u72 Z2076 72),Z5674,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2908 49),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z455 u77 77),Z4517,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1383 u31 31),(R Z5364 u84 84),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2266 u60 60),(R (R Z5795 u39 39) u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,Z7557,Z3211,Z3211⟩⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨(R u93 Z1595 93),Z5459,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z6814,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R (R Z7767 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z962,(R (R Z5031 u39 39) u103 103),Z962,Z962⟩,⟨Z1834,(R (R Z5559 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1014 u24 24),(R Z5201 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1870,Z5598,Z1870,Z1870⟩,⟨(R Z2782 u126 126),(R (R Z7198 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4222 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z5292,Z1304,Z1304⟩,⟨(R Z2161 u46 46),Z5712,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3011,(R (R Z7447 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4592 u39 39) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1415,Z1415⟩,⟨(R u124 Z2288 124),Z5839,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3328,Z7614,Z3328,Z3328⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4957,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1723,(R (R Z5487 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6852,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,(R (R Z7814 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5221,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨Z2828,(R (R Z7291 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z292,(R (R Z4338 u39 39) u103 103),Z292,Z292⟩,⟨Z1341,(R Z5320 u84 84),Z1341,Z1341⟩,⟨(R Z2210 u47 47),Z5737,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3035 124),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z541,(R (R Z4624 u39 39) u103 103),Z541,Z541⟩,⟨(R u124 Z1449 124),Z5422,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2411 109),Z6758,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3420,Z7707,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4987,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5522,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨(R (R Z1173 u24 24) u31 31),Z5243,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5656,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7382 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4439 u39 39) u103 103),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1359,(R Z5346 u84 84),Z1359,Z1359⟩,⟨Z2240,Z5768,Z2240,Z2240⟩,⟨(R u124 Z3098 124),Z7517,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z561,Z4660,Z561,Z561⟩,⟨(R u93 Z1528 93),Z5444,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6795,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3465,Z7737,Z3465,Z3465⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5013 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨Z2651,Z6996,Z2651,Z2651⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5269 u39 39) u103 103),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2107,(R (R Z5680 u39 39) u103 103),Z2107,Z2107⟩,⟨(R u113 Z2934 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4523 u39 39) u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1390,(R Z5368 u84 84),Z1390,Z1390⟩,⟨(R u124 Z2271 124),Z5803,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z7580,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4933,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R Z5465 u39 39) u103 103),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2513 113),Z6831,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R (R Z7775 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R Z984 u84 84),Z5038,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1838,(R (R Z5565 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u62 Z2736 62),Z7090,(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R Z5207 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z5603,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z7243,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z256 14),Z4250,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1315,Z5298,Z1315,Z1315⟩,⟨Z2183,Z5719,Z2183,Z2183⟩,⟨Z3017,(R (R Z7453 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R Z511 u78 78),Z4597,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1421,Z1421⟩,⟨(R u109 Z2313 109),Z5849,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R (R Z7622 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4962,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1749,Z5493,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,(R (R Z7829 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),(R (R Z5227 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1971,(R (R Z5625 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2836 u103 103),(R (R Z7302 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z317,Z4349,Z317,Z317⟩,⟨Z1345,(R Z5326 u84 84),Z1345,Z1345⟩,⟨(R Z2215 u47 47),Z5746,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3043,(R (R Z7479 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z545,(R (R Z4631 u39 39) u103 103),Z545,Z545⟩,⟨(R u124 Z1458 124),Z5426,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2424 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3433,Z7715,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4995,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),(R (R Z5250 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2068,Z5662,Z2068,Z2068⟩,⟨(R u88 Z2873 88),(R (R Z7398 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4454,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1368,(R Z5353 u84 84),Z1368,Z1368⟩,⟨Z2246,Z5778,Z2246,Z2246⟩,⟨(R u124 Z3102 124),(R (R Z7530 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z565,Z4679,Z565,Z565⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6803,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,Z7748,Z3493,Z3493⟩⟩,⟨⟨Z934,Z5020,Z934,Z934⟩,⟨Z1826,Z5546,Z1826,Z1826⟩,⟨(R u124 Z2665 124),(R (R Z7021 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3721⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4104,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5276,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u109 Z2121 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2953 62),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z475,(R (R Z4559 u39 39) u103 103),Z475,Z475⟩,⟨Z1395,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1395,Z1395⟩,⟨Z2275,Z5813,Z2275,Z2275⟩,⟨(R (R Z3260 u125 125) u128 128),Z7590,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z595,(R Z4940 u84 84),Z595,Z595⟩,⟨(R u88 Z1643 88),Z5469,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2517 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3570,Z7782,Z3570,Z3570⟩⟩,⟨⟨Z991,Z5046,Z991,Z991⟩,⟨Z1849,Z5571,Z1849,Z1849⟩,⟨(R u62 Z2748 62),(R (R Z7136 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z5211,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,(R (R Z5609 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2796,Z7257,Z2796,Z2796⟩⟩,⟨⟨(R u14 Z267 14),(R Z4262 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1322,Z5306,Z1322,Z1322⟩,⟨Z2187,(R (R Z5725 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u124 Z3026 124),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z522,Z4604,Z522,Z522⟩,⟨Z1430,(R Z5403 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6726,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R Z7631 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4970,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1753,Z5502,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z6865,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,(R (R Z7839 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5231,Z1140,Z1140⟩,⟨Z1975,(R (R Z5631 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2840,Z7353,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z331 72),Z4373,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1351,(R Z5334 u84 84),Z1351,Z1351⟩,⟨Z2223,Z5756,Z2223,Z2223⟩,⟨(R u124 Z3081 124),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z550,(R (R Z4636 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3454,(R (R Z7726 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z897,Z5002,Z897,Z897⟩,⟨(R Z1813 u103 103),Z5532,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,Z5258,Z1190,Z1190⟩,⟨(R u72 Z2072 72),Z5668,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u88 Z2885 88),(R (R Z7404 u16 16) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4481 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5357 u84 84),Z1375,Z1375⟩,⟨Z2253,(R (R Z5789 u39 39) u103 103),Z2253,Z2253⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7547,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,(R Z4921 u84 84),Z573,Z573⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6810,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3512,Z7754,Z3512,Z3512⟩⟩,⟨⟨Z945,Z5025,Z945,Z945⟩,⟨Z1830,Z5552,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3726⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,⟨(R u29 Z1266 29),Z5280,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2139,Z5692,Z2139,Z2139⟩,⟨(R Z2970 u60 60),(R (R Z7437 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z483,Z4567,Z483,Z483⟩,⟨Z1407,(R Z5378 u84 84),Z1407,Z1407⟩,⟨Z2279,(R (R Z5822 u39 39) u103 103),Z2279,Z2279⟩,⟨Z3318,Z7598,Z3318,Z3318⟩⟩,⟨⟨Z611,(R (R (R Z4944 u39 39) u84 84) u103 103),Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5475,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6842,Z2522,Z2522⟩,⟨Z3577,(R (R Z7795 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z998,(R Z5193 u84 84),Z998,Z998⟩,⟨Z1859,Z5580,Z1859,Z1859⟩,⟨(R u62 Z2752 62),Z7180,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1009,(R Z5198 u84 84),Z1009,Z1009⟩,⟨Z1867,(R (R Z5590 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2772,(R (R Z7195 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z206 1),Z4207,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1287 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u46 46),Z5704,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z2988 124),(R (R Z7444 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z500,(R (R Z4589 u39 39) u103 103),Z500,Z500⟩,⟨Z1412,(R Z5385 u84 84),Z1412,Z1412⟩,⟨(R u124 Z2284 124),(R (R Z5831 u39 39) u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3325,(R (R Z7611 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R Z616 u80 80),Z4952,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5482 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6849,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3585,(R (R Z7807 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z5616,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2815,(R (R Z7277 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z285 72),Z4322,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1333 u30 30),(R Z5317 u84 84),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2203,Z5732,Z2203,Z2203⟩,⟨(R u124 Z3032 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z531,(R (R Z4621 u39 39) u103 103),Z531,Z531⟩,⟨(R u124 Z1443 124),Z5419,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2360 109),Z6754,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,Z7700,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4975,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5517,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z5239 u39 39) u103 103),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2044,Z5649,Z2044,Z2044⟩,⟨(R Z2861 u64 64),Z7364,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4434,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1356,(R Z5343 u84 84),Z1356,Z1356⟩,⟨Z2237,(R (R Z5763 u39 39) u103 103),Z2237,Z2237⟩,⟨(R u124 Z3092 124),(R (R Z7500 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z558,Z4656,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u128 128),(R (R Z6789 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3462,Z7734,Z3462,Z3462⟩⟩,⟨⟨Z926,Z5007,Z926,Z926⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4090 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5264,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2077 u103 103),Z5675,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4519,Z459,Z459⟩,⟨(R Z1385 u31 31),(R (R (R Z5365 u39 39) u84 84) u103 103),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R Z2267 u60 60),Z5796,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7560 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4929 u39 39) u103 103),Z581,Z581⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6815,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,Z7769,Z3533,Z3533⟩⟩,⟨⟨Z979,(R (R Z5032 u39 39) u103 103),Z979,Z979⟩,⟨Z1835,(R (R Z5560 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2720 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z5202 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),Z5599,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2784 u126 126),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4223 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨Z2176,Z5713,Z2176,Z2176⟩,⟨Z3012,(R (R Z7448 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R Z507 u78 78),Z4594,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1416,Z1416⟩,⟨Z2290,Z5842,Z2290,Z2290⟩,⟨Z3331,(R (R Z7617 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4958 u39 39) u103 103),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6853,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3594,(R (R Z7816 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5223,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1963,Z5620,Z1963,Z1963⟩,⟨Z2831,(R (R Z7296 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z298 u78 78),Z4341,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R Z5321 u84 84),Z1342,Z1342⟩,⟨(R Z2211 u47 47),Z5738,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3037,(R (R Z7474 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z542,(R (R Z4627 u39 39) u103 103),Z542,Z542⟩,⟨Z1451,(R (R Z5423 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2412 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,Z7709,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z5523,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6901,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),Z5247,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5657,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7387 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4445,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1360,(R Z5347 u84 84),Z1360,Z1360⟩,⟨Z2242,Z5770,Z2242,Z2242⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7521 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z562,Z4671,Z562,Z562⟩,⟨(R u93 Z1531 93),Z5445,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6799,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3467,(R (R Z7740 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R Z931 u84 84),Z5014,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1823,(R (R Z5543 u39 39) u103 103),Z1823,Z1823⟩,⟨(R Z2652 u60 60),(R (R Z7000 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,⟨(R u88 Z1242 88),Z5270,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2110 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2942 u125 125),(R (R Z7417 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u14 Z470 14),Z4555,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1391,(R Z5369 u84 84),Z1391,Z1391⟩,⟨Z2272,Z5806,Z2272,Z2272⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7582,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R Z590 u16 16),Z4936,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5466,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),Z6833,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,Z7776,Z3542,Z3542⟩⟩,⟨⟨(R Z985 u84 84),Z5041,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1840,Z5566,Z1840,Z1840⟩,⟨(R u62 Z2742 62),(R (R Z7094 u64 64) u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z5208,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2791,Z7248,Z2791,Z2791⟩⟩,⟨⟨(R u14 Z264 14),Z4251,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1316,Z5299,Z1316,Z1316⟩,⟨Z2184,Z5720,Z2184,Z2184⟩,⟨Z3018,(R (R Z7455 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4598,Z512,Z512⟩,⟨Z1424,(R Z5397 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z5856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7623,Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),Z4965,(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,⟨Z1750,Z5495,Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,(R (R Z7831 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),Z5228,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1972,(R (R Z5626 u39 39) u103 103),Z1972,Z1972⟩,⟨(R Z2837 u103 103),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4350,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1347,(R Z5331 u84 84),Z1347,Z1347⟩,⟨Z2217,Z5749,Z2217,Z2217⟩,⟨Z3044,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z546,(R (R Z4632 u39 39) u103 103),Z546,Z546⟩,⟨(R Z1460 u84 84),Z5427,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2435,(R (R Z6780 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3434,(R (R Z7717 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z883,Z4997,Z883,Z883⟩,⟨Z1800,Z5527,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),Z5253,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u72 Z2069 72),(R (R Z5664 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u88 Z2876 88),(R (R Z7400 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4455,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1369,(R Z5354 u84 84),Z1369,Z1369⟩,⟨Z2247,Z5779,Z2247,Z2247⟩,⟨(R (R u124 Z3103 124) u128 128),Z7536,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z567,Z4691,Z567,Z567⟩,⟨(R u93 Z1582 93),Z5450,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3495,Z7749,Z3495,Z3495⟩⟩,⟨⟨Z936,(R (R Z5021 u39 39) u103 103),Z936,Z936⟩,⟨Z1827,Z5547,Z1827,Z1827⟩,⟨(R u124 Z2668 124),Z7022,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3722⟩⟩,⟨⟨⟨Z165,Z4106,Z165,Z165⟩,⟨Z1254,(R (R Z5277 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5687,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2963 62),(R (R Z7434 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4560 u39 39) u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1396,(R Z5375 u84 84),Z1396,Z1396⟩,⟨(R u124 Z2276 124),(R (R Z5817 u39 39) u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7592,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4941 u84 84),Z599,Z599⟩,⟨(R (R Z1655 u80 80) u128 128),Z5472,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6839,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R (R Z7786 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z992,Z5047,Z992,Z992⟩,⟨Z1850,Z5572,Z1850,Z1850⟩,⟨(R u62 Z2749 62),(R (R Z7166 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1088 93),Z5212,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z5610,Z1936,Z1936⟩,⟨Z2802,Z7259,Z2802,Z2802⟩⟩,⟨⟨(R Z270 u8 8),(R Z4274 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1323,Z5309,Z1323,Z1323⟩,⟨Z2188,(R (R Z5726 u39 39) u103 103),Z2188,Z2188⟩,⟨(R u124 Z3028 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z524,Z4606,Z524,Z524⟩,⟨(R Z1437 u60 60),(R Z5404 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2322 109),Z6739,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7688,Z3359,Z3359⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4971 u39 39) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1755,Z5505,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R (R Z7845 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨Z1976,Z5634,Z1976,Z1976⟩,⟨Z2841,Z7354,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4390 u39 39) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1352,(R Z5335 u84 84),Z1352,Z1352⟩,⟨Z2224,Z5757,Z2224,Z2224⟩,⟨(R u124 Z3082 124),Z7490,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z551,(R (R Z4645 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6785 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3455,(R (R Z7729 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z898,Z5003,Z898,Z898⟩,⟨(R Z1814 u103 103),Z5533,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5259,Z1193,Z1193⟩,⟨Z2073,Z5671,Z2073,Z2073⟩,⟨(R Z2887 u128 128),(R (R Z7405 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5358 u84 84),Z1376,Z1376⟩,⟨Z2255,(R (R Z5790 u39 39) u103 103),Z2255,Z2255⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7551 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,Z4922,Z574,Z574⟩,⟨(R u93 Z1592 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,(R (R Z7758 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z954,Z5028,Z954,Z954⟩,⟨Z1831,Z5553,Z1831,Z1831⟩,⟨(R u49 Z2693 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4119,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1267 29),Z5281,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2150,Z5693,Z2150,Z2150⟩,⟨(R u124 Z2975 124),(R (R Z7438 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z488,Z4573,Z488,Z488⟩,⟨Z1408,(R Z5381 u84 84),Z1408,Z1408⟩,⟨(R u124 Z2280 124),(R (R Z5823 u39 39) u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3319,Z7602,Z3319,Z3319⟩⟩,⟨⟨(R Z612 u80 80),(R Z4945 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,Z7797,Z3578,Z3578⟩⟩,⟨⟨Z999,(R Z5194 u84 84),Z999,Z999⟩,⟨Z1860,Z5583,Z1860,Z1860⟩,⟨(R u62 Z2754 62),Z7182,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28657 ok28657)
