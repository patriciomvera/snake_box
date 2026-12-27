import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 5460866824533992112136) (lf 57349)) (node (lf 3825410071) (lf 1144013272338382900) (lf 7674728331454972461094) (lf 3825410071)) (node (lf 499741) (lf 117658213859356) (lf 499741) (lf 499741)) (node (lf 140752589652176) (lf 16845471756) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13355835527) (lf 3473755) (lf 90169349013516) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 1144030866671910996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664485213765386246) (lf 12214255660) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 882790749048438804) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750407) (lf 89619861700624) (lf 17181081620) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 7379517363785671557136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 7379517383576880857140) (lf 16040730767) (lf 16040730767)) (node (lf 9224480056519836713138) (lf 16846340214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 1144021518205829148) (lf 17181229094) (lf 29139004465157)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9371900858127027437632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 138002668585016) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1138823) (lf 3195187) (lf 6124994647185017716744) (lf 1138823)) (node (lf 1302683) (lf 1144021519950659638) (lf 8560181059691454447664) (lf 1302683)) (node (lf 12953575599) (lf 810734799445983262) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1098963530625744908) (lf 1925351) (lf 1925351))) (node (node (lf 9731907719) (lf 3211625) (lf 9002803818478277361676) (lf 9731907719)) (node (lf 15637815463) (lf 684626311150501904) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 622636) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908937) (lf 1130493676490096662) (lf 1908937) (lf 1908937))) (node (node (lf 11745353871) (lf 963859940119330832) (lf 10066788374) (lf 11745353871)) (node (lf 26941189365777) (lf 1143993478645645328) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513254010118275088) (lf 963869282075770932) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 10603749406) (lf 15972810808) (lf 99516339626117)) (node (lf 135801968320663) (lf 86871887822876) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1144030862041055308) (lf 778267) (lf 778267)) (node (lf 3318163) (lf 1062957274601717828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 1153011673687425032) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 1144021520621748288) (lf 1062963868517138488) (lf 10551816850382935736334)) (node (lf 141300197744817) (lf 963857187447865374) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 85221681070094) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3539315) (lf 107761669537806) (lf 2885787659)) (node (lf 15772016811) (lf 6420178585559972954128) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 819750794793762862) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930162339885) (lf 1130537656955863062) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605734408) (lf 900803493190197272) (lf 9076590800270807924758) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 7822131139562495524888) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 105565330604086) (lf 7852433477) (lf 7852433477)) (node (lf 140204310421687) (lf 1130517866820010022) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371475) (lf 116553870049315) (lf 135253218738246) (lf 47830836371475)) (node (lf 499755) (lf 7895990175650529263644) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 698136016694919176) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 1071965573368102982) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 8560226073697495678984) (lf 1006706695)) (node (lf 1351843) (lf 117653516156963) (lf 1153055658985029712) (lf 1351843)) (node (lf 46734412161093) (lf 1008901980485435436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1107970730014720014) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3391869) (lf 8707908115977032499214) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 9664036880) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 109962840309806) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 13288824902) (lf 16040943791) (lf 16040943791))) (node (node (lf 936845489248239752) (lf 107212853051420) (lf 108862657576996) (lf 936845489248239752)) (node (lf 93091568025198314593337380) (lf 7822203197156533583896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 123157516910646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994790460) (lf 936845489918836784) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615985488007) (lf 11677491246) (lf 135255903092846) (lf 100615985488007)) (node (lf 1466523) (lf 864776895462899740) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 936833943771676680) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 1071984265065775208) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3391789) (lf 7231754255613330292744) (lf 286727)) (node (lf 3825410057) (lf 900819991971561526) (lf 8707908129171172032550) (lf 3825410057)) (node (lf 1564735) (lf 783713199668428830) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 792718755963994124) (lf 827427) (lf 827427))) (node (node (lf 1122313) (lf 3375457) (lf 107761535320076) (lf 1122313)) (node (lf 12282355879) (lf 14362894422) (lf 12282355879) (lf 12282355879)) (node (lf 13490512007) (lf 954868679756480556) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1130517865612050452) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387275) (lf 783705504496336912) (lf 792714902036152340) (lf 96216999387275)) (node (lf 131404458762415) (lf 100065222246416) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040648847) (lf 864790089602433076) (lf 16040648847) (lf 16040648847)) (node (lf 64329148440629) (lf 1130494776941264932) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86321931657363) (lf 819741998096760862) (lf 114361021104176) (lf 86321931657363)) (node (lf 31339772698647) (lf 9371846792941266337816) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272585) (lf 9371954901322555981888) (lf 6510272585) (lf 6510272585)) (node (lf 17249067201) (lf 138004682096696) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1204363) (lf 3408183) (lf 8707538817509052563464) (lf 1204363)) (node (lf 10478020865789331144716) (lf 105558217089088) (lf 9076734929752535203888) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 819741998700740638) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 140747891376140) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3342697) (lf 1062926485121597452) (lf 84122371432581)) (node (lf 15637717129) (lf 5829873768000938803216) (lf 15637717129) (lf 15637717129)) (node (lf 5436416069) (lf 1144030862041055276) (lf 5436416069) (lf 5436416069)) (node (lf 7449960523) (lf 1130500273559961622) (lf 7449960523) (lf 7449960523))) (node (node (lf 26939175854093) (lf 1144003925214478352) (lf 127553416003606) (lf 26939175854093)) (node (lf 12953460911) (lf 117657408552976) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 7896161325630509187124) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975031351) (lf 1130538757407031332) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6641530511650192507012) (lf 95668450738220) (lf 108864805060676) (lf 6641530511650192507012)) (node (lf 1107986125593821334) (lf 864776894657429532) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 1144037459110920268) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 1098986071620747332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 792708304966385672) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 954873085252239432) (lf 1153030369411907652) (lf 86441664369572064459407374)) (node (lf 1153027620231151792) (lf 116558836432926) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 891797947900542990) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3277173) (lf 129751902421006) (lf 13624254603)) (node (lf 26941055131661) (lf 7379409277394614468624) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 100067235512366) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906717924) (lf 11007123492) (lf 15906717924) (lf 15906717924))) (node (node (lf 97316511015049) (lf 107212584878104) (lf 1062931982679736342) (lf 97316511015049)) (node (lf 1482805) (lf 783709901133545496) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 109963377180726) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001717) (lf 1062940781927301158) (lf 17249001717) (lf 17249001717))) (node (node (lf 87421443301523) (lf 1335340) (lf 130855843250256) (lf 87421443301523)) (node (lf 417835) (lf 7084360458003596869660) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 9127026696) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 1130538759688732742) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543626759) (lf 3539277) (lf 9003074032256896827400) (lf 1543626759)) (node (lf 1351717) (lf 1335372) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 900818886352863276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1130485979774369812) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 3506557) (lf 675621311724306452) (lf 86321394720901)) (node (lf 26941189349391) (lf 783705505100316688) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1008901980485681198) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 15570526312) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 134151425392676) (lf 10134659219)) (node (lf 99517816152213) (lf 7084360455804573614104) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667543) (lf 7822320312737077985344) (lf 7986667543) (lf 7986667543)) (node (lf 2089087) (lf 1062946279485440048) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 878307492533633076) (lf 17181884534) (lf 6715326495144419672198)) (node (lf 2056347) (lf 105563585773596) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 1062934733338279944) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 1108013062084804712) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 8781280757807751200776) (lf 286739)) (node (lf 84122707067016) (lf 954863187500105782) (lf 1062946276330897456) (lf 84122707067016)) (node (lf 8523358271) (lf 10603560990) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 891797947766325260) (lf 942147) (lf 942147))) (node (node (lf 40133852274697) (lf 3514795) (lf 129751768203276) (lf 40133852274697)) (node (lf 15503515783) (lf 15033172003) (lf 15503515783) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 1144019866924613676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760200) (lf 1130534358286712852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671497359) (lf 819734301515366416) (lf 7674728321559367811092) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 8265006115321614434320) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 105565196386356) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13724904574675183108148) (lf 882795697320525860) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 900806791725080606) (lf 134152230699056) (lf 117108525670547)) (node (lf 65424633258007) (lf 116558433779736) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510256153) (lf 13422395464) (lf 6510256153) (lf 6510256153)) (node (lf 3162371) (lf 138005219033144) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3277113) (lf 107761266884616) (lf 1597587)) (node (lf 103914386137229) (lf 963875879145463872) (lf 1153056756349190192) (lf 103914386137229)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 1130485979371716622) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3309933) (lf 8707908114877520871436) (lf 13490004101)) (node (lf 1044931881714614408) (lf 7084252365015470014480) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4899512329) (lf 1144037459110920236) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 1130511268676403222) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 89620398571544) (lf 17181098006) (lf 44533509398543)) (node (lf 105564995960976) (lf 702645107706527768) (lf 105564995960976) (lf 105564995960976)) (node (lf 7718215763) (lf 9371909858729212428340) (lf 7718215763) (lf 7718215763)) (node (lf 16577880279) (lf 1130500274633703462) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957683957892) (lf 100066497314860) (lf 130855037943876) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 963856087935975452) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 123159530176596) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 140750642962500) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 7674728314962298044424) (lf 13221568645)) (node (lf 999886538786652302) (lf 13422362691) (lf 9076734940747651481668) (lf 999886538786652302)) (node (lf 581699) (lf 9371909846634584522782) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1044920335231418382) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3228023) (lf 17181032462) (lf 1155085)) (node (lf 59926403964941) (lf 783705503087034384) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747652) (lf 7822284274044454305838) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941732) (lf 11812429872) (lf 1941732) (lf 1941732))) (node (node (lf 114908697043081) (lf 1008895936929988632) (lf 1153030366324899862) (lf 114908697043081)) (node (lf 29140480991253) (lf 954846689523761176) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 1008906378532192310) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134952) (lf 1130537658029604902) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615985504407) (lf 810743601377476654) (lf 129757942218856) (lf 100615985504407)) (node (lf 1548459) (lf 8264952078723155656732) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130493675550572552) (lf 6510338079) (lf 6510338079)) (node (lf 3326231) (lf 1062963871671484496) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 5534689831825006821388) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 139651063988300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 12080021548) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 738675560972320788) (lf 7986798663) (lf 7986798663))) (node (node (lf 85771571798154) (lf 3408255) (lf 9932570644) (lf 85771571798154)) (node (lf 61026184060943) (lf 95667175669776) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124497688531386380) (lf 8265096203806836424750) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852679219) (lf 16846258284) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 89620667269148) (lf 11140530214) (lf 14161207443)) (node (lf 134702859460757) (lf 819738700165857304) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 9371846814931498893376) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884026638398) (lf 1130537658700693552) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7896026205551489900678) (lf 98961147322420) (lf 1153029267752779812) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 109961632350236) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1130537656016338952) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 1130537662727225452) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 81372987424776) (lf 1138821)) (node (lf 10268868744) (lf 12215148598) (lf 7674728336952530599984) (lf 10268868744)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1130531059214909452) (lf 1925349) (lf 1925349))) (node (node (lf 9740205143286557491204) (lf 3228003) (lf 9002749775282748817420) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 17046986878) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 1008916274136809516) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 140747891441684) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222795) (lf 79169938022416) (lf 8707908119275567382548) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 7896107262643771342864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 8265042163909842763828) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547829) (lf 1044925283906158628) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 954849988058832926) (lf 13288128568) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 123155503644696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549285556453179416) (lf 117661166649416) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3227907) (lf 936856485035114564) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 129751499767816) (lf 1409359877)) (node (lf 990895282651873428) (lf 12886237248) (lf 1062957271447273528) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 8265042151815214858270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1130493675953225742) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490135177) (lf 3285391) (lf 90169483231246) (lf 13490135177)) (node (lf 1400875) (lf 8264843985735028801552) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 1044920335768289302) (lf 7315742765) (lf 7315742765))) (node (node (lf 44533509398537) (lf 819738699561877528) (lf 792716001547780118) (lf 44533509398537)) (node (lf 3691405331) (lf 702645109854011416) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 864791189114060854) (lf 16309215443) (lf 16309215443)) (node (lf 17114783927) (lf 1130511269750145062) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650343447) (lf 109964249595948) (lf 114362497499206) (lf 30238650343447)) (node (lf 1405158271937331224) (lf 6715398554930970476572) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728715) (lf 139652339056726) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 1044943975603830854) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 7674737322161552801800) (lf 11074183301)) (node (lf 303139) (lf 1144024269602144328) (lf 8707800060372300988486) (lf 303139)) (node (lf 1630403) (lf 810743593928343596) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1071941932995690510) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3449251) (lf 936826793187803150) (lf 42333143965709)) (node (lf 59926403915789) (lf 900799095143497744) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 9371810776238875213870) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503584176538450182190) (lf 13153894427) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 936828446616682632) (lf 13087473688) (lf 1153055655092715542) (lf 936828446616682632)) (node (lf 31339638464533) (lf 6715398552731947221016) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 116560447045686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17181868264) (lf 882802294390292528) (lf 17181868264) (lf 17181868264))) (node (node (lf 118209782161559) (lf 95662612267043) (lf 17181769832) (lf 118209782161559)) (node (lf 1564843) (lf 7896026204447548293148) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 882790748243132424) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 1130537660848177232) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 82472767504396) (lf 11208302727)) (node (lf 15369281669) (lf 14227767363) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 100060658843692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 792718756500865044) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 3539327) (lf 127553281785876) (lf 17043571204107)) (node (lf 34637770711055) (lf 7822230214356251344912) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415695) (lf 9371909855430677545006) (lf 14027415695) (lf 14027415695)) (node (lf 16443662547) (lf 16375832692) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 10940022812) (lf 129753513033766) (lf 29139004465171)) (node (lf 1098981675319574676) (lf 100065759117336) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 999917328870719638) (lf 12885524544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358887615) (lf 138001863180344) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31337759301653) (lf 1008905283517022260) (lf 9076590809066900946982) (lf 31337759301653)) (node (lf 4094074909) (lf 1144000075715411996) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095056) (lf 698139315498287116) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162407) (lf 1130538762373087342) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 76974940848136) (lf 155653)) (node (lf 31337759285257) (lf 1144013269854871604) (lf 1153029267886997542) (lf 31337759285257)) (node (lf 12953559221) (lf 9371909845535072895004) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 738675560435449868) (lf 843877) (lf 843877))) (node (node (lf 11208417415) (lf 3490139) (lf 91268860657676) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 14362001443) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 1144014369366392876) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 891797948303196180) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 79169333854224) (lf 6125057704176870785044) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 819734302119346192) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681671) (lf 819754093328646196) (lf 16040681671) (lf 16040681671)) (node (lf 2007157) (lf 2097179) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 86865915248670) (lf 11811618864) (lf 46732801187861)) (node (lf 31339772796967) (lf 900803493458673688) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272597) (lf 117660629778496) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099197104318) (lf 138004279394360) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1204359) (lf 3277107) (lf 675614714654539784) (lf 1204359)) (node (lf 1269907) (lf 900825489529700416) (lf 8707755012281399296048) (lf 1269907)) (node (lf 12953575583) (lf 7896017198347805163550) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1130537656284774412) (lf 1990887) (lf 1990887))) (node (node (lf 10268778631) (lf 3228009) (lf 1153018271025725452) (lf 10268778631)) (node (lf 15637733513) (lf 6420151563962208682000) (lf 15637733513) (lf 15637733513)) (node (lf 7047028807) (lf 139646433067052) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 747682760361295894) (lf 1925227) (lf 1925227))) (node (node (lf 6420178585566483398790) (lf 10939924496) (lf 107762206408726) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 8265096187314162008080) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206729) (lf 1008905279020564532) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260759) (lf 1098968479434702884) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117108525670533) (lf 13087522846) (lf 16375513144) (lf 117108525670533)) (node (lf 855784546461073558) (lf 783712100156801052) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 14362001484) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 1130533261996294212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 7305658325498614562824) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 109956263641155) (lf 1062977062656868408) (lf 10551960965571011592206)) (node (lf 106115624304816) (lf 10603823134) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315693605) (lf 137998239203342) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3178869) (lf 108861181181966) (lf 5033271307)) (node (lf 15771984011) (lf 6641539514444890226704) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 7822239238048180518958) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 1130538756467507222) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 1153018271696814102) (lf 79724190736521)) (node (lf 12282388627) (lf 8264852997332330070040) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 9371810780636921724982) (lf 5704818709) (lf 5704818709)) (node (lf 140204310323383) (lf 1044926383417786406) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 116559171977260) (lf 17181491270) (lf 47832447049751)) (node (lf 516147) (lf 8264925057125391384604) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130481580922486792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 8707800026287440527368) (lf 1543577607)) (node (lf 1368227) (lf 117653516156995) (lf 8781713156148537688168) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 11677319212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 1130538755930636302) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 1153055654555844622) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 1143993478645383184) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 9371846805035894243374) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 16845946950) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 114360215797796) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 7895990173451506008088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9371954895824997842998) (lf 1761367) (lf 1761367)) (node (lf 25502318652) (lf 1130517867491098672) (lf 25502318652) (lf 25502318652))) (node (node (lf 118208171532423) (lf 13087653934) (lf 17181818990) (lf 118208171532423)) (node (lf 2056371) (lf 7822284264148849655836) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1130534363923857512) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 7305541231908302716936) (lf 548871)) (node (lf 10330428896601853558792) (lf 900819985864613942) (lf 882802288551723056) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 864777994169057310) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 85221546852364) (lf 942183) (lf 942183))) (node (node (lf 13745036271623) (lf 3408225) (lf 108861046964236) (lf 13745036271623)) (node (lf 11745419399) (lf 1144031964036055126) (lf 11745419399) (lf 11745419399)) (node (lf 118210990497927) (lf 963875879145439276) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1044920335634071572) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 810737552788455440) (lf 7231916391796985692180) (lf 9731956875)) (node (lf 131403519221903) (lf 9371765723749927010320) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159878) (lf 7822284277342989189172) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7852564565) (lf 792723704772952100) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 127555160834096) (lf 99516071190675)) (node (lf 65424767508519) (lf 963853888912982040) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272537) (lf 139650862661696) (lf 6510272537) (lf 6510272537)) (node (lf 141304358772929) (lf 134150821412920) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335435) (lf 3424567) (lf 1153003977105915912) (lf 1335435)) (node (lf 1279038238836817932) (lf 954868685058244672) (lf 1153035865627951152) (lf 1279038238836817932)) (node (lf 17114325175) (lf 7896026205547059920926) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 698139315632504846) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3178861) (lf 9002893890470824935436) (lf 9731907717)) (node (lf 15637815433) (lf 702640709660016656) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874309) (lf 14362001452) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 85222217941014) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 1143993478645571600) (lf 129752439291926) (lf 44531361898509)) (node (lf 11879702673) (lf 123154966773776) (lf 11879702673) (lf 11879702673)) (node (lf 123159329702032) (lf 8265096207105371308084) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798732086116386390102) (lf 140748495478820) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822122132367603810436) (lf 107214061027372) (lf 114362363281476) (lf 7822122132367603810436)) (node (lf 1107989974220062870) (lf 900805692213264412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 17046683724) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1130537660042870852) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 936823494652919816) (lf 9463472261)) (node (lf 105014031999119) (lf 963880282359513160) (lf 8560226106682844512324) (lf 105014031999119)) (node (lf 140750441922736) (lf 9371900839435329765406) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906709733) (lf 1130512367651176462) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3309941) (lf 130851414065166) (lf 11476787339)) (node (lf 59926672416811) (lf 711647911062257680) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 9371765740242601426990) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717924) (lf 16845668388) (lf 15906717924) (lf 15906717924))) (node (node (lf 114908697059465) (lf 954852741401444376) (lf 7674728322658879438870) (lf 114908697059465)) (node (lf 31339638579237) (lf 819738698689380376) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 9371846809433940754486) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 1130533259983028262) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615582834835) (lf 548908) (lf 134154378182736) (lf 100615582834835)) (node (lf 11584834534455200006170) (lf 810733699934355484) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 10402988040) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 140754334302278) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 1153055654153191432) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 622659) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 98961147199532) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 9932333076) (lf 7986864231) (lf 7986864231))) (node (node (lf 702640716170477700) (lf 3539325) (lf 90169885884436) (lf 702640716170477700)) (node (lf 61026184060971) (lf 7822203192758487072784) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 11677564974) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 16846225512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 135250937036836) (lf 12013707411)) (node (lf 134702322573461) (lf 7379508360984463310872) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640414) (lf 1130533260654116912) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7895918115861830975622) (lf 900818892459933748) (lf 9002803831672416895012) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 9371810766343270563868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1130533257969762312) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 1130538761970434152) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3408175) (lf 1152998479547695112) (lf 548883)) (node (lf 10268885140) (lf 954863182198366262) (lf 1107982273275691056) (lf 10268885140)) (node (lf 4228309039) (lf 1144001175226777630) (lf 4228309039) (lf 4228309039)) (node (lf 548899) (lf 1130512367516958732) (lf 548899) (lf 548899))) (node (node (lf 9739988966106397196292) (lf 3539297) (lf 134149814779916) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 109956263641132) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 1098963531162615828) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 8560172037099036901396) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 105562780467216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065127054) (lf 900818886621462580) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662549) (lf 1130511269615927332) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 86866519416862) (lf 135251742343216) (lf 117110136283283)) (node (lf 65424633159703) (lf 9371900836136794882072) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704851481) (lf 1144024264971223112) (lf 5704851481) (lf 5704851481)) (node (lf 3187075) (lf 17181139000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 108860778528776) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 963877535526600768) (lf 891820483057057848) (lf 121506572181645)) (node (lf 1581121) (lf 864777994974527518) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 10403037198) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268844169) (lf 3162479) (lf 1153055654421626892) (lf 10268844169)) (node (lf 127554490237064) (lf 7379400270195359711248) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259970569) (lf 17046683692) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1130512368188047382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 783709901133471768) (lf 1153011674626949142) (lf 26939175837705)) (node (lf 1466419) (lf 6420169582758764707864) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 123157382692916) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 91269867438118) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230220957885309060) (lf 105564055535660) (lf 134153572876356) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 10469343260) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 139652204838996) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 140754334285892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8560172030501967134728) (lf 10000375941)) (node (lf 999903581552459926) (lf 13423370312) (lf 1153035866970128452) (lf 999903581552459926)) (node (lf 614467) (lf 123155906297886) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888523) (lf 3252619) (lf 1153011674090078222) (lf 24740957888523)) (node (lf 26941055082509) (lf 810727101253910544) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 7896071250339426730030) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 16845766704) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 10200834072) (lf 8560226081394077073430) (lf 114910844559501)) (node (lf 64324987412517) (lf 963853888912719896) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 12214435894) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181884660) (lf 1130538757541249062) (lf 17181884660) (lf 17181884660))) (node (node (lf 118208171548823) (lf 819750800632234030) (lf 130857453863016) (lf 118208171548823)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1130494775062216712) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 1130533262801600592) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 81373255860236) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 963886874261880899) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404162) (lf 1144013269854748716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986798631) (lf 1130493676355878932) (lf 7986798631) (lf 7986798631))) (node (node (lf 85771370446980) (lf 3441023) (lf 107762072190996) (lf 85771370446980)) (node (lf 25841409253391) (lf 9371729694952907980816) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124496039062568972) (lf 116559910174766) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896947) (lf 15973179502) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 107212853313564) (lf 107763280150566) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7822239225953552613400) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 954868679756578880) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884494345342271550) (lf 1107982275759226928) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 1153030367264423972) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 954848888547278876) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 1130538755527983112) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260709) (lf 140753326931995) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 8707529810309797806088) (lf 1204357)) (node (lf 237595) (lf 12214362166) (lf 8560172052492199690288) (lf 237595)) (node (lf 8523341871) (lf 8264925058224903012382) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1062934733606715404) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143287027277830) (lf 3260771) (lf 1153011673955860492) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 17046683715) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 13422362668) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908967) (lf 10403102742) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911367) (lf 107212048007184) (lf 90170020102166) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 109960827043856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 109963242962996) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443416757) (lf 1062939682415673380) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190661) (lf 963859941058854942) (lf 13959299128) (lf 99516071190661)) (node (lf 100617327796375) (lf 139648178307096) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145536024) (lf 123158724870216) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3260675) (lf 1130517868833275972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 135249057988616) (lf 2483101701)) (node (lf 990895282651873420) (lf 12885450816) (lf 1107993268392067128) (lf 990895282651873420)) (node (lf 1441187619047702576) (lf 109961766567966) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 747682759824424974) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3309935) (lf 91268994875406) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 85771570872336) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 98967723868206) (lf 7047028745) (lf 7047028745)) (node (lf 59930564993069) (lf 1130531059885998102) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035244958226898321416) (lf 864780748853870616) (lf 7231916392896497319958) (lf 10035244958226898321416)) (node (lf 92487031301390908245950482) (lf 85772107743256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 7822284278442500816950) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 891803996086911014) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830836387863) (lf 10939367468) (lf 127556637229126) (lf 47830836387863)) (node (lf 1405158271937314840) (lf 7084333436405832597532) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056403) (lf 139653010145376) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 1130531063107223622) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 8560181037701221892104) (lf 13221666949)) (node (lf 319523) (lf 116559171977292) (lf 1153035867104346182) (lf 319523)) (node (lf 1663171) (lf 819750793317302316) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 3187075) (lf 1153029266276384782) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 79169937834000) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12175328511995280900106) (lf 7822320302841473335342) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1648378493627318318) (lf 13154607172) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7674638247921714299016) (lf 1143997876692082712) (lf 91270471270436) (lf 7674638247921714299016)) (node (lf 64325255864357) (lf 7084333434206809341976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 9371900852629469298742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 1130511270421233712) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 107214061273134) (lf 134156257230956) (lf 100615985488019)) (node (lf 1564827) (lf 8264961085922410414108) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 1130511267736879112) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 1130538760359821392) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 675616913677795340) (lf 13355786375)) (node (lf 125906229436549) (lf 14228676692) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 954863182198259756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 1130500273425743892) (lf 15638257863) (lf 15638257863))) (node (node (lf 17043571204103) (lf 734170311808974864) (lf 129752305074196) (lf 17043571204103)) (node (lf 61026049777679) (lf 8264952072126085890064) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988999) (lf 123156980039726) (lf 14966988999) (lf 14966988999)) (node (lf 16443662515) (lf 16846323828) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 10469531676) (lf 130853024677926) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 864774696439644184) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951382) (lf 1144019866924712000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310388927) (lf 108862053597240) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910037) (lf 12080021539) (lf 1153018272770555942) (lf 1677910037)) (node (lf 499765) (lf 7896161312436369653788) (lf 499765) (lf 499765)) (node (lf 140752589668572) (lf 1130484879725854732) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211559) (lf 1130538762775740532) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 6124949611188743929864) (lf 548869)) (node (lf 1677893641) (lf 864791194952532022) (lf 1153030367398641702) (lf 1677893641)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 747682759690207244) (lf 942181) (lf 942181))) (node (node (lf 13355901063) (lf 3539291) (lf 96766418878476) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 14362632278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 900825483422728236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448974183116652550) (lf 107212047745040) (lf 9002758786880050085908) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 7822239221555506102288) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 8264961099116549947444) (lf 13624729743) (lf 13624729743)) (node (lf 7852679253) (lf 2097403) (lf 7852679253) (lf 7852679253))) (node (node (lf 83417800140907063963435012) (lf 810737553727979550) (lf 107763951239216) (lf 83417800140907063963435012)) (node (lf 31339772796951) (lf 7822320290746845429784) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167561) (lf 9371909865326282195008) (lf 5839167561) (lf 5839167561)) (node (lf 9408965512754617893054) (lf 138004547862584) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335431) (lf 3424565) (lf 7305586267904576503816) (lf 1335431)) (node (lf 1269899) (lf 900825483422752832) (lf 8560226095687728234544) (lf 1269899)) (node (lf 17114341567) (lf 98966650126366) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 1107970729880502284) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3260777) (lf 882782497342423052) (lf 110511187370119)) (node (lf 11879620745) (lf 7379382255796850196496) (lf 11879620745) (lf 11879620745)) (node (lf 4899528713) (lf 963886874261880876) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 1130494776001740822) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 9664225296) (lf 108861718052886) (lf 1187857)) (node (lf 35737416605713) (lf 116557896908816) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 12080218164) (lf 14027399313) (lf 14027399313)) (node (lf 69826975260727) (lf 1130537657895387172) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136348821) (lf 1144003926154002462) (lf 16509747256) (lf 117110136348821)) (node (lf 1107989974220161190) (lf 810733698323677212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297153620230170) (lf 1144031961552699468) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3514795) (lf 1071964473856475204) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 8707610875103090622472) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 109964249628744) (lf 8707755023276515573828) (lf 10551960982613777399830)) (node (lf 1153027620231151792) (lf 1144001175227039774) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3195253) (lf 114358739402766) (lf 9597722763)) (node (lf 1053937981793255562) (lf 6715326490739862650896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912455614601) (lf 7896026214343152943150) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 140747891458070) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015053) (lf 89620398833688) (lf 882787994900561942) (lf 97316511015053)) (node (lf 16308953267) (lf 86871619387416) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 900819986133090358) (lf 7852433429) (lf 7852433429)) (node (lf 140204310192311) (lf 1130531060959739942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517438318590189256710) (lf 123156241842220) (lf 127557308317776) (lf 84023517438318590189256710)) (node (lf 516139) (lf 95667980976156) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 698139315229851656) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 1098987171132375110) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 1153035862943596552) (lf 2617319431)) (node (lf 1400995) (lf 117660831105100) (lf 9003074085033454960744) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1144009971319816236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 140747018035214) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 82473304375316) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 6715398548333900709904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 954858784151928878) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 13959913552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 810737553593761820) (lf 129753378816036) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 95667712540696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7986667591) (lf 139650191573046) (lf 7986667591) (lf 7986667591)) (node (lf 25502253116) (lf 1044931880975925296) (lf 25502253116) (lf 25502253116))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 135256305746036) (lf 118209782210711)) (node (lf 1400987) (lf 7896071240443822080028) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1044920334828765192) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1099005862830047336) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 7674476113383164837896) (lf 155659)) (node (lf 84122774184073) (lf 900827140072210486) (lf 891809487940681776) (lf 84122774184073)) (node (lf 4362592303) (lf 86866519228446) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 137998104985612) (lf 843843) (lf 843843))) (node (node (lf 40133315338247) (lf 3473761) (lf 114358605185036) (lf 40133315338247)) (node (lf 12282290311) (lf 1144031961552699459) (lf 12282290311) (lf 12282290311)) (node (lf 15503909063) (lf 1008911876090232876) (lf 15503909063) (lf 15503909063)) (node (lf 1621353597059760200) (lf 1130533258775068692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365063) (lf 810727102260609040) (lf 7305703368091958116372) (lf 87420906365063)) (node (lf 131403384971407) (lf 864770298393133072) (lf 131403384971407) (lf 131403384971407)) (node (lf 999913480043151502) (lf 7896071253637961613364) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852564533) (lf 90170355810340) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 864777994370547742) (lf 129754184122416) (lf 117108257235091)) (node (lf 65424767508503) (lf 10201169944) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839069209) (lf 954873077803089992) (lf 5839069209) (lf 5839069209)) (node (lf 17248821441) (lf 138005084799032) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3178809) (lf 96766150443016) (lf 1597579)) (node (lf 1279055281468424212) (lf 954868679756505152) (lf 1153051258790969392) (lf 1279055281468424212)) (node (lf 12819226783) (lf 8264961087021922041886) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1130484879860072462) (lf 1925283) (lf 1925283))) (node (node (lf 10268778629) (lf 3195245) (lf 8707800028486463782924) (lf 10268778629)) (node (lf 96768164659336) (lf 6641530507245635469328) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 1144031961552699436) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 137998776074262) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 734172511369134104) (lf 134150485868566) (lf 26939175854089)) (node (lf 106114751783057) (lf 9371954874934276915216) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 116560312827956) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 140754334023716) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957885309074) (lf 98966985670700) (lf 127556503011396) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 85767007600668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 117661971955796) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1107993270875504708) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1062924286098341896) (lf 10000343173)) (node (lf 122606218043535) (lf 963880284506996808) (lf 8707800059272789360708) (lf 122606218043535)) (node (lf 140750441906352) (lf 8265105202209998159902) (lf 140750441906352) (lf 140750441906352)) (node (lf 16443580645) (lf 936833944174329870) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3162487) (lf 134149948997646) (lf 13624270987)) (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 7379562416274619760686) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941738) (lf 11141341222) (lf 1941738) (lf 1941738))) (node (node (lf 114910844559503) (lf 954846689523949592) (lf 8560172038198548529174) (lf 114910844559503)) (node (lf 31339638579221) (lf 864774695634173976) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 954863182198439990) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 1071947981182058534) (lf 17249001705) (lf 17249001705))) (node (node (lf 118207768879251) (lf 1597484) (lf 135253889826896) (lf 118207768879251)) (node (lf 1564861) (lf 7822230220953321111580) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 16845438984) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 1044949473161969744) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764852231) (lf 3244369) (lf 78074720927756) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 1597516) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 954862082686615596) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 10403086356) (lf 7449927751) (lf 7449927751))) (node (node (lf 702640716170477700) (lf 3359103) (lf 91269397528596) (lf 702640716170477700)) (node (lf 26941189316623) (lf 7895990169053459496976) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1144009971320061998) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 15838576667) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 900805692213452828) (lf 17181212708) (lf 14161191059)) (node (lf 103915996881045) (lf 7822230218754297856024) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 8265042170506912530496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640382) (lf 1071953478740197424) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026205551489900690) (lf 900818886352986164) (lf 1153018272636338212) (lf 7896026205551489900690)) (node (lf 1548349) (lf 900805692481929244) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1071941932593037320) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1071986464089030764) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 78074452492296) (lf 77978150488493595035746308)) (node (lf 84122707067016) (lf 963870386754863158) (lf 140749299974192) (lf 84122707067016)) (node (lf 4228309023) (lf 6715398556030482104350) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 936833944040112140) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 135249326424076) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 954873077803057196) (lf 44535120453701) (lf 44535120453701)) (node (lf 197919140266056) (lf 1130537656821645332) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 96217938911371) (lf 864770297789153296) (lf 8560226080294565445652) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 9371810759746200797200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 7822320306140008218676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662517) (lf 891802896575283236) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 107212987531294) (lf 17181311024) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 8265105198911463276568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510157849) (lf 116561655005256) (lf 6510157849) (lf 6510157849)) (node (lf 3195139) (lf 891820488761327684) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3359035) (lf 114358336749576) (lf 1089541)) (node (lf 846763051944411276) (lf 1008911880586788928) (lf 936856480001851448) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 105563719991326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 16845488142) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3211631) (lf 82472901722126) (lf 110511187435657)) (node (lf 127555161342088) (lf 702640711807500304) (lf 127555161342088) (lf 127555161342088)) (node (lf 7047094345) (lf 7084360467899201519662) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 936833944711200790) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 6494001593950499291158) (lf 44531361882121)) (node (lf 3691421747) (lf 6641530511643681980440) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 139650057355316) (lf 16309199059) (lf 16309199059)) (node (lf 17114783975) (lf 137999849816102) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 105557613084716) (lf 135253084520516) (lf 1237015)) (node (lf 35737953542169) (lf 1144000075715149852) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 123159664394326) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 936857584546742342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8707745983091911983112) (lf 11074117765)) (node (lf 999903581552459918) (lf 1144024267454660680) (lf 1153055658179723332) (lf 999903581552459918)) (node (lf 680003) (lf 9371954882630858309662) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1062934733740933134) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3277175) (lf 7674593210272011567118) (lf 42333143932939)) (node (lf 59926672416805) (lf 819734300642869264) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044945627757707400) (lf 8265006131814288850990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324271) (lf 458779) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114910844559497) (lf 10939990040) (lf 1153035863883120662) (lf 114910844559497)) (node (lf 64324987412501) (lf 10200907800) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1144014369366573110) (lf 134704470204565) (lf 134704470204565)) (node (lf 16510779624) (lf 96760781733915) (lf 16510779624) (lf 16510779624))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 134155988795496) (lf 100615582834823)) (node (lf 2056381) (lf 819740899189112860) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 792718755695558664) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 1071971070926241872) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 8707529812508821061644) (lf 9597689991)) (node (lf 12148056197) (lf 14227767331) (lf 12148056197) (lf 12148056197)) (node (lf 954873085387358340) (lf 864791188308672556) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 747682760227078164) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771571798148) (lf 3473791) (lf 108861583835156) (lf 85771571798148)) (node (lf 61026049810471) (lf 7379508356586416799760) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124497688531337228) (lf 9371900848231422787630) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13651122103080490516530) (lf 16846274670) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1220629) (lf 954852741669879836) (lf 108862791794726) (lf 1220629)) (node (lf 846776247694688404) (lf 7896026202248525037592) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 963875879145537600) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 1130538758212337712) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1253401) (lf 954862082686738484) (lf 8707908128071660404772) (lf 1253401)) (node (lf 532541) (lf 963856087936237596) (lf 532541) (lf 532541)) (node (lf 141302345474257) (lf 140754333794312) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309861) (lf 1099009161364930670) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1153002877594271752) (lf 1335429)) (node (lf 253979) (lf 13087719478) (lf 8707746005082144538672) (lf 253979)) (node (lf 8523341855) (lf 95668115193886) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1130533258238197772) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143287027277828) (lf 3309923) (lf 1153012773467504652) (lf 9740205143287027277828)) (node (lf 15637733541) (lf 17047249022) (lf 15637733541) (lf 15637733541)) (node (lf 5436416071) (lf 116553870311468) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 16845553686) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480967) (lf 954842291477176336) (lf 91269531746326) (lf 10671480967)) (node (lf 1450033) (lf 1008885487811264528) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 9371846808334429126708) (lf 53331750395921) (lf 53331750395921)) (node (lf 134705544077493) (lf 1130533259848810532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235077) (lf 963857187447791646) (lf 15570108472) (lf 117108257235077)) (node (lf 135801968418967) (lf 711654505984540700) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054011318296) (lf 139651399532616) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3285391) (lf 1044942876092203076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 17180983304) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 1144019869408149568) (lf 140750642249784) (lf 8117414155484147122316)) (node (lf 1441187619047669808) (lf 9371846796239801221150) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 1130494775464869902) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3342703) (lf 96766553096206) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9371648630159615164432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 7084369475098456277038) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 1130533258909286422) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457605750796) (lf 864774695835664408) (lf 7305703369191469744150) (lf 10035389090457605750796)) (node (lf 12282405043) (lf 6420178589958019465240) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 7896071254737473241142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 1130512369261789222) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 5100822572) (lf 129755660517446) (lf 47832447000599)) (node (lf 516157) (lf 783712102170083356) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 698134917183275016) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 1062958374113345606) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8707754990291166740488) (lf 13221798021)) (node (lf 352291) (lf 116553870311491) (lf 1153055658313941062) (lf 352291)) (node (lf 1728707) (lf 95662612267052) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1098963530759962638) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932933) (lf 3219847) (lf 9002947934765865107470) (lf 42333143932933)) (node (lf 90673421238059478307651620) (lf 954842291477250064) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 7896107279136445759534) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 16845930564) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845489248256140) (lf 1144021517937393688) (lf 96768029491236) (lf 936845489248256140)) (node (lf 64325255864341) (lf 7379481339386699038744) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 8265105215404137693238) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 891809493645049904) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 963865988708352046) (lf 135255768875116) (lf 118208171532435)) (node (lf 2056383) (lf 100066027552796) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 891797947497889800) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 1062977065811017832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 8707538819708075819020) (lf 10134610055)) (node (lf 1026919682161262724) (lf 1144030864524427348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 963870381587218476) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 85222083723284) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 734172510832263184) (lf 134150351650836) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 98965710602256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040730823) (lf 9371954891426951331886) (lf 16040730823) (lf 16040730823)) (node (lf 16577880275) (lf 16509747227) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 13087506460) (lf 134151559610406) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 7822284261949826400280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 7896161332227578953792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106334) (lf 138001997414456) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759301641) (lf 12080930868) (lf 882796790993584166) (lf 31337759301641)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 698140415009931276) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 140753864188020) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 630578718380752904) (lf 90119)) (node (lf 3825410069) (lf 864791188510081078) (lf 1153035864956862502) (lf 3825410069)) (node (lf 12685058205) (lf 139648446742556) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 1130494775330652172) (lf 827459) (lf 827459))) (node (node (lf 13356032135) (lf 3318163) (lf 9395699724) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 14362001475) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430052551) (lf 105558217064492) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 936833944576983060) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 783715955024183312) (lf 9076545763175022510100) (lf 87420906365067)) (node (lf 131403519221927) (lf 8264961079325340647440) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 100067638165556) (lf 14966907023) (lf 14966907023)) (node (lf 7852679221) (lf 747687708499165220) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840614172431630340) (lf 810734798842003486) (lf 108863462883376) (lf 83418980840614172431630340)) (node (lf 65424767508531) (lf 109961363914776) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839167513) (lf 123158187999296) (lf 5839167513) (lf 5839167513)) (node (lf 17249067233) (lf 130852286480440) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597575) (lf 3359031) (lf 7674521149379438624776) (lf 1597575)) (node (lf 1286173) (lf 105564055633984) (lf 8707800048277673082928) (lf 1286173)) (node (lf 12819292335) (lf 9371756724247253647390) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1130538755796418572) (lf 1892515) (lf 1892515))) (node (node (lf 13490004103) (lf 3309929) (lf 936825693676175372) (lf 13490004103)) (node (lf 15637815461) (lf 83572547584016) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 14227767340) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 792718756635082774) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 13087408144) (lf 114359276273686) (lf 9346855575561)) (node (lf 1369121227842879504) (lf 9371900831738748370960) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206673) (lf 1144013269854945332) (lf 15101206673) (lf 15101206673)) (node (lf 69826975162455) (lf 1107975678689460260) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283269) (lf 1144001175226966046) (lf 2097208) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 819740897712635932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 15033172044) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 1130534361507938372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 1153012773199069192) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 954873077803057219) (lf 9076689904751377694788) (lf 10551960982613777399822)) (node (lf 140750441922748) (lf 7896161313535881281566) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1130511268139532302) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3228021) (lf 127552879132686) (lf 11476770955)) (node (lf 26941055131685) (lf 7084261372214724771856) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906717924) (lf 11006148635) (lf 15906717924) (lf 15906717924))) (node (node (lf 114908697059469) (lf 83567984533528) (lf 936831191234314262) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 9371657641756916432920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 1062940778772611099) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84023517546404981246148614) (lf 360483) (lf 129756331606096) (lf 84023517546404981246148614)) (node (lf 516123) (lf 9371729701549977747484) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 1130485978969063432) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 1130537660177088582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 8707908112678497615880) (lf 4764803079)) (node (lf 1466531) (lf 622627) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 864790088797028396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 698140415546802196) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 3473789) (lf 6493929535256949604372) (lf 86321394720907)) (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 963865983540887598) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 16846028880) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 819744752848519196) (lf 130852890460196) (lf 3422740499)) (node (lf 93091568025198314593222676) (lf 9371729699350954491928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839052823) (lf 900825483691229248) (lf 5839052823) (lf 5839052823)) (node (lf 208914994790460) (lf 1130531061630828592) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 17181868148) (lf 118209782145159)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 1130531058946473992) (lf 2089183) (lf 2089183)) (node (lf 3473695) (lf 1130537662458789992) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 8707493781512778776584) (lf 548875)) (node (lf 84122707067016) (lf 100060658950198) (lf 936845484885475376) (lf 84122707067016)) (node (lf 4362592287) (lf 963857187447603230) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 882790748511567884) (lf 876611) (lf 876611))) (node (node (lf 40133852209159) (lf 3490145) (lf 127552744914956) (lf 40133852209159)) (node (lf 15503646887) (lf 1144031966183538774) (lf 15503646887) (lf 15503646887)) (node (lf 14430036103) (lf 12885426220) (lf 14430036103) (lf 14430036103)) (node (lf 197919140266084) (lf 1071941933398343700) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96217938927759) (lf 819744752043212816) (lf 1153018271562596372) (lf 96217938927759)) (node (lf 131403384938639) (lf 7822284257551779889168) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074081079438) (lf 8265006135112823734324) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852433461) (lf 137999715598372) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 878307491057238046) (lf 130853695766576) (lf 99516339626131)) (node (lf 65424633258023) (lf 1143997876692156440) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510256201) (lf 1008916274136842312) (lf 6510256201) (lf 6510256201)) (node (lf 141304291655872) (lf 135250333057080) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1335443) (lf 3211577) (lf 9127264264) (lf 1335443)) (node (lf 1279055281468424204) (lf 954870336271843392) (lf 1153055656837546032) (lf 1279055281468424204)) (node (lf 17114325167) (lf 100066161770526) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 698140415144149006) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3244397) (lf 1153035863212032012) (lf 110511187370117)) (node (lf 127555161342116) (lf 6715317483540607893520) (lf 127555161342116) (lf 127555161342116)) (node (lf 7047028805) (lf 15033172012) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 882790749182656534) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 711652308504789016) (lf 135249997512726) (lf 44531361898505)) (node (lf 12953460881) (lf 139647641436176) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 117659824472116) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 792724804284579878) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230218758660702340) (lf 98960543219756) (lf 129755526299716) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 954848888547016732) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 9371909876321398472788) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 1130538759554515012) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 140746615619592) (lf 11074084997)) (node (lf 855771350710796430) (lf 13423108168) (lf 9002947964452679057476) (lf 855771350710796430)) (node (lf 565315) (lf 117658348077086) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1130517865209397262) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3211639) (lf 135249460641806) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 9371657637358869921808) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 864786791067549742) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906717924) (lf 16845684774) (lf 15906717924) (lf 15906717924))) (node (node (lf 97316510998665) (lf 963853888912908312) (lf 1153029266813255702) (lf 97316510998665)) (node (lf 64325255864371) (lf 83567984345112) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319253) (lf 963870381587398710) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248985321) (lf 1130534359494672422) (lf 17248985321) (lf 17248985321))) (node (node (lf 87421443301511) (lf 810743593928343587) (lf 17181573200) (lf 87421443301511)) (node (lf 1548467) (lf 7896017197248293535772) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 738675560167014408) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 1130531063778312272) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 1152999579327774732) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 139646433067075) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 1008905279020367916) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 16845537300) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174300680324) (lf 3383707) (lf 96766955749396) (lf 79174300680324)) (node (lf 61026184060967) (lf 8264925050528321617936) (lf 61026184060967) (lf 61026184060967)) (node (lf 12248998395249496195084) (lf 7896161322331974303790) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986913395) (lf 15838961772) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 96768163708966) (lf 12013723795)) (node (lf 134702859460773) (lf 98966247473176) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 109964048269376) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884563509310) (lf 1098975076504469552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7896026202252887867526) (lf 98966985867316) (lf 7305793448880598712356) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 7896107269240841109532) (lf 4362575925) (lf 4362575925)) (node (lf 6510338129) (lf 1130534357481406472) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 1130534364192292972) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 5534689829625983565832) (lf 1106053)) (node (lf 10268885128) (lf 963870381587324982) (lf 7305793455477668479024) (lf 10268885128)) (node (lf 8523341879) (lf 783713201681711134) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1044920335097200652) (lf 1892581) (lf 1892581))) (node (node (lf 9740205138888510980100) (lf 3195235) (lf 17181016076) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 963880277192015916) (lf 4899528773) (lf 4899528773)) (node (lf 197919140249672) (lf 1130538756333289492) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10671480971) (lf 79169937760272) (lf 1153035863748902932) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 900799095412162576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 1130512369127571492) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 954852741804097566) (lf 13153894456) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 117657945423896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054145634328) (lf 9371900862525073948744) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3219847) (lf 1130512371275055172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3391803) (lf 127552476479496) (lf 872488965)) (node (lf 990878240020267148) (lf 12885426211) (lf 1044942872669356088) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 9371810767442782191646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 738675560569667598) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490069641) (lf 3244399) (lf 1153003977508569102) (lf 13490069641)) (node (lf 127555161325704) (lf 7822122127965194256400) (lf 127555161325704) (lf 127555161325704)) (node (lf 5436416009) (lf 810743595539005486) (lf 5436416009) (lf 5436416009)) (node (lf 7315742797) (lf 1130517865746268182) (lf 7315742797) (lf 7315742797))) (node (node (lf 44533509398541) (lf 819744752580083736) (lf 7305658333195195957270) (lf 44533509398541)) (node (lf 7717953587) (lf 7084252369413516525592) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 7379562420672666271798) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 882796796832153638) (lf 17114783959) (lf 17114783959))) (node (node (lf 17044108140563) (lf 109962102112300) (lf 17181474884) (lf 17044108140563)) (node (lf 1405154423445291032) (lf 6641611578635998052380) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826971) (lf 9371954913417183887446) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1130517868967493702) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 1153029265873731592) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 1144024264971190339) (lf 8560226107782356140102) (lf 8191210140077751713934)) (node (lf 1614019) (lf 139648580960286) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1130533258372415502) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 3342711) (lf 8707655914397899292686) (lf 24740957921293)) (node (lf 59926672416781) (lf 864770297587662864) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 105564793733166) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438291503) (lf 2056248) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792713258540826760) (lf 10201096216) (lf 8707908120375079010326) (lf 792713258540826760)) (node (lf 33538930286629) (lf 1143997876691894296) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364932) (lf 7896161326730020814902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17181884648) (lf 138000520904752) (lf 17181884648) (lf 17181884648))) (node (node (lf 118207768879239) (lf 900815593925050414) (lf 135255500439656) (lf 118207768879239)) (node (lf 1564851) (lf 7822239228152575868956) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 137997836550152) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1098992668690514000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 1153002877862707212) (lf 10134560903)) (node (lf 15369412773) (lf 14228414548) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 900819985864507436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1130494775867523092) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3506559) (lf 114359142055956) (lf 1171471)) (node (lf 61026049810447) (lf 810727102864588816) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027415751) (lf 117659421818926) (lf 14027415751) (lf 14027415751)) (node (lf 16577896691) (lf 16375513115) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 10469269532) (lf 114360350015526) (lf 15944596496403)) (node (lf 1098981675319574692) (lf 8264961083723387158552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 1008911876090331200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358953151) (lf 107762541953080) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 13745439023113) (lf 963869282075697204) (lf 792724797640802342) (lf 13745439023113)) (node (lf 4094074925) (lf 10469605404) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 698136016963354636) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 1130537662861443182) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 82472499068936) (lf 1597573)) (node (lf 1286299) (lf 1144014369366499382) (lf 1153029268558086192) (lf 1286299)) (node (lf 12953575607) (lf 9371729702649489375262) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1071941932861472780) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3178857) (lf 7674638245168773726220) (lf 84122371432583)) (node (lf 11879637129) (lf 5756068777307456864272) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 117653516156972) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 738675561106538518) (lf 1908965) (lf 1908965))) (node (node (lf 11745222791) (lf 954842291477438480) (lf 96767089967126) (lf 11745222791)) (node (lf 35737416622125) (lf 9664299024) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 954862082686812212) (lf 53331750363153) (lf 53331750363153)) (node (lf 1103514964915290292) (lf 1071946881670430756) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 10940039198) (lf 15838576696) (lf 117110136316053)) (node (lf 105015642742935) (lf 711654508132024348) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 14227767372) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 1130531062973005892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8707601867903835865096) (lf 1409392645)) (node (lf 1302559) (lf 1144019866924638272) (lf 1044949469739221048) (lf 1302559)) (node (lf 1441187618913452080) (lf 954849988058906654) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 792718756098211854) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3482023) (lf 9529917454) (lf 1006739467)) (node (lf 11745452171) (lf 711647908914774032) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 7379517380278345973806) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 1130534358420930582) (lf 7315693613) (lf 7315693613))) (node (node (lf 10035389090457605750792) (lf 878307490654584856) (lf 8707655918795945803798) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 6641539518842936737816) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 936839992360697894) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650327059) (lf 13086851116) (lf 134153707094086) (lf 30238650327059)) (node (lf 499763) (lf 7822203199355556839452) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 1130480481410842632) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 1130533262130511942) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1153030365385375752) (lf 1105927)) (node (lf 417827) (lf 116561319460940) (lf 8707908152260916215888) (lf 417827)) (node (lf 1613893) (lf 954858784151683116) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1130537656418992142) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217674757) (lf 3375485) (lf 9076734911060837531662) (lf 42334217674757)) (node (lf 90673421184014633310388236) (lf 1008885487811002384) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663115) (lf 8265042160611307880494) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 13288128539) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936845489248256136) (lf 89620667007004) (lf 11006312484) (lf 936845489248256136)) (node (lf 64324987297813) (lf 783709903146827800) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 117659958689846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 1130512369932877872) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 11678277678) (lf 17181802604) (lf 118209782145171)) (node (lf 1466539) (lf 7379562406379015110684) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 1130533264412213352) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 1153003977374351372) (lf 11208351879)) (node (lf 1368103) (lf 1144030862041055299) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 1008906378532012076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 137998641856532) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 711647910458277904) (lf 135249863294996) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 9371756716550672252944) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027382927) (lf 139649654702126) (lf 14027382927) (lf 14027382927)) (node (lf 16577880243) (lf 16510050422) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 1144000075715338268) (lf 135251071254566) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 7896071238244798824472) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553853078) (lf 116561118134336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106302) (lf 114359611818040) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1677910025) (lf 12080144436) (lf 7305793449980110340134) (lf 1677910025)) (node (lf 499757) (lf 9371900838335818137628) (lf 499757) (lf 499757)) (node (lf 140752589668560) (lf 10403020812) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 5239505895649074839560) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p39308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4e04b87ef8fde4d4646e87aa9147228c40ec8d310394d3e3488285269b4a4444f481991b620629a5c45109064d2604b934790ae236c3d453459f1a0d6474a534391ca21be46c886ea683014423c533f8c661d7437e85c2a67b0f2c420933b91de20d299cc40d086d4cde1f9843888cb113c232533588a211fa999c8db10ad4cc612c826ea65f01dc05d46f98eba1be2996c44f0c7612ac232532b8f6e1fc2994c5db0bf11be637c85c2a64f0d6431e804504e14c8e31d84af0d254c5e1db87f911b620b2988d311026e04a48625311a0da04c484652e582d206aa07ac5eb08621e0a078c0f1003203d2971c51d02794a5e2149296a5b7087420a81b904894726212875b0e5e1e243c0519b881a4c5a8bbc3ff0d861d92893c3f50b9a22962f8843b1063223c448884884a70884129444d8bba1d6c3c584250f0508b610d8545045906ce26e875f0bce1b743c183d90d6506b60d6801b0365112e22683cd08951f2602d84748f2f14ec3cac4ff0af11e1600a87970f290e7e06480ee860b17c43b8830391da2222046c42f2239022e32784728013018c032806700c20494046808b0266002418190c3224a461c8ba8305073e19843c2479d8c7a09ba3c2c2a123760a648b0878523310e7e02f82a12376098c14b919905320e848b091c10c7a19941cf4303826a018c0308303224e13fc85a4303826a019c03083030f3a431497291c88f3b0c0c03084ff09fa432a181c009026604d4045808d024a01940308303231243148bb83050542471414c86632336458c3c2c63d073f1a4c452879d10620ee4219833086070194030931106064b8c15084ff218d0c0e988800901160234032806106064b8c331868b0da6116402f868925ba0e841cf84ff1c6a38cc85f90cf0f92124427b84fb0ac615c43c285c286074c44004808b011a019403092e3060a38cc71a83030d12198c34586d308b2017c85f87c9092213dc27d85630aea15c42e190cf0f0b1e1499183b908661d5c2fa878e8f9312f486092db053242e23bfc42b0efd1e863d087c88aa30e9c2bd833d0a6606c22a5c54b0aa2170a992c6630d294c8e41688310f261e7446688a50e5a181434952ff8016000497f5321868a0faa98fc71b0ea94c7622c84c30cf6124298dc33d07494c6602d81aea62f0fd421d5313a60620ba97bc8db113d21e63ce88790b3144763ad87848db322e441840098266018c032806100be0e0400486d9216a447488f830525b900261c08133011a0194033806100be002400090c3230e45d41828263052e185c31086610cfa0a648dd91610c7a1a4c45087970fde09bc16c86cb23791b6609a806500c21b648bb92e389fe42ea36cc381026604d4030805f25ba1b648c4830521891b6602f838125ba0b9c3448459026604d4046806500ce018498992f7097a12442ba92e309fe13f486782a12196431c36c90c9262b195436853138702017c96e808d00c24c44183830505420a6486590c725b642e2988c133026a019c03092e2a61f115c23d530d88ae098402e8032a617225434947c591ba1f12459c8db11654c2627b84fb0ae2170a983ce5b1cb2170a44ad30311411c9632e805d08ed1b66335800b001218dc3528693113e1e4c44a88b30c2a1c9436c4853910e214a982c877260723743f74b858a862e12980c05906e606ba96dc6630c76002400092db0d26036c3fbc8a904de1e8e3d187f6819f089406752ff8c761a4c95f8466a5fb036406d8bb2a5f722e443c52ed89fe13f418b47a78fd617c43d388928fc34bb43f052f98da60c5a97bd0c1230a0c148b952f58eb60a5c34186870f094bce1318296a5e305bc0f452ef82d207a2976c8ef11114bae0d1819100654ba60c6819d006508e62e48238a5cf065401952e58a0214248dc52e3a31242f427f9186a5c317a4110812104a94b7e3ad85e70dd21e0a96ec2630d120a5a428c8510f6f234c3db52db8cc64b0a96ccda70f1635e2967c21f259d1f1e45c87c6915f234c45752d791ba213a96ac00b000219043628465115e234c42852d38fae222a404c8e310114b46470888a90e7224443952cf880a08ea966c853110e1fd2965c6a109b14b2642788dd10ed4b1e41288d90fb14b160e982168eff1d6c3bf52c38016000431d846525831a4c95fc84f11ba228295ec6ab0d914aee1948442a573209446c88e4a56f1e9447452b591da237a1d6c3ad07be0c6a959c26504ce0faa958c1d904214a6e205929aa55f4a8421c52ad90861f5e47187d6a5574a8421b52a982360952953c45b08ba170a952c1750e06156a951c21b04594a864708842a53f101c0cb843ea53b08ec11b8407035d4a6e19a8398a533067c10c52978442074412952958cb211e2949c7ed2523236c3fc528f81fa42f2946c8f9086e212e3d3884aa5171e4c44a8614a513028c0ea821691eb23d440ac8bf102920464778810a50f05a4019528584420952941c5330ab5238647188e0a503210493fc8ef0fc149f647b87e991221fa2476c8ef11d949ee1e783a4a4f3100c22152778c2a227c46d8894a4eb23b44778840a4e710341f9821b063e10ec06b8849045e1e963d287dca4e304f43dec7d711c61ef211cc21f033208e221fc21f047110f621f83bd087949be10d83f3045949b610e85d1081e0912935c0b9043149a61d9840b0879499e35983e50b85) (ReplayFast.packedGroup 6 0x4d823e4c4570f91022e22b808a82e7088c0b947018eba1c02162c26505891df63ad877c8f031d6c3c047838eb61e0a11ac21f046908de10f8236847b087c11e427d84c209f223ac45708e91ace3af86b289231164248434784ce0d1a29ec45d0a790946110825084af088412b424f8442093aa44c4010ec511de22b847688e7115c239544b8bce512aa22c685288903d63ad80f4a5bb021c96e472588ae1c929eec3df07b20e9223fc66708a24f7423f54878a6615daa42c1c90065520e2579400850f19a412d9473050d520626f85c2a8ff16ac28852c980a2116432c84768b3b4f5c964859ca7a312bc9e8547d808e4f42a3dc5a725ef16ac28647f98cce1fe497b93a0a8f31954a0a47dd8fba0f2c448883aa8ef0d240d74803907e200a42bc5a90aed1fe612d84510ff2215c14384850702158c0f7534f84b60bbc9a7408d8bc602329c4c667271150060239323257e4f423e8d4010fa151d604e9473a69a1a4aa38c63b0cce4e2aa37c5e10af54f46227863b27a151b613182b2a8d74ab421a545988a25162a34c6f90b8605c429e455382da170a2a6c5530a99519e12d82fb0509119e2278466a8cb096c143541784b619a4a0b53eb84b6501c17d93eaa8c7199c9b25461824e025a9bdc08304c60e849bd545f8cce120aa2ec039040a0262a2dc119006551662b38484a7b3096c9ec54578cd24fb2a2ac0c90b85514e31d94518cc61a42a27c63927414e463d993910d2151369c887b2a8971ba40465449909e0262a23c16303f6071aa05d355012515ce2b9940aa88b11640428575092122d635288978db6185445a88dd112d4ede03793b6a8870034082544191aa22e43ff809ca87f016c23b542580ca5092456c411060b173c18240118cd61a9439688cf11ae237441f88970fa2185400881c68a272374456450f8a1e16cc289543d87164c5c04e47b991b61ee245bc8d3116d50ee16b864109da503aa1cc819064d50de36d88bd900620fc45e54358bce4a9a41ac8ef106a0f2aa19c69f0c6550c60b181fb0a86011c0c353ed84b64fb29f0c56727c150be41f87d0a85b192c95e448188a212029f0c4510cea4f84a15c38927dd50a602680baa84f1a8405d54258ce6027437794238e5a500440145618e7e0ea22aec55d0b521582a09c0732825508639f857c88f3115c23c53e1a7c2121242cc1050f762162a0fc5c9046d50762dc85b30aed206640c87f8a8370f4418847cb91b61f2aa0cc38d0e5918263048603282f0e24143541588ae015c23b5413a7ce4f8404e541180ce4fa69f48098813b096c04e540f8d4a1b12a06c6250c4e00ca9f0d3e110b9502e2b785c2a81319b436d54078cda120aa02c72f0c65500e03393e6a80320fc46b53ff91ba225c30a48cd91b62332001c003038d4ff601480f2a6cf096c032809d8ce64d9a04dc09b000202729fdc44f007a119a9fcc67526954fde3eb87e2a6a30b041f5484fa6a2213a9fac23103614fce01e93d6a7e3096c3398393050d4fbe12d8675050d4d5e12d81fd07124d5c04d53ed85da0a129f5c85d27c20a129f4c7b3107e217c9b053e788a219c42b28484a7cb016c10a53e3886217ac12948a99152200a9dcd31727714f864438800a7bf18dc34953dd8d264f6e999889ea7b30bbc14253d7889e19142a08466a6831a8426b457f88b213049a0457d8afa16c42bf53d58a6615ea9e9c6f70cb218ca9e8c54308cd4a5622b9294a79f018c0e3800301314f361c993b8915320fc454868e8ad719c42b58484a7974e8403388a7279302643d8c8870f610eae342807b09210ea61d483d707554f1e025814326fd4c9e12c9326a773096c9dc53c583de07b400d811101754f0e12d838b050e4d3434a53c18ffa1eee46987baa77f006c00b81e8a77b005c0f553bb84b60a149aa8098a77319a40378286a76f096c0b181f907120a1c0e387ff0f9f22e43e753b58a4e4ca21bfc7370e7207b20d3c275034e0dee1bf83cf06f54ece10e85cf083a1dbc93e8244a76317842438576a75f17149d6c5d90bf14eae0cc85c90ab54ea62ed85fca5bf10bc96f41f18412081487841ed83e2008c0f6477f8e721dfa8f3d1e722da0d7c88053a7a74e43c410090e4a74f081c0fd91208da305a40d446cd8b8a17e230cc6d10c321b329d2c0db22ee1b0c17093a391ce202e45f880a901f213440753a18cce1a4a9cfc2bb06014e7632e827c8a9b15342e1425587a60f342ef8254a737045c0194297885210b414b447b88ae197413e81a508f54e6621383a2a72f05a40f553958c2e186437553938f1a17fa9c8c83f11514e3e32a92bca71b19a4039938b8d264e263c9889e84df096402082d904dd4e1e0b481ae8fef199c349825905b201043fb5385834a0de29c1c0c502454e062f085c2a6ff0314077537d866a4cee1e5933b11bd4dee3438296a6ef169c9bb53798bb617e49bbc5ab0a15180622b85c508f517fe30085a70bfd20f61e5884d10794dd61cc88f391e620ae46c882aa5c310b4970423b843e08ea9b9c4210dd54dc62ef85f8a6df0314076536d844a087c076536b8a6a1c02462c8dd11894da63ba86eaa697019c9a5536787160a1a9b2c7a90f271e4c42b8482a6c7009431953618cea120e2288482a6bf11440398484a6bb1fcc464c8b911914d6e19e83eaa6b3098c3418632a6af0a1c9aad2910f51)) (q (ReplayFast.packedGroup 6 0x19a4a8055898bba1e02ac3c03d04125126a2493d6a7a300e4a2e884f27a153062a394c0ab0b00f44715583914e56063348692aaff19a49914785837e1e12403c835100e0b82abec039096254623b0c83511be1d82135c35904d5557e32e955eaaf7191c1af80932af31fbc13854778c9251daabbc5e525091bee37d8346aaeb1ebc36c83b6a7eb014c9fa55738f62024aab8c05708e955be096934aaadb18f4a9a556b8cba01749875569a992025aab3c667094e00ec31e955aaacb00dc9a546b18d620b12ab1c03d013153263d894c882db05b429e54518c7a5142985c63d0cc64c2ca9a5561a722518601b806128c1557e02e8478aabb00dc33181352ab74e4404b47c78f8e09c2aacc2fb293911ee23d80eaaaaf12f4a0a41f783ee02629c5c663271555563249518aaa7193c2649414a52b016c94a55518c8e54d2aa7c64f2a794f6633793d8aa9b19bc447554986b65522aa5c64908c954fe3378037024e54faaa4c64704e1528e32494a2aa8f0cf41d3554584e24c4e98983b68f8f1f1c0c355438cde0a12aa0c66f00ca04bca9fc2fb012e4d54142553d897e11daa9dc061280e4d1c04a5539893e1a42a9bd2c108c954b6035952caa6b01041699330aa67011ca98c35904e154be037838928c954b605f8129278154ae03986690c7612649c5552984e2225434a551d80921264a8e8270aa4f541c4505525867a109c1d348a3864e228c34a55238b4e15eaa90c1cd02e5547e2109278aa3b4c0c45093a0a70314cc9c0546f8a6651baa8dc5b10bf11e8e02486492a320d6442a87a304e154662a18466aa2f534c3f6469789461a5aa8ac359264e4c4c1dd5513a6161e72564cb19154a06ec5644879a8b2159c43c885aaa2319a4a87d3272a1b18f49855431808e113c0b193cb2861542e98188a10d1d54262f08576aa0f4c0c13855058bd2094a3e3c7c70fe5540e1c494c6aa0318f434954ff8cd2526aa3bc04908ce09c429f9476a93f19a4a4f482990520e62a7ec06528b90c3e18794fb8d064bcaa50d4a129290ee610083b8a9c3538499a545980e25162a7cc41f088953de405882090b301b4a0382f110b153d619e83748d471a8c36d54f3868a4daaa78c71b0e324c3aa77c5b70b821432a76c2f10db553ae2aa930ea9d3188436340c78d62031c16254e7884a1122a72c4230891214632080bf00860b5c072885108c9538e2ab81aea787108c9e1532d89ce4cb2a70d2fb10b5537ea3d93a8a9bb0f4411d541780de505aa6dc8390fa953662e28558a93f527ca2b54d78bda1e3aa6ac89f29a74ccc9b054d18bd64a1234bd36126661a5aa67d2d7299b228434a54cb8d56221aa64c8a70d29531e31d8286a98b064c0b954c38c721a4aa4ac043292953063228466a97f18ec46d54bd8852095a3ccc799020952ee02894b98c9e11da9e0c2ed278152de202843ea96b108c12754b38852093aa58c33f02e552be58481c316511e663dd8798a95b11dc23a86590ab51a5e44f86958d2e180c34a511ba2c2159c88d52958aaa4a52a55c07b25ed52a678a8f170b850eb621383aca94f15543aa54a58bd20942a51c4e908c9528695f949aa93f4d34a4d545780d6515aa4ec6690509526e31d8690a9331a04248527ba4f61112a4bc2c9069a2012a4ac4e92659524e3ac86f70ead52460368802a91f195423b548d82d24f12a3ec5b10b721432a3ac427074951a60738032a89f1e34225543f8bbe4a12a1ec5c7080e08eaa15c7870bfd50962e38236a78304149e0828490074d8433a82ed10be200c14253eba652176ca3f53e18c6e1a3a9e9c5e908624a129e5c7c700294f160f581ef08524f0e2f49284a7771d3c22553a5916e1b6a9a7c68909214bde33d8490a5eb4ca42ed92f6a5934a9ca3452a988ae50fa94ec4c125914a6e03e93c4a4cf19a49e148ef80ca4eea471c4a7279511ee130847a91bb087c94e48db8cd24d3a46cc66928e9235633693ea91a70194a1e48c180e64f8245fc3ff274922e613192f4913b1d7c933489b8946513a44cc06128ad22461c59424911f01949f6460980de1822443c45727a515ae228856a910b01cca15479d84b21e72120c21d0481091e10e824684db0964136427384b209ca135c25904d509c612c8270845f086c1174229843608a2115c21b0455118e227846288d3113c2344883875e4a6a124c21d0491091610e824484870874121428184b60a02242c45109090a1612d82848507096c1414881885a4aa2426c4af28f91fae42687ea8fbf21343ef47c1909a1f0241bc891106d219e448888e907f224443347b3907e1eca26dc88709b51e7e443879e90f7221c43d485d910e2172432c8bf10c91efe45f87be904b2364412482391c6208a402c8e3100920e64778838904f23bc413479b91721e6a43fc8b911a921b6469886c8677237419d47b591ba1ed23c8c8db0f211bd646086f48c2b227430a487d91361852430c8990c29169644285a4907722042d2483990fa169241bc8830b49208e43f85a489b7218426d43cb90760f2a410c8390795201641b83ca8677208419d479b90460cea15ec805057900563cd80148f331e6400a47918f2200523cfc79f0029507e10f941ea80f01b4a03548b8b8e4dc29f7c07327dd0eae22c83aaa8071294a01429784c60a5a9cec26127394dae3ae936a84df190c137536180e6) (q (ReplayFast.packedGroup 6 0x140411182252d760b5c4dd8fd109d6115c9868f3f1f6a00cc8b1867500e6187c13784770fda124c3c956bb8a02088c11296bb1c060b544dd8fd108ae5af64e48032ad771404111822504c24c340198fd114d95ae69aa8096ad67103c21c49bb844608944dd89bf00653f467e884eb09ce383a7e8ce1509da3e6272ac905044608947a496b30066098430f8e551f423f447de86751c36098478d82d3043e257c020861f137611dc06c849312024d2c05b8de89fa311dc26084bf056139567a482611e36386c16995a50fda26ec94884e91fa2395427e8fbc9cab19d40398e54ad6724147a48e1b08ae11647d08fbd008619d403996b31e360b4c32489bf266213a43f68fd1252239569f685011ca95ace7a484591f7a19d422b8fa100865acc7ee82a91bd204cc24d934aad673d2422c8fbd00e619d422b8fa1093218ecb5996b910ba120ab5cc0730cea08941108801114e515c14295391caa0b9c7e896b58296048ab59c68b05692416111822504c600cc22b84592d6a386c7d08fbd0086241478d829b053a37a47ee813309662586333934a920b115c7d08043043e0b4c4df896101b224147ee84571f42192402184591f7a0a8c6f4849b2d65241648284591f7a115c7d084990f3a26e43fa80b70f6237a4b5bc067012d5ad6b5882d513995ace0339352ad63116422b96b105ae2732b58c223043e383c7088e030c820a6c14e8e0b1b7a385c01e84b300ce199c34888a1114e4b5c3d88467013214fc0fa8203035637e24d5c223044a26ac4d48032ad5f0b5470156ad844a088c9868e0f006a013c02c8dbd1bf212cc34888a70f625ab41018e0aad5b0264acf80671bee5aae27f8e10ad53038411756a7833e0852b52c45d08b215e2b51d2af0ec95a862f2873f03ca15ea422c82b10891abe3af86af0b855a7e132826306215a762e480cd018a170c1ea823aad3707740f18032ad33173c10d8822ad2f0dccb3b5277857e0c5a360c6c10d7649dab4ac4290bca07941294d858b9a173c6c256938852074412756918bca074c128568f8bca074c129568d88520784127568bad025a2696985f085cb16e42d9857a85bf0b941e082dead0f23b493f841d2c86091c36980f70a295a1629985e1090e4ec42bc96838e4206d49d9568187fa035c1174c378b9e174461b5277a4ee1a42b3fc32b02bd59f639c842b2cf7179c3c05679832e0deab35c3f1063e59aa314c6290e3d59de32d827caceb1ba418a5673885e0c6639b85e30f010c5618c83d9062959c62f081cd0af559be0cc941eac73101cb1c566d8e6e512ab35c2bb05c159a614483a8ac8b1d14b22566783321562b32c2892cc74f74189566183ae085ab2fc84b0b4959762ee8787085e1e0ab2dc5c7253d596693a876e8fa70ae43e95657884a1e2cb18565585760c8445f56538e1e0d8ab28c53b02e54aee21092baac9f1e34adf564d88421014b25c78d088d592618e944eac8f51149a783a4ac8b07641d35643883a175c3b856418bba17eab1fc34b106958f626f80ceac7710841968442ac73065c11a56378f1a5792af3c1752bcd5876210961cac6b0ff4add870f0fbe23acb0d56338b8e4ed2b18c403088d4be607b92f8ac5f171c9d4562d8842111ab15c7390f0158a62029136ac4f100c89b52b986a208a21b0d2b906c158962e295beac471e2496f5621880a111a406c80d2c3f1e94114561d865a49e2b0dc6c30ecd58662ee87870bf5585e1e482c706c1585619a96138e1e573a973c0b3042e055c10c816900fa042497345fd8f0e17742fe560389be580ab08c2932731583e3819488ac1b10443b7560b883e110ab04c1130621581e1fd870f0ec517f629385fcac0b1e1caf256038216033ab00c0b3043157fe0599298abfb0cf41bc55fb906e23a2afcc721036a0ea2afbc28d074557d621b95f3a5421d92479c39911e61dbaaf8c19f0ab5573e1fd95cf0ec557be41587e4abdb196423b55eb8a6e05caaf4c5330af1579e3818378abcb149c2ff53a98a4e4ea2af1c19f06f157862e293b4846714f411955df8b8e57763c695db8bb617ea224c4250f121122aecc5df252d575e9d182dcab6f10b4adb55d5883a1dbcae9d27d048d57460bd92a2ab9f4ae41b155cd8a66155aae5c1a5087d21ce4398772ab9320dc47b55c788420c5aa5bc5c7296d5716394876eab871e34ada55c1866a20d2adfc5d90bf556f6ad884eeab770fdc07095b9830608a2adbc10f287d56d62e285faab670cbc22547d384fe0c4a105c7d3041556c643287da90e721cc47b483f907e23a2278c8e710ca13c23e9c7d70fa556be0da95ad8e420e9aad5cc1101c22e82ad4c2890621569e2e392cea5c7171c11d5137883e111a821c0db01fa0c8412392e3204b1efc3f35021a26e409403980712041409689b904300de409289bc06300ca019c89b534780ca129433a8099268e1212ad2c6492a69568e1069396a957131ca5555a1aa920d6c989559f80c204b4049559d840654cc3f7809aab370124aa492cd27ad08ce02981b1043e08cc2e155998c9e4aa2943c07d250d565e33a8284a6a754d40999352ab2b1ec404d434782d60d1aac9c6b107d50c3e03f830eab1f18f401d87ab0f524c0c948879d04e252741fb82bb2b1d56462f2825280130264004809aab1f19a4032949d28ca0cd4ac6c41310430c0440a8820ab17) (ReplayFast.packedGroup 6 0x157e3a78fb08a2704cc16b8793006a088c11285130f5a4c3402c82750abe1ed42768f771e6e3a04101806501261ea4948809d0e963eb23dac21f175a31ac2d785bd0f6a060c2ac8c9c8f6b3a0435084b11925157e2d7821f0b7a157c3da8c6b175a327438781831d251ed62768f771f523a041ae8c708f5b022415646ed88ca213c04b45139032023c09982d701121e4c01a801f0b5e16f414e86ed1c6e144c42880bf10aa1eac3da80e509da3c4402d864f0992022c9ac87130ab51bb6099830f0dda1eb4280850910da458c78a84eb09421482428c819011e19dc3c98e37017e214437092f290ab00d44b9485182660b5c01a83810dda1eac3d787b50db203942768f1100b639c440183b706ba207e795874f1e45206614e8f0c8d8b13b4428451382b6458c2758ada811f023c1738793006a207c289881911460b5432193310fda1fc445988af0d8a37b40288fa48d8b228c32182d505ce0f941ed86a50db61b14336885500a23f449768f9490ab0f941ed8dbd1bba04dc9768de090330f94173851307b60c5c40c88550d4a22ec6de81372876378445592ed116650246ee48bb809e3b2242acded009e3c7a40cc641006a087c16a93310fda1fc43fa88b3115e214c42a8e1f1bda13b40268bad103211a242ac64108be1a9436d943b0d8a19b4b558fd08a2700d442a85131b7a01440278e0f1236380c32083272662206e981881a8a270b5c193881b0a264c0ca1d826f1147228c02e80511b9d228e6ec804f1e21215670f8ded05ae01447d284ed01562b6a40fc3e507b6023c18b82e70f2600d440f891b10aa190c99887ed0fe222cc40e832707ca0f6c17381390266385470f92ed0d4a1b6c3368e10903f0f941ed808f06260c5c173879304460894986881f027204cc70a8e1f135e4bb43528e110cda019c36d848310ba22ea40fc059044a088c98682e7006a258c45189bf135e0b5c193881b103e144c3d8943b01263a044edc2031eed26be707849b135d26fe1128223261a276c04b48a385ce387c7d282d7053a3f8425988a292c70894111930d12c626fc04d89db8f561eb496b881d064e0b5c7078df90c8255f24dfc22504464c344df82090d4a382c7bb82d709da4b524dfce8f04063e1a4b1c067000e26bc4b18fa51f8212b44ddc4ff1fa926be7078e11095a13fc70a496385ae0c9c40d85130f6a50ec0728f9509fe3f4242ac0350b8216dc2d785bd1236380c78f8133064e206c40f85130f6a1ec4a1d8f1100b639c44018093000e019c07294a909d613fc8b1480384063c32047c803011e3b22376c0350dda082400446ed8266246c01a85c10b6e16bc2de84930412567c0498e3700ce018ca548e9f09fe4d3c0ec916309d62d3a047c8551b961bb44018ef30d4a246c321826f0fe222bc36284eb103a1fd442a8133064e0bbc766808f12c63f42047c13304b2246c3c980350b82087c2db805b12c63a1c28592dd176603540478493097e4c2c7e6408f9396087c5d987b119364d3c4d78b5502ee023c3cf49af83ea076404980631d69258e57081570a4a13fc77084a519351bb642a879310063bcc48d85af0b6e17042de889d006a380c6de864326621fb494886ed1c0a22c603293d88ddb1a947018643006a4cc43f888af0d8a4c0c45087f50f621fb412c801d003e0f4c1f088b11c2e19f49798e0b12c6383c7e8844f135e4a2c37686330c9a38841bb835b18e126be3368e1109fe37dc4b9c2092b3d258e7058e0304b2007400f83d307c2016c3278df906ea18cc1ac86ed135e3164945866b0dae38943a08c729163198c25d869090ab37fc3c9805110063bcc352891b044a088442a864304de1fc4457881d28761b147e888b12d6a3912458c2f102520c9a42ac051044a088478884ed18ba0bc405581231c6d20660568e8f02fa2d3a401cef30f260164027822504464c3401a827510060b5c42a8dd91d0204cc4588f3705de19bc032832710320a12458c22504464c3414e8f771f3a080c33184bb27be5134004485585ae087c2768641287631745d68c6b11620bbc429846508d2060c73a8dc5053a12cc74548038d4a013c1128223261a00d47078dbd0c82200c702829d1c2e12cc33196ad27be385445092d72659200e177866f00ca50dc142479387ca088c1ed82250f2621541308269261a200c019897312c60b5cb588e1f1c0a0c4c17789e292c711641f2821f07b6386c7f68fa11f7a26ec1898f4905de276c0708962937719b4021829b053a37a47ee81330936019c4d5c097289a526a42ac855123625ce1118225139a5af248dc91b2d5e386a48dc2d305ae3c6a482c90505e20bb47a649058b8216dc2d785bd1c760bbc98348559ed2215470447938f263da4704880310ab3c2c16c8223044a26ec27584ed1ec23d6422b803304c6187c23b84cb09920ac2401ce091ed2088c10f822504c24c340198f5908b213b432080431eba26fc4b980d71236200c5228465016e21546ea87b32d6d200e24c849b1eca0aa46ea479387ca088c1ed8225120a39543c983112d760984986803308b226ac7028df71c1e384403588030932126c70b82a91b7926ae16b96c113555aee1ed83e5120a1e4c1888e5504460894b5f82d72d7626ac01984572d8326ec2768f3705da3912b5fce051bee380c17682d513555aee72a82d713911e4e72a89050a12)))) (q (q (ReplayFast.packedGroup 6 0x38260038089010e0ac40038081010e017c70a84fd1d6a39647b68f591e5e38fc7b28e09096654fa72cce611ede39647288e3b297e39127b7cf730f521ec494888a71e9a2264aa68fe09e9b3d0c7a694531e6d3ad625e87249cc3124c39284bb1cbb12c47ce4e15800e3da47b78e15097612dc7e64e1581020214043805f1c2a385c75c8e511e8639c4a054e15810217042db8e5d0a21040e7268eb51c2a3cfc7b98037017e0bb40814e5d804a3bbc3558657004e1a043198081010a021c02f94a11c7638bc6fb8669006e025c3d487b12522229c9e686911cc218e437b8e5ca943021c7b987a92522515c7664f73a8c237fa7b7c0070102021c04280251dde3cbc71f8f651c123a9c7b08669006e12e4aa094611eda1eac3d487b10d561a0496b9291114e52549e68f591ee6221ca618f6ea8873cfc1768e4c9bcb37947974b6d8a8a0d745b6543ba886071aa1cc1d9042550de0a18149000d3d2611182251e915036427945c8f8f191c1af87c6a81700dca3080bf0207040c3d4540985da07f41c4959f26aa0a0257bcad301c22bda9e5c49b09054f06111822504c6021c019534980a603ca995c065012d040e12d87b925220a1414081030c1a06fc3c849bf85da2ba23d6c5d7048d128625087ac935726fc4d58f98a5ab10043b24ff5a50210e27f6cf65094e3d727eec4b90c7a55727ebc80b108d3f46ab6881b90360c9a7e2c2ef28724f627ded3cb030d3ec639b85769f5b12944604fa183fe159c9a34f69800e3b446ff8129026638cc03a8dca9e3701243248f1b2b493d2630e861f00653c9e32a8051099611da0bbc1771db53c8e24c866729353c6e96684649e175434ab64e93806611642864e0383b2380a745c5c10b6e16bc2de8e1105a652a2738ce5105da3d0a70fc61f1c3d395658b8ab301c22b62710d4d52b15387e31686ce9c370f941ed82250442048c284831292c711f44b140b1816209aa707c4b1096e3e62701c73f074d37e61048e7c96d70d645b54ded812e4d549ec4de980ca502c9ec4de59c0a3d3479d88591c75378601b803d1c1d37765788b131bb30c7c5704dd59f8a3fd4a038e5c9b9f19b49a54dc59c163dec7bb8f0d00ce19249a94dc18a4a048a6dece251f5a56947934c7380d64f02003c619000d317699580e498b3192c3644bab807600dc7014ba580b25a5a5a7c0672692500a555c4b1094a3e524f1c6550d9d26fe4df84b309723e624dfcde1095637624d7c5c10b6e16bc2de94a91f82198c31e950b2ad925ce7ca8f1100ce559a4b1c5c10b6e142a48dc07311b5216605f812910b1240e27e8f94917708247bb48a380b61b42436c067090921561308263055d1fde22b845909a91ed633286928f2712aca5046c580ce144e104809886fb0d6c1c589e481c7088c112940c81631fbc0494007800e3b42047cad91756036464940079dde1e4c047800706fa02c42de85af00a201342ac80e305ae144c2768c93193a150c3fb84a91d0613f4743451380a23b6a1bec793011e001c07182d706fa1b1427e8ddd0a2613b44518dd90c86016c137930311421ed46f288538cce128c34847b58b5e16f404587b50ab51fde24b8c928d8b1e4c047800701c60df436284ed0a251b1624988a31bb2190c26484bd1bca1fdc6ee45138f26023c00380e306fa0b5c2808dc10252055c56d437d85ae378427581370a2505de77084991dd1038e01a8dbd00a2013c0268e0f1236380c0718e1702ee3f446fc8e0f0b5e16f42ac8543193905de6fc8e0f0b5e16f426784fd1c22156424b85431b29038e320879d0fea4c0c42988a1265a385427e8e1109324e82003cdff011e1e4c01a8133000e0df442a80e302ee1404728417780ce18dc25386672ab5038e033845102660b5c01a80bf10da1b147ce805d00b63c64745825904de1fb43f887f50f221edc3d880e302ee024a362c13309361b12436c637094e199cab04855806a13f416b8fb910aa1eac436805b1d061404724959f04063dea436cf9509da328242ac6370b82088c2db85af0b7a089496b930304de52a49868f95103313b4259846486fb001c09982d70112023c3c9803506fa21542758fd11f9a3ed402e916304b255b43f687f50f6214240ad8e4d00c22064acf485582660b5c04485128f5b12e42848fb886fb001c09982d701121e4c1be851382c22b6a1bec067026613ac7e88fcd00ba559c8b1400782660b5c0478793006a0f4c10f83e10a2609a412c86432a6a1fb43fa87b10f5a21b4003845100ce4d4c049849b09423e647eb805b06fa3a1c1af8ba518d603540bb8790800f1eb432195350fea1ec43f887b70fda096409982d7011200d445d8007012620640ad850910a9206601a821f15b62aac48184eb1fa2035402d879102ee3a1a003c00700c2206245dc6432a6a1fd43d887f10f6e04cc16b935328c2001c40cc0e509d62062436c5130c8654d43fa87b1011e1e4c01a84fd10da4d4ca3080670a023922436c7ad094a215616b8fc504d20f4c2d783e10b7a12c47ca805b06fa3a0c2ad835f0a8a31b23d6c6432a6a1fd43d887f10f6e04cc16b80350f5a039400380bf26a6024c25282091ef614247204851894a12dc7da47ad8c8600d427587ad00b6214424984c9097e4d4c0338fb490a30b5c3da48199c9a14247da47b581161d3c38d8c711f260d6474c47ad89da) (q (ReplayFast.packedGroup 6 0x22ec6f441039da20ac414883e507b6040c2b584592782130c27f831109fa2414670456b8ad63b82081c85902050f86012867b08b2192c33b410382063b442b580071ed2017c77782910c96384401b80970f524a44a77807f1e764f6472c410385623b442b580071ed2040c02f80271dde0a44325808907ca0f6c9e08085010254f4188815b1bc2025c3d583e11c0a37f46fb94091c150f861f083db0746088440f8f371d4638ec22784e9017e245c56587851605207e4d5881f1d5e213471749ab9eee3904426c4e9137d207e1ed83e1071250241d18e4509d22c0a081c05f004e3ed49e080850102040a33bc6ab0dd6207c319456b8cee21646f08bab2ad60a4442c8677006e019c7b48e0b0412026c3d4933327ce389433c87af25f64a4477782b112c6001c23e8ed10a7e16642b38dfd1c5201f4041856b10992166158885892c7087c11283d301e6378233bc2b1043e089407986769207009c9b14677800e11f41488eef0abe258c777829108fa001c2af80671ed2025c3d492911da20ac41e98677109a019c04b87a926660a7470a87ab260611f46e295491baa1d2c5a78dbc909b11f46f289052b2d19de0338f69012e1ea4948800700fe3bcc9ec8ecc8abf0094013864b07ca0f6c35586770c66207c375855f0a0238da40fc5b707b60f842de872f0f021d3c380455f8b8216dc2af86ea9007119496693308ad717042db856b0abf047c28643d38992523a158ced1002e001c02a805300ae00d415883d30abe200c40f80671206213410189ab013222643d493331c2926ae7d28e45025a54ea426c017000e014c01a8e8f109a373a481cf871c8219b4ab7489992c2080c9e487f4903f3e547418f151c923dec324812d2b39200e10f8017000e0ac41e980f10b8216dc0a3850a8abf005c003805715550f4e777942d05210ac604482b104fe200a158c291002e001c02a805300ae0f941e985b707b616bc1f085bd05623b342af84c3263a4bb496e873f06ea15ec2ac81d91206207c7888f7711762daa40fc2051709157e1588017000e015402980570abe04e444c455f8522005c00380550562015c01a8903040a026c3d592d72606157c7bb95551e19157e00b800700ae015401a855f1e22530440f455f92c255242af8fa892e71924ace49618c9254ca481c017000e014c73648999f323a1c8b187a31efd200e00b800700aa0ab2158c4b1002e001c02980571d023cdc4ed8017000e015402b8f1100a63a0401a83e507b6383c27f92ed1eee391496e83592b3e0e04aba4291856212ec15882911dde124ca3c8e5c85633ba4044896108b20ac401a93c105690ac64b9896105220ac444c880308b211f49e0805712063e6244cc29112c20ac422c88992782015c02980551cc12266148896112e60ac444c8eef044608944d5930d1bf2458c7ea8f611e7e18f44d749ab9e6e26ac0328f591c8a04b44f180969bf31954aab49e39eb224146fc4899843e089400b80f2900713f479f806513c613f42848e4d025a5ae444c42b190060a44044885900aa0ac2704c12d012d37e63d487b12522229ca4e8f4c935f019446d49ab811203dc70d89af024a051c3318f3f00ca26aa401c97312c2116414893c100a6200c768812d1bf23a1c27f8e2a9bf337e409689af0cc650026fcc50909fa3d840968e4c909b39e40968e2a90070a444b0845927820154029863b12e6200c4268e8728a613f4747484d93761eac96b884c93c713f47b049bb840a026a4d7c5c10b6e16bc2de89bb260d25ce4b0829112e626bc02b805300aa278c72885091cc218ec34a88039142229c96b93030f62119c04d8df91c12200a730cf111d0218f47d286630d22228498193271eed394628b8089043e057c0784e0982fe09c24d7c859052125ce4d7829092c30a444d7885900aa014c02b821f01e204944b087ab012e019c7ca8e831e2a18ecace8f7a92c325cc96b8961109a3a0a4f1c125043e03c24d7c03510b3087c11280f28943022415a42919dde001c7b4805f1c120a4403f807d094221644d789e31c0a3cec75180370cce025c70bc7a91bdb4ccca2c49e3800e0a4403f84a11dde382442c89af00fa017c7b4866913c600dc6fe93571c15278e334800700be3da404b87a9252252744f182ef26963d724f1c6691ed24d2c7e049af800e017c7b48f651c2e3d0c7f080371bd921664d78859094a3ee242cc4a71ca112861488501000e0a4403f8e091ed2128442c8fb91c2e3d0c01b93f890b3382414884a11dde1aac7b488590cce4d2c4f18de090b33824003805f1ed22162250c4a11f9a129c7da48599f7238447da8037097255a2148ce09000e017c7b48eef0522195c42c8fb91eba392470880bf1ca251843d487b9020a0bc472cd2bd1f81394624984b30e4a3e5242cc00700be3da442c84a70cce559433384a71bee4d947b94e3f8c761192447c675111d21667778f651ca2385c25288591fc20a4432b92bc8ad71aac9b442919c12001c02f8f691dde2eac4d780970f564c0c148856a9c6f0a2c188456b9f723d74745879d1e290a467b48bab1dde38244d78961000e0224158829101063da402f8bab1dde38244d780970f524ccc3d59303004a3d9478c8e171ca23ae4ad2935310b215ac7ce86471fc23fa4a658fe4935f3fb42528fb91c2212cc7ca938f135d385671b94071e3d) (ReplayFast.packedGroup 6 0x552a97cd64325f21eb212bc1d304ad55562769234aa9b4adc4df53c18bae4f02aa5c8df11d637dc7f45485839e5212a9fcc5301fa33eaa9ed49f254554ee39c9356a73704749cd5539a5020912a99d4a10869547629993aa872f0f2417a8396aa331064123550d91c21d92a2dc11f28b553f620094c7254553ae34e87190ea9357608d8d5ca9a309a41ba54cb81fa10647ea54c7a56e5222a60d66b297f202c3ed54bba706005c9bf54b38bd64a5aa51c18f034200caa50d2810481527e956843aa93b074412b548fa50210ea9c2c407270951c69408246983710342078c1aa8c322e403f94d0972b1a843aa4b43972a070c5a1544387be0f441bb4d5d822a00ca616c18b00652dde5bb8d5d037630b2380c3410e0150de5498a970c65502e9b18da71f7a32ba046c7370119502626e86b2a80b0cfc019474387fe5a0495b87648e831d0c3a053fd887e4ff411d540186460c9463053d1881a4f429fec05301dd4fd611d843f00a64dfa9f9d2ad08794fb61928fbca6234c448429189025642f29e8c40b198d4f2e09a9084a7930d041f553c181fa091a9cec1c304814e667fa92daa7174a0421a536d805207ba9b4c5e70ef94d961989194a6c70c9465753578bd610c488e534f8e22232443e531d834a08f2986c6e50c654c1e191919a8e831d043194e2b8b9238aa7b9c6c31ee5410e39c944a9fdb102c9574fe9909610e27f2d48902ea1c0c2ae4fe188d6197a7eac5d5048d3f3620782469f8303dc9424fbd87ea45dc45f88eb078a212c21d4fb988520faa7dac80b2cd53ea60da82129cc3101c7304fa583863e662ea82449f2b067c2ae4f8784ee0ada7bfc33d05120e9214ac6330e660a541d24f7b8d421d6239ec70527fd1cce399873d0c653dce06d82e09edf202c1704f6d880e10fa7b4c5e10a213d96243857c9ec310648214f5d808a55ea23dc05d08f5235624c88d487c3127c1f04f5980ca50227a6c21f2d393d0e1fa96a28a27019428946c5894a1b1279fc3f72c2d3cee25793d09e6f1924a8e4f2f8cce54e278fc4ab293d3c6625794c69e2b1264a384e298e3638a26f4c5c91bd13c4631c87b487cb191c1f24dd986463762779c06727953ba621596449dcb14ecb384ee18a66599a768c5d72ba93b361fc95d0801300dc0044eb9897653f2135c04504d53abe03295589d4f0104a514047808e5462751c05701dd3a6e03593ec8f37097c3cd433b84be0cea15ec25d0579136e22984da9d270ff4b544e1b8bae386a702c4171c091cd62f387349d1f054c0784e8b8092552a743c0732b2d3a0e25893f29d03011ca604e7980ee568a738c3ff2c3539862e495ca9cbb108ca1f488184422202482c4050471095e2f4825686d7195c482416b86d605aa426c6591099396622c93c09ca31334a5d4e4d810e4d3a724c05d2739390620e927f11da3902722c4232d1d39062eb8e1b048a1c840da857a9c7751acb544e378bbe17ea717c439255a5aa2715c43f047603149754e29867a4e12712c5d711be23ac93f88ed1096091cb2182f12335386e20e876e9c2b10043eb88e12546579ca444e1182fa383e20092a29c170a249cc4e058ba657126fec5dd08561e026fcc3f1064a10d26fbc5d724fe23b4122838d0edd095e216812104ad37a60d2871b0ab537960dc926c9bc310a419e81d11bab1ce41d34dcb83ca52ca1c7c8ed0ee21db42d0838f106937161239025027d36f628885ab0bed2eae2038238970b02fc01f8fbc96d717540dd8244969f04440ac4b198bd22bb6088928486070c0c3b74ae7884e56a2564c5eb08621e02555c5a70b621c6caf84831906217c24f1c1d108520e8a39ac6e30e6a1df24edc7870bba1cdc3be49d78dba18ca4dfc401045d26be06c822e93571cd4a0249638792102c1c18434922f102c18f82bb086a0f2c1c1c38305f9241602a827c91ab00f431d88e30cce18ec9d0803d1142227c96b933308ce161c43648bb807618f447146fb80a608c49fe93f482d705ac37d485980ca5272428d2d7260651da426c05b29d51e1626394ba8b83012432484668abf01dc0b4820d03dd0f961af827087c301cc9c543d3a8e60a120bbc389050d040e03e81f2814f18ec25788da800f040c6e580a7000e01d4a1b40079dde029c0bb80a109261e1400383d328f23b942548eda85233b6c24b8ee082ef029c3c285c1044616dc11280a1000e0f4c05b8e931da238cc1ed82632d3e275c1768ecc814f1e14053936d000d029e0538eef07ca16dc1ed85bd109a001c7b4807b00f201d403b83110af20a442af83e11eca3d7475381770ace2c621f0c84d000e3da41ed807907ca01d4188855f052201ec2db85bd00ee15e477782211ce205dc1f080a315910f8675182ed1c5d05de0bb8f27096a0f822afc07b0b6e16f403b857915ce2bb4051858d15450a46426800700f63bbc2af807b052119de3248676909b1e149b6481f83e6084a401c1b91d351e1600b804b000d19de02488028ad701cc46a43e1a8863d821e9c15126d90ac6024864926610a462e085b700ea1452081ceef05220ac408183e115560f4c42843e185620a4477785c107ca16dc1ed845927822164003808106220f84288845905624f04777829102060f4c2b584b11e6d15ae1488ed10206116415893c110b23da400380811dde0f6c1f2831107c20f4c4b184b11f4a))) (q (ReplayFast.packedGroup 6 0x361cbd4c4052dbd5ce6b9c8caeaf4f35841d78d32af4b0ebc9c54845875e2112963c3f9258e5d62b77c02b004a048a3a0c42b0bce1d0436e911c87930f2419996ef05f95e8e39b93d4af431ce488e579f875e10d2bcec3b107315e6e20995c08e83179c31987410dc64472bccc74527a95cee20e973a868b0d141d2547f8b4e51fab98c4112e615e5e26280baa15f42bc09b81392025509ea1382aca15f42bc0999064af2b00a400d80eca5f349fc47692f8ab9f1c3c0bf95ceab3b0fccace5793890e135abbbd2a3291205d4bbb57638e425d8abc8d759256e581a7f4c4011fd15e3e1da96e91d993fa647888f9061a3fa2bc6c73f0ead0bfe1e4833305fd4b1e0c192c6af17012c07657898c2e1baabc3c1bd26e95e161a183a69ac7102c2088d62af071d14a25578185a220d2477c4a50cea23babb6c2af2eda0ad26dbc5d51b6d0c2e07a830b27a5585e2159616aeff19ec31954f7879e0e9a1a6c359069a53dc16d576b87ee5daa1a8c35105b55df69408fa4aef71a8415a5663884e0a24194977b0fd223dc70d96430e421b4cb31577b865210742eb87ad048a03dc0da9773aee62b9abbcc42b0e721e243c057778e064a0abbac27f01ee0c42bb9c3df1c1559ee21587390f1259eabafc0ad2ced0c36200975e82df0d0c70540cb84421d6c21885eb27a603d418c82532d9e07bc0b783eb061a032abb8c3b5234d0b1e1638834aed71f543ed883510165daabb7cc05195e5ce43a1576d809e59da17fc3a504fe0bfabb5c3c906960b6abb4c2a70eb14dd620b872926ea38121cdc39b06214dae389936aaecf49fc476955d07be4be2bb2c2450ad21dbabb1c7030ea55d860ec946eaebf1f5c47092a306ba5222422c8451105594e0c19652aebb193438f4845908a10d2badc7170eb15d661fc8183254537e66fc9680ac27060cb095757881610e297cc41d25f13e9620a8fa4aeab19e43a357538fae4a8aaf7c1c30baa0e64af78244a58f4b1c1b15751a91223a43d28eccae9f1c5c319574d88ba115c2ab574b825e40b216ec3f105b94c3636f930cad5b5d0cb5680eeae931454243852aae8f0fc41705745802e06aaba1c021002e03ba6fbc4171bee1f52ba0c5d7083a0912b9fc41d1bed1eb620e87ac9bf34ab46fc573da77e4cba41fc4f5107e45dab9dc43925025a7ab7cc403257522feb7c973b117e0ca493c573b917e1084b7c477f860e1dfab9cc6c31b4d5cde328864d06f55cd624396978bc25a5ab99c6530d9d4d8e9b18d86989b06f40dc8c4c84f7068413d837aae6355a43b8572f857e58f2b96c4dd27015caeb21841d0bae574a9d1d3a305c55ca632b86c8ae4f0cf438c871505294d463af93508dcf1b843738632862f23b418b86d32c850c5e20a821d24fe23b43d6839101ee20d415c8316ae4b07840ed80328723105c2eb8e1b072209129e4c75d27911ac6029805506f5032e06586b09faf3f5cb9057238a76170ab90c3f108755bbe13f83a2917f33ecb778caf057622fc6d356a988525aa29c2c71b27095c5638d85c92e2955762eb841d24fe23b4aae562b885658aab8fc3750cb60de2b8ec61923195c6e3908580ae3310a41d25717810a07baafbc4292bed3ee619e8fb8ae1f5004b878cd4ae2b069494157138fd20f2a16fc0db0d860b7ab88c2af056e01e49795025a04a04eab87c32306423232b86c0f1212152fea5f82e0ae1709fc1d25709882210eab83c07d03d10e5e20988ed104e0e5c41a57058f125aaab81c4252e031e24b1856ffa54210eab7ec3310f1e4652b7dd2a129115be6a058d86adef139c74556f588464a12b79c3ff1ce24e8c7b952978bd24a5ab78c7a511ed5bbe1908caea98f531cb4043838fc61f9c402881507055bb620c841b18a95bae3ea841b24fe4f02b74d2ad08715b9e29591cea397472c2a091aaa6df4e0c00b936eadcb073ca5252f180ee4bc2b71c3f32dc305f4951561183aa5842b6fc423088d1a0e34186eaaac31c840da9560adbb036411556db880226bab6cd39b29495b5e29c87310e2a1c0293ec41d0bae49f4b2156d5a3020e2c8d356d38a1215f2b68c33d07455b3e129807d25095b3646f88ed1c095b2e8b790bd05f6463ab64c5a70b561452b63c07703d15b1624385e10a155b0e02580baad8323c470256bf8032048ab5ec53d0b85275e2a28b848e6b179c39a89d70f055aee2ea841d1c0a070c93e420b8802082c95156b986d20faab5bc8270fa95ad60ba8214ab5f17a412995af25095ac619e873907495abe35082b28ee71c843b956ad803607baa7dc07929f557de0f095f68edb1c84369876cad571ce456456a98e7e07941d356a383720e62455c8b311554c762e4931cad3f175c96d569d89d61d92b4bd47d0af159c620583b308715916b2281eeacd74d7438854618bd610c4a305645867e05a41ba561b87ea1d8ab0bc745223957c640587e68b4316843b74397872e1db2af3c3c1086957560e98212aba3178472655cb8e36067c1bd55c58cfe1d1aad7c1c9273556a638c827706f50b0616094089faf3f5cb3555a3890e134aaced49f135d565e06b9084ab17467c8af82d9210d55ee1f989aeaaeb015c2ac556f80ea01f410855699fd223e2ab3c4870a1d559628d846109e9558670d927da4fa0912aaece1b2b5e0912aadc7d7064a5566421843aaaaf099ca02554b8822) (q (ReplayFast.packedGroup 6 0x4b34234586f880660c422351f3a3e6125c8f8586d8b8e08f2c35c5c5250561a600c8017015e5f3ac33ce0f30cb4fdc12258639d9a4fdc5b55787866a5e1ac30c5232651617e2e783f50be2222444588ed11c258343b187210e061d52af1c33d2bc5617620e8248b027604c287572f919e1cb2b33c5c92ccd1b1601d86c4a73b10549ce4e29880e38a271bc5c51c6d0f9602283e482330464b9742c18dc20b0248bc03b22c5205e40b89168ff301cc3fc438f882e0e3ab43c5d72d0d38ee1fe8e3aac8f0214b23585b882e32f2c24c3f33091616639f85769c4b10347125857882210342058cca8d631ac407958558c3a18ac3675853a52a0dd2c28c3ff0ec5613e1fe822eb09b0764a10584baa9645daa86c3f52a196126b74822eaa43062ca9058478b9e17442e68c50b08b19649875843881e2daa99bc40f266d546607e9518b08317842bc5443909a510abf4c5b12fd160fe04284908fc31f842f8583d8d1218ca63acc752d76322ac03c5d10faa1f5c93f888b048e04c42f857dbafb6601c80a813320d9604e7b48490a17b42f4c09901502724312161c2c30d6560ee2e788a4b0730fcc45258378c2e1242c1ac3fd254560cebf988f686070c0c2f8583187ae0f341bb582f832e0862014c029003603ba846c4ed211960b62b2847ea63b16d42df850a8a6f101c98e433f8a6e0cfa7dcc2211f7138be1fe8e2eb057528c21f582987e608bac13c3f52e116096358937eaa4314eca905823b0462ea41918ba2b0470c941908bbab0433a4cc0fc7df11d645da856c2d505a642b2c0ec72508e61f2432c837aaff75fec586581b8c9e11e2c0cc27500b60deac0bc4112dfd4036806906309da4142bffc4070342015c11a53cbaffe4f2aaabc4072aae0de41bb82612945602e1fa96b2a98b4dec2bb546d84c251b25cec261301526a606c8b9c920f11dc00e8632920326a4483831f120126a6192832313510cfe19f94c4aa430cfca9054e98c2e53a2c0ac40f0875603e392980eb02742f409681312069604638e8376b01f15641b985569acf14746b3580d8bce4d5c218944504a55556aaa9240985b014c616580b84c60ab2c04d15f05b2467ac03c12d0252400aba5c12b025e400a3f0c7e1048942f685e974b2311601606d80d7173d600e0378176b003066c0c5939aafff5ffc846813320695ffe09b813920054f2e8c493cb20595ff60c5819b28b55fee574831f15b55fe606c8ba8afef14cc9c084f70af15016203821f256650141f557f585e20bb48bd57f390ce17c2bf8c7032dff0fd4b7f961aafdf23848bb57ed8ba2103cbf5c5f10fc2091abf4c5b90a294db6010936cafcf5d64bf2d3f71f495f8e0889690afbf008c00b81b0af630444b49574f88320874bd847138e265d3abecce93255a5c82b3fc0b32cfd5f4e2148b1898ab10442078c54afa304449e957cfa5d20862576c5e908462bb2a73d4e708955ec693f8827106a09041798394af4f0a24b04576fa56a1d92a73c32f01962caa314c6530c521b1aa05c3352f552dde0ea82930751032e065831d2ede502c96f970f080a539a5a1cb4316ed5c1e20a97b09dc317247704899807a2262b5fc0990fde4cc2ac9d6ef2fb218caa9fc0752d7e02eaa72c28927ba2b9a626c08325e523be34d87568197502c96f80ca908b00ec47740cba9ca502c62680cb0bce21143be8781081222fcbe78d611b0e314cbd383f5234a10d485f8841061e49fc8b8839304815396065953e8207048c0814845a8161cdcbe780cb1ac236d442281c318a5211662697cf1ac21c8445f8844a6c7048cb834c4daede502c2028425088d2d0e6268b42946b00a41a1959281975dbcbe894e526c6502c3ad976f0bd603d4be88a9727a65f8c187843104a6087c0658a352c72101cbe680c52566521251ad7d128165f8c07a93d3061e5f4c34f97df2f4e502cbb78ac90e5e5f44a728a97086228d439a57dfafa24852065d7e32ede5f44a72940b0196101c1f684310bd6094c0da8ac90e425f7abf1d6ab28155f860ca8234afbb10c4b55831903dd21166c383f510895f46bee940b024a5f42befcd61108b361c699840b10895f76bd4976eafb7421481681272179048e014802302455f66481802d02455f5e284850109a15f5613e805904315f4ebb68758afa30c2c19857cfacfa502abe6c275015a0ab2ac6c2bb2b195f2e34f80ad04f20acaaf7c335082a57ba08fc11f062956e61fc95b8af93194c38f416f839605ba946d28d1c095f1e1fa83af2c0e5f169509338af871c6caf1576b83864dd21a6c21b2ed60d3411457c1836a1c8407b86d305ca5d22bb3c4232a09371607e8dc4a783106c9e04761884e5d9a166c3f7059a0d6c1a58760af7f1cfc0f557bd866a4b1ab76c5e11c81502ea0596ecaf770fbc1f88c6eaf73074410945a199720ebc663439791da16841cb57b787ea1d92bdac7310a7215dabd9c5c927015b969cd96e500654cfe342933eaf631f9441596a2af570aec1fb8804a9cb1014a7256a3866a0ec4b51476787f61d9aba4c5e12e923da21b1c3b106c55bb6bb797ab2dda361aab0c427051210742eb8e0b2ac20e92bc4d2bd0d565e22bd7c73f0ea55c2e3f187e7100a2054199970b05f95bb6629976f080a58b467d96ed195e0aec1ff88bf1a6608746dd93c10fc6201419a91371ac15eb637c871eaf57) (ReplayFast.packedGroup 6 0x32fe14d869511424b5c65f86610cd2393c80e4cbf85360a948278ea925221d743ad8cbf1cb6515ca3283811cbe3a047a0c6851e6315d43a34e81a6664a449ec946507021d743ad8e810e8e19fc9b08fc29d03158c2428ee29cbf413c94893d91cbe390c7c4850929a63df272fd04f25224f64999809d1cc63fe428493611f91396e14d8ece9c9f0a6c22c804f0ebe1d742d685bb04c2411c3198f390cb609dc7a88e811cee08340b494e2997f0aa414d82a5209e3aa434a88a125ae4a443af85bf0eba0fa42da85ad0eb609840008cbf1c9e11643428575288a4cfc82387470cb60e0472d8f3927ae3d4272dd45705060bbc72d8e4727ae397a72dd7d71de9393e14d8e4e997f0a6c65f8e4f9dc601cc7674cbf853632fc7678ed707163c0265fc45907c60f7414d83a5054a413c75492910ebe0f9c3ae82611e620c4465f8f4128ae0bbc72d8681208e18cc723865709fa4b0c72b84e71c9d3d0622c875f0eba098471e82f11e9e1a0482386331e72195c27e92c31e96139c7a04cbf850632fc71e84c5016e3d040988ae49e630a6c82792911e620a0c7674f3185363b3c14d82a5209e3aa417783e307ba0e942dd8f3109824ec4284855f1f4e520c7484f3185520a6c17383e307ba0e9422c804f0ebe1d7413087550cb618cc22c848d253602ccad781029d534a441ee83e31e623d5c33494171d521a5445092d720ae0e947ba838b013a4fbc7af8f711eb613046a44f718002013ca4192ff27ae39ec29f8f7106e608349c35057a5223d5c34a88a125ae505c75493330ebe16fc1f485b50b5a09849b08f5f08b21a14a22933f208e131432b865b1eb63d8c7b584631ee1413e44f82a90d2a3baa823c75f0eba098422b865d0c65118e31f854109ce118a820c2ed0a12394a815c4591e8a3e0c3af83e70b7e1d741f485b507ba16b41f182610cba130499f86331fd60e94340838b06263f8c1778cbea03b199c3348f3ca0273efc7938fb69ffb3e147938f809ebb3eec7cf849b1bcd3cb616a93309e571964c354ec58d862c7a5b6c4050469245e2a086450e210da62b286710e590d1e1b4834687a719a41e948c589ee4e02452c40f07de0cd421a974f10810e6e1ef839a90ef103c2e888a4905f210c416c7d711c208b4a44460b88625c02304c5df0846094a2b7c2d52d7d00d6462887680071d3400180350546460201ac03509261d34827874d0e9661fc01a8003310662142b784b1207915be92a920320ae492414e82a109fe47c490f90db0076567c3f7954880071d3401a91b70e9a124c24b8003288a470a001c74d0962000c2b782a92079000e3a6874b30fe00d40018497096209fc92e926122b241ac27f8389055652ac871922f09fa1cfc1768315199115be3a6987f006a125c2a0856f23e645441ad86088adf1d343a5987f006a000c2a08645096215bc024835b2a9218243f687f322aa40ac94888c909fe0aac38890b72286182c74d456f8e9a1d2cc3f8035000609fc79691331e56458c8208389040213fc27d82ab2956434c8f684fd0e7e15bc17684f7062a330c2e18b590b8a02ccba440038926145cc42987d05520a8ca5594450ac620bc254925523e248f48a7882d071201bc10087cb00065682417c4a9240500d6c3f874b0e9a2db401a882f0926127425b8ec51ffa3d74a2289169ebb0aa414e90469d8b417c1519204922f1e1425b90412a9e0d6cc0c805b1eb920be2499261240e0a8c14e82a120be419448b916324565114aa782092a923b1402b87f500c642bcab9403596da1d3401a91ce8c13080430440358e9a00d424e91c2806b1d343a58b6d1ffa00d4249882f096e1c948b1482f8f0a1d343a58b6d1ffa00d42498725208118261c483b7105a20bc94886089ffb498425b878520d500d63a68b6d0926511401a8ec4905f20bc41688c5252261ea762d155096e1e1481540358e961a7c249987f1d8a0e2401a4ec5b03211da01ad87f09261a7c3a68ec5295600d423b4f5da03a08545b74ec5b0fe0d6c39f8d06806b00d402d901d2b413a6600e847696db115c249869f0cf22db43ae875f120d2db698b8493288a61fc3a5874d1eba553c76282011ffa16bc2de981900b6014410a8e990ab62db27aecf5d09264c5c27d944530fe19e43a687852972005c02d8491203a08542b784f70b86022c2e497449ebb4c5c27f8493288a554cc3f874b0e9a42cc83f906f0f0a08040349013310e427414e82a12a9e426c851805b025a3d7483b5887aaa61d34c3f8493262e511483f82010e9642cc1c494b9006a0174ad0909aa62f394498b874d094a470a98bc74d2079496e98b93eea0bf417c25284b724b5417e832849d20bd40761048207203961f6c3e925b0952492245ec2f10cde0a1445e94ecb10b621482b84a920c9621625b84b124a5620e24b84a520ad61f623e849d30f9620601d8096b0ff1d348d3535f8cea4d7ac3ed253092e496a91ed23d24aa47c48a7920304020e241ad83b6b0f71c44305952ea6bb4d741384469809211a2c3cc43104a5596620885d32cb2609ac19d8332c1961de2e28556b0eb329c3618d9eb0e71764af45871b0e22c6c28c8b1eb0e3147c28e8d90ae8b2e345aa80e116754b365c88b990b1e2e1a181c5cf060516762a0859c8047008cba2504fa09e0824258923ca09f415c82784970402417ca22902a88d3))))) (q (q (q (ReplayFast.packedGroup 6 0x824253806708fa411c34584630ad6135c9f484a70072195c744947928263a3474b86370cfe0f84748456b8412129c823805d0d2e00e432b815328264dfc74b8e2d0cfe15ac7484697894e504232bc037007237ea23dc3d308c61a5c6e943d3a08e198432e845708c63b5c3af85bf07d216d41ee85ad0eb60f8c13083d31ba6377c12d933f0d020e946f98def071628346b28a1b1bd618dc35293e111424ffc391848d1abd0f4e1e9847b141a3efa23dc3d31dae197422b875f0b7e0fa42da85ad04c24cfc5068f4b23ba019425d926687a73b5c40c90470d0216d432e826108ae16b43af85bf07d24cfc31b866107a6195c76743d38c6e411c3308f531ff2019425d820927be0f4c45382fb0f62398c75c800901363a5c23d8e26903318dc76b90470cc23cf432b8fc90cfe3f0c40c889f114e4a443d88eaf1c9612ec1048eb90012026c7428e1308f70494062847a9033411c33093e08caf22a49b3457f8976144a0fbc037026a025a0bbc4630afe0a9c0bb8dd71e6a3e0c75680650cd207dc7c8865710323de4a4d88a70f6207fc6f6481988c6375c1538f830cae01943af85bf07d216d42d6826108ae197499f8f7d2712118c6eb82a71f06195c46c88191f19236633494c2903316d413084570b5a1d7c2df83e90cba4cfc7be8ba51cfe1a3e01c8fa08caf12cc2538f791efa1a1482341f788c605dc6eb8f3500ca3ab42bf82a71f064f3440092910f62227c25d8f111f1a2e9473f803903ed181601b8637103105de2bf82a708c605dc302868f1e8a3aec032936703fa1fec40087b111b23e7c227803d0132024c7ae84ad1f9e234c1a48a590ce6096cb3b827d1fce18d432b86ef1fbe4ffc35284fd1fc5296602a8e19024e13fc72948d9854e3d140fe8e490692234a347c57f02ee181450688d91e9618dc25d868e91b3199430293672522227c9f08a0d1de11a3e332868f14b2019446c4a59914e1ec444f87cb1d4a0e340fe8569279d28363af97288c0b0a9c2318de71ba6371c9e69291113e1ffc43f838b0cd21a3c30285690e5905de2bf82a708c628340bb8de71ba6371c6f98669282e1a149489047113e4c8c6ed417788b21d7c2df83e90b6a16b413081771e8a3a947a9806303fa1a1499f90470cb63ce47a88e9b1bd905de03281770cc21a147f58ec3282e07f440092910f62227c25d8a589bdb12ccab1417780ca11643af875d04c2411c31986350cb637b4754866900ca05dc3498eb11d82385e70b88a09d5337b475d8f9f1fce07f401e94489d371eac70bd2d71d0537b625d84b11f3d28362bf82a707c60f741d18463141a411c45e90211d3637b46f38dd32a06376a6f6ce9b1c2e37b274dc75d0eb63aec7618eb31d6240743a38563090a4f6c7914e17871207f470b8885282e3eea70bc75d0eb61ffc40087cf0f624f3c04c8563007a1d1c7d74ded9e8a3a9479e8f3903fa18ecac24a0d88c640842bf82a70cc228347a28dd31d4a3cf42538e1703fa129c04c80391cee2e947a88cbfa98637b444f4a0d8cc2118c810857f054e283433f8feb1be63b0c7e484a7282e07f440092910f62227c52cc099298600e47fd8ba51d2d283623190210afe0a9c1f183dd074628341c48dc71d763acc253938914b128362da85bb0af21984a329291113e0a9c50684631f763f0c99284bb1bbd283633094652522227c1538463141a29666e38ebb1d7e129c9924a0d8ace357a2bfc463056a1a6c13083e307ba0e8c23182b50ca215fc3af875d208e18cc22c88bd0d4216d42dd84590b020f8c1ee83a30eb628345268a590e523e447a983891d8522f645e8ddb094a3e5a45ec4970962377a2bfc75f0eba16d43ad86790e8e5a9431944638ebe16fc1f485b50b5a098414d82a508c632fc2bf8e9b1d521164342933f208e195c75b84fd095e12d47588f391eb63e8c7d38f9b00de1a9427f88bd1c8d3aa61f183dd07460f9c3ae85b50eb616ec2bc87470cfe0c4c77384a31ebe3cf47598fc307123aa2773c4a31ef93a6e2bf8cbf08c60a6c1548e9b203a124c72784a32abe3df479e8eb31f9215a49db94a71d093a6e14d857f08c6124c15285b50b7601ec2bd94991d353ade25784b51f353a6e1f383dd062616d42dd857b07c60e8c7698ed71e023a747678ef5071615a41778cc49d0312d4773457f8afe118c65f84af1db915fe74084630926013c32e857f288a0aa474d4ea985de332274dd31f04f93a062318e5b197d397e39d85769cb7128c7714e4f894612bc7cb4e319e4e3fc265fc2a91dd5118e15484631c6232fc7dd4e3188c60aa4827829b29a63d1265fc4630552413c9488f8305363d141528f67197e3aec3ae875b1c62394c176806b1d360a0404e866107023cc47f54e3185520a6c15284631ece40ac22c904f25223e0c7a2875f07ce16fc1f485b507ba16b4130850906263f8c33782ef050638c41c5933f1fd538c67cf85ad0b76196c7f385570a8233ca65fc06f110a0e249ec8fbb050241047f14463a09e4ccc94882a505360f741f18ea90d2a228496b8cbf0746396c334945708c601bca9793d91c863e24a2c85091ef9118e3ae85b50eb616ec7568e311c9e3b0c2318eb30af201cc3a393d90cfe3afa231c75f0b7e0fa42da85ad04c21164342933f208e195c32d8eb11d7a3b0423184ff1d6d393e1c5941305063acc17785091d7d) (q (ReplayFast.packedGroup 6 0x1e24b104fefafba61e27f5c43106313f9e215873929ee53e26e2c4191b893f9621481d12a8d3e5638d8f949fc71d6ca1a4fcb8e1e43f27ddc1b921c93ece20195fc9f6310c4b474fa78166083a6eac33d085637527d0c49b206d3e5e1fd92ab2c0d3e0e95096069eeb02d410c4f71a55a4a8a7b5c3f52ce13d9e20f83a29ebb03dc1214eb19d623bca7a7d1b70a8644027a2c42b2d613d0605a982e9e631e3c3a94f2d8a3a17c278ed60d1c7b1c8471e4f1b8b9e58322dbc5b70bf53c4628085fe9c3b027478e8fdf1fde38749858f6a9deb100c38f49cd94da1b0c4e64ef3824e294a1b4c4232aed049e77984a306d2115c09391ac9de7115c1b4845923510da624b83689db7177c761c5c70bf53ace16a82b09d53198c9f04e918bc6170a71ec45908ba5422538c5e314e1384e24b90308fc3174420a87e09b8f116422e985892fb151c4be4671885a4a12148c5470522171c4be429185224ca22f9c5c726510a462918a5308b2115c3388dc7052217ca6e3c4591dc612640938eea8be7384c2f98459024e371a2f9c45b08ba17cc2fa85c29c2719c422c8497238519c6709845908ae38f22a3c67108ae11648d48547024e128c8d646718a8e125c2a3836988b2049c25791ba824f11641b4867123861d3c00191bf2382466437784b120660aa48b0835b024d19c624b836988b2115c8db91a90e9e000c8d991b5232e1bbc33884a520620a8c8b9807307160da4a324e3d893a46a21b4c7ff10fe0da2713ce3d1c1d385e75f96da94f7097412f88048a8f3acc70b8a7b1c4e151c7484e4b867a3852538c45908ba3ec22a3c5471d6629c444587d711c226fc27692d494e33aa42f885cf0b9a172c22c845d151215dc39b8a9c8a8f3aa42a385f10b9629c22a3ceb308ae222c2a38e4b14bd3ace7548a531c263acc2928e911d8629b2538c45908ba17c42e685cf14ca3ec45384ec3924e5b6c06c87db0fae219444584ef0b3e17c275fc0d92b793ac622c84570d4202e426a4e139d62384c22b85f30bea3b7476d92a69d7705d47074eb39d523ac622b91aa9d533aa45294eaf882210e2754c5171d4b115c22c8e9b8d421342748c62b0c4a187431794369d1313ac8d74e839512160c53d4e638a3a2a24493858b016a2562729c4010fae2384b4e89be9c971f5c4708fe51c1d38f695b92d48a8f1f5c4708e0f0a8e5222713c45708ba171471385591c5b1c0c0ba94fc9c4f115c22e98769c33553496a4e178a82150ca7e4e1388ae46da2b7c6430add381ea4a84ab2581049e323804926ba245a049c127012507f6030812f0972025a031c063007607f404c4dfb880a38aa6fac4e91e35379e6f391250ad247026f3c5670aca44ba6f1cde321e6150487e4de38a8a150c8d94dcd8c863cb26e3cdc7238a128c8dc4dc7896a12748dd4dc38092119a6dfd4591d59238e20092af25a923462fc878e84eb19a409c8274918f4f5c95f9322913701b4a2f4879840221e23dbc89f26661a5e3338ef288c7019c01c8203013103963af875b060e1a0a007c8c3118e4a2c3db800f01c90f8639686a5274a234204ec463013a0a741f088e30d12411c34b84af0962379a34bcddb09763e7a1f0c8e307c21a5c04e829d04c222f432d889a94b3018c0fe8dec91373bac44d8efa943b13f47fb48d9a992026a1f0cedd07c2027413088d8941b082404d48e387c23b8a46cc65d1dc622f63af875d08b260f244dce170d290f862318dcd07c2027414e8eea86d70dcc1b548198eba1d6c34383a10e8d1a5e2318dcc8caf12d46f146518d2a124c39243d389fa3e9a13ac691289a4caa04ec275013a3baa13ac69b04c219440bb83d31dae118c3af875d208e18cc13a8f97007a22f432b874d1f95195e79e8fc90c0b4d9c2bfc8010f62144a13ac27509361a84529427584ea3ebc3a68fb284eb09d479c43d3813a3b5c23182611bce194434d875f0eba18cc1e98df30e9a37d21e9cdd304eb0f741f1872107160e9450e41778ebe1d7422c977e813b3b5c0bb84630d160ad41e982751ba6376ca958ddf013a01ac6e1866908c615fc27f8de28aff118c3c98dbf08f701541f4c14526fd0276231952b1bbe19a43ae875b2afe227c948809d28ca37cc1c08f4084eb09d41f0c4a70d2a129c033938884eb0f4c76b817704c209d479c80650cd20f849b39291113e4f845068fa287c33e5c3ae875b1f5e0f842ba8685288a18d43a3849307020a1a13ac4b3299e3b5c13a84b30c7611ec3d888a72b020fa22b5c2091bd911ee01e8ed704ea15fc1f4ce831ea109d6259863b007a1d7c3ae865b07d2199434988a1113e229c96b92910f624fec9b3853f0e3e09d41b986cf1cee3d2c10186050132026c7038061024a4dfc71e43e98cb612cc31d875f0b7e1d741f485b50b5a09842b584590c664cfc33086931142229c96b87b127f611ec29f83730e3d15ae259863b007a3cf4ac088a70f6215fa23dcf531d2e01941018dec87c31d7c2df83e90b6a16b47d78f9708b24cfa1e9ced708c61a2c15a83d308f615ac1f085552ad515ae2b590470c6e18e4a748ff08ad73b5c231868b056a0f4c23d83e10ad6129c9c6456b894e411c104856b006e381c7248ba51ea2226c44f88a726661ec4a01809b1ea6049433f8f4f280e609471e456b8412238c31c8ba51ea10f86253806707c239dca64945c87c3) (ReplayFast.packedGroup 6 0x5114a5449eb86361a2c78285b50b5a1d6c4f588d113d21d54a228a2e91a3013410688d0945f0c6c78289eb013a0f8c1ea83771a3616d42d6875b1c9e0144468820d12b927ae18d89eb1dae28bc4b78ecf30063a72517c07b0b6a0f74740851702aa13f412984af145e3cd47c48f791d5a3ff4334806f27c2228444f9303252209bc1428e0d05ce0bec9c18e42945f3b3c74e866904020e24a9787ff25221b6444f83b7148a0d6c79393e11fe1288625a8a48941312d47e949eb8636396c7718ed71d9e230474e49d38946240a18dceeb145e0aac18d49cd94423b5a481cfc706b63df2469cc7111231b0c692431b9dd63c14517831b054222443a78df09123374c04e8dd11bae1d7c3ae83d507ba0f8c381835b06ee22443a68df29123007c390838b074a27944e6431b9dd628bc78282a1013a224418d890311a63c9218dc09d1e123c3c1f383dd07c612dc25884a522c63c4c78b84ff09fa193c3a681771c720c6c79083a51e520bec1c589d291a7027478480651e1e16fc2da85ad0b76561c789864f11a652a4a09874d1e51234e04e8f091e1e0f741f1874d02ee0e94794838b141122467758a2f1e0a0a8401d889112061d3452988d31f2229347a948d3807629043a68a53013a0f8c1ea83771dae08244f5835b11a5294e7c68f510c0a3fea4f5cf5106b6566c4f58f390c9e05da520ced7007629047e38f3d149b55243f78512948300ec03386c50f561ea498193332a924f9c3a68ffa92073bac3a78f04912322442528ee291233bac5178f0505421d3434f875d0cf61d7c48192f70ac61d3c76b8ecf1df622447804a2f9dd628bc5204a499f020d6c7ec4a459ef20d6c7d54a418eba1d7c00f8b9d139928be7758f05013a0f541f18a2f0e9e0dda517cf051dd639443a78a2f0b7616b42ab8edd1df6150468a89f3092e3b8c34f817694670eccb9d4a2f86921d3c4f4804d0b5a16ec3a68a2f041a05a40d78e510aad28be3a782a3013a28bc5108eca945f16ec2da857b07c60f741d38ead1e6a3e441c985691abd28861ad8efa93d302744f48f0f1e4a0d7473949e9a68a0d6c1af8e7e939b1a6ca1949b9813a3ca41ac8e96909f027415b41f79d4e213c0fb48d180ee02ec0aa832f11a1263e032988093034cf421b497daf56210a4b7c09d0c7a18e479246578976195a4b5d7ef108525762d685bb295925667b18fd2927f027476549278c82012416a95128fef196445e450b8252142a317c04d00ee083405d461d881e0fcc11787d7300e55622e5c3b52055151e98392812781142e1698fd088b7007c074946888b3039c0d4445780364ef2093c31d0ec1009e1929720803f3ac45248547024e007c013896f14e2115c4c0402788b6413c00f8a7112ba009c22bc6a108b2115c268851730bd116e22d8703003e29c438d895d0b9e586c46f88ed2c1a38f4741445b8e06087c30e862f0e3e17244ac8a71003e586c46f88e911d623b4433884b1ed6116c2e585cf151e371c510445b803e049c22c84570be2145c22d8e9b1499116e78e850a803f151c00f893f12d6162c2c88a71146628bc5209715209e173c4f4870307f61d8c46f88e924fe219c22d85f08a173f8c54e445b924e116422d85170a1617842f487f692bb25742c88a808c570fbc3154943906210e23fbc01f127e29044c78ea5146518ae1da84388c4b1cfcb34445d8bca19c21a3c089056d0b162ee877c85230fcc757407381ee01ca0b5c41f2a8d051e8bf91e105f6433a039d7f52d9500c62e78f2c805b05d4951401f803e25f2013c1271285007e4e6862b0c3a1b24013832f0652007c22e80311d6200b40778b6d035e10145298e1d028e124c10f80730c56189430e862f08ae0b14ac984231f720fac1a3816b22ca46bc8cf959b23b5051e148892708b214ac0a681531489009e779840514a6009c2928e1c804f11742028eb114a600c4013801f005a051c5b681af2a3e110c2118dc088bb294c7a585c9259e05440a9821f00e64a9c22b845d1372155c9dd87f693730a4454b85cb14a6145c2f8888b11c2049c4dc4f4b8b92101401693fc9d4b10745b54e1d924e116401696c927f92a3e2e785cd151d2916b6492ce937326e48bb8a4494bf1014b054a5385222a5c7528e1d14be294a70ec9cd30aa471a28ac2d905a6489a039c92708b24c742da892708b2116c28a82910c5618743649077024e249c22c8457028e273470e8fbf1f463f7c0a6852b0fee0a7c78a80731e9541de3508ef2828f007c016814701dd3d8e04e916305aa3d8a837d64320d74ad48bb4a4985222a5a4a1ca490b22250a832d38b3085417e20194f884fb09f415b467785aa19da338c10f0ce1415ebb79642a08313a427390909cc7103421d4a6da35642348e34a65ab024d341414a5f8a3229b24d1d6891d2526561fe82d7045d252620292ba924f1b4c820862b0c4a1bac4be8ef325c20a4454b845908b6115c82b85cf134623dc3f48867129217c428b892709a6044c73185e10a1925261488a970b9e116422b845d132a107412281b5308229945b589492cce160c52f5057a0822a724d1d6431345249e493851d14d9413e2e4974ca08f10142215041852229c454b4a89821e4f4a538ca711d6225642c58a88a057610c94096b2949b250c2c58a4ca0430fcc43b501d87ea21da7fbc4251fed3fe63c495b29fef))) (q (ReplayFast.packedGroup 6 0x198600f87328ca7007cb4d4633803e4ba22dfc01f25d516ee00f92e68b6b007c3194033803e00ca2b2c4ad2ded121633480650c7a00ec24294650aca02641d895272b01159631e9390890b19a422cc63d28e50f8e032958f131d003e0078710876f01442608476863704e446c428fa81a55f2072c0e51c2640ca072c4b1094a46a2043c05108e9017e07283b704c6017c45e8659013a0f8c1ea8377010e346c13188bd0cb2273449f405f803e039404383b704c60c6c345809d0ebe16fc3ae85b50b5a16ec14794a90cce11642b283490ca61a1c31988870c6a27a49d0805b113e4ccca2c886d090a3a846e8805f00da4dec1d08169041a38e46ae92ee8ca716ec2df809d0b6a16b4a5484591e1e1d743aa8659252a1c7c739853f040e53842cc4565876e0a3c2dd85bf013a16d42d694a908b20c6c07280870d160f541f185650e4215dc68b98530ea9159600f83b7051e16ec2df809d0b6a16b4a5484590636021c131875f0eba3ca434386330c6a11fa22cc09d0ac615942b38f2910323a82147c01f06360edc072808704c602743af875d07aa16d43ad83e30b7618f422c8659252a18cc1ba86610d0e1a4c2bb88a12606194c68e8d1704e20a3c0228d010e523a5a329c01f063618f41db80870eba1d7c13180e508b2196431992950d0e194cc168f7d06b23a12329c9b91f21116600f831b076e0394131868b0ebe1d7422c86550c661a1c3aa4459863618f41db80870d1611647c28fbf1fe2199c9d0835b1142227c98193330eaa09c4a2c80011d7a12142b1881888b302741f183d506ee0c6c31e83b701ca021c329890313d2199c9d0805b1142227c453930326661ec413794591dae007c131835b0d8a388c7608df1010605a4106803308b202ea329c09d07c60f541bb80871a35039604383b706363c14072893f1dba194c7be86670c7a23549d094831bae228444f8e7f0cae4ccc6df46538c7a566c332868911aa3f1c34180490c7a1d7496b93031b863a2c15882710a7e0d2438f86530d863efa344c63d0eba377c6f88f3727420d2445092d72606370c74582b10a7e1c7c32986c31bd519963328ee28d0722843da87491f9119963d1959b0c7a1d743338f3727420d24450889f25ae4ccc6e194590a7e1a0c74a87490e3e0a7c32986648d073a7432bc169041a013442840e581ca24fa1e9c131020903961db808706363c141e9801f04c622f414f80e50c6a3934345809d0b6a16ec34a88a1114e4b5c98187b1264e3b740248dc308ca0ac413886c32c6a2fc430c865f1bd63a343a482090af637b45c381d9039a01840ca92dd28b6395a072cf79009218d40728f890cc6231ca4d95371f1a228432993031f0a1b0c15843d3876e021c18d8f0507a6195c3448f570ebe1d6c3418ce11f120bc49858e43278e3832344c3e707aa0f742d6875b25da22a232bc68b109d0f4e18d868b013a0adc18d83b704c622f431a80871dba0124a94831b010e0edc13188bd07a63b7472686891e0a0d2477d87a30ca6007c3af85b50b761d24389857b0cae199402693868ccb3a3473d8e970cca249a32bc5bb0b6a15ec1068e6e87a7566c76e4087876e0c6c782809d07ce0f541ee83e30fee1c0c1bb895d010e3adc72784ff097612bc6ed8f1307a6391c14f835b1eb64bb41788cba810f3c1418d8087076d09b6331889527c1021e3fb8703013a0f8c1ea83770c7212ec25184b5010e3c5c4e98ddf1f6e3c9c7df86571f86198c9f088a1260609b416a829f1ebd195e04e8f1701ca3d7c16a8c70810f12d425d87f70e0602741f183d506ee098c34588bd0caa22cc0438657053e2562043c0871c9a1a2404e83e307aa0f9c1ee875b09fa25bc6f748b384c622f432a80871c9a1a2425d809d07c60f5434583e707ba1d6c4598deb141225be028829f25da1fcc4b748b38cc612d425d895d0fee1c0c04e83e307aa0ddc31c88b31ba20d6c9f088a12606224413648b384c622f432a87f70e0602741f183d506ee0a7c459895992b2458c5108c7092bb1a2c04e83e707aa0f743ad83e31dce257425a84af00f61a24726829f1f023de497687f300a225be4b797108fef098c3fb8ee71f1a12bc45e86591ef11fde25d87f704c6128c25a84af143a27ac5178a41117a404c7274a418cb2194c7d14a2f9fb238c47d54a1d895e12d42518263145e22f41e98659143a3f621e9c3d31d6d28be00f875f0eba393c7e38fc30cb24d624f5c4a3013a198c4f58e4f1f8e3c5c94a8e8527c2225499349eb896a12ec3fb8263117a22cc7ec86591d6d22ce14f86a50cc613fc9f0889f11663b4ca768e3492df380c05d47f784c637c425184af1bbe1fdc6ed43b786361a2c04e83b70565257625d8dd691a30ebcbab43b786361a2c04e83b7055d22a622193290f1d1fce22185270f1d0ede18d8f050b6a16b43ad88a912de23443a483b71ea639dc33294831e7201444ae43b79dae16b43ad85b512de234449f8e6f0cd218f4993820706b2520c3f993030db222841db9581071612d43a48fdb1f5e3c9c9f091dc92df3b3c76b8e9d071201bc78c8edd00a24a544ae48a986363c1404e85b50b5a1d6c4b789eb1e1e3c243348a2f13d2234475088a9282d28be04e8f0f1e1228bc750820107124ee2517c09d1e4a0f8c1ea83770d1616fc2da85ad0eb616ec468855b1ce6151468a84a30eaa) (q (ReplayFast.packedGroup 6 0x49400e8265004a099c130802b21263be48d18efb22d203ac74189271d4e464475683eb046243f41ac89ad064a279a756c26322fa10a421396ef12024332753c02b003a009409284cf212603ac4938efb1d06468c198826122d23bec77c826504ce109c1f5823121fa0d644fe49d5930a03f44e8490192020bb44ea495f935a24c40bd895e9d07087c7414ea186424a3a267c9c9099e098470f98089d3b0e8c746d7bf07493a1605c96ae92e3080480f44cf93923a142678e1f04ca3a3413382611d2a25c41f54e9b9d2e4594169918c9d2f0b6416b915c9d2b3b2416c8eee92e3035c06d8971128a101c20289ef076a289a746c62d0c3e098476586c905b23bc2267c0d1024a098c00e802504c2107c21484272dde0cc415688552622133c05d4e859d0a035c4bc4e859d0a0344b37963901b6296e4f7870f14b53a1606896390c3e18c4b37871f0c5a09848b482d90d92476a741c41f080a4aca740c92d01ae24c273fc3352f3939ee1d795ee9ce70ebcbde4e5b9d8a2b82076c021002e03b272bcff50489393e7ca87252b95391e0cf986a9c7b0364c244e2bab861c7a711c40d063e5f62709c40f0646523ca8c4e0d885a50fa6efc7870bba1df639b877d2c3217fc2d48dde8a6f103c1f988f111ee23e43eb87e9109608bc3d681290875111e208840d1aca2a2466440559c7a358402a84470a6d37be17890d0888f384c58480551c462de4059966f1ab21c3c71e8d6100aa111c6a08e0d199210347098b092dfe0c740ab816101ee044428b8dee9c47111c6a08e0d19921034315884311c232048bb8d528a6f341cb1c85371c462de2706ce131612044c1958e3d1ac2383405b80b31a9216545bc4e0d80aa055a54ec1112949015602a8c2f153a111c6a08e0d063e3202706cd53088e350420680d119021b0c7eb405580aa111c6a08c811aa60c7c49fc40f0a1f1b0c6fd40559c7a35842238cc900aa17246a98d591902186436191df0f1e59b470640558a1e101c6838c810462111c6a0840f1aa6186436190fb1e860d741ac91db00aa4592287ccc91c8e2c246a980e7190210fc49f8d651c6238f46b085d10be2145c28c8d490dd2044c727850e927f38f46b08d5301ce10fc49f85170a3235240898e4f14e2357c2c585831c562de2727ce3d1ac2286424384891abe16fc2c18d58927f38f46b080e7088e35041f8843f0ba2103c50c85f12fda21dc456889301ee0c74369884b062a0a2c22d893f0312341c3158b789c8f354c64084471a820c941f88e3d1ac2390e28e88769c7b58cc5848e13888e384c6a04e398b8e5862709cc81064a3ef46a94dd79c822102538d6970a1e06d4369927c89eb0c7c99c4447888e38e47098c2f1c86359420e8e3d1612354c5388dd7120a356450c84f50a2e14646a480b51eea085cc178189036a341cb0388df24fe23b4124964301ee1b4c2878159010a116a27acdd71c8635944828d591c2630bc27a9639259e341c2d4960711be23b470d858f0e42160c6a493b11abd13d66eb8e3d1612354c4828d5901a232048bb86c311ce160c2c788651abe352427a80b508be1494ad14e438f12111a71cc78d1ac1375e5bc84471c7235846a98c810f1235948bb88e910ce16446eb8d589c7b38e46b08e3d0a3a354a71ece13185e38e46b085d10be2222493f95191292332271cc78d088d38c6bf7888a9c5708e46ac44479c2630bc2028447084a35942eb84211992112c1978e13185e2c2407e8c811c5635847b08d529c5710142e393f521a1384e50c8dfd1c263582711c5911ab137f620285c725c637f421f4e138846101450c8e131ab217a470ed2852d9e1a0a709ce130b222de2709c405047239146ac8e0d8b06357a704c53b03ba15ea6fec609143a39726fdc3f52be610ea6f9c3f301ae556cc274df1890e61026f7d7ed185d377e27e85769bb717743c584250f01375e2e785f10b16165428e8d5f1a922c24b428aed185d374e1f98f71052137463eb88e12eed228e0ba87d71c1d155e2ad88a30aad371e350931e9b870c94c134dc1822659fa6dfc1b51abb49fc9364d158e06586a680c53327611df62f1877c985b10445c2c3ef2f1d2a769708cc8952f148c2ff4a8f8bb23b0a540c7d711c2383c952876294e317446b085d72c0a3592529c5c72c81293637186dd0b692926aa486ef0fda23343964a45871a0e248fc4a41a2820e2c89a4a2f8bce4722052c0af014a00ca510d47d27611bb601e84ad00ca1bb250ec0c500a6007a504d28513d70f3411d46218c420cf43118617052927a619293f32d01274e39c8dfc939b01ac9ec487380c238223e6c6f90a961c7a3dec4110ba621cc2b6412fa39a433c097903a827704ec3de822e82cf059c1c2833b0f9a071a4dcc7390ead26ae7078b85137d1c262ec948686df179c26e86dd0a21015602a836f2ced1916322844f056209c438486c092df18ec33184ed2a6d007e00f928692bb007c6fd4959803e61a2483c01f120d24fe00f982a924f007caab4903803e600246cc01f2ff922f600f97ce9167007ca0248a9803e30b244ac01f29451c4e00f8712910f007cb92486d803e5b92428c01f29091d0600f8740909f007cb6c4819803e5c9a373c01f0dcd1fde00f930c8e6b007c39a47b5803e56ba399c01f27351a2600f8d5c8d07007c7154665803e26aa14ac01f0529) (ReplayFast.packedGroup 6 0xeb42ef82211cce1e1c0928a270bf239a4072805f0f0e289c31686270c3e18c448389ef118a2512072c9a5024a00740128e6901760eb42ef8e670f0e289c31686270c3e00bc318802b120e27bc07281ef04a60f349fe81a91d1a1572734ce670f0e6184513c61f003a18042e285c71cd127be4d2801d005e00ac73e80ef11b92516ae687490e110eb630f801d075a1804c3083ad0c3e3a621d6c3ad024a3ab21d6ce670f0e04944d2801d004a00bc2ed8e83043e171c46e92e330c24ca41ea80bb024a009401780e503d25fdc4a283ad01b6400c83c81ff12a90eb649889ad075a26ca4a2ca27128a0eb44f74e8d8e9e51b2741ce670f0e04944d2801d004a00bc0d48e690b8a1574c30874f1d0539a601789a5003a06a430f86311cd13a0e05d946c9cd31c7c2678de31cd1399e0928e670a7b176c2e395bf043e269400e802f0c6256d40d788dd0a7a10fc1ea839f0b85399e7338e6d1cfb00bc4d2801d0352187c318871f099e39a49878de29cd328ac4cd89f29ccf26942ee95b50c3e18c438f802f003a06a4130930f1bc6479c4f944cf934a133c4a54e0b804a00bc2ef8fee934b382c7348e01134a21541bec26304c203948ca918322de45743a7874d23220df48c94e01864a27224d2ce691cce382c09283311c021e1c97089a5063a0fd421d8e77908639d64708a549cdf098c13394749c0339bc1558e009cdf187c31887590e3e39b62ed95b49cd328e4733c61f0c621e34a278e6705561d642ed8e2a9ccf1e34700c2191c02576a705c9231c1602cc4914e0b84324ed4700c01d005e17142e381b0951702cc5ce4a7d8166085a532cfa92e8129564e4917714d127761318025005e099c20f8e8d13b9092e12589369447248c07e89de942b098c00e802504c2509c42a49dd84c6099c7b3499b92ea30b453e49218f0e3faa1d6c1f5005e00940f5826307de0ed44d28439108249fc4768a2313362a2cb2187ad2e76386c36980f7142a1c841d689210a8e2772511c3ef0b96267a500c7291cfd269620784111349261619a961292cb581c480d2a10c55200e2e285f6899f24d4bc8892c871f07642b042f38bb6148c2fb424b899e09840d588031202259451189e70816092c9598f0f11c6612416c89ac8497261448081ab1446279c205896507e624d4401802f003a06a4131842d086227445009171274e092c85f82ed05e60bec21a838f108126160d58901126a200c01780251309288e0d58901126a200c01784cf04ca00941338ed707d6108c4c2c1e9130a06e4890490192f225540bd802f003a06ac0d4880321e123ce2bb85790e4206d447948b38bc65e8a401c02f0356133c01288b303d2275421192b3144624044014a23805e00740d48e6e93ab27541d883af1275275649a83b313cd22ce017801d035606a4267826304ca099c45989d507d6288c49a83b313ce108c7dd8984944700bc00e81a921ca0ec41d7893b08461084131826107120e34881910706b644143a58855065e295447d49d59cee0e2473448b3916624061d88954916706ac401c2071269133e00e8025005e088410f81ab0352133c0f488b3120224d44018984920300bc0128221099e07a4131826112023ccc7868eab1cfa0e4c1af8f8f1f161d247c9490184c6098448083591d3e0e2478349019cea0e2473348b3805e133c00e821f035606a449b896713ca05ec73644cf87b6088426741ab803a00bc133826106ee0dd438d81aa899f098c012802f04ce3a72143c63d050d0396092862d0c3e098c00e802504ce09840158381099e22cc38180e513aa0e8c4808377124e0dec20180eb041a420484180bb0c8e124c364909113920b5484282ab0662423c173866914c90a1e34a828711420004a834901920227f24eac90101ca02244598703099e098420f842b0852109cc1889e7140226144ea89d1135a0c9481293c0920322cc2678125003a098401580ef108b42041ad908681cb22cc267812504c2098c156831d0566099c350890106620b9c2138e0b074a5114390873f0e722114511861f282a0392422c26304c2420484190872006422c10488449203098c00e826704c200ac1c0841f074a0e8c3a69445226e101407590812106421c801908b06b6082492d48b3824a098c13088b3083e109c7008ea70702133c74188b3083e10a421381252dde0f34313861f04c600740128631005602ec75883a9042615843a592950922240475b80eb032e1c7a75bd083210e422c83c908f211212bc4604eb19d4e049400e8025017607d41c084cf116610a421383cd0c4e099c130820d03b20dd42488a551d5a421c839908b21020d6492d4ead803a00ac0774a55824a5bbc131826122e2456c85d8a5521d93a9e09288b3083e109c350833110a92406131801d004a00ac05d8239041a03ac83c908320da422403789011e324214155908e9c030cc41564a5586b22752459ce83099e0494131801d04ca099c0158381074a0e8c45980eb1c0237fc1f5908704c2420400e874b28da423c525907306e208343684a4b86b24c9c10393129167098c13383a3074a133c092861f003a0994012863100560e0410f874b28da3a9c45983eb0e3e172475680ef046d288e52a8a232cb2292a756c53f04c600740128231041a1554841908f01764224334849325fe3c62753c02b0b5a0f549fe4e83899e)))) (q (q (ReplayFast.packedGroup 6 0x24d6200965292630ffc7b9492980824d4a487c4152d4521162998df08ef71d844204779881e009a3bbc8410c550fae21287890631099e1e68b1884cb0994133875b084a0faa220c0d91c310df63d682f12c850c2621982e7108a39dc8cd42878612478c1438441000d0a1e184826322f60f34143842b0eee478450c838b23410a1e3c7824b050e00943bd42878496171c21f834904c2459c131917b04ce46841bb874f0e92474c8f0838b050e124c257929523610c261e6862d0c4e00ac1be83090ef21bac3c7842d084e243c01285c7276a4ff2487c24b1316281451e927d037224ecb2d877b921e25a21bec62d0c4e10949b9430984c245b4316861f0612465436491df05aa2722184c62d0c4e0c24375842b0ef6098c1be8a189147010462e933085df0cd4bb5407380e65b2c86582ef21751df620797a51f4904ae1f9840f0ba2408421d812b28e116de1f9953c8a0716e42818576899f288c4cf4375882260ea1b8c3f9135d0c462438a2083571474534402f8e0624c2012c02512f210cc26785d9005e1e1c3be402f8866243c1e6893504c2228c54c4025835617743c380252b6a2554542858714ed00960d587870bba25e44cd8375086600bc012962b03e61d6c2db95e5125210cc2678263042e084c1b887590556460c88f916f07120c422dbd2b30b5e16da1bac433099e1e1c2ee962b079a0984133837502ea383c3ea927f1432267c7d28a84933706ac4b3c78701ea257e78893d2926b098c132831d108a582449448a3b02e609c381884311460dea0d5ca99035625e2493c1111227149c9f541ab8866133c13089130e060dec0ba8e0f0fae210c0d59826922706acc0b490f84ce09841bb8e2d06e9242e0ba9752920f102c6fc48558e6e34021d1c3af07ea3fb43b1437dadaa47a20d5c31d01e506a62ee86cc81e7001c30f8263003a00941338261005603cc0fa8a8b10aa2e74350892903520d24ae584790356249cc18837b041a0e8c18889070e9a61fc00191ed245e566c90f4311803a00ac0758967121e565c4d841ab84c609843a7874b23f647b490a9231243e0e2c32480492a8906a600380f3151621544948311035206aa188c74d232906ae00380f3151621544948b9d04c606ac10683a9120e0df448741ab800e03cc545892904c2242a0d4c74f232903ce50a8913003a00bc130802b035606a4188916d232a44044af82d301e6425a188c913035621544cd8310921745748c8919321de191c377854506be59ac1f24311800e242c017801d03520094130874f2306211418881e921e24e9c8af91a306be24d24cdc007005e00740d4862d0c4e098c130838110aa1d3c3a68e6f0752266c42286eb13de43bc8c78563230645748c89193008a19ac52441ab9226098c0d58855079a26b48c191950e9a4c6c50c83b312a926b60d583cd000e098c13296091089254674d89b32121244e003801d004a0984015895110aa249c3a7874b1c3e46544228e6f234e45b48ef82d51225254600384cf04c226b44a889c513f20ed48c1915f05aa18b442a8c59233d26b64fe89ad12a926ce74b89b2935b0ed4316861f0d9226b442a49b3a1020b5484249ad84c21a848cf918322be0b542ca89b692cb25941e195ce934b0cd4ae7499b84c6099c21583a4932f5bec21c497587e65ba4b71494b8ba210e4c2488411092034493f8867048e17c407b851702b524de2ec85f6926305d4c35431184c609942168310925b173c3b8492994723804491490b93aa242a489c9b312620ecc4d8490b93ca28141da8936908b277c4e4831f1471001e1338261000e0f34422837727762152483c9071216290489c490b872629148fb4907a42629148a048fd8ba25462422c0070846267c4e4884513f923ee15d933a908b001c20f8a19043a001c21089df066a0ffc20482bb106a237c52a42d78fba56ea003c00707aa110a003c9c908862e740038403080a112c00e802f04c221543a789fd12f20b5c05981a911f6255216bc979003a098401580eb12460b5c06b884491f705ec47d42d791fa0b6416b91ea91fb426416a90a091f743bc16a90ea8623043c1884007800e4acc5ce8405080618b4131801d04ca09840158855089623ec3a78c5901d6050c8c6919f22ca45e48ed831121920d6c17689d091f718b462c82612122467c22591651d361d3c4d6835b23b5231629193928d9f176cae1424b899e58dc125453d8a524e4a125c02f134a0074267824b080a06a43c6862d0c3e18c429e85df1c56570c2fd86010d9e231449a892d1296060c47e48c59bc627cc4ba817b11f914f626789a513ba007401584cf04961014075802f134a06a4012826103d24e9c49a88fb1d0242048398359210d092e267878d134a00741328025005e099c89b853d035223142d685af07d6108c0f493a704952316aee84ce8a7b133c3c6853c899f269407284cf1226578449d89e70c3e007401786310e3e06bc4628a2a91fb43ec87e870f14b61b0c4e144cf899e039448344cf934a187c00e802f0c6206a447e871f099e27f4485817f02f625d2485c025005e43f4387899b0f0e274c70581e914223eec4cb48fd81ca26942e296192bc2242c47d88fd185a24a24f7c263004a00bc13381eb2e3207ba4a2c8e711d6202c4259747078a10da483c5c7276a248a462c17f1f950eb62e3986081cb) (q (ReplayFast.packedGroup 6 0x1fc8eb90ff008a020417382f123c202548ee826b029240ea135d4fb070209aa137c63d10a509ae8d2807f23ae292c87f414980fe475c01c916b21fe01146e687f50f6212ec4394095807201fc18e865508ee014415b40818a164254a3c808123ba47046e682d50fe24c0c40e88a1064e04c48e684fd01273aa48f040818cce18f4a3c91dd2a16373201cc07f23ae43fc32e8081007e00e484a903b053645fca2b880110ba024c8e0889b239a132ca0a4081810240ec14d8081207601fc8eb917f28ae200442e80932382226c8e684cb0e49024e32e83b6810301fc8eb90ff040a1c942498081238212f418d91cc81031c94249959f0f524ccc030945e80ff43fc03f90cf0102464c0498095238102c602e916a812b1e1481d80392a9e017402b916b212a0b4c8d2820904d61fbcacf40938102464c87f8093239a554c2649095012a45fc39280b122d5025626480a70e4a45aa049c0812326024c151917f014e0aa48b54093a1fe02048c9807f219e01b4098809300fe020428b815f2076464c28390fe8127124c266903b00724fe4102917f012a1eac3d493032666120c301829d234a54c48b5408181020aac81d408180fe433c87f808900c200e410282a70542469410c916b06b2024c8e6812f096e025404087ab23824c0c25f8271154a190c4c78158812745fc86780612aa6425404987ab0f524c0c948827104de180c8ee8285271e051a040c061012a1ea49999361054245fa03fd0ff029201f403a808100fe44bc81d91c10d1e45fa0a4c14922d601741f191c088b30a9c8c9405d80ba553a1f1c14922d60aa481d829d22fe43fc102803907c5052687f814922fe0a848c98459239a554c27f9095238202c61698045054640ec0998067234a08240584459a1fe05248bf84590542464c28284c70a0f022409c84b7040a08645524505a1fe11641509193099a40ec09c820524d62a9a22cc2a123260114327812508b2124c26684bf2076470410280671b9e15bc8f092bd23b91166150919308b2131e151903a88b3049428b8045011212dc1028161013651e43d591dd260637320a4c0a723260aac81d8459238212fc97b84ff239a469425b814888b3029c8c982ab2076011410283e3894a50420a8c1630f8d05260539193055640ec01d8065041202643d593032a9247943d493330c9e3bfc780856326be470425f85070a0a152c23940ef81de42540539193028a031475140ef81ee029c77e80ef2076019425c81351fba0f8a077c6690c7a029c8c98075029205448e0849f01de02e48d288c12a1e44bc87f81690ff103be02880bb234a19a4460950f01dd09d610690fe82a301440539193029201d4334863d098202ec8d284b52a1e600c077d0ff041a44ba053c0a7236a09d481d8a2714424702053c0a701de4732053c0a7219e09d481d84a91bea28aa077c0a7219e289c27f91c0814f012451391c105da01ac0778131239a13f48f0866f27b21fec3fe9303116e37348ee8151014e475a0a8c64b0d461b2a077c2ed01de473478f91d702a2116440d82b088b30b545204151944e470413a903b098e01ec33d806b01ee4784c0984dd1f8a0b5462c91dc81df09d481d8459212a012c51391c109fa05448f0866f01de02f4639445980d6192451391c105a6569409480bf0fda228c94884e927b228f213ac859236a12c413a91d710b246d4324803b144e470422c90cf09fe473409c8a150dda47842738a41a85a477222cc12d08b109d642c91b50c9200ec0328a27238212cc46d8275147b2a148f0485980ca289c8e0885923ae19a451e93d928ae478428490ce947b00ec3fd9291260628f4ab68dcd092642544c7d47923b9216601d8065144e470425f8859131e433c17688730f561ea498192911b9a0a148ee860328f254d484a498f944e470427f8509239a28548f04859896e29048e6445985da289c8e08a8b1b9a477422c898f23ad116633484b308b221624c7d42d23c212c44c74a8b80ca1fb43fa92910f624f6443991e1095a2a1627e91cc9483289c8e084ff219e554c84a8a4114b713f48f04a418cde54b2513ca271482129481d4a41944e290424b91b4948339445204a2794b6289c81d4a5b8076534c3f68a559b9a291630c91dc9483475c71084a323ad28f631e889f0d21289e5138e2123ad28d6a6a8f2e944f52448678a2714574f1c84a4a27aa2e5544511d1e50e9e47a218ac4ff0629288618e826904fe1e141574a158272263e4c7935511612736152829b232645fc9e389cd219d284631d82a5053e46948b5917f30061e8cabf912f140b43fc32b88a093fb1a7cbad483f8d8620fa4fcc75300061d624f5c251049e169c4f541ef8036005c0f749f382c60e340fc81c693a7178c4e949ef8e7e5d824f3c3f31082210c93f87d724da07ec95145158a2a427a281c5b30a05172e1f785ca93cb100cb6f49dd8f123f9a1cdc3d7073527561d8978693a70764bcc493b884e24ea4e8c5d11ec124de2e28936938b171417949c38bca38224dbc41f263526ce2e295cc9137127c44d49b18bae61724d6c05517b9266e3c389d2859b0b64166434d87fa0d3240bc4012eed0e0e20983828793212440b43c387860f221cbc413072d0bfe1e182fe92c70efc4b14295884e0a522ddc32b0b75262e1118a3492d34db4b564819884e206249dc32b2f4d) (ReplayFast.packedGroup 6 0x464c02791c11236478402e85012399017601b91d7001246d431d8a34809f00e48b582a52326017402790ce80bb00248da803723ae18ec78f806b239a236c52d404f80f600e48b582a52326013c01b91d70cd200248da863b0a12478446d945300de228444f912f25ae4a444e690950f2647340a5804704ea02ea01cc03723ae0174450803880bb291401b91d7001246d431d8049260609c43ce92d70b8238fc05391930cd2096c044844f265a1b042768645239a14c419b86f502aa1f040a08b1a80730024a7f91b4806f017481d8037007245fa02ed1a5006e45fc00491b5007a018c2bf805c80cb00248da8465008e139c27490ff23ba0dac84a405d80ce45ac01b917f001246d401e8081219e01748978f5908b1017601b917f00ca00248da803d0102022402e91c1012613f409780970f521ee48e690cf00ce45ac042809b21fe0a3c3208a408137098401b917f00b205a401982a7017a464c17683d2810301748e0806722d600dc8bf850923c222c422c405d80ce45ac130803722fe019400491b5007a221474393ef225e0b9c1c0808110be1ecc02e8099012e43fc0fa812500b205a404d873326c5026e033916b219e04b422c4081806e0522033c03722fe019400491b5007a1924031889921fe019c3d587a925ae4c0c99982b104e255241a583570102473404d84ff26c2470204dd1e50c9a00248da8e8b0b824ccc948803722fe192412d844f1dfa433c04992bd23ba0b3c35d84fd238219d4743935f25160be4297883d0de9024e8bf91e1028e550a040c009236a00dc8bf80a72326019401e81f70aca42548ee8053285a0fa48f09541219d019e01b917f001246d4031803d0a25018e00484b1236900de00491b5054640ec258803721fe00248da829d22d61924151903b234a0a848c98263010247040338929212a018c3d593030125018e00491b5007a21cc0318284812700248da829d22d60a848c982a3207600f452a4081801246d4151903b007a469414e916b01021eac98195491445020601b90ff001246d4151903b007a46941509193053a45ac131887300c6433c89784ff143a47346fa9094806f00248da82a3207600f48d282a123260a748b5820312c21fd43d8959f219e01748e084ff239a00dc256897280bb126c2314037a39a40ec09c82a123250026004903b006e475c02e82a322fd017601b91d7001240ec01cc2ab0552464c053916a806f01748b580092076024c26591cd092600dc8e086670072020444f933328b2226c89790cf01de45fc131829f143a464c7859094810301748b5863d0126124c01b93a12381017601c826b0126124c01b91c10cce017465f912e80bb002481d805d053645fa02ec0092076024c01c8169041a01748f2863900ee124c01b87f9238101762aa9300806f002481d878509820202004c09b23ae04cc8b5800900ba4702004c0390136475c099916b234a3bfc02d80b1225e0a748bf81690412098478084a504da433c03e8a1d003e4254066803700124d1c3d4856325224fbc1c081f3049a1534ab5426d826645ac04d91d7053a45fc25291a504121164447812d2b2a2002058c09b23ae04cc8b591a5016247047d6829d22fd02c604d91d7016204ce01c809b23ae016caa791c1109a47948d2864700761b141ad9578813704cc8bf826d2382026c8b5826f1175026e099809b22fd04ce0498493007246940998485232645ac130829905a642547248ba523ca18e4c01912f143a0b540a9956b1cc203c216ac493011204bc50642998cd2024c249829900710b4e01b84930a2504ce099831d0d161282142d12f143a433a099c09b063a1a2c1a3409b850a464c13691c10cce098c0498493234a026c84a803702664d2a04dd1c10cce024c249809b225e21e429f956a813700e450e90cf025a47043338093092600e4104809b05331ec442688a729864792142c26d2382469410488bb053245aa136c2630126124c01c84bd239a09b48f08663050a464c14c916b0076540445387b103fa433c8d2820900c600248978a1d21290a1604984bd239a124c18d826f84124692136d1a5012612f48e684930072082418d919305320c1c8b592dd00760e04ad0826b909a479204ac29b22d5024e345808180724a543aa407f853e45fa01cd1a50126470403f91d7010240ec25d8039232643fc04a916b090a543c525917f0cc60e048f0830725b9025603f91d7010240ec25d8039232643fc14c917f29923ae2049d0ff010240ec03f91d70976019c8d2946308c50206040916b012600e48c9807f23ae43fc14f917f2a224692049c07f23ae43fc25184b52382473479384fd23ba47848d2826d264d020601c82a5232500e603f80810126470401c809522d505269b0917e812b475c2518695113e0a6ca69917e8127020403f929d0ea9020681d807f23ae00e48b580810f62229c328408180fe475c01c916b21fe02048e68eb50e4a4704249806728b9020625c8139137500e601c90cf00fe0204134831d056d02068eb80812606228404a809304de4702049d1dd23ae142404940958c7a195479391cd1e5e0edc8e04081aada28aa01cc07f23ae00e48b5863d0102025481d84c1099647048e6889b27b63cba04ac081092600e48b5807f23ae43fc022887302921ec48ee88a70caa4af4a2891e0810300e48b580a722fe))) (q (ReplayFast.packedGroup 6 0xeb44bf8487147e103c2638a7f12ea05f41d994fd143e1c0c39f8b94898f2a34263870907661cfc50f44cb88ca1e1c231821d08aa114c200883910461f5442088df0fc6383cb708ecd0ec64b6c0ba87030996133c0dd81f92d6628b4c358a30899f5d04122840f147d132e0ba81fb2e82280c7d98a1e898f10044cb84390e06210c3eb8e0f02ea61ac54344a18e6e4ec224dc3232b39119e2b4965888cb1194233448588aa114c41c88df22ee272a233c4670a52120e9c98a3a88cf148cc3085ff0b5216ac2e384830bae175454d85230f16119c5184483843a115422988390faa120c4bd96db1249120e9c98a2888cb119454b4471881e184430688f10fc6210c70d824528325aca232c4930bda11942cd887b114e2a1cc3085a9092618343038451090e4ec43a686932375119eb62877527611196c3085c70bb6148c366821d08aa114c2ea88390faa237cb0d84650f0e29fc4bf85451c1d1196229821d08aa175441187e311e2103cbb24463b0c2171c4bd445b816a056222cc21d08aa114c2eb8a71104603dc3f187ac87d302d410a43e3890e29c21e9c7870e6e4ec42d482f28773145c2ff43b78bca57a21c4c40326b50e0e20882bb07e226021bec42705120c4c1ef956086e349fc476837c86d74b4c1b843579d9a5adc73f434780ba172410f8487068d0d2e02e85e10b92087c299857727620d1e247805f2702137426f8006866f114c22a882285db109cb324281b0625b42082c29529ba033a04bd0ad0a290206040809680df062414a400d8712080403782ed05021fec3fe87ff26061eec3e786d90562071c1dc800d064a0412193c5df04ca094a18dc5cf0ba2312a184c3c505a20b2ca4f822e860f0fc41ba428185da01ac140404786be59ac1384007800e011a17cc0071439029600380a485ab001c52642d3800e188214dc0071c390a660038dfc852b001c22d401f800e007a147c00712b90a2e003895882ef001c0bb4287800e240a142c00711b109d600388bc84df001c454426d800e2252135c0070e250996003888684c7001c4364261800e214212dc0070e810936003884e8497001c40c4203800e1b9a0fec0070fed07de00387348357001c3da4151800e1cca0a5c0070d1105260038682828f001c3324139800e0a52099c0070cc104be0038652825b001c319411f800e16fa079c0070b7503be00385b48067001c01940e580de4fc2066c235046e0f342d38252817f07ec1039138816315140228150814f1cdc9ab401d8d6a37ea003c01d000e28e400e80f281370fbc3be4097a0824222049c0e129823a4a00ec01d01260cac51c830913bd02569e9878e81270cbc00e408194da4104744407f87fe45dc36195d680cb49a40dc94a080571744709402591da49fc2eb80650489007600e83ff13910076491807f1526007451c80250b8e0394b2d8e6112aa29dc2c99861149d007603f8a93003a100c125401d8102087c316861f003a098401586c901d6272474a8dfe810301fc54982651532592c491831d0c5a189c30f82630c62107c2118421050e2864ac9899f099e277c10e93c1217642fc17a838280ff01fc51c89230356020410f840504ca2a642e785f11cea222a040ca6912f260844e4407f863a10cc03f901d133e4b84198407f8356248a038c1b52e35019e93f88ed2e820196afc8e1a808f1c4c02340638a9a11c47a4405d8a6617842468e5e809f0a2c08f40478b9216fc941403982c601a43c8403780d202fc3cc4009806e475c00491b5095e00dc01c8009008e1364023903b001246d401b91d70c7601743d487b12666229c34b804e80bb011c81d8039006e475c00491b500ba13fc2438489219e018479d8ded21fe07d40ff948d225d017600491b5008e40ec01b806723ad011e01b91d7001246d4023917f2afe00e402e91cd098a470402394d522fd017602e9193008e45fc01b91d70cd200248da87931e3e42549e390ce808f01748c98039006e475c00491b5008e199c8e084c5239a018c8ee84e70cee0252031c03723ae011c33191e1001246d4355869511424b5c14d916b00924f5cb9991e4808f00248da803723ae018c31d869100e247343c9909511424b5c9818039118e011c8f290ff00ca45ac05c804b28ee02dc0144071801246d401b91d70c76228496b84670a7e227c9998039098a4704463804728b2479487f912f041a195c0b4930122d5018e00491b50092025202ec03723ae002450891b4807300e481d803723ae00248da806300ba019e46a91c080c700dca6491d680bb01748e691a5001246d401c903b007a00dc8eb863b03fa2964867912f0a12478433186931c0e228484a92d72afa144c87f917f04c6287202ed1a5001246d401c903b006e475c02e88a70f6e47043d884ff219e01842b5405d801246d401b91d70c764e84027c693238200dc8eb866314b500e601b91d7009e4704333803922fe00248da829b22d6469402e8f232a1e281202ed12f00e200dc8eb80091e2a46d2027c009236a00e48bf829b22d646943d190ff006e475c02791932ba2393402e86572999017600491b5053645ac8d2959b23ca00dc8eb80490c764f542bd853900ba22849818dcd04e247741a497c880bb00dc34a91d6809f01fc01cc03922d60a948c9804f23820174a4890ce80bb00dc8eb8009236a18ec01c916b054a) (q (ReplayFast.packedGroup 6 0x7160d181c50b1e08dc72281d32d1e5a54204866108b2121c4f68a2514161c3c1d144598b9e115422884530afa1c843b788f11dbe208a1dbc0c5042255bc0258032846f163c0fa85cf046e0edc0cb963901a2116410981b508e210742654471889e23fc30f89830a3a20fa22cd29f0b4e16a422c85cf0ed21154229821d083a208c47887e30ede1c842bd81b5099d1166b1c80d10c950ede2e783b708aa114c4f689912c0e0874afd43b78b9e0edc44488df0be2581c28b8987090e116211bc58f091608da1dbc45508a2114c1db4237889e114411b821d1dbe3b6423884c1132108de2e7845508a620e411b448b832e5484b1c829503ae027c1084471889e115410e89872c0e1c3c472886f0a9205d410c423791be581c4ff41c58346173c22a8453038a08dc5168e451332087441c88890be2146452e423783ea158c2e7801300161154229841107ea08dc4cc821d09960f1c41c882311ae2104478942f08721dbc1c681c6846f10442e796950cc2284c4fa83af0872212443385f12fc6147c48f41c5834607d42b1859910ea21ec3e588cd114e291c0fa85630b9e113c009800b0c1a181c2288237145a0fd41e38999038a074c8919125097e1a3489443c788aa114c10e882308e108de2e7845508a6391411b41a38b9e115422989570b2a16440d18a47078e08de4cc821d083a20e44448236878f1644b4a8a13082e165452385cf089e11542288453046e222441c83c71dbe3b6410484c11b9108de2e7845508a617c428b8237104623c4242c76f0ee21c8436984c6846f114411b43c788aa114c76a8838876f20e411bc4871dbd068e2e7845508a6068c10e841d104623c411b41a38b9e068c1e38417076e12144c943b7ad2a064450541a38346195473085330b9e261c4c885e1090e0d2c39f898907620cd447941a38b9e068c42088ed046f19943b741a39cc219a40c889ed0c5628920c8c5e51cc214cc2e4821f03224a0c21f8559046e1c5c1e683d508da1f3412980c9025d06462f285330322068c1ee8f4d025e00cc24583b687bb179429985c9043e09449428a09025e0f74a2a4669930e18ac4c64667836a26c2332c7210695198e576892a8cc3074c32ec1970425195e8bb831f2f8919562f2829a8ca714ec0ee818f296107560e581d50529194632289ea89e7113c22984f28c97113c229898309e6264a322c10d020e00ca321c423035500961448024820b190421485c9049e4a140ed85b3052a04142da4641821a5a3231ec963073118e65378e05141d18ce2f5829a8b6b047ca0f45058f1e032a14dc40508460a6a26ec5e9022252f2231ca9507730ee426e86410c72118c2da858514ae294c4b643b98b6a13741dc85050c72118c2c28a572cae266c4f697e714150ee64d084dd0c820ee42828639084618f4576963114de24ac50180d90c6656c4adc463d8a0a3974231844d0c0614041dc84512371137631c85b50c86086c31e85850ba60cdc43885050c72118c4c88609036a13742c38a0b2bb2250231ec5b50ba618e4321821b066e1f8c31e87d50c82141423186451f4a5d64505962713d919162da85850c71190e2da863908c6190c2c28a428c8716d4282863908c6190c10e8645053216144c846458c72118c2c2896c8c8716d41dc8505089e114c31e886309de0344ad3897a8c831e3428243b98a0a1e341dc45b58b6a2a1a31ec45508a6174c41c46398a0a1b3c53c4633889e114c06c84ee8b6b16d428246318f1a3b0a2dac44f08c616d43c691b72c4a022c23a91d900a212ec81e462d889e114c70b4627a9b6383a310ca5d120a251a30fc9931c8a251a282c5051475180e9e98509301900be47087d71c1e00bca4445c18bb24f522dfc4cb0b7715a470d456f8e7e0d2a2aac05f0b85141653585551c72118c528897b0a0a2494b0285548ad711dc4d945558b7616fc2dd856f153617142aa966f01a2113c2e089830ad620fa2e0c44f08aa114c10e85d710762194277856b8a2e4ca22aac46312f65784208845508a6086c2b585d70aaa132c41b88230b4a06d447b88e910921f8c3ef96431c365224c1387ad2af649bc390838d05e224441ae89092a4a24322dfca9b1342255c20885d7099608042aa45bb8bbe15bc3668527124a4b844f09655139515feb4881d30a661e522b7c56f14f215fc2da85930b0a24944ab8a870a0a5a44b47897b079a171c9fa45b588c629422bfc46314a2164c4ab85852fc62a1a2b7ca9b14f215bc2e393b508a611544d0821d0bae208c3f1883910c62104231844f14a2249428d87ad09de04a4c13456b8ad626422b7c41108c611542298a51134225ec2c9821d0bae255c41c84cb0faa15b60da926f02ea084a2b5c8ff0a0b146c282456588ea11cc00b98368aab087422a84532cbe602a298c18904c5145622a84530ba6572470244838a5250aa232c3b312e9118e23284832fa2118a232c4651341120e23289a11536118c54e81b502225f4c294848308aa114449392f50da6121c50d8a870e521ef2231c523124a118c28a8483082237cc4e545158bfe1e1c54d4513867a5aa2285c33d1dd1141e2d4984089e745dc36188e710ca13ca241c5230905141622784531d7e55ea26ec45508a21ca42b644cb843a115422985a50fd60912232c465152d131e243941d2d8911963c684650f0e132c2eb85d5151a) (ReplayFast.packedGroup 6 0x29aa19bc9a715da24ac1398a6e85b318cc139c18508c61474316400f88c617440c2821b08aa114c0078401045b169441b87df11d252241168a78838f193c16a400f88c617440c2821b08aa114c41b88e9038e583c00741c788c617440e3400f830a10040c284630ba2114c22a821b0aba20dc474853f25aa061423185d108a6115410d85a50fbe08bc19b888b0be209cc275800f14520ef420a8a0f1f6639244de82d90f1245b21dec18508c617442298455043616943ef92a3099606d40fd8213128d003e0c2821b08a6115423185d1106e23a4a448337111617c42d287df045e13ac951884b0fd6184c30880050c1a181c307840f026210e4007981484e7118c2e8800b030a086c22a84530802169441b83370fbe23a4445822f0be25a7453742378cb211ca0e3c175098d002e00581c703ea118c2e7818508aa114cb4c888b0be2086c41b88e90c421f7c4788769046e4a8c11781752d3a09cc30f899314c65ee431c4273830a114c22a8463046e071c31087df254605d4b4c87e314c908de2008184838f0614200818508c618843ef822f038e173c22a84532d32222c2f8821b106e23a4b4e8946838f118c0c285910c421f7c766800b046e107420b82731332071c4fa8a1303ca133a139c18508c618843ef83bd045e4a8c0ba800b0b9e11542299699111617c410d883711d209cc313969d13e109ce0c284630c421f7c1de822f082e173c22a84532d32222c2f8821b106e23a4b4e8a0e846f118c2e7818508aa114cb4c888b0be216542c5851711e22a1c2428a508017118c2e7818508aa114cb4c888b0be2145c478823700160f1c49e82730b1616545188a250a665a84503841709090f1e23185cf030a11542299699111617c410d883711d218843ef88430c261844002860d0c0e183c1f98411087249bcc14843b026e52243b2969d045a003e1ae8995001d002e11b86210fbe11542298463030a5a64421864b07e6104421c926f040e002c497423783ea145432589a10017118c22a8453030a5a644788f1b0b9e0fcc11b800b0fa20f1a325c4630b9e061422a84532d32222c2f885170fc623c44c69643046e1eb4ba08e1b0da628c407b81b50e4210f228ac5152fa6145421481d11476118c2e7818508aa114cb4c888b0be2086c41b88e90c421f7c42188f107e6104478d843924de60a421d8721026e551c486835d2c35145632584630b9e061422a84532d32222c2f886210fbe210c28a83f3082260a421d81371249145623185cf030a11542299699111617c428b821b11e2281c48a84170a2a147c51884851449192e23185cf030a11542299699111617c428b86210fbe23c42f48a9d02222c6420487710da6144426f826101522d3c0689829309e26d2319caed1249189e38d8fb28c430614231821b08aa114c2e785a48bdf28bc4fe81f68b7f1cec39880ee8adf164423144f38a665bb2267c73f02d5131e0c2821b08aa114c31344bf8e0657f225ec3f30386175472b449b8a721c02238c1d311651166206849a8773062412641858772061454a445192025eda0c2c18512f5113e28c85f0838f113c2c881c6889f25342c58a72804b0094420443d85ca3da2139ca2d0b2224f20d1c48f308106461a583472d0661020c2c1a3030a06420e3c583129d06460c889570b2229e20c8c191080a09cc2ca858b038e10f44d38a8d043a174419b87e325b615bc50f443d87d61e244ce8f03226e174419b8a170fc64b6a139c40512b60fac3c4894f1e065ea489b85cd066e24bc49c87e31f49071e31982728323071c4ab85950b1609cc54385eb03221cdc29986030aed09ce52b81911519071e730845508a6071c4d3895b147e280c10e85d1081e20e43bb41c79cc2071c22a845306b208742e88839066e21043f18273127a253c9368fa50ad224e439c800886b324bc2c5899c84e7162c51889f7076a602a0e3c737069504c62e883f5081e17c421d8131048d07163d088cb0e2106160c28a6b099e29e20c2c1a3030a2a6c7fb8a3a830b06140ba819713fe113c22a870f2c0e4d0c2a44185834629ac1fa85830b1e14fc0fa844f0026001422a860d08a6071c46f88e511ce23ac4378865109609cc2a48451030a116477b91b3038a20e4ab585ef22d213bc1ac8f0b0879116622c8659261e11cc057c0af04311166227845508a63b6441c8213150e17440e989a088a31844227860d0c0e1f0c3e288cd11421cac3468009038a1bdc2288749236d114632c930f2ffe1c7a0e2c44f08a246fc8d981c523a909ce2c7844f08aa114422987030e1e15146f18e6b21ea20e42f784ef21ee034425e963913d9071e29f80050c1a181c22891770ec6581c38185451bc643d4ab590eb04e64c0c450868d21f2071625f808a8017004c005845508a608742078839099621040e3838d0871068e22785cf03462a1c2c5858308b208dc2638a5d0c4211c47308199145207144f889bd08223b6473583251c925bfc1af8ec6898f2a1c22c84c7099f59bc06884f31395131e543858314f111c652e89931232099e133823888b3162c4ab423788aa114c10e95c9083a16fa0e2c3f50822173c22a860d0c0e183c22988391046210444488df11e2609c98380310eca1dc419286db1156503a0d1c1a30b9e115422981c5047259bca8e83cd07da0344381968f0ec6237c41c821d0c95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4eaf6951c8f2314ccc204785813a5ae23c0c4110836616a34ed319009a135234cc6990d3a03ba3bec48d0e7615f23bbc5950b22365a3bad6071afd1d0628f8d668e7b16ac067473583b25492098c8df11d223ac93f8867109604c2399c73f03b259a2388c3ef11a10d1e29983473081168e0eb871089df168c277435d87c60d7424241918a6606421f0c66b2c365edc37783e08e5f17442f884f311111cae03d97968e2736cc2c78d9c802323b470d927f24da586cbdb980b0dde18fcb9f8010885b0fd41ba414b8bca10b4942825303ba052a388c1cd00651c360e6818904251c0601980a52cc11bde1d889a48773074c1dc95d48deb17443d388fc871b0e343f046f391fa03f481246ed972e16446d645a585120d121a8c80907de103415d83512f5500563e780148a2b1cbc0fe430186020c7459485a5289e1452343c6870e8d188629b8e1a8adf0fd418696b28a2b14546554031adb64b4c0184515864a360a226c4032c950f2e1fc822e8603145418086ed0b490c0628a85a50c422ca41e5856f07964e4c1138b290bba1134b2b95c30a0203c418086f320da03f467b46f39882311c6119635181d0f2e1e58401044e2ca421183011b461bcc1148175043202b40d546f38fb6202c67b866319551bb6194944e8c43169428a95df180114562d2851508a6360c17392e11b722a0c6d186bb189d187e208861e8b4b18842d246e798461c3c62346db884606ac0ca86d9815a086230ad2b52c0d169628a8d830b4a36d226dc4db0c29183e33a86148b4b252459485a525c2588cc2385f111161f5c3078c008d9f38c42f846cba7ee5a02364c42303ef52cc3c4946103ee5f2c0d546c58e9a1a7c16a93568d83169c9fa463dadd65b6a180c30101b603645d84301993e035c5fa42c58c7a090439087e724fe0b1440a88410da60c0231ec40f076606e412087e70fca49fc40a882b108218f2032c40f00c91aee2eb840f07ea37ecb7f843b0d7a1adc42088ed2c1a590c344c66b0dde1a221e5c62107951aae352866b0dde1af4344c6db116e1a22310c62116511a8e31f86978e22232433b46958eba4c82349c411081e3142348c6ef0e5a21fc33b4039915e1a22002c005007100de00280368d1f00144d5468d800a1cf2345c00513ad00560028014802300140084689800a218230ac0050c291a0e00293fe8cef001443e4675800a1e7a310cda327da32aa1e5cb970c420f2c6c1456f989e36e42b78cf68103020453643cb9652300401586770f1a19d462783cb25be36e21e5c0050802086c20e860f0faa1f7c3d2927f11da23acb4f8e1b2c86522496a866b0d4a18fc377872d119e4ffc12e825f079519de5948c01005633dc33b856f0cea313a2b7c56f278119de600802b1b722ca433a8ddb06fe313c3c685db2ef203c46d180d91abe06e483f46758bbe1e344f295b5035a44040bd817d1a5119a638787668cc70c8415d89308cab10540dc864b82fa619a31cd271137d18863108d830056313c202878d226e07b489881b900a918ceab887c9284918b620383268c4300ac14c8d828c3f103467c461d882639fa180d5e70601184e192830680571454970802a8c1f5a04b6d8c9e8a2b1454594460d8836502a1a9c00511da0c8420d82bb106a1dc43b782db04be1bcc36b8353269d169628e8da2805736d42d2802b0c1e313c2e8860d081e0fd45cb90431abe18461d993988c1f1694594802b05ce313c3068db9150632ac002840f064a370c6fd96ff108218fc35c88ed1e36590c377866b112d18362d28d828c0f00141ff841d0be20c14444888b11da238470d98510eca1bbc335863f0d72225a015cb29189e360c1fa802b19ed04de1fa802a825718740958129026e5fb22d2cdb50b4a25246558c013042368a2d2cc4f19ee2ca465589d11b4515be3f184010fae26bc6d14515995633dcb2a8da28997107410e93c101fa0aec76887212e15131e3c497a889371e2c5294471885a383412981c902950c9e2e392e3087e014c2148327018a50fa231c789089507de2f381f688ab5c1c96d41f78f021cbc0fb44538f0e4b7a1e3c31f23350e4620e821d24fe23b41c88834877b100c19e8e15030d0d7647b80f70fd21eb21acc33d2ac10cde3ea88df132a4b52139c0050bae10741f7843b108223b43b8876f0cd65bfc6fd87070e1a22d2116c41d309237dcc1441c5879a55720c3c7e311e2386cba08721036a05aa0c2c78d226d003e14a97e08017140c9c0400580162a6c0028a790ade255c0078fb1000a061410d845508a61004116818708c5001613981c5001e0cdc45981e5000a28ec7b58a1a866f09cc231858b150d09ce0c2846304361154229840104e629ac54385cd10720b663ea888911be26fcb4e85f084e7003c2388956838b07144ab84630b162a1c306861108c606142c5800b0c0e09cc29f88430fae3b3447094890e22230c466872b0e6e0022139ca79038a15bc4ab41c59082003c218818508c6086c22a845310721734b478a86830f1734543400f801e2682009c49b01dd001619b83eb000a003c16c899c800b061419b827303ea118c10d86110026001422a860708a617342c184c7106e23a4a4487030f121d643a9987f06ba07140c34337801e002c19b427380160d6453783590016003c4d382730cc50d66007846305b20fac1ac42d985b2) (ReplayFast.packedGroup 6 0x5cba0dbc7c5115a19ac20785d10be2222493f8245036e224c425862b25b6222c470821d0ac60fd4bdb961b0d6e1af4377872d119e0cec341825d1069167e2e88ced0d9e3192008cb67167a10442e788ad2fda17c4444888b112649fc470884b048a01a400840d581aa195c2e8840f0be22224445889324fe1f5c42582450b3e2ef43678ba28caf305c60f85cf0d9e302206acb67167a103c2e88b5f12662ccc3e285f12fda2224445889324fe1f5c425824524de60a4148816300d227cc01f80d50029183ea4486ef137e4b5406e80d50d6e1af4307442d87c2025432b85cf0be22224449884b078e30441b8842c8caf0f84175809518ae17442f8889310960f1c659459f87e649bc0fc96b287c302541758c371af21b3c64742eb85d60f842e8840f0b3e17c4444889324fe212c12281b516ca379431586571982375465b46578c561b3c62d8dd51975167e17583e10cae17442f88893081e222493f8245036a1cdcbf6821d0b3e10ac80e83f505d220f419983a68b3f17c4449884b0b3d195e2b1840f0ba217c4444927f048a224c425888b11c25fb4080821d203a0fd43b1980b05d220f4378834f02cd0f8604a83e08a1f103428743e1968a16542c88c3b10aa3122175ccd7012a0bac61a84190ba217c4444927f048a06d44598dd50ba217c444588e1061f1dd468842eb85d617442f8888924fe2e0496d8d4085d7025461a41e58a4a559a04ac563061e0bac43a809503ca0e0427086570b9e22b43e285f125a20f8232bcced27da3192270cad115d2195c57941e589c21fbc57985cf0e79025604a81e510ba372a43ad695061e103417584e11bb21be672d8dfa812b0bac04a8fea85d70c3c0888dcb05d65f445b28cff1992173c4188f6a8b3f0f1c7b58c8085d70c3cbe882eb022217b43c7859f115a37bc216459f8b2a16446ce8db30a4a01742b042ebafa20c3c0888dcb07ea10342f6878f17362de42e788ad0f8a10b42f882eb05e222244498e65109620d41c38438861f0c3c66b44f18d9e45dc361859f09e10c3e43a86f907ba0c3c2e7841b060617c4390888b1012238443c834b10fa1b3cc288b0d1ae61c3c27085131a1121f643a83dd061e173c2f8841b10fa0c0c39086f91116202443c834b0b22322243ecb7b0d9e2d3243ccba917c2198c5584875afa217b43c78c8f1af21ede30c86c323bd0c3e1878b148e7b13845728ad115460ecc1f889428e770c7c5aa42d785760b5a37cc22701e25a5404a84e1212e2c340708ad68d8b5a5404a46578b9e1b3a287c31f0a1d194e7b589ac8ca30fccbab463582fa342a27ac3f109e9180e1fa86568af3158439d831087bb5a547f597d1012906862e485e507ba03a4504412f8bca194c0d080e901ce191409782508343179432981a10ca204bc322847e85af0ff410d833505ad068620381a10469138604a84e1091e4d92270c09503d24d92247ccd70642323a23fd28507b21cf4504446fadae1c6407742c389c20b0a187ccd9192259546bd41e99bb20c9463140958bc2123c04a97b509260cc42b185ed0f1e1cdc2508f650a7611bc9e997e903d25b1c36e82d52e861a6431a97db1bba1eda04ac48f066202542f6852b30e211fc37c86190bda1e3c08b93e3025e17842b1830f2f6a1b1204ac095091e0cc42f085ed0a5661c423f947d217a5cf42bc40958bda0252247c48f09fe121c19885ed30e21e3c23f86030df352ec37c448f890e17b42958331091e121cc38847f217a5b0c988447f8c32377472d9226800f0174003430fa38a471c8dc830f08fd21ce2c88b2490a34b74428984090e301449874851a5ba531231bc75f2e59158624394ef090e1784ab3885128fa158223fc63708fd03ee21181dc81f303ec07c867490db4b6c6a548638eb63a42430c5e32c2d217eab5944290bb1784b0b87452da52166299885b10b202ea42dc051009a156242cc07700f657a2429d37b0af12146243947a909f1d242ad41dd8bc2094c0ee815090772cec2c88bfc90731d6441bc4d1103a135a32dc7570cb61d6240ec0513089206e96a876510330fec5e941f183e24064103902e902b20b43f148018b2236523fec73f0f291ab63568f688df354fc9e546eb96c2163c5ae465b8cb616fa2b0c6af0dd50a4e37c975c83cf0a4c0f385608ff71474675467da5ba1d3433e8c4d0af90d861b0876686c70cd40bd83628ff312ec25790508fef100441688f08fe334ec69c84611a6d1b660cd86d88fdf102c2068ae48fdb163c58d47eb8822102c61847e7b03a465a3f0c51d17ed1f46ae984848f9f2fc42c78bfc8f9b0c8c73147c78306374a3e2c5cf30651f0e68a8752889f2224227466d8a3a1bd2240c7c3164d0c3e8dc91c50932129c8d58051206901b62409361266a01b48c0866d21a20c3c8f1459990b64bec2cc8207234d1f062f687c08f872af4bc88afe8f8361c4b7344b38f8212cc24c8fa0896746ec25990328f8346a48d684a72061010e02184af12dd1ef611197228f7701449f247b7a30e11fc8c547b5875e26123d9cb450b2231223d8cd7f0b222e02237d36326ae054428086dd05aa11bc34c84d08f57168c6f847a989ae134c327930e838f121cb6295a3038e135a3d3c5d12fd51e8e1918b648f430accab584d48f3f1474675813718851e7628e8d788f33121cc2647938f263b823cac5a92a45)) (q (ReplayFast.packedGroup 6 0x18441df83990e421e12442c6250ba20bac444927f108b4b6c02a46258ba20bac00886250be2145c39f878582260d2c18887848c4b0cec008888924fe166693681b50c490d761958289016e5dea19dc85500220cecb368d8a867721543b4859506750d1e0da966885d721540088599186a0d1cb3688450be2165428b8c5705d630ec208835c8b3321f42ca88792cda166243ec5952cda0cea036c3b300d916662cc8c0686770cec6b7487987e621e44f396b30faa08046ae4879a4de0fcc4f382072d6521d637481e490ab00444a4885490bb149418841e58226079242ac01110aa21745d0486da2ee2eca42ec3eb180e16542cc4855865a6084608840130420fac21085d119660b6497c831707be557464042d988020b6241dc51d15e11f7674980e1297d10f60da9866885b086c3ee968083c718343f1407185765702008c07119d601c45c680710022078c1a9c3eb1b55078e1a985e103c601c400885950b222c7c2168d9f0536310a1a9c1e300e200441f58dab163e32841a98bf6885b106c2e786f52782064428b87e91b1a23dc242435387fe173c10d9681298e1d0c06b859106a50d7621e87d486a71f543ed863f0d72202c1a941e380220fac0f180711b55078e0088aed00e2310c0388b8d00e216542c88d912d0a367a038c011085a145c28e81e300e261c45538af110a61784c1088df157649fc1ae8acd053621ca038c1e3085a1464008885519c2121c8bb8aed11be3074038883a90ab078c216801110aa2bb428c851722ee237c93f83eb1b3a0d7462b485583c610b428c85170022106c57685cf22ee237c47088ed07ba121461d435d8ba21064123824501ee06d4b9a41e3885a1474570842d0a3200441ae8ce116ca2bb460e81e310770fac67f41e3ad0a078a1aec01107d632cc216801115da304420d85cf0a32145c1ee8e530b3206441ae87848b332fc4b42883a885b215421684e181b613c2216c42d0b3200441f584e090ab318c216c599002210b442a965507d632ca42ac42d07d62cba216c5cf083617c4181888b0e4223843e888530dea20642f2842d00622ecc1a58591194d10b62f8888d0f7e0c8406d842c90a745dc570482f81b626a23f9d17718251cbe30c80808b3316643f9872f0021166600883eb0fe61664576882f0be221162e78c56905f22244768c570b9e106c41b4819a2ee30423f9c59900220fac3f985d10be22224476927f103220bc5ac8b67082a20de2928484905f174496d859119965a1466148198e7e2d942c88d0119e5200624380708fe717442f8888924fe166420c87a7048a03dc0da86eb8a4a5cd22ccc6eb00221664397caed18391bae008859907d61bac3978b670b2a338a3bbc32f2c15166600883eb0eee2bb42cc47778ba210642f8888924fe09140da87f30eee17849ea873f173617442ca886c8fe717442f8888909e61e123f7cb470b2a30f23f5c40110311f468bb8b548f630cbc93c46eb8dd616542c88cda8eef1ddc5c4858f17251e162f692cd0b2a20022cccc3b0b2a2d122bcc9ad1d2632022bbc8530aed01c6476927f0bc25a1cba08e1b0b7201c2281cabb1d262b82249c51d165d10b609e80f72de90d1e44587d705d730447498ba083c7164467940958a3a2a9a003c21f0b920d1c3c2863703c6137c003406d88725cc442186d328fe1bc2008c7b1085a140c2f6809505d61e3c21687b10bc2004428b85630926121c8e185790b22367c422853300fa15dc39f806d25de166488042eb885a1ec428180110a2e0baa04ac7b1085a140c008809527a6145c2bc47b1885a2e3225ec4150979003e00d800e8a630654298448f876a25920f4c48f024a07a23c2c21f2f650d8e1fc836286db0db43c245a5884e16921c4c41f0711195e20b86568ee7103c3f54763884e3dfa169c42705a51cf620b88f28e1705543f946f188023742362c3af11490f261f883c88d230fc44a2468d87e6265a341c40f1cad19fe200882e8caf06f450046518bb636f2281c5951b210256216809502220cc428186c52329140e0f497fa885b10b40088519012a33842878c9a885b004404a85170a060bac2c085170bda15e407b86510f1e195c2e882470b2249fc3f4884111ee18ac2428d3519fe36cc1e3842d2e2a2ed232bcc570b9e121447888f911c2212cb0d8f6b0e065ebc6174651968a2e6c2e887d08a07147428b86510e6e140c08883108ca3147428b857902222bc45708561165e0f1c2e7843d1081167e9378207052116062068411081e307a2b0c40d08222bca281caf10a1e2b82223c40b088d10f64768484885b0fd472989e72d661f8c100926c87c30ecc32843dd91e21f8c70d96432e821eb439086d3036a03dc21e40959af2004404a85191add02560088517012a0bac19dcc350f625a146c542eb8bc2121cbda87370942507429996c50dba1a6441b8b94812b00441ee809481ab107406a41b782f6619a06ac4870bc249fc4768247048a03dc0da956728fa1b4c3b98580812b1e746bc85e50a2e14646b78b130222121c2b095670a1a19fc2814011812a158c175842d07c2035400886570ba2103c2f888891116224c93f88e110964b6c315859f115a1f1433581b7139e32dcbdb961b0d6e1af434841b78f8a22b433585d10be2222493f92db111623842b19715036e276467297b72c361a9438586ef0d1a) (q (ReplayFast.packedGroup 6 0x58fc46f473b8e762e021bfd66d28960dfc39c861916860cac89f47f58e72096a33acb590e522d8a323c5df2b850f26213828902660d1219cc5c50ab50b762008a80857f10443ea87d706e25562138c3d1057e4ff211dce930ec21f520c7c4071eda063c14a823a81ff1f544df40df843a2214361831f05760fd420687e30fd22024470880507925d1c16e8e710672040407f80df0c8e19d43fa8270911b4f04af88662910f0fc4c254885881a0ebc19a897d09e921f61b8884087070c7c1d78335070521e6ab4960c897b0ebc25e4875a49612c48304855966e2df40c18b688f8b2e645c687c50c321e345aa86c32bca2a9c06d8855168a21d42e3840527ea432407e894916c921d6078909110ea036c06c8b3090eb2a7c0708aa090e7036407b863890ab0a64b86400b8eb621843a2800a8f8b2e643e28b8c8fbb058c34747c58f8a2d5430c86c30fb921163c396728fbb1e1c8ef47c597361f145c68b8117321f74422805507ea10445aa87d10d86552c6fd8b45063e56dc5b248458fba10445aa87d10d86237c6fd831d063e2d94adb876116891fee0da85c08fbb2a9c9f68b548f8b2e3459d87c1b0422d523d9c3fb100a333c15d8c86808f191c023473d8ff62ba2351c17b02fa347a329c58b04f6167e0038da28b331a9435142d39606035c63c4265ab660c020a4c3ff0fb904163208105020e05242da811f079e03a414a82652bd509ee003827b108623842c5859884f7001c169859f04f6162c113873d19ee410c329479b8a1e33da3c2c1e91bb91bb6206862a8d2f5b6c5d9461d837a18722cfc6970b3d19de8bb8c8e8b3f162c2cf80071b05167e003859f1ff20b4a2cfc58b165109e613c81fc8b231e24a7c430999060f1c66542d3800e0c242c582d286f30f7c1e8837888a31e6c33b42d388a20b4c00385910b3e3984376459f8f0a167c1f88eaf076660845ec459f98fa0f845d8459188a20b4c003859f0f82210c470859122ee1eca3e0c59f0f8216443e287b30ec61c843f7d06b1e351f167148cee8f83167c1e385910f6738a4652459f8b3e1e1642187d718023a4c655459f8e7a33dc3c2859f18011e163ea88ed1e361c843b1473d878e32aa34bc007024a1a5a228c2d3000e162c2088d2f08a21b0c65546978b160c02169c2d30b161846003830085a70b4c003830885a70b4c003858b1b050b4e13d8aed000e0b4c2e780550b16313c96d87e311c216668bb8caa8abf0cbc52f42d3880a0b4c003858b083e313c6558cf7043a107415d917707fe237c1b6c83506665572184c58b1b7109ee003858b04f50b4e196960a84f73004c108caa83cf09442af8156813b1c9c34b4007800e0bac5c6406d882201741fa954b07220c2496a405d90820cdcb90401186ba2e0a003c0112cda0bac39e82eb00da1ecc16981e70c32087c2e4971504f60d2c02e8637000e61fc2df826b013a3f8402f42d3832217b43c78619002201b40ef87b323be5dc446941e783ce0fd416983b300a90b4e21c884124fe1844621427b876a16620f3c411081e31120efc73f084e087c20382d3067a5b5ca9281e726a203bc0ef824b2e3e09ec0198377057e0db2308c5d110890d4e207861080db1ecc03682eb0f0a2ad45d6835300221f049708b9e8f83174420786110ef22f54420873f24fe49b42c881b528de2fca3c2c2eb00da1ecc008887925c22b2c6068df30822102c6229783185101b61758bf700220bac036966d1b5501b63d987c10022043c6e582eb0b9e0fcc3c285f10a2e16442088d5300da367a3e0c2eb17ee1ecc175887918851ece0c882eb1af11e1644588930fae212c2cf45998766340a1a9c3f107e62eb20c8c2eb171a0044970819107d60bac6d5419186a60bac621859903221cf62c88d9e8b33328458f85cf17ee1cc42cc968a8e632c7c312d68119410d4e1758353002225241758c430b9e004419682eb17ee18943ea8ecd0b2234946cf84030e363284707833702ea07ec10282072272412431392f106f11896210927f25f24b6c1ef955d1aa5166628b87d707b911ae1f883ef15a50bae00892e108d60bac5a2459580ba09aa270c1752c3d11ae175846b012a1382235c2eb08d61384008851910ea2e1a235c2eb08d6025417584e18ba213842f8446b973611ac270c88b11c21f42268c18102f200da235c5d1002217c428b8519170e044c1f143bf8a3a1b3a1cdc6c318210bae175966d00210bae175839b077e147456643bf87360bac1df8c1309c22b3a1dfc5cf0be2222c470881887370bac1cd851d165e61c4b4288728737174400885f11112222c93f88e1077e0e6c8bb85d125b6320c2cc8c90873700442e885f1111623848bb85d10be21084444927f25b6320c39f832907350efe2e885f111120bac00885ed08d61e3c1df446b8ba217c444588e122ee17442f8888924fe17b423592db01aa1654b318c7688d7200429543bf90021f021cdc2892cd20e940da8f5d07350d1e1a3974087332aa40708abe86772abc06d8ba685d70bac00883990f0a0cecb3681130bc2189423585170a3230ec02a8c5703ca121c1d985cf0da651f439e83bf2e6111ae39887210f8a16443f78c311896079424385250766080cc3f846b09a11e161cc82eb0e7e18961a587b287330bac42a80110ba2189444285f10a2e015496d81b9082a1f94415887d0766) (ReplayFast.packedGroup 6 0x9fe63891771a4906460c88afd04fe182c72281910602173436d8bd310fa5a2c63848cb81b2035c635460b832200ac68840a78da6029a13fc875032306442188b190322182c13f819106623784a3084312f9a06aa13fc1912e0609fa45ec277302109fe015847a832300ac0c8827f15da05ccaff81cf1b0519867028d4084ff064436c81910056362c3c286611626106c2e78c8f05765a04b45827f0faa145c28f8d4111da35bc70284850601198633086d98db2190a330c66117d109fe20d833d2d263f944f180f70e4209fc3b788f505f9198633084070472190618081cf8b0635fa0c8c1cf0056064423dc653170106463298b3b0322108c82384030bd25bd412996cf022e09b45b6847b29ea59121bac5871649073e0e7802b0ca62bb45c041cf8ca60dd45c68031154d063e2c585831721041e28f968a805700ac0838cba805700ac0c781070c822f4c007c1110bd22c6454e83cd0392073c14a800f08fe098a320cd251c4631c2228cbcf0b062f320b2c16508a1063e0838874821b1f5c47088bc820f063c0158641118e0434aff97d1020e2f042c18bbe820f041caff8b1907ae0f3467b8e151196160c67a48cb91e238142c18cc2918f194c5b2464182e6001a083d69303a21904083418f80565f440c746f9863e2eca19fc1db067d0dd63298b9a84c3194c59d418f8056063c130810da53e58e407480e7021909860158261031d05ce0b9819b02e6074c054821084c32c64bf197b107ae0f341308375195a5f0c2c18ca886eb2ecc2e78cab19021be4650426196320f341eb83f5081a0c7c1e3884111da09841ba85118a1e2fe21bac3c71c2a210a130c1110bd22a740e7892d06ea1b4c28b851109be062c13080a90431063e01584330bda231c0978e6111961b4c08897d3153a1e3c86882fb23024b7404196c9031d232e32988cb16a6160c5a848cb8ca610341e3884111da24b42878b8e918f231c3298b390a1e2cc2463c3f5081a10cc329873b0876210c3eb9745305122f64ca97b691630cc43c291949123329c5fe8db3111f10446f9402b80562bc463193ed19d521f628e8d248f471c6cbe195e30eb21d4c1a097548df3381447682d8805700ac20684330f0a1be2309cb271c0a2c12015c40d064600ac63888911bf500ae01586130f46065cb1c93d310134f1c10c47a3864610341fa87cd10861f5c40487a31766567439847a3ad02198c5fb4613864610cc2f696fc8c231ca4b2c4095878e184c420851d0b0623b47028d4c805718442f6865316de2a9c5b285130f46103404a802a8c23194c5538b6516f21e8c2098611012b449c04a8b8c90eb194c5b742b5881e4192156c2b5055a1a7cbea443787ee038421b917711be23a441a87a5257120a619a84132f5620a23fccba50ea912e610c8ba50eb1129e02e88e32f02612221bc6c301c24e8c8bb442b88561ce41bfc1cb2f09096e213955c814303dc1e1404f865e34cc19580a10f1e013c18e86192e723fcc1bf83b5191a35dc66a8d8904b60fdc8bb82bb0836223a1bfd73907f61d94475884b086e361a12dcc8d117a35da055c26b17290286be880a10f12539c050c04f0c325ce4050869f0542096c05540a1ae721864195804f0142053c0a980ab0972231c4654345868a1fe443a4345895212d425b90528143028430c869f05420dfc12dc42b0e720d1412d437fae7202ac0274343a072081487d426fa1ca07fc80c4155a0c2128c82c40a1809e0284b9c81f5063a0dfa050d739009e186405081550686179c8cf826f04f213f425343438a4a232a055c26f233d0286b9c804f0c3221f425c80a1053e02ac8cf826f08561ce49ee83a50686580c019426f84de22c468744b9ae72013c25c8d87076a31bc691850f197112e692192410972413243ec8cb016e21f2465cc9919be363c2878d6c90fb013c463887c919302140f548c78e721d5426c884d03e121f643e80b709ae136496e8e490565230e8e391d1095646ba253d1d12072129c8de48bd99aa0aec03f487d9872087464c8d191a8e337c4428d6c828b05149e9426f87660ed46824251881e21f43154173ad225484322410d84c216a42d3825304a20f5c086864504de05ca084c10924ed22ee1a1818d2bd522de26c8e49056d22d630688f082b3145c0ac48b1876234fa457c2c9106922b634d80ee886f10dc99c841119f922ae2eb8db68ef71f5c1a88228841f1dec21c4107820e02cc0c5820e91530fd41d795f4914f0cacbb9404f809e1da43c786192e72477a452c4112519228e0ec8216914349fc01b8246809f013c6c346b1acde06642d2c1d5042509e621597a0809f36ec30c97392f6e477c46f88270f8a09e42d28d611512314cb36944b009e36d43908d330386220a2d2d04304f333ecb9c8caf063e10346fd404f865610bc08986e92896013c45092770e921ac2027c32b0166044c37488a1009e01bc10c416f8e722ddc059832b29ca0a240b782ad0b4a0bb4084827900652286059832b02ad062e0c5819b0065116e292845a913f06d4b5a47f58bce10ac88e86dd0dc609aca7987550d3e1fd212fc25d04be20d244dd5390875220629188809133171cb274881890e4ddc9d644e387f6100459a414bad3a138cafd411f8a6617142ef88811c1a04540a5811f2aea16d244ac6c3112a45da44bd6cd22ed22567da88e6911f)))) (q (q (ReplayFast.packedGroup 6 0x160c1a486f307fa08740fa87051b32360c6dc80b5081e0174936972108721eb4286806902cd1c1608998210de61cd46bc926d036a1bac389806d1a91096e036825b1ab1059e1fe948925aa1c141658166922300c4b0e890db0422c7a484d8212cda1dfe6cf85831b451d0e3bf8f44806324243a18bb3024a04ac018966d0602160cb118c88806332cc0188ca08e8724243a188ff8ba20efc5fb48f389ae193c1014743921223fcb11890911fe5a043eb87d524fe04943a183011f4a160c6d981871ab11d0e48486f32dae54842e8968b0a2e5a043eb81250e861ad41ee82c10e261a6424388f309ad23feb4087d50fae1744b45812b121a049447f8d7e921b04ac092890d0602145c1ee8d8a921b49fc7d285831a76360412dc33d04b5242648092e117425a043ef88eb25c245dc6214903864a1dccb9047358e7e1cd247fc58311fd23d6b6b873711ea0232480d2e1182123feb36830091eb53ac0fe48f3814a0af6078811881f303e415e487daefa1de2417c82f300a30323f9c1c30d05046eb1c80292e8607ca08ac115023621f2169c0d905a51bce3798653071a2e345a28b550fa260842c188df11d22cec5c8927f0f4a38a47d2857884f7194c003827b0fe523665ff96bb17ad0e36003838c84974d441254193832600ca461c4032c591bce1a492e1047919b630d86170e8d08f601580c70cda194cb81823d168a2e6c5aa8b8d2fde061a11ec5cd047a2d1459d827b05b249fc7d28b78847b39842c1823c82930aec0a4423d847a2d02347c17530cd119e206831f078e119ca9c466d818e1734305802b0cda162c39d8b81081a0fd421d8841108649fc3eb8583168a3f5412281010382254c3478b3a8cdb162c2c18e611721037e06f8fa484f72dc4b5d8b8e847b2dccb5d8b92818f182c015823d018e313c20c821d080619b413d8cab0576608460081972c720344175427b84f62e5a336c0c71b450bae8bb83ff0d860b8a063c60b0de608f4063802b118610642e882eb0cda122c46c95ff3042329c21e858f193523662e88bb3180e1b3c8bb88b98a2e23841ee466d8c3219b417585ed1cb622e494f8905032e58e42d590fb29765d243699395042608640da887124fa46bc2a18b2691870fac11e48b990a64adc28147319cb6238496a8aba8de7031c01586f31742608460846f3818e0bac305802b11b1031e00388f30c16031caff848b083217445fb8d9f0f3e091c12280f7036a1bac2c78d90818f001c479823d0c1600ac0638b1f0ba2546437a87e30fc21f5c39840c78bda4a7c0cb85ab2c7252ecba486d3018e084c0da927d1b55031eb1c80c72e86034430c929f0b4e065c482821f080617b4212850b1172110c18e86e30dba4f24077973704ee0accb3c808901722074379852b162e396c46148f38056310a46dc2f9042d20ee1f985d1081a0f1c02e88430cfe49fc3eb88cf24d90b8e46f88e7106a202c19994d105c52056180858f1e8235aa3f9c65317151e7e20088148b730fd4709423d8c1608f46c18da30a1e32aa1c6c653172d0dc67d4926c847b00ac30587f3047a236c2e8821d000e07d420683f51c260e342dc831d0df20c7c65082d9016649fc1b8850d1296091c9368cb32f6e586c08082e9036a22ccc3a870502cf059c41a45b98ba2001c206919b108249fc123926d01ee06d43758e4f0f9e20ec2db438d9bb216e211ec8db000e17b42458dd90662186411e878f245a396c3cf86f4847b001c24581970bda1cdc11e850b0a5661c402a920f071a48a246dc007188623645d08e23182123662458acd113f595460847f3986a174420c80071af21fcc2458be905b249fc123824501ee06d43758d6f1c9e163c6bf47f39626274464745b98662396cb8e44a18fe6311211ec737080e5b5c25094eb0b5216e416a823d29765d22286c8df11d249fc3d28245113e383a0e3c4a10a4a16e40e344d38a6617842438525016a134c23687ab09be042c28648d7986a0c7c608483791da20da466c1b5107705d47d3460b859232ea1c2c4f30fa90b26463802b05920e14305473d836a29f2305cc1d119a235c41d8cff18c6608439e860a919b174441d88cd19fe10742c78ce1087b3dd405a8175087a085a305c401044e17442f888891116182c3eb88e1199226fc96a82d1072123362e88c6330421cf4b458b1e907720ec46688d7abfe33ca466c83b178a065c2458f75119920ee5e28cff032e20ec2e885f1111249fc53248cd8b06163c66e4385ae060b26463802b0bda0b241c2871b119923460cf926b1c9d23363c78f7b13f233821c2c8d1118e00ac16483848b4b065c2d29638870b335c67988cd070a122c5e28c6311ab608467548cd8bda1e3c207878506625bfc4668545032e443a468c02b18390b2660e85d119ae103c16488d1175602ccb5381b5048a49fc631805d17890b2660e88d519e60b241c2c58319ed0b2666b848b0a16103c1fa821d18c62f14664805d0cfe4cdc93f972124da0e1441a82cb0592386246acc1d19ae23463c2901d107720ec39e41c7816a071a467c2470fbb01a43ee92a2919b335c5e2812b15e121f60c582188db306d47d340378ba249fcb9f926d048e61246e981bf006d182e44588890806107c19e8e4b2aba2f1a01bc03f006d06463c296fc805700ac0c8860b19761b6466b460b918e06460c88aed0c15) (q (ReplayFast.packedGroup 6 0x2f6970802a806302f41a48031018e00ac2c18c49069200c409b82c902360aec05e802b0de6572c13488d702ca0f1c43e884282cb01fc6194137817a0d2401880c700561bcc09b95ff0d3104deb818403069200c4164811b057602f401586f3026e2414be18ba106660ffc62b841b085a2b3209bc3490062031c2c180bd0056312208dc0bd069200c40158c10817b0d2437980bd032e101c01882c9083208740638137057616242c1811b175658e4c1780d105d602d46c6411b82ca04dc08d86f3017a065c018819f0692031c2c182c90b9a073c1f88e131649059609b811b06921bcc05e8197080e00c406385cd0ac60b242f6858904b60594b1c85a5305e034440a8895016a119c6c9425b880e158c3c787a282cb160c2e686e529961f8c93f88e110820f1c32084bf30a104de08d80bd06921bcc01880c702ca16242c18137175660bc05a8c94826f0d2401880c70b061bcc05e81970ac60b2409b819f8e362aacae58f951bd24e141bc82770a6a0f5c98a82d52812051c88e413784ba04dc56e4165817a0d2401880c70de605945d585a50d9505961a48031018e160c08d80bd0ac60b240b28e2904b604dc57196bb15a9059633f825d0a8e2b7208dc3490de602f40cb8031018e158c0158905043205942c485830cba046c7ba8d9482cb065c2038a5f054a53d205ec34900620b2420c86f3018e17341de81650b06067c05e8bfd0fba06d4122927f10820f1c5f440bd869200c406385830592106437985cd080212843ee81b5048a1f8c93f88e110820f1c05e44a183ea12846bf419f869200c406385830b1205941de85cd05921bcc2658511033e49ac559813717bd14465f185b9156d132e1a486f303ea132c288819f24d62c6a288cb0f123a20ea0b2d703077a0d2401882c9018e17343fb8661070220b42c4858302ca1ae423385108d732f8c4438bde82cb0d2401880c70b060b2415d84190b9a1bcc0fa840130421e943b286bf0d721284200834900620b2420c821d018e17343798d7b1afe1f740da82452766619c3f187270e4629ec0b28804910f1c6ca6b8f7a905b1fdc01881918bda0642372cb2708ce2c3a330c3490062031c16483bd0fee160c37981f50bda1e3c458866108021b9438d8f7b1c9d1b9637284a1878e4ab425047f7877a0d2401880c70fee160c20183490de60cf4be180310592031c3bb8b2509962ff23fbc3490062031c2c1858908060ef437982c90fee5f0c19995ff0576106410e83ff100a1f8c7d294cb16111fde20c85cd0de623642658d95087a2c921dec34900620b2420c80c70b9a158c3fb83bd1baa1ce40da82450b121f8c4708591105a586c64d8703172920b612e8dc7190916467a284030f12164415089b8877b1fdc1a48031018e0ef42c485830bda1e3c653871b1ef6326a0e2c1c51c950ef619e83490de600c4063856308065f0c2c1867f077a2eba3fbc82d069200c41648419018e173437997030b121fdc0cf8c8f07ea384c43387dd036a091493f884108761be416c8ca090cf49ac56c482d869200c40638cb32d763202330c34900620b2420c80c70b9a1bcc46c87dd036a091493f87e9108223dc1e3866117d51b964168d3a8d97158c372867e89971b2ca6543218642132a3eec0b32d4d1e9646f88e924fe1e943ee44a1881e174402e84a11ab91f7612284a1a4fe0874123825f0fb902f68bb8d7880631bcc46892e1017a1bcc01884a10916059a250d2e1017a128418086998b063122250d2e10de600c40cb80bd049617b44438c1108665b5c0f2878f0d3223cc421884911c2219c2f885cf094123ce4818acc910f4b8405e96f9186921f647088199032310a40ac6410de620546be46418c8220b6b5d85831b0119062c18d3a817b1bcc01880bd04961904416805510e23e943f1858311c245dc6cf48718ba2368c36788398a2e3702416c7f7195519063798031049602f43208301105a160c02a887d164920b605e83010fef160c653424b832e101c10f833d084e092cafe40bd8c8210cc2f686f30062065c24596d703ca1e3c05e83f10ba21a642f8887711160c943cfc8e110a62c7a05ec641086617b43798031032e07943c780bc8d33145c30c9871090e0b0434c8838817b0d24379848b2a42065cad480bd0a2e61c405c86a12f2502f62e885ed2fda17c4444927f24da06d40348215015a02e405188710a5600cc9299117017a150c4e094308c831bcc01881972c021bcc01881970f3e3fdc0f286408f3f1e7c18096f9039d1e7eb7c8b130ba217b43ce85f1111249fc4768d8b083a5d043b883032f821eb2372c5832d7631ea33fcca90b0632b212ecc890b06322a12dcc751921059e6248583189d00de095840f006e09741c8403182ce24040b38bb30dca059c01886f30cfe2b84653840f086617442f687f70b1e32cc64d8e1b0e42096a382c69f1f0d1b960b38ca70b0659b465546df880220b233fc16700622b84b0e8c8e8a1b608462141e5adae1cdc04686e50dbe07f423797370ea9059e0b392e118924b8401881670b06163c5668c4f18761bcc05a96d703ca149424388f32b45059e379850d02ce00c455d961d17d2301c5fe858318021cd44d6888717ed14360b387cf17fa23d42c18c0084b702d4798850d2c1d059e01889111212059c6bf8db3081e096c02e4167921a174433f879f0b1e) (ReplayFast.packedGroup 6 0x103cbac81830faa16dc93f831f24da160c0da858f061233843758cf68613103c0d58311030616dc18f97590fae210c38885d1111617c43ea927f24da06d40fa81250b1e160c123830d0a2e0c741b583090dd210bc08480b302b64d2410a436b8ba2222c2f8851707ba08ec6af4311806231c401898211a4906ae5d981ab0ba205942f8851717fa1f3c2c18c0107c60c4439b8c0681430cd4050434d94ea0fcc20785d105ce0d34420884324fe1f5c936824725461344117434d881e5c84388831d1ab255841ef8ae6861b01a4290886b0f721f2ca1d43098e260d746b243078d4222da175c3f31112222c93f87d724da23349514165881e2224449927f109649b43889721036a059216bc5172cfd088e007822305165e4462442c9878e3072145c00f1741088e0188c24835700c45e94165826e229c4d640bd8362088c2a9400f801e4b843648164801f02f400781ab30e205949e9811d022e04b493541ab801e02f40b292e106621e142f69189086206ac145852a85670cd41d7937484cf06642e493ab0ab21c5ca0a425b86d617c2127d68b13462c820fbc3f708220c1ca4b8eae83cb0aec1a641d19b5632cc249968a832302e435082b325ba13520b2c00f017a17a497081910846190cb678019015a09d2087c5b1250902f6be8816525c202f4bd881e503ee043c640802b15da086c3c081d1197907de05e92e102ca5ec4015985703ee608464041f784360fec6608c7905760c7c02e88350b6e0d54b7f41e5990660846aa4165817a5ec44d640eb8a2e057a05ec00f2fc603ac970802b04ce05940f28cab082e086c01580bd1b4610dc15d8aed19a5079610d8cad1b4a0bac67c416597622fd45e08aed01ea2f92075caed25c200ac0758e0511e223840b28335082e19dc015800f04ce23840f2821b15da1eca0f2c86d17ed03ae970802b02ca003c13380eb15da086c6488d7b05d633620e8c2bb086d05962e6800f04ce4b84015830b075e0cd420583f502ca086c38884a73092238c4248ca309d65fca0b2cbb517f2180c5e3410f95da34e2075caed17d502f610d84170b9e0ebc1848383309238bc1de80d119ce17c408780b302b102861d784a6812b0fbc164400f814202547d894b301d6003c18080bd25c2173426381650f0a367c0e88b052caa31ea0e8c41303a21474b2a91271911074656e80f5161d05960e88aea81eb0ebc301409581421b6c07a800f014202540668300812b03ac97081650b9e07440159297012a322463d83f506460b2204ac0952caa35ca0e8cc5f077e33920b2cca91b42595467a40f581d6003c59240eb801e160c18080a1019b5a440e983b9003606541db80cc801f003c05040a58c2a3812050c0a1014a4b840e8843101d607dc64440eb82ca028405292e10056074407a84310bd6079406b8d7f0f12094c9429097018a03ac17c804b043107960528bfc81eb2b7455b8b0f07ee086ca5980f51609074697080a502ca329c5928bfd24e633ca052c3791f62028616b84670142391497080a503a2173c4488c8919a25a04b45841b0faa145c28f88ed090a35a20e8c1e51b01029623392e100560fe40508e4504360b5c0b28aeb15ba2c9c587841b078e0aec1c18843100a2c1419984291c05028623382d702ca0284970802b014a07446d98301084617a412981b5252e093c63d83351c0a4dd418688f0849f5a043ea88ed1c0a35620e8c02b07f236046688c891b0a106c15d9681085a1f54199833511da34ec3b781d1085256b2052d2e10056119c10d82d702ca2bac594825b15b9028623382d702ca0fcc18085cd094200ac05081e50822223c1858c5f18f61f3419181d1085221042db9839049e23b40ba851f022e3c6c10a8c950e420dfc05241e5995249cc67a40a1894200ac23383f304360b5c0b28aeb0ac22b741e3831f05760794420883503a210a4b4988110141128623382d70062128425f888f18da0c2ca4e8c7a897f32a46f9840b293a356a250c2d702ca00c45938af906165274582446797fa0b5e16b92e12f2200aa1dec41107e6086c444888b112623b43eb884b1e3608bc1489721070e22ba16bc2d706f239145f4437982ca067a16bd2e1005609741f7843302ca2aecc118f83087509762068411178d0596be897d305ae4b8412e8aed2fc60592184d68f07ae074cb488dd302ea59441de821082cb086c01581651b5e355c6528cef070635f20b2c21b061205946c0430986120c2c63d8cc31c463532185ce0524ea1c4216bd2e1005609745ff97d317ae0b5cbf18bfa85af381447c884b0e220b5a184cca91ab6368420583af1c5d0976970802b06165d643ea87d711da210c12e858300560c24bd883788613074cb48969500561c4418485cf2c1a1c844e18217077b02a432243798e2233141e38c7c86172bb497097e30b062f945e08bb10a1e2fd217ec39305f90bae15d8413086d059697097d319a234ec0b296c085af2bb45f142c9875e229212ecaed0062160c12e92e116325f8cbe984091aea322c66982d71a79097601582571a1903d619a94b3160a4f4c07b8789089603d418e830b0da65634575425ba52e07965938b05116a184a0cfc5830601066eb038413032f0cd447d41659912183469d41378df22f1208dd6392e8600a40cb824b03ca207a057c19b015d031e1ff88191886239c36195ab1edd))) (q (ReplayFast.packedGroup 6 0x5bc0cc82c8804f368c0df800502de00c4013821503020fc4207843b108617446758e131cb6543210ac6b1043a33ac69288851aa5009e0df8027006208546928b1f064a026c8218d52842b06fc2e8800502de0fc401886b11aa6088c69241bf842a00140b78199283e03440df800f112a307210ac00502de0664a0f8027001e0854014974328961ce440f4215800a05bc0fbc1992c0106fe0078c4282df05bc3bf81bf060221c43cd41bf837e160c2878cf2837f160c2e893ed0d9e20e45924181864a5fea0b7c00f004e00c40c081bf0602308c373850f074630640b78c2a837f003c34c418183ee31020b2c40b2f3d009e0b2800f024a0c04013877910820c240b2800f000a0494180825b004e1de4420927f24da06d42c483f1064a390c0cc8d9301720852013c3250bda06042088027108223b478d87212fe23cc20c0d3ed188905960b28301037e2cbc1458b1e82cb096c0028199001e00c4358877302ca0604164821d07e236946908a611a9e1c4419a83af0706210c4028f43059609ca0c0c165001e00143588199308e00c40c082c9a2ee237c93f837083030fc40c096bb0b1249ac6a241819aaa088c6934165800a1ac40cc800f006217b40c08164851703748bb422f845e0f1a12dc5ed0f1e18648ef825b0d86368a12dc6c30b06367a117c309108107de2c18c3e83031e3c3db4165984231046228c29066a0ebc36c937481ab035493f88ed045e0c0209bc00f182104ae369831d05d9043693f88410e2100de05c88b6800b04ac086800501ee003c0fb8113186a174466b8419048e1f8c3eb803682572fa4086c25b026e05942e8800501ee103c123927f10821f8c3eb926f02ea04ac086803115a61c4456a94390302219a12dc165026e174400280f7081e091c93f805c82cb003c0b28c10830316241804165801e043409b803102ca2b32086c137000a06042e880f7081e091c3f1927f1082043420785d101ee091c93f88410fc615bc127c03118e1043620783f3021a10ea0c0c00f1822003c002813702260b2442187d71d26310a0adc1cb117504de00280f7006204dc14585d1081e091c93f884117a60fbc21d8bb3064a2aea09bc28b0ba2001407b840f048e49fc420803117a60fbc21d8113026d034eb2186d306f900160078031000a056c0c080d318162b5c6438c670ba2147412d40d3801e00140ad818101e2034c2e8824f01ae5a2c836874101725d2a127d821161907de6478c350ba22c4c3ce968a83032fa40adc18102b604ac00780311822059609583f301ae5a041928df313d21f6c1e2880b05b630941ad94c682b7001457081f70ba20604002803115fa05940ad85f10a2e61c4127831d0f0a1ba4a2596752ace1c841448b291cf62c22127c00503ee060420797d9163d056e0188afd0ba22cbc0ad8517049e140c58f424f8faa1f5c93f88ed07ba49b478d8569165108ee0188afc83ef00140dfc00f15990606007818117421f845d983f1064a21da0c0c00515750596444888b24fe1f5c2b6926c82b7056c12740a1881602820adc21b0be2222c44987d7109649bc0fb982882030cd4b898fa481bb0c2446f40d3b04230ca055c7d511be205a002c005061a2fa201bcc8f1d2635e200ac1d70345001608080310622174401b8165000a31c400a8cb3194202ac65589d309a6320464d87110a3220c2055c5e7006231c42c484bd19363204292873904f20dbc37180aa802b318c1f985d1057e49bcc14817501a2328405980151956134c279844f193500561f9840f0ba2162464d852507d2056c0da831d113500160808311006e05942078031002a001417580d31c460f1c6d180dd1081034e6758cf71c5e274c1d78cc8800b0fcc20785d1043a0494018858911aa0c7c71183c7204216dc6928a671082210c290818124fe1dec435926d048e034c0024015802a33fc6758e930faa49fc47684f324da3c6c2b48cf6802b388c6d580151a4905965d98137127e2fda06ecdbf116500de188840f0ba20404092803105ce05941f9823b18e2271c6508307195600dc65989d319020ebc3888683309221040df80dd114100de0188c7105ce00dc1db8c80860f00c46388589097a326c1ae8c8084770c1c175823b06f20fcc20785d1075e1a0c71781b51166368a11dc2eb05ce0d341c2823b076f0764453423b881e368c11d8db8870b35946a98d5f070a15e21a6c40f075e00dc7178daa85d717440188d2505d634bc2f8851909a6346a183c0310b120d3425e830706f3410cc108d5286d760846c84307806216241a684bd06d602d429284bd081e0d746a997d9063a0c1a1b5c40f1b2236746a4823bafb20c7411d434d9a4a346c74987d524fe0d747d28d0682cb0c442e8810100622ecc5e98bf702ca17c428c8bf109a630041a68c072896410c3908e7b13590d36b5d835d13590c460078c11035714345d0410183560404186cd793042323a184d27f11da08be2dd9740820306ac5f4401586120fcc20785d1043a0f1c18f82bf108216dc117927f11da097c0c0817901a649b4123876f0ad2040400a9446861308741c1803787e61c4401b884081430fcc0504223875e1fca0d5c22303560c441848ca72eb21f5493f926d0b06163c0da8cab0dd6326a184c22303560c4420781250612367c7118e2f19e60ebc1a68d5902de36ca184c1ab0622) (q (ReplayFast.packedGroup 6 0x14c00280b300620cbc1568a7d010609d4b00800f02ce0f341e7890517e2063415b869f0d36000c9b580ef02124bcc054858918010636724818d053a5114259419f800a014c482800f035500de19786a1006d04263708108833b392410c975f0ab903e6002842501f2014a0c6c29d0ff1059eb1d95b3065e02cc3bb82ad14fa5804041819d031a07cc979867d0c2e09f209bc42501f31e242f74071a4fe087420e87ad01f220d2029c053194e01c40298005026e3fdc12781671966581c2c188df0602163c4008c9a82cf014c0388137049e00147fb85d11966581c20e88df11da163c64d8525090a160c65540378a4a00da09bc053049e5e445d94071826e014e029800f00e200140b38ff706360efc6cf405380e2014c592416780e2014c002800f164a31242e88bfd2d02059c3ea927f033e23f46d9962319e5067e18488011b59059eb45851f1b2901c60df85d1000a067c0b3805300623fdc03883bf0b060c046d58d252c0e200446f40718476581c46f88ed24fe0ffc0028ff70bda160c594870d017225249358217114606540da870100e2590c4d886d301ee137cba44071843a2bcc0388b0a837f00140cf8053001e2b344a48c1d2caa310a0cfc053000a067c002805302ce06fc0e581cd2f2200140298167037e072c0e68c072c0e160c46f8801060107360188bd32d021f542c1830107d6200469a41cb80a600140e5819f87d6067a0e5c03100a6059c0df8afd09022aecbac85830faa200459441bf8062003c61297911741059e029800f0b1e1fb461d85d1077e36420acc33b17a9039e46d821880a700140298405001e00c47fb963b02b202d410b81b501ce34b46d98c491b3e33cc1ff841d043a45dc15d88df106a49fc19a89b1039a0152073c053000a05647ba8195031202d410b84052c763fdc113800f0062160c0e580e702ce06fc1fb841d043a06d467b96070576237c41a927f066a26c46af81cd81ee075422d4167883a173c0188d2f04fe20dc46f40e78062003c0028053044e3fdc202963b02b202d42c181cb0b9e3dd40ca818902ea186461281671886307440c83f70e02228c36182bb0836237c07389ad11da4b3c19a96150ede16a42d38835071621447a341cb98ae36e469a8cff043a228c1fb9607057610649be89ac837f1c0445180e7259e16a42d38851037d01c620a8070837f0cbc156415980a60014202963b1fee003c01881591a5a36cc6248d9f19e60ffc20e821d22ee0aec475883d066a06fa0acc58f02b2346c6ce8c3b1b22173cb0388b90d9d05662c785831b3101be2e88219042e05d40da98653069016653e9601036a1a3a029c059039e07341fb8005001e00c4029979102b236b42c48d9480a72ff42c785832c0e2fbc46f80b500de3dd493f8217036a072c0d880532cf6300c4d880f708b5056605a85d100de3dd410b8175036a072c0d8805325461f543eb927f1116090c2f880f702b1073e0078166839b00140078031184a07342e883eb17a634d4696841d0b1e10f468d41cd8062003c0028c2508a23fe469685d10b1e160c68b8d31038f107421e4059800a00c405495b3065e02cc1568a7d2c0207340d8805300b2055c15b81130cf902a645181d90e7e0e3cc26841f287202d4054837f2ba215420dfc55f00a905be202963a81e758d4624406f9eea02d4bef8217004f05a40f94005804e323c013800f01e60014037851d162501be36784f10ba2036c5634005800a03cc01385ed0c321b0c0b7821523be1e3c6bf858f00de35ba0b7c00503ee009c6c18027039d03ce0138d78813f174437a8606804f009c04f80f307ea3284127840f0ba204c4444889324fe212c93682470e2210ec0da80f71902057618e97730f0904c62f8851d15c103ce0028027026205bc0ae80b501e6228c653870f074601520aec16f02ba04c4002809f004e06040df8c950e1e0e8c1398c76837f174428c85f1111249fc39e926c82df00c40138c7082bb04c40028027006231ac0ae80b501e6327438783a3114631e20aec027000a0604649858f193904c60028027026205bc0ae8caa82df06647ba415d813e04c405a8217036a49b43f1858311c261d4bdb4131800a009c04f8131049e17440ae8c970a3217c42c78893194a212c358871118f905760028027013e093c1fa85d104460574358858918ed05762c48583192904c601883f5013e1744013800518d6327c111858318f21ac464e40f383323b8412d941f08da039c2d1409f801e009c608406f8bc6121cbda81c6804f009c037816f0261009e0378131004e003c04f896b078e1c4407981d90e7e59a49f68ac081e74fb4562409f801e00c40df406f82620014079840f0ba245dc49f82c90d9e237c18e851724fe49b412381b501ee085c0ae809f00dd096e0cc821281e729f4018800f004e04c4002825b039a07640eb829522ee143c475884b0e2203cc60a425b8a1e182cb368113184e173c16b86ce830306642998267283d04c6002802702625474381825b0062003c621840f1a4a5bfc1d1832503021ccc58141319b3e00c40078c4304b63494b038131163d096e0138005042a0014013822704b6367c38783a3135a09ce0ec8a7c84b700c4692421583323b84a0f805701ce1e4c2d183e8837f4fb4561416f8ba200c449f86cf063a145cc3886a1006d009e01381bf000a) (ReplayFast.packedGroup 6 0x1e14198870f0a7e0eb40df805f032a059c0649190821f029402282991c7207040e787852bb2043c0e880951ab107466d08b272caa32a20e7c1c1008a029414c95d90f0a5f1c02a41c1808a02940e08299021e35fa0e0c0a5008a581c472886f11be23b4387852f0a7e38e414c95d9075a06fc0ba85490b0a1fc47028d70837f171ca12843f10120952052c005037e029466a81c127a20d242d08aef07f631841928ce90d8657d2052c005037e24146788ff719fa07040528cc683834a5c02241bf800a01140e08433037e072e2828b2a837f001420694b327c64f4c0da80f7035e0c8c0df809f1082204441388830e424d5c369939f195d07060028045044e07040d78505120a4a5c4d681cb1c0a23c447081cdac0e067a0e5c005196259546d441c1800a3fdc6bb8b112caa32320dfc0051aa2595463f4045808a30740df8045113e310a0dfc045159906360028c52808b01140c6843307f606fc71c8785081e10ec420830919fd06fe0028cfb008b06fc0c681c108660cc43c28199284a03441fd81ab1c72103c10e90ef087621044218309008a2b8a0e0c0050baa0fec7098b2a837f0fec0c681bf038206ac71c840f043a072c21d88411086097c470960719ea1aec67241cb88661e120e0c1c1038f001467d41c1831a06fc2ea83fb1c2506fe592870f031a103c21987852dfd06360df95df19ae06fcaef8c35037e577c0e080fd0f0a0cc40e3966f191e18640c68d78838f1e146478d7f05761c3cb798d78838306fcaef8b12837f0014629800519f600140df89051b0d06fe00281af01fa17541fd8197033e581c46f927f273a358420f8a5f063a001420c821d11be23ac93f8811049206d41e1883d057632ba0d7c005165506ae2ea8e12833f00146d84197800a361a0c7c00529cd063636194bb21ad011e702805480235e446d640079ab252746244005808e004400280070b9e2d541df8b8c82030ebcb0a401180220402003c005173600440238005000e06345aa93ed171906360028047154d04060028aa680570c9460840078022001c18080050056162c5c04031964a0c946534007800a001a015d623008e0404263800516ca040401580050062138c5aa8b3b031a2bb4553418d84360aecb4087d52f361e24b558b7882031e24b3e83eb000a00c40c68b6f000a2d140028b5507f61064080418d800a2d92080c2bb172e04045bc40c9831208842f4824d0a620ee406492c882cf17a40ca81890a62054423f410f84720664b3783cd043249ac9e3810f00a50596bfc8c8682b349c41e54101843a040206ac0d502b104de211959080ff0fdc03f413190aa18d4075c17b02fe2f8a03fc70f0d860d82029c2672cdd00460088ff9000a0e340088053129204c2029c0050de6011c5b78047000a2e6c0028047171a00140238b6500a601fc59d405380a65aec002804700220fe45c684190ba208745bc82d9083e49fc476836d048e037617b964280ff014c10e8047000a10741fd807f01ba2de45aa81970fa103765a4889716b101fe2af8011808e00145c080050de621d402985d107de00141c68223008e2de403f9043002101fe023800501ba01fc1c640dd8de62dba03fc005008e014c0088b65171a17441f780470446179c5bc858301d609e439c8b910a321b8c36e826b172a2e1a008c005008e2e6c03f800500a6001c02380dd171609ec2c4801081bb00140238053071a03743e8407f800a011c5cd8005008e2e04002838d00a6011c03f822f16a901fe00288c680a704dc0028047168a4b84be88005008e014c098838d0bda1e3c002804716ca1cec8ca807f031d04c60238005171a001413080470f810426421829080ff001423d831d008e17b40828109026205940b398570f1e186415d86c30c0622547f982cd00fd059e5ab8b4d012a2d2a0b2cb8f16f602545b84131808e04c45b34137800a011c5768b448263011c5af8007008e2d6c5a486750fdd0426003804716c62dfc5a9859f0c3e2dd4361831f1151014e029802b167d041e3c08cd90826350a07cc53b0f5503ae20785d1043a0fbcbf688770be20ba44458893100a2384425961b069e5aca06ac12505a502a62f2857e813f0fbc0b240838c360f22037c5d1115501a63058cb880a70d2411e404783ea194a022c31f06a100de34e81ae801f01140234005801e00dc0028053120a01a460885d100de04c444587d70d2e1cc2037c037194101a607c806f0ba2014c03480b5000a241401b80831966027c93f9741036a085a04fc2d91765020e03785d100a601a40028037120a2eb40e38ca280d3014c0028137006e00140298905001e30442e88ca1196610745d989c719360b6428c927f09e617c418287a706065d04655888b0cd601a40e087d711c2183a037c00f182200de0028053026e067c01b80830ba201bc04f96812d161f5428b80d503a1027e01b890d00df067c01b8083016a01bc20e98211b5500de0028053120a067c47f8053000a00dc4828aba806f00140418031006d020e041836b013d020e0cf809f01061744c108107163d027e0028053120a2fc40028083033e17440298905157625dc28f809f0be2301c44588e130a21c0c3c489f8812f025c8b14083800a067c2e88053001e00c419780b302ce0fb453e9601036a05d404192a30faa1f5c93f888b048617c407b80ea8107))))) (q (q (q (ReplayFast.packedGroup 6 0x103c1248d2f108a32ec19180fd2a6509261248d2d0382092e2c38b6e84930014699849b1a2207045b7899b1a0e0ecc1fa82491a5e0ad41928c708493001469985dd0f0e171c2fb875b043e1cdc45993090e1107060028d330b8e0924697803103824ea2124c0051a661764117c631045d08ce2918d1a815710742eb802f11e21f8c70d82450e421fea033c0051a6617645e98d110f0e34d40338d2d0b8a14cc72080aa80cf2f4c1f9823316de28cc7088d070faa0afc0338289197508ce5e9823315fa103c121cdf318e108ce2eb8bd3081e0162118c1c10476031c68841c1800a34cc3c6822e815308cc002853f03ea34cc4fd8afd0152309411883010baa00c45e9823b1a22103c1f98787038234d431087a50a6e1c9c39194890b32590a11dc0050f1a34ca118c0050152309469985c50a7e07d44fd85d90a6608c4688878b120a34d45e987eb0bae107416e8e410fc61f544678244846300142998d330bb202a46128afd0b8a14fc0fa8433081e020c5e983f30f0e34d42eb82308153001469985c526e202a40028d33060200c45e9823b047b1e34688423b95fa08e69708cbb08b23492119c0052bc234ca118c7a51c821f5440b422f84460014699806315f9088e00296331a6508860178d2c818b03140a1978a83cf1044c2440638b8e4a7c04a402d8e3a0cf413b88bd06f60fb401640218042137c031413b81b204ea0eac75d0ebe03ba0e8d87f0f85073e1f9946b2dc5035609280d4839b148ca1541898f0e0624217958883131454b2e418180f612420aec00519f630146dd8c530c7a369a07ac1c324fe209c0e740c7800a01bc063815d180a36d46998c53097a358439c87f5000a03d4699415dafa201ba07ad7911b6101be03780c701e700146d3406f800a031c079806f009e001497081110bd25ec4b0081e701a232bc44a8cfa80df001462a8c5300de0162079c005180a031eb02801180220574063821b07e236e469a81cd18ae5ec4adb98571aca33fc6d58335063e0aec07086c3100d031e008815d018e34bc0ea8c4f2f6256dc6af8cf701ea368a063c1890bb6149c3668181018e56dc0798c42818f031c60e8ceb2f62225c66440c78822086c18f82bb018e10dc0e84181984a5ec468388971a4905766038c0102ba149c1f8818083ef03dc3338a7c83032fdc361917720ae237c369927f11da4fac70d80f70ad226c20aec181174100465d9815d0021075620885d700b1004669785db0a4e1b3400841c187e630943d292d482bb07046598c712f62057464041d1af6205746a941c19766070462b81cd881e072e2ea805883832ecc60881898ba6104402c4181af62301c5e989ad02bb1cf4159407f80620c040648e39012a0eb40668ec50c3206040ae8afd08d62cbc2088b1f16122b345928853075e0cd410e88df1f2e0b1c03f415d80620c042e39329114607641c7984d09fe0a7c0ae918c81930014595809580620c0410f80950b92046ca8e4095810600c418080951c721cdca2580c8812b001404185050b8e4ca428b83ad1af2323c06d883f1afe11846b7408381060eb401883010302033404a8c1127da310a04ac0830c320eb41fa8e390c66025465981891a5a234c6348c6b033b11848d741898a8e329c4e38ca118c6581c35d88df2a960c743b08054812b1de442188e127da367cb03827e810700140188301012a03340cc87372cda020c60d834b0311066600285048313001421d884311c20734699411b8c6e1652064c005191a35dcb2a8cd48107020c002970e812b0014bdd4083800a2c4456f831f15dd011e0028afb16222c1c1d7804680a700140e54047800a2bec5839615164501160029400806301140148031080e4aea018c04525c20014014965b0062011408d850480630114970800500520114125965b15be2c1c0188b2d112e2c72018c02902360112014c1c11c7200a402292e1184a34d418488df04fd00a60e080452c9a070402980450ac6020c97081990312011c01481750062032402a402980525092018c19d075e0254b0a8030833b2c142c28b00819303240158094808f1dd446f88ed008d06660cc966f00535d0c01441898382020c71c818880535094109802903e506266d985851b3904e62ef847081070eb40e04053808a109c0e085c70ac604e42e98083033208e4b378213043209c41e783ed278e0eb402996472fd20a2457386d3074a0c74390876b11e223e4470884b2e1219dc6bc408383820eb402f8082827307040228e390b8e0eb4994805f0a2e06240688083033208e40298619079e14d41608139033a1a7c38b865f08be32cc41f8daa810701140e081890bb618641608082831350949718119032a06240e840838382171c0228271084e158c10f8029010608640ca8231073e1a54119408380960e7c04196bc83a300cc1e7961083830014699804512920702065c005019507060e08197008a4b840028c53000a0fec2ea82231ac1073e9ce97750729049e09398168383001402281af208614120dfc3250d86036c348917681930ebc17740458192596c0228cbb0192596c0228afd18e259546924167800a22fa087c0051b7503260028045014a22fc0d740a5800a34ca022c045014a0a643c28e390192043caec8cd702ce08e4b3782552e8603149e3827482cf33d404a8cc2819302942e380450532) (q (ReplayFast.packedGroup 6 0xc74119c0db0baa532c118cdc50fc602243eb8ebb043104ae145878d00aa078402784030256102420e8415083211146598c810e86318a095c28b00aa07840278cab037607d45d9878d0baa08fcc33830502ea329c313871b03da03ee1bd8759055203ea02accab0baa0a2c02a8c8f0f1a101424d8231226e32cc5aa8c810b0e1ca465384551cc204aa02accab046600c45aa81dd081e2dac93f88411ed6172c02a8e29025508ceb19828a84630a2c655822fac6600c2110c78d2c5d07be29985d90b8a1e1c39b89db063222cc384868107b6155c357826a83c32ecc0bd81c1051630440f085c52c3232cc20e85d7044207bc65542218b8a58640558cb283c32ecc14581c1182205ec1a481f5035a329cbac85870b261f543ec8cab193649fc412822103c23202110c99b0e7e32ccba081b5284209bc3ca84c5275907be0dd986683c30cd41d8893483b71074c3141c185162ecc0e095b703b607746538cab0b262484b4a8c9b196614f43c08b85191d07065d981ef03c217140e041e183c22eca0f7c5df1766570c0f0c1dd06025a546538c810e1e0cd41d892c683bb161c65341db8b8a191c0e0d619196630b4647414b8f1a279209fc1b90d8904f61c7829f114504ee1fe880d05c104d619480db038d048683a82072151036e1978329063a04d43c68af118c6048406d83010bb6570c6798585118a338206dcceb01b658944408cf319c255944348865101e239c16f8e710cd209a4381986f009d04d6194832f2bbe04ec67f8bc50bb62bc4631977907d604d466483012d025f9460e413b86520cbc6318769178a2bc406b978901e2048484841358f1a2794323804f19e658d4675412198c61b0c67540fb81f60824103901681f7408c10290e881a332cc3618daa81530e6c621406997661b0c5fb40378bb20c0200fc42316320a640d7801f06d200dc05480fa806f00dc00f8e4505ee179421196cf06d25a5414c80d105da18641a1811704da048416686f700d1034600f85e505360a6497082c6806f007c211836903ba00dc054c04d00962db201bc01f05321014092836927ea16a41738e4505ee179414d82ed0c3200dc24386a10aee1e8201bd0390122088a00fcaed060200c401b976726da02a420285e912d2007c11a40a9806e2bb41808031084610140f794b50d82094a01bc4232a0a2bb4180803103b607849e28aed060200c417b8299006e2db49e382ed0c320d0a01bc4c7006e0be40f0828f15da0c040ed82990c320bb48488eed238e02a409a9039009a0542054c25b053a0b6416485d307fe14bc0a5403783c20a3c57683010062076c14c852b022e13fc13686a1006d007e21196f5003e094a052c75529e61a7c456401384ee004a04ec4cd00a211e2033d30505ad00061c586ef14921cb40009440809f02940278c25015217143238d1100ce4ed457e406781a2341c05280a90b8a0274697806716de586469a8e0524ea3daa068c04f184a03449708cba81a3019c5b780a50152013c61285df2b8634441fa8429287e03dc36685172d9e1f3419188470f7e04f409f80d10122148c08b82390b6a2fc2054c09d1a5e34b4033824a813b029404e83030a7e019c5b780a917a61fac0d6817d03823444052804f184a397407b809d00ce2dbc87895e504122bf4692844b063a04ea0e0c0a917a6013c61296951a0e019c5b7840b08c902a6127809d814a1e1c052804f184a02745e982991a22019c5b796951a0e3dac42188e104fd027669a804f184a0294b4a8d07082e08f40338b6f014a0ecc1f089750442210a033c0a5009e30940338afd01522f4c04e82391a21027611d809d1a5a013c61281c11a22391469780a50bfe161411941c1814a013c612806715fa02a411c8bd281530a64031409d809e309405280a91c6d019e052804f184a177c033822f17a5019e0338d11009e309411397e3018d019eb1b80a4809f04ac5e981c11a22103c02780671a5e0274696830516de08c41218afc860b17540dd864a813b029402781c10f0e34d409580671a5e1754688840f17a627ec29f80a916de06ec5b5927d0fc61fa447088f725aa5224b0686a50dde18fc04e4303ac4a34b20e0c23b009f02940e095e515f90016002804e85ef00143e242ef800a1672176c0052e710bae0028d6285d300142d042dd800a4b6216dc00515210b660028b1c85af00142cb42d3800a166a166c005198d0b2e0028bda8593001459142c7800a33c2162c0051b690ace0028d2a855b00145cc429d800a2b7a145c005195d09f60028be684f700145e84279800a2ae2138c0051785099e0028cd484c30014602425f800a358212dc005165909260028cfc844700146cd41c1824a04ac5e98d2501b203c430c88d3212104ae00282231a66171cadf812a8237046c941412b9a5e088c1248d352d76341c09596291a2104ae1248d3503822dbc20e8b6b0fd223dc0958e1a844700141248d35083a07045b78d33044634bc5b587e911ee1e3470d8d1102571c84095422384462bf41248d3503822dbc11d8d1107ea151c5198cbb1a0e1cfc1a3812b849234d40e08b6f07ea28cc683822315fa151c65d927f0fd2210447b98270256590a127c005151e34ca126c3b30372103c19180fd058909260028d330b8e1e1c12493a915f909260028d33093634440e08b6f1336341c1d981b907ea) (ReplayFast.packedGroup 6 0x8c49e0410981e6596c5fb8d7902fe36ac148812b0212367c0a48d532bb20094621417f9af203ccb2d8bf70802266c6a9840b0292367c0bf843510861f5c70789bf031200b406b8ca082571044148868d10861c0c470812a821303cc3c386df021236aa0c4c1751eea150c3f34185ab7e368a0bfc17f005a0c94650417f87e658040ba96e91c1d05266bc8bf702820ebc468804e82830504079840b07e61c6c7238da302b2210421c4141809e0cd40a0814918850566476927f01e63e9462185df00aa38146d5414981e61714b0c8dab2ed602ac6d14141881603cc2ef80551b563fa43888e05108600bc6d1412b83a21d6208ac3f3081e09143f1890b0431034eb2d82f68137013c0bf8bfc8133104443c402d805a1e7c421402d835e026456685df005a2cbc3c3843112be1e0a016c09b16260fd404c8acd035e1044c138439005a2c241d98711154e013c3c280af827238340568114805b026c5898411304e026456681af2bb22a9c315804f0c5a144c55d8b290ba600b4390876f11da0174570409b81322b340d7842301361134027409b81322b3400f8abb035e191c0954099835e02bc553809b01322aec0188899165102660d7809901a61714095cb1f164a58d457040d3835e577404dc09b162602bc5538099069201fc57040af8132034c59480af0b962c4a057c0d31652175404c81af02562cbc6ed872108aa02ba095c0d31652026420e812b30c62aea095c0d3165202640d789d5161203ee202818481a702640d785d901a62c4c07d8b09076204ac55d94b702ea5854ae18b24825703ec58481b9082a034c5898099035e05ec1ab98670e42175c6ed8b2e81f706bc0698b130f1a06bc2ec80990e7e3b0c3a98abb0e065d42069c1af0bb2026420780d3161218ac2478841164a14cc720899b165d034e04c83b503720cd41fd81af146659c45978841108a5d3c5784099835e013c04c965b0137029455d409981322c4c0d78aa70136266c07d8b2f036a06ec594873f2a4a2bc47128e5b2f6d026e553823f035e2c240958b2f0f0e034c0f6809a81a706bc553812b165e1e1cb6b89db0e6e034c3ab412b81322c4c1fa8a3281372a9c04d8b2881f702640958b12813706ec898409981325c0c597841d0bae06bc3c6809b154e05240a08b2901f62aeca5b81a506e903eec33817502fa2c9438d80fa829306e40dd8b09099e2ca204dd703165e10742eb81af0f1a100c89b965b1576084c0ba9867295e026c58f4099835e0524b2d944f1576026458f4149836a08fcb818b2f083a175c0d7878d154e050459481ed0b0e107c59296210c4e1a3c55d4141ae062cbcba087e30fae10742eb81af0f1a17647618abb30ce38440ba8b2502671c6cc35412b82562cbcba0927f108204cc59480a5157638a41ba413388660294c138abb03be1e12095c99b035d034e3a9864d05a9030e3908752815f266c58440a5921a2b8204dc5d92bca3b0c55d944f01330c7406d8ae11cb6052201dc33503060fe4bac87d9104a0d941b1838110de1f6c43287bf0a7e089c1a480a501b2026c17b944f27260c7428b8159028203dc03080890076397404c821704321ebcbef816925f607cc2b182d2814b0cd496397590fb220941b18e730faa49fc052944f063a036c00e841301ae0792052c2f7019635e472283eb0896310c6d593c101b5026e28d846101b213bc2a440558f0e56d2012c33d10820714421401d9956009460880552fa60a2caec8b550136323c057862d1766266c65983f50822174c00e8ca72dc61f543eb88ed1086583421d8721005b1d8c3c2401d867a57dc145862d176657645aa809b191e266c65984110e360cfc0d38033005a0294b0687710e421b4c3b182c30f0a0072052cae1051657645aa809b191e0fd406988f0805b1c6c052872102665834b78802c815f0a2c4cd8cb32bb22d5404d8c8f0822174c214804f076a02bc19383cf0b0e329c082862b108223b4b068721074a0a241988785230502be14595d916aa0784027409b85161e3400f89e50382013a02acc81004a3044655828b00aa2ecc00f8edb191e1e1c65983f50616381402788f92cb6212cb388b5480ab0a2c0128c1100aa323c72e878d2c6e17fc07b8ae10a2e328406c96490c7101566408025182232ac14580550faa23b404d87871c0a32ca04dcc810516177cada8ca70f6a013c0ee8b550136161464d409b8bbe56d47bd80af0d4202e438c930f027212e40c840559942383c0ba82272db6140c02a8ca702fa58045aa4055abc20a2a012ccab051608742ea8055176604ac64783f3081e00945aa81bb308607843f187e9009e1f5c47088f72dc6329cc3389bf0b8a1c6c0ba855b0a5a208c04d83531901026e061828b081e17544e3899b19661dbc3b8948925aa1c8c39386a90c7e139426d402580aa2ecc0958c8f07e632ac0e58ae1013600946408fa50fc6034e3eb89af1941026e5708c8f17660fcc2ea8e1318c50096145899b1966072c570802500aa2ecc0958c8f0a6e034a012c055176604ac6478cab05160c740e58ae106620624027809b1902266c659840f004a609a0c4c28b031232044cd876319661c8431041898516103c2ea8fa5038649fcc33884102ea609cad481891965072e0958c8f081e01545d981cb195504ae02a8bb319560a2cb1b8ae102562d549c9944f0a2e))) (q (ReplayFast.packedGroup 6 0x1424143811d019a5f8c3be968f052e5a5412b8e45008e09f413c827104f60b2c19183af07de027c76a91712342210417a979a808f5a440e98213050e05d4b4a8fb104ae3914023826704920ba46e94047ad22074c1098117050e047409697e302ea5a54722804703a6084c0ba813302570fcc09541339c8a065a095cf710f99047e8a381ff2095045608a84b7096a127482d411582aa12ec2529256821310342088cfe81f716a4a8d40f3a472490427490a88183103c2db40af84de08140fd901e8157175c08a4065978a26b4be38bfc80ab1e54994403b88020094176828b25aa0aec07088e909c20b8a014c3eb021e175c20e84032c76071c0128261043a0bb4145861907fe45dc15d905711be23ac41e927f11da1dbc2af89ad03720e1c4d882f1065e4842012c0f300520bdc0058d79004a368c2ed95c30b0e367a012c037001635e407980250296310a012c0251b5600ec6a9841701e6176401b800b1af200a417b85d703721e347618bf70caa0304c33403b806e00946d5800b1af200a417b80f32d2a310c20e85d70f1a03ec39f8bf702d61d4c0da871b30ce05f46cf403781e600a417b8037001635e40da8609188606ec6d185d90372354c01d873f0eae17043ca857b05ca1d4c32685bd2f5900ee0058d790f1a03ca01bc00b1af203cc3c680251b5600dc62185d7083a013c0058d7900520bdc079803b036e2fdc20297410fca20ac0c280251b56002c6bc802905ee195c89b8d52807700946d585d7083a00a417b80f30b8e17145fb86a330cd00de027800b1af20154079800b1af2007c5fb85df00520bdcae18d9f0e1e161c01d8da32d2a354a012c025006e013a02acaed005900de0058d7901e6126c5fb82dd0bba00a417b8ecd0fb2209401b8d5306c61c3cada8d9e806f002c6bc970501e6002c6bc849b17ee376c390802905ee310c012804f1d9a1f54413890f1336354a012c00b2e0635e2005c00b1b4603cc0128bf70b8e00a417b98610b1a3642005c0f300aa36ac005884519d5002e038802d064603cc0128bf7006e01546d580ab188603f42e3821f00520bdc032800b1aa502ae10f85330b8e218c218948b09f250fa02ac037004a2fdc01482f701e6104402a8c431cc2047cb4a804f19d6354c1da83ef0c560cd44208665072d015601b853301e617640128bf700520bdcb8a804f076a375cc0540379b3e03cc0128bf70b8e00a417b859330c23642012c0af044e00a417b80f3004a013c6168dab03de00da012c0af00520bdc038802d01e604243ea927f0256310c0128d5300aa5a7c6cf8dab0b260f4c6c84055988603cc05785d9015601546d5412b82121f5c42180af00520bdc28983e11aa50426057802905ee03cc70796e3018305d40998d9e815f02bc038802d01e61e1c06040af80520bdc0798da30b0e367c2c689c51b2101c60388dab00520bdc079963317ee02bc6cf96e30fae210c6168f6b009e354cbe98ca118860f1c1ac8cea815f03ccb198bf700520bdc29380711b5610442e29371188602bc6d18ea524fe017465040af815603ca038c0f30a4e03cc03881a91b3d00be0178842814b17142fe407180520bdc0798593039a364201fc7870bba56d2014c0f3014a00fc01496051b5500a6079806f009e596c5fb8071014a00fc6a980292c0205d470787d511da5cfc7028c4302e6368a038c06f009e029401f80f32cb601c2052c06f0256013a01fc02d01e601bc027965b17ee35e401f8d532bb20094621403f81e601bc027802d007e368c6bc80a5188602bc4b38ceb1b560c8c30840a581e601bc027965b17ee3e943f187d70c4900fe6bc802d01e601bc027965b17ee00fc6a9840b014901be1a4806f01e635e408485d90f1a58dc31895c3005a2fdc6cf870f00760502084c0f31af2368c0a48d532bb2310c9c9944f2c6e03ec28b831d021200b20a4cda30292310c00f8bf707f2086c19a80f3289e58dc323802d1b3e060c3878ca101ae08a43ea87d90fbe209447583650ece0b3cbcd80da829303cc9c9944f2c6e145c18e802d006204261198bf680df013c084814917ee00a41d7806f1aa5042621980f3005a018c5fb81091aa60ebc0144149809e089c0638029075e050601f8d52821303cc4cd80c19b561044052cdf319410096079899b1b5600943bc8ca080e32fdc079899b1b56576462185d7083a0162037c03f1b4608bc079403f81e617640ec873f309a1e5401f8bf70c62596c6bc9329194213f403f84ff122500fe079899b1b56576462185d7083a00fc027812b0e6a35e467580590a8e029201fc1d901e6176439f93d5006f5e446cf4029821203cc01f963700de2fdc3188029006d01be079803f2c6e00b43c681091cda03cc3c6804f07f6367c0c197590e1e43c43ec87df007620944758d5306ce19a489b82690d6a1becac58ca0807f042402780f31af200fc4cd8e391aa62fdc0a487b51b3d00fe6bc8109009e0fec6d584110872210442188e12c0e367c01f8bf7194201fc10a86b11b4605646a9403f9af236ac084804f08220fec21c884311c2581c6cf884124fe299c079821b044e079c6e9868d11c60504017803f02f20d546a98da300de2014aec85d3005a030416886a7188654640384109821204ae079965b17ee595c201944f0f1a4e4cb1b8dab2c960c744f28517005a10846218ceb0bae) (q (ReplayFast.packedGroup 6 0x65c09a8421208e098412387e30fae0402022c03904be059c7e6810d009d00de016803b038e043c01c825f00ca063401b831d0252059c02780530842411c13083f9062e03fa01bc065031a00b401c825f082e01141e08037032e10ec0b38841009e0254279973f04c21f1c0cf4037878201940c6802d038e00e412f81350842411c1308167062e1f544d78036808b063401681c70072097c20b8045032e04d4210904704c2059c027833507f210b41454045843a00e412f841702ce013c19a83ef267a027a01dc03b008a00b407e805c808b00ec07b804505160ffc15d9691031a087401c825f004a0bb48bb88e711be202cbcd82e1009e03842458260808b0a2c087831f032e0bc4722818d2c8623c44708159051500ee01c825f021e105c02c804500ca0634145821d063e065c0598217007606d402781e3136101160168323008a065a02ec0470319016602c819700ca00e412f810f082e0664016828b05760174245804f05da22a202ec19707ea063401c825f082e09841c8805c80b3043c032818d043a00e412f8417008a0a2c15d803b009e183447887e31026386c17e89b0807701940c6821d0916100c01d8260808b00b40b3802d00ca063410e82e702ba013c1fd803904be24140cf819b051500e602c802d0072065c022818d0306013c1f780bd058a06ac09781c6817b00e402c8183018e03240ec85e10e7e27bc3cc88a30f2a50e4172805f009a02f2063c183009e00e40cb8045031a103c15680590b960c045c282610e7e013c156834b091e067a02cc183009e00e40cb83ef008a0634002805904c2031c156817f0b96123c162819f0e8a0d2a063c045031a031c2ea82730589031e063805904c2060c0028045031a00e40cb840f009e1ce421586b1033e581c46f927f048a091c0da80f707520a34059829502ad031e02c82610072065c022818d0306013c08786b1033e581c38788df1c4a049c0e34059808a063401c8197081e060c0278227170a5e4406382ad13de067a01cc045031a060c20f8039000a055482381c704c2106407c810f0bae037402c82ac81bb01140c680f9021e175c01c8155038e106420f8183000a411c130804f01ba06d40db40f98072060c00284628073107c022818d043a060c027802d01f20ab401c826114be00c418e813506020a2c07e841907ee0c8415d810f1dd2218419986d3104100e601680cb083e01140c68183009e0b6c3c4810f0072071c09a87610faa0406b40828a80730fe49e080fd064218f43f1972b11c21b5436b92d5291218fca078707007103e601680cb008a06340c1804f0f12043c07c82611d9a1f54b31927f2782071a07cc02d01961e240878183009e0fec20f8045031a03e4190828a81f3101420f8135088501160809705030a0ab407c81c70306013c0cb840d008a123c5c2819f020a0982022c19701f200b402281c70306013c0c282ad0dda21044088843076a103408084292a761ce436982ff05160cc47aa97aa830b52cc08040f9820252cc08085eb01f219c401640f9855a04bc0aa801f01f1040608092970559040608097d301f303e40164101afa6040401640c7832e103c162804f04c2031cc3182ac8307059c016818304c2169415681852fa606320c1c167005a060c0cb828b304201c20c2c167005a060c0cb83f5081e06241308185030e610c087878f058a5d048d3873f036a07e4a928e0f057e071a0c4ce29033e06242c382c483130a2c0b3802d0306065c0ef81c70a1e01c2009c46f00260dda0c3c167005a060c0cb840f030e0614c2182c510c25b5c16a86e9038e56a41458175063e16da0c3c167005a060c0cb82ad2966142c2d2818d058a09842078dd5036a3e640c2d27f00ba0a2a0c1c591021e060c576818c83070a2c0c3817991c205668bb802481bb013c00283fb09ba063410e8179083e411c0aa8261038e3b3420c89dd0faa043c0ac927f11da175c39f8247074e0ccc06e883482f313740c6804f07f600140cb83b502f205fe0cb840f076a043c3c7820f242a09440e340f984c2059c07c804e82f30fd4815848f058a22cc0cf417382ca0bda0b5d5b5035905960d681f082b30984087818d009e076c162415588420cb422183d1127504be821819881af04bc72a80d717d904ce099856a829319bca3341418a76610205fc0bf21ce08048844131a5fa059406b8be081d704c40758bc8826726cc02d986a8137013c0bd809a825f4bf472a412b83e20bda08ec5c52701045e291805e800319cc00040cd90ae17ea032c065003e0334088c125033259b41988197008a1864176918c8203007c0cc406584c2011c17b806501f305ec1768e2680cb019402740cd835e2bb40cb811100ca011c17b8dcb009e097c22386f7170a067c0d0826080cb01940b397d10059019602382ad00ca04446e58aed032e03341d9825e819b01940888dcb15da065c175812f04c20bb4471406582ce06ba023d7e304ae074c72285e52d2a5a4406682170426045c08e8175025a0a1c02682631dca03e43cb80470bfe03143e48749005a0194080812b004a100406c82290fbe23ac1874101826604046644133996a33446678ccd0e1e036423090aa82030fcc95187d710861c4411c406580ca2eec5dc8bbf02022eda032cbe9064601945e94047ad22074c10b8213009a045c131853b3082) (ReplayFast.packedGroup 6 0x7c5f8800b1c223652021c0432c4e1e34111404384461e34b8182232c4a088c2e284030e361d643a986790e8e0d0437e980f06ed00f600580431a36088c3ea927f007a01bc046403d807a0264021804e8133088c046c14b187500f63ea927f011a0fac01e8d492d3e367201ec2230f1a1cfc3ab803d20be0a844db403d8e7e0fac111878d00861f5493f8d1d2e8206d42e0803c811b088c3c6826480871f5493f8223008602340058d9900df3e94752806e8017002c5c3408d80160bdc61d82230c8e010c6cc85871b2901be6a4899b1b39010e111878d00863524111801f17e20d2400582f702f60ec40378c3b0c8e06b4878406f8fb2209400f8bf106c61c0c3ea88270186243a021c223003e0d24005873f0eae5894a2782ab02e500f62ec873f0af60b943ca85bd0119002e04a844b03ea007c005875905561a7c10c832f054e4aa402180f121124204849804905dd002e005874b00120254225801f065e0aac1508219008603c494a90872006420c844803d0c09002e002809508960cbc06d800b054a12e2005c09903ea007c5f8800b008603c484790872102545430c822b21221f6c4698e5b101601bc3318c9a8133025422580992ed261ba04cc095000a595c38a9627013236746a4814b2c6210846cc872900121a1c3a580a70e8e1a14ae2840307ae5f0c00f95db303a53a4b64810326de00a4021908320f2230484540a7812a0286af280048133100c04a963107ae5f0cb13842107b200149c985630bb256fc2d485ab10a2607404c80cd0eae19ec27e846f013f18643594099869207d43a58099233a465c8b882d30c7621ecac1409980160eec419887b05a502563c68004803f007c049c00b1add007e049801f000a126c20285c71b3a364461d8b1b012a326c9fe93f51d42338421092770da641ba04acc9b000a364424d8d9d003e30ec0498b1b111a036a049c2210009023e293800480e30a141bd406d88a60012005cc9b00da4fb4005406d805a01c4002806d276902363a982930ead01d6153986e80db171c5f898211935019655692fd179501764658af680b320bc1cc8aca80a702bc17b40458b6617ea021c0d7011d00ee2b391be807311dc7958474806f171ca12843f2d8601d412a4029a10e46748d0919f0086465a002c045031e00a4145803904be00141568037031a06e420a821d008a0ec419a803b2f5644843f181ed2d3e0fac087403b80520a2c1fb803904be00141568037031a06e420a821d008a0ec419a81c7026a10843c4810f24fa5d0436987e30fca20ac1ca87d3100900de01b803b051500de01b8789008900ee01b8045003e098410d803904be001415680290762032c564802d0e4200ec5448829038d00de01c825f021e00a40028037055901160148005055a00e412f8045038e014c016805900ba043c4ea845d0589017602281c700a600b45448059831a0164014819707de0014156803904be28cc0874059808a071c014819707de00e412f8005055a0ec4b36902b0589014e00282ad0072097c014819705160ec40df8024808b065c01c825f00520014156828b063e04fc0c68045086217ac20583b109ea2104408882700b20b1430e872126ae1b4c0294059908220440cb803904be00a400282ad05160c7c09f818d008a10c42f5840b014e014e7e0939e808b065c01c825f00520014156831f027e0634087803793aa01941624029809e00dc0b3802d0076100c00282ad0072097c1978449021e1ec41eb8423031a5d04b5d87e3058a3854014403b800a0ab401c825f036a06e40de818d026e0b1201bc04f02ce00b40cb83f500760b1401b803904be001415683b320565f440c6403b832e00e412f8005055a3dac01d8167005a065c01c825f000a0ab4205884124fe01940c681b9048203dcb3681c70e6e01140cf8005055a164c42e8222808b5c5402c82608077065c1fa803904be0014156810f146601940c640378072097c00282ad032e0ecc08787290ba60262002c03b008a00b4002832b038d001601c825f00a6065c022802d00760a2c002803705b65f440c6805d04c2122c01280df05890176029819700b30a2c01282ed0125014e01d8045005a0014b818036808b00dc065878900a500ee01d804500a7049401c825f032e102c0b3804f012a0ebc1308e3d00150116016803b032e014c130804507ea00e412f840b293e26fc14580e100e1011601b97d10076014c0c68261008a013c0cb803701661c1402c81c7063e0a2a02cc03904be0a2c19b927f1f4a0b1404696d703f9014e022804f1cc258e40cf802505da18640748f41044611d40ce40458076065c1fa803904be102c01b8335075e0114130828b00b2237c47288eb104a212c04f84f5038e10bc544818d043a20d415c8f3f01ea1c0c38782c52a3a067a022c197043600e412f80a1051500ee2318037851600e412f810f006e0b1444b8024806f00e412f810f082e00ec0e3803704ae063410e85d7008a065c3c783f500a6122c027800505160cd41d7921500b2237c47288ed106a2094b0697631e7d01668bb807080a7065c12b818d0072097c130806d05150116087803b038e00dc12b818d0bae00e412f84172c3a04d40b7963b07a2011446f927f11da1dc436981f72b8d0116176881a806f00ec0e3803904be043c20b802d006e095c0c685d7008a)))) (q (q (ReplayFast.packedGroup 6 0x440b04109823e009207dd1af01d646f2079d309307d0396860800b2029034e15582a307a20f3418985010319030e86c90d521ba000486f40c1a43a03ac91140b588d23aca053c1850016040c8d4408da41603ac9064035831a58b2017c67301c900762fa8554802300142ed85270d9a0074008802f065e360a008c0a700220074017832f01c20014046899b0069023600e802f1b5a00bc053801d0d260384008831d07ea10ec42187d72dc23002017c32f005e323c0708be930420092017c0052c660fd40538099000a0c7404680b50b8a00bcc0a86f1108500be62b802f304d02d60468011014e0c7401298211822329c0be80c0811b0fd4053831d17662e84c0a8179108500feb128004803b023400280b5029e50f400e80b50c32004401f81bb0ac6029c8958e79233e081c87d40b58022161c00280b50a52023401f80a7018600747309874818718640dd8563018640a41049148818707d422b9341010a23249cb81710d4202bca78837b067255aa00ec03f0ac600440c78069308600743f187d71d26009205ac10700210236070832f063a004401f8005016a149c2ed86cd011a2fa205ac3f5056a0ed4027408d865e004404681bb0baa0014c33841d082a161c6c0899b1a7500fe05381151892161c0084027807e0012008c0270022001406982f701664a6405a80052c0205d4944818b01664a64451810b0c32042407d4011800a009c4cd82f7004e030c0598005114658cc00840c3800a030caf080b50009030e05980050186045429380f28187001405988a32512578497b80b3018618640c780fa822b578400240aba76a0012013c0ab05ee02cc08a80a7042e030c0428026822b02ac17b80b3000a029c10b80c302d207cc03e808f25e902ae05582f681f71f2407d4109814e0c740c780a9018201a2055c08f015503ee07d905d01d6415207dc00b02064912055c0050c3202640598217036a030c2ec856306564ebc2f985ff01f6214405a87c901e60a9c3a6874f01564774084906300164932084c109021a411481f800120d104268268115247102ae05980a7031e02a403480ab01a103ce06187c9015d0386b198004814f029c01280f305ee02ccb0092c5080205d400e80e1303e08a2079c0050a4e5f4c01280a7000a177c18e86cd0212038409d8447305238ec07987d70766051442198271ac904ee053802501c24b84197831d19ae35fc0c782bb027503ce0798b4e82135f4c05392e1065e0c7400e8c8f1902329c04c81090766073a079c0050bbe1b3401280b7010e1cba053c0a71766053400285c7275a0072053c0a7065e2fa49708bc50a1e0092053c005029a522a021c0f3014e010a0c7c32f191e1b0c0124189820240ca0a4c189206d04feab8808702c101960a18064821f04fc2fa8155029103fe8448127211d03d639f931a81d303d407f91ad01d246ea07fc10f01fe46a2097c5c7000903d68dc91ab01ea4712095c12f024e04aa0c6c3cd283506260939030830f4024075900a830b40cc0759030830700c4180412583060494970878483075924002417fb0d600120a9c70d060103960728393284505260a491ac829b00142e385df02a6053450440b58d4202d20bdc5db000905be27484ed20c5059e273900882bb171c01895bf0601056692c80eb249904ee0be813a82af1e54adf405981e2016201dc03b225904de09b91bb01d646b20aac12701be46aa0a4c0a5238904fe8db812723b104de08081272351042ea4c810b122501162d58044825f486c07592208257040490b41299bce0c02005c4b10015049e257800a823f146c0054115895a002a087c4ab0015043625b800a820f163400541058b0a002a081c4a500150406251800a81ff127c00540f9893a002a07ac499001503ae24b800a81d3125400540e78976002a06fc4b5001501fe219807e81070494041406b80d60522031c12500c50376c2b8106813b193c04e40db8b8e509402688dc81af115c3684035989e02646008d5f006a360a052c4a9001502666ef80048127026408f4089a2ca45e400091da806b00d40028787076606e41c081f5047e59cc0f69120806b024c1d9841518c6241c016803519e6073c18e83b3000a06e467987b50b0e05f40278cf704165b5c4ed80890e0a0b52049c0050f0e09340168093063e029465381cd019b164c0054093800a1e1c126802d076610540e78035194e38ec0124035814a0012001d0d10126002c06690c10952431424b90c30962405427b94ab0bc2158c15490b909fa38d4719874f219a42fc2a0835b000617d42b99309001242d43778201122e00d416b4003856660c40b38003223a00b438584030f1d024e00580cd218212a48628497218612c480a8e351c66024c00240cd9ca20322065d5db0009032632792a9018502d629480b5042e3dd4241806f09b255ac02d884d261e1d542ba866d07423a12063c5d901990246048800a80b3186402c80a92121019617c81f080bb017403240c3843204aa029c21100a502661048098817b039c0b040af868a136400540a789d6555204cc201204d024e03d84f7023a1242046c1f501d501be26b81150015010e07990a509ce429a01ec4b30015007e230800b8126010c01e8223003e2fc43c6800b00de5b6c689406f8086088caf28af48017002c01e801f1d9a2fc2021c043007a) (q (ReplayFast.packedGroup 6 0x8400181272389000e05982f7019a000c04780ea804302cc17b80cd01ee023c03380eb0007023ca5580030d3e0084c3a808880cf037c05291ac8053023c008815f00ce037c05280b305ee00a41519113040e48da014c0b305ee01e4047804d054648dc0748f9f1f3a0804726817b229a03840144067811e0174059807905ee0a8c0748e4d02f603840418073009a019c1008e59009a03a404b81271f9e00a48a94097809a3e6c8a580298ae24b94368815b0051020e103806680e74444093911480bb023c0414003800606a200ec01d02a5015e22b932e8073021427f80be806715f43a6813680630524073800b235900be07381888053170c42d81cd09be064a010c6c7257a1ab200fc16102b62162006d81b013a016c10c4001800202e4056803908ea213410680208003011c00f80010019004e1129480801b02cc004800d00c600b2006c619016602e4004803101e2003411284df02320cc43c2812b09fa13fc24692dd058658f4b8883df07a20f9c32d80f90ae61d54009976c801b02cc05c8031014602b42d180332a42050427e80f10c3203fc014805d005a04c41d780d4801302e40b080b3035e064409a800d09fe002402c80fd0059003605c81368013430409390c680071d3c0cf400185560644151801f016600048cc918302121e12000c2a30556007c00082e7021200348ba8003001100363a691c28007158c390838b0ce60a0c3ff887f0e5a1bbc063874f237d000634f869b03aa0a8c154801f0172028c05681610ac6000c07c874d0e9e04f400487bd0066089400e853901de186416184fd22ea458400091be8007015c01782ab03221a6c00f80b9238613fc006800280af00fc01782ab0322007c05c80b309fa461c02b802c801b02e40cc82a305520aac2b196c900e615d48b69181232a0034898407380e600fc0598157041a3d3c8ca809715d500be017874f236d00be8d986190d3e1a6c0ea82a30552007c05c80a3015a158c09680f90e9a02d491d923323fa3ddc377802f01e64512096c2ab03221a7c05987530b7e0b043c2921e816b07540b0856301f21d3409e87bd0066089400e853901de0b0c27e91ef23fe0004923401f817202cc2b1814d003e02d415482a30e9a1d3c02a9251246a458c9008001249d02d60b0814f0172043a00fc0b90166015405c8161029e18640a68185003e043c15582a922c619248e39189016a1d3c8e5411f812a1d5a02bc057012f33cc19181ce80cf019c91a401f803e02cc0164067824e48fa00fc0b9038618640598087023e04b415582a92356007c8b1856303ea03c404b8067056104b605c8087025a02e40aa412d8172047c8e2402182fe067c2998161002a37c4096805f004204ca0e8c3f33029073e6bf8057803e0092002c0570009007600e8004821f043c002415d82ba00120abc15700090736a6c80048397537c00241c7918a001206dc0db000901160228004818f031c00241c5a6f2001201cc0390009070e2f98004826704cc002416b82d6001208ec11d00090706a158004837f200c00241bd8c8e00120a5c14b000904e609c800480c7018c00241b9910200120dbc633000906be318800483573b0c00241a9926e00120d3c9c5000906964cd800483471c2400241a18ca200120cfc9b300090676ae1800483374e4c0024199ab7e00120cbd5b500090656b0c80048323513c002418fa7d600120c6d2f5000906169d7800482fb18040024179a65200120b8d371000905b6366800482c31764002415b8b8a00120acc5230009054e2fd8004829f17e400240f98bea0012075c0f9237203ac8d540f981f202948d44117822e001209ec4f7283904462ba803c821313f418a40c1a242159c8cc40bfa612523201ec4d50079027e1798004811b618400240838022057a028d2f7002e52e201bc01100a200da00cc019002e012c2da407f9132001202ac109005900c604181d90062056c299976130e64ebc2e281a309ee017c2b98225006604b442d92b08063020ca1c88a3015a076413985e1309a0e3c39f8ee50ffa56fc03f877d2cd20a8c17280550f1a1d5427e80310362154423783d9013d00c63c28030810702341398082811b04f420f8443079e380a041c111005901fe14f838e80af1e34201871b067a417c3ac82a706ed00de02b8160806358cc03f8e5100620bdc01b808d040e0804041862f227603ac89e4083a21a03ac88540318062012c0ca9424806358cc2e385db0bf6186403f85f300be3944018808309fa1e3406080631cb500c6b1980310306054c01985a300f6053a041c1830b8e176c10f84df0586170c34f8539115901feb1980bf030601fc04380510f2501feb1980bf0b8e176c2fd86190306596c770816d0866020c03f8e5b15b6056456e416d83063b8430c878d00c6396c5868b0f02b3007c90e40bfac66171c2ed821f05ee041c1808859010e04ac03d94292d8661b41ea8159261202fa0acc159014a049c9124159a432037c90d403780f652ac17b9429006e02ecb6182a330da02fc1e783cd277e15d41d2414fac66171c0c1857d0e9a56fa0a2c54f02d903b6076979503d50406081810101d640b48c58e51230904ee83e820121510226047813b055252ac0a280a10e9e0a8c044414d8bfe00120a2d241014a48e2044c5630e9a02248ee413b82b2029407c92448217) (ReplayFast.packedGroup 6 0x5604a800d005207c4155844a801b02540208137000605ec08f809503560024006801d288a4e9c014400d812a0104018400580120bdc0bd8095000a1cfc3a988ef001a056c0df826b0a66068c09e84fd0c322272006c00d012a001439f811f05560a8c030400d82f6002404a81ab000a00540b24005800a05ec0018095035603c2002c17b000600840028029034a02540d5803d02ea0c0430c800d027600b4068806901523a943f187d72dba009201ec17b0042001401480950356000c1808619001a048405481bb20e2081c83d400d80060032010c17b000600a404a81ab00124f0c0de814b02e605ac0628065001b003401640058042001201ac09100b9008604a8159034e027c02181cb034216b401a803d257a008201ac0091192107c0d28095295600d47bd949313164e5477a404380060254004807d03d6048c002832911861a84144976d1ef50086001817b012a06ac00480ed08ae00a401e930f004a010c1048020800b000c0048057000900d6194828900690016014800503e100f620f80950d3e1d6408f8659073a00f405781592c8d00160bd800908ae02540d580d7000a4b92000c001042d010604582370eb100868068021201e05bc82a403b82b6017c9c040278006009c016403782b64c240d14011805a000e001808f00224b2c05b80028023023c0e0800302f605b401b930f002213040c681c502264e52008c08f006e05ec0b6930f0c9e55ac00882b68053002417b401b8036012c06d402799660c946c5401d804650a200ad05f083e5e3415080f480270834000400b810a07cc0b8813902fa4e540a8947e800302e4059800b08fa01ec00081831c9a060497b83ab0c46185c0bd875504260134071814500261c7c0ad801d02d9004e004837303160abc15e83308017002c009874d016615f40944013816604dc3dd84750e4a11dc46887910cb20c0401d911b01820d6c027400b829a0564009800b02f6065c043813707561d5a005c14d014205ec0a98e51002652ac180800b1bce1d2c34f82a901a600ec060911b06b6009cb648203257a1bfc1bb8014804f004ca5580a106020aa488d80c100760d6c728800b00e2186400ac8d301f5002e050800b002700040cc847d0a0d002e1098301017200541d580130602002c05c8015075603041098381015a05740fa869f0e960aa4151803b22360a040bd92a92b42065c024804103625e54844400b8602002c00ac7572956379a009c137252a1d62005c009060202e41d58213001619b4954813705561e14014400b8016009c1d58087026e1a7c0a386190365002e0a6936909fa379a004c19b02b200240c882ab0015003697e80248013002c004800d026e0eac08f400d82f6002c0ce80868017064400480110306002c006808d02b216b42d7815b015e01bc2448219042e05a402d8643036207cc42f8388801b002c04a811f0eb2086410b884d288a00f2005c00b001a071c053400d83361324064400b8016130c0cd400b8cf60024c1f82168013391400481c7002602540cd8191001a019c1558217002a011427f85750ea604d4314800b015203f407240458012064415581c7002600340534015812a58c41ec81990b52066c00a804500fe06440048219031601ac04a807480d71d2ca8484ff1d1e033a033c1c700cd004e0b0819c8013004c04a8e45033601ac3ac881d001101ae000847d02c2056c299803f290e1e44106884e8027085c10c8013038e047c3e481108027085c0eb806b02c2056c299801304e901ae2d6811702f100be0179037020646ea033c0030059019604d907280c3107c93d40538006018404a844b0542014a030c69f012a018402e82f680c3085c10c80cb01925b2417c92fd030d017600180f125fa401c0c3820725524002029c4ff026a03c497e90051ffe0bec8084051864633fa014c101230d00862758166802f151cbdb961b24fa1aacb06400f81c20c02005c00b2072040c8de400b801e002c81c400f801e005c7ef8fa30c9e05da00bc017001e3bbc02e84f7235e014c014848d023a0184045802101e603e43a840299dde014c39284ff09fa39342b280510052019a030ceef00a61c9427f84f7023a55c43e4808b216244648fa90e124ca455c0b1820504b201841af868a80bb017400b810d2499017600b800f1dde0174035811d0116019202ec017001e0174035c05100c9019e8fa90e124c64824932911900d64a4c1f2405d8b56005c0078eef00ba0196086925e80bb022cacc811a802f003c777905520ce37ac327847308ee056c00b92f7270213dc0bc400f9dde039c82a8deb01be418c007906900a708dc0bd84f70a95003e06f9063000637ac777800f23ba13eca2290290e4a40fc27b80210aca1534180901b020e02c2010c4f7288a04743e48052801f1bbc06f90631bd63bbc392903f004214fc007901b005305ec27b854c80431c9481f87c920361514007401d89ee0072001c17b0006023c008816d027d000e047814d00f20bdc08380cd00e60084001874f0e9a0174154916300ce00a4061405d811e01e417b807300ba042c032809280f3023c00880b3017a0172039c0a5021a40c40528003218202cc17b80cd00cf023c0a1861900420044154811512a2020464e4021821e02aa001c0f7011e00440af808f01ee0084001806702aa492a033c08f01ee))) (q (ReplayFast.packedGroup 4 0x49ac00992ca80034a5c0ad8001039249ac009805b00161ea200bc12f00462e82004c003004a023402a8195000a002400b801f004e00bc014802d0b0100be0288010805b05ec008802908120974439928480530044ace8c06804f00440048005004a005c00f80210029008e008854717890086008841103d2567200ec63d0039007e0088cd72caa323a00bc195000a0b9c970801717d2007600884412db628dc6c58c350d6e1af43ea87df0bae107447688eb0ee21dbc3449488802f000c9708195002e016400dc0112af61f5c42187d501b200140e88779063a006411687611901006601381d0802f004400ad3ed1765003e00897410fd223dc3f188e10bae103c10e8a7b002d003617b81b500010026046801100120bdc006800f00060044004805f043e00fc0c2803b003e005427b874d005d00360bd80030022002400c808d036e054c0a7801b001a1cac05d80770065006e0bd8011011a053c00482f7012206dc02f821f03e2029c817803912e10066046801100120bdc007c107001d002e0059716802b00dca37400d8032006a004c00900c500160bd8095032e071c0bd8003005202540d58009001a005400e81ad0046052c0bd8003012a001400492ef0d3e06ac0108055004a0044049809109fa014a010c17b012a06ac01280350021) (q (ReplayFast.packedGroup 3 0x4bc0128013002e056c00d800d2af600743ea830111da041c08283091c0a307400382f6801b00945fe8ba107ea0334006800e803b00440bd8003004a16a4097957b0faa390402c401b802e00940978c0718ae006c67f40178022009409782e708b2005c603401380222fa46c5801d186900060088003004a16a409792e100020bdc005801317d2362c66b96db08361f544768587060203340dc876d2761004e00892e1004a04bc0098bc52caa2eca009c011004a11640108cfe80170044012815b025e35fc679845917f9000600892e1004a056c0979297024a000406e8d7f2b3a2ff2000c003008e0c0408281590002) (ReplayFast.packedGroup 2 0x1400480030002070404c806d02b20c04082800a80030044012812f0002004c003800d180e315cabd87d710860062006c01102b2009409780150006004420880252af656743ea927f11da007418085d30ee21b4c0c780f71f9a00aa003c0110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39308 : (runProg 6 (evenMask 217) (s39308,get4 s39308 0) p39308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h44 h46 h56 h62 h64 h80 h84 h86 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z6714,(R u1 Z3 1)⟩,⟨(R u44 Z575 44),Z4466,Z7589,(R u44 Z575 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5179 u56 56) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6044 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z127 65),Z3738,(R (R Z6932 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z957 u20 20),Z4672,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1787 u39 39),(R (R (R Z5450 u56 56) u86 86) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),Z6194,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z317,(R Z3990 u86 86),(R (R (R Z7201 u16 16) u64 64) u80 80),Z317⟩,⟨Z1172,Z4839,Z1172,Z1172⟩,⟨(R u103 Z2013 103),Z5588,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2942,(R (R Z6344 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z476,Z4188,(R (R (R Z7422 u16 16) u64 64) u80 80),Z476⟩,⟨Z1360,(R (R Z5008 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2241,Z5737,Z2241,Z2241⟩,⟨Z3260,(R Z6504 u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3555,Z6766,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4512,Z7654,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5238 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6090,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3794,Z6979,(R u84 Z173 84)⟩,⟨(R u84 Z1022 84),(R Z4736 u86 86),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,(R (R (R (R Z5477 u56 56) u86 86) u102 102) u120 120),Z1825,Z1825⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6240,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4026,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u103 Z346 103)⟩,⟨Z1204,(R Z4875 u102 102),Z1204,Z1204⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5619 u102 102),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2999,Z6388,Z2999,Z2999⟩⟩,⟨⟨Z502,(R (R Z4239 u56 56) u120 120),(R (R (R Z7440 u16 16) u80 80) u92 92),Z502⟩,⟨Z1406,(R (R Z5069 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2305 45),(R Z5801 u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3326,Z6550,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z6805 u64 64),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),Z4552,(R Z7707 u92 92),(R Z745 u16 16)⟩,⟨Z1641,(R Z5279 u102 102),Z1641,Z1641⟩,⟨(R u49 Z2528 49),(R Z6126 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3841,(R (R Z7072 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),Z4770,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R Z5523 u102 102),Z1848,Z1848⟩,⟨Z2753,Z6284,Z2753,Z2753⟩⟩,⟨⟨(R Z379 u16 16),Z4083,Z7341,(R Z379 u16 16)⟩,⟨(R u93 Z1287 93),Z4930,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),(R (R Z5659 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3038,Z6420,Z3038,Z3038⟩⟩,⟨⟨Z525,(R Z4341 u86 86),(R (R Z7459 u16 16) u80 80),Z525⟩,⟨(R u29 Z1470 29),Z5109,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z5958,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z6586,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,Z6857,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4597 u102 102),(R Z7816 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R Z5426 u86 86),Z1723,Z1723⟩,⟨Z2575,Z6162,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3874,Z7158,Z267⟩,⟨Z1119,(R (R (R Z4809 u56 56) u86 86) u120 120),Z1119,Z1119⟩,⟨(R u109 Z1917 109),(R (R Z5547 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2829 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4132 u86 86),(R (R Z7402 u16 16) u80 80),(R Z405 u80 80)⟩,⟨Z1329,Z4972,Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R (R Z5698 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6462,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4407 u56 56) u120 120),(R (R Z7484 u16 16) u80 80),Z555⟩,⟨(R u93 Z1494 93),(R Z5139 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5998,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3460,Z6658,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3528,Z6721,(R u1 Z10 1)⟩,⟨(R u44 Z585 44),Z4474,Z7618,(R u44 Z585 44)⟩,⟨Z1553,(R Z5208 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6054,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z141,Z3758,(R (R Z6936 u16 16) u80 80),Z141⟩,⟨(R u84 Z967 84),(R (R Z4680 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1798 103),(R Z5457 u86 86),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),Z6204,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z329,Z3995,(R Z7227 u92 92),Z329⟩,⟨Z1183,(R (R Z4845 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u103 Z2022 103),(R Z5599 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2956,Z6352,Z2956,Z2956⟩⟩,⟨⟨Z486,Z4207,(R (R Z7426 u16 16) u80 80),Z486⟩,⟨Z1368,Z5020,Z1368,Z1368⟩,⟨(R u44 Z2247 44),Z5746,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3297 124),(R Z6520 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z6774,(R u65 Z28 65)⟩,⟨(R Z692 u16 16),(R Z4519 u102 102),Z7665,(R Z692 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5249 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6098 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3800,(R Z6987 u92 92),Z178⟩,⟨(R u84 Z1031 84),Z4751,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1829 44),(R Z5493 u86 86),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2693 49),Z6248,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z356,Z4046,(R (R Z7301 u16 16) u80 80),Z356⟩,⟨(R u84 Z1232 84),(R (R Z4890 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2074,Z5632,Z2074,Z2074⟩,⟨Z3018,Z6396,Z3018,Z3018⟩⟩,⟨⟨Z506,(R Z4314 u86 86),(R (R Z7444 u16 16) u80 80),Z506⟩,⟨(R Z1410 u92 92),(R Z5091 u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5810 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z6558,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z6818 u92 92),(R u1 Z45 1)⟩,⟨Z750,Z4564,(R Z7740 u64 64),Z750⟩,⟨(R Z1656 u80 80),(R (R Z5294 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),Z6134,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R (R Z7077 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1098,Z4774,Z1098,Z1098⟩,⟨Z1856,(R (R Z5528 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z6294 u16 16) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z385,(R Z4088 u102 102),(R Z7348 u92 92),Z385⟩,⟨Z1307,(R Z4952 u86 86),Z1307,Z1307⟩,⟨(R Z2161 u46 46),(R (R Z5668 u56 56) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3079 124),Z6430,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z539,(R (R (R Z4354 u56 56) u86 86) u120 120),(R (R Z7464 u16 16) u80 80),Z539⟩,⟨(R u29 Z1477 29),Z5116,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z5969 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3418,Z6596,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3679,Z6875,(R u1 Z99 1)⟩,⟨Z883,(R (R (R Z4606 u56 56) u102 102) u120 120),Z883,Z883⟩,⟨Z1737,(R Z5433 u86 86),Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z6172,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z284,Z3878,(R Z7177 u92 92),Z284⟩,⟨Z1151,(R Z4817 u102 102),Z1151,Z1151⟩,⟨Z1937,(R Z5554 u102 102),Z1937,Z1937⟩,⟨(R u103 Z2833 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R (R Z7408 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1341,Z4980,Z1341,Z1341⟩,⟨(R u44 Z2199 44),Z5710,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3211,Z6474,Z3211,Z3211⟩⟩,⟨⟨Z559,Z4428,(R (R (R Z7488 u16 16) u64 64) u80 80),Z559⟩,⟨(R u93 Z1498 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6010,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3465,Z6666,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z6727,(R u1 Z15 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4486,(R Z7638 u92 92),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1557 29),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),Z6066,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z159,Z3763,(R (R Z6941 u16 16) u80 80),Z159⟩,⟨(R u84 Z972 84),(R (R Z4693 u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1815,(R Z5463 u86 86),Z1815,Z1815⟩,⟨(R (R Z2651 u20 20) u56 56),Z6220,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4003,Z7249,(R u103 Z335 103)⟩,⟨Z1195,Z4854,Z1195,Z1195⟩,⟨(R u103 Z2027 103),(R (R Z5604 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2970 u60 60),Z6362,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,Z4215,(R (R Z7431 u16 16) u80 80),Z492⟩,⟨Z1376,(R (R Z5038 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u44 Z2255 44),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3317,(R Z6528 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R (R Z6783 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z714,Z4531,(R Z7687 u64 64),Z714⟩,⟨(R u93 Z1595 93),Z5257,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),Z6108,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3816,Z7022,(R u84 Z183 84)⟩,⟨(R u84 Z1038 84),Z4757,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u44 Z1833 44),(R Z5502 u86 86),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),Z6256,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,(R Z4062 u86 86),(R (R (R Z7306 u16 16) u64 64) u80 80),Z363⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z4906 u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u45 Z2089 45),Z5642,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3028 124),Z6404,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z510,(R Z4322 u86 86),(R (R Z7449 u16 16) u80 80),Z510⟩,⟨Z1416,(R Z5096 u86 86),Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R Z6566 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z6840,(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R (R Z4575 u56 56) u120 120),Z7746,(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5302,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6146,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3853,(R (R (R Z7081 u16 16) u64 64) u80 80),Z247⟩,⟨Z1105,(R Z4799 u86 86),Z1105,Z1105⟩,⟨(R Z1865 u108 108),Z5535,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R Z6302 u16 16) u80 80),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z392,Z4102,(R Z7369 u64 64),Z392⟩,⟨Z1315,(R Z4959 u86 86),Z1315,Z1315⟩,⟨Z2179,(R Z5675 u102 102),Z2179,Z2179⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6440,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z544,Z4370,(R (R Z7474 u16 16) u80 80),Z544⟩,⟨(R u93 Z1486 93),Z5122,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z5976,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3430,Z6610,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z6901,(R u1 Z103 1)⟩,⟨(R Z907 u20 20),(R Z4620 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1758,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1758,Z1758⟩,⟨(R u49 Z2589 49),Z6178,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3882,(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R Z297 u86 86) u102 102)⟩,⟨Z1158,(R (R Z4822 u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z5567,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u49 Z2902 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4154 u102 102),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u65 Z447 65)⟩,⟨Z1352,(R Z4993 u102 102),Z1352,Z1352⟩,⟨Z2230,Z5716,Z2230,Z2230⟩,⟨(R (R Z3235 u61 61) u64 64),Z6484,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z563,(R Z4435 u102 102),(R Z7530 u64 64),Z563⟩,⟨(R u29 Z1502 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6020,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3491,Z6680,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R (R Z6749 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4498 u56 56) u120 120),Z7644,(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6080,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3769,Z6956,(R Z165 u20 20)⟩,⟨(R u84 Z1016 84),(R (R Z4718 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1821,(R Z5468 u86 86),Z1821,Z1821⟩,⟨(R u124 Z2662 124),(R Z6230 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4015 u102 102),Z7278,(R u103 Z342 103)⟩,⟨Z1199,Z4862,Z1199,Z1199⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨(R u124 Z2987 124),Z6378,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z498,Z4227,(R (R (R Z7435 u16 16) u80 80) u92 92),Z498⟩,⟨Z1383,(R (R Z5047 u56 56) u120 120),Z1383,Z1383⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5775 u56 56) u120 120),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3321,Z6538,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R (R Z6788 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),(R (R Z4538 u56 56) u120 120),(R Z7692 u92 92),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5272,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6116,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3823,(R (R Z7068 u16 16) u80 80),(R u84 Z187 84)⟩,⟨Z1042,Z4763,Z1042,Z1042⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨(R u62 Z2743 62),Z6270,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z372,Z4075,(R Z7332 u92 92),Z372⟩,⟨(R u29 Z1266 29),(R Z4912 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),(R Z5654 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3032 124),Z6412,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z518,(R Z4332 u86 86),(R (R Z7453 u16 16) u80 80),Z518⟩,⟨(R (R Z1438 u20 20) u60 60),Z5103,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,Z6578,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z6848,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4588,Z7771,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5418 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6154,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z3861,(R Z7120 u92 92),Z262⟩,⟨Z1114,(R Z4803 u86 86),Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z5541,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2809 u56 56),(R (R Z6309 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4108 u56 56) u120 120),(R Z7396 u64 64),(R Z401 u80 80)⟩,⟨Z1321,Z4967,Z1321,Z1321⟩,⟨(R Z2184 u108 108),(R (R Z5689 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6454,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z548,(R Z4385 u102 102),(R (R (R Z7478 u16 16) u64 64) u80 80),Z548⟩,⟨(R u93 Z1490 93),Z5132,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z5990,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z6620,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R (R Z6917 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z925 84),(R (R Z4659 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1762,(R (R Z5445 u86 86) u102 102),Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6186,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z3886,(R (R Z7196 u16 16) u80 80),Z302⟩,⟨Z1165,Z4831,Z1165,Z1165⟩,⟨(R u103 Z2007 103),Z5576,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2927 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,(R (R Z4174 u56 56) u120 120),(R (R Z7418 u16 16) u80 80),Z465⟩,⟨(R Z1356 u92 92),(R (R Z4998 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2237 u108 108),(R (R (R Z5721 u56 56) u102 102) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3246,(R Z6496 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z568,Z4450,Z7576,Z568⟩,⟨(R u29 Z1506 29),(R Z5164 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6034,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3498,Z6696,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R (R Z6716 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z579,Z4467,(R Z7596 u64 64),Z579⟩,⟨(R u93 Z1527 93),Z5182,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6046,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3739,(R (R Z6933 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z958 u20 20),(R (R Z4677 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5453 u86 86),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6198,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,(R Z3991 u86 86),Z7202,Z321⟩,⟨Z1179,(R Z4840 u102 102),Z1179,Z1179⟩,⟨(R u103 Z2015 103),(R Z5589 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2946,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z478,(R Z4195 u86 86),(R (R (R Z7423 u16 16) u80 80) u92 92),Z478⟩,⟨Z1362,(R Z5012 u102 102),Z1362,Z1362⟩,⟨(R u44 Z2243 44),(R (R Z5739 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3261,(R Z6512 u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3559,(R Z6768 u92 92),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4514,Z7655,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5241,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6092,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3795,(R Z6981 u64 64),(R u84 Z175 84)⟩,⟨(R u84 Z1025 84),Z4737,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1826 44),(R (R Z5480 u86 86) u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2681,Z6242,Z2681,Z2681⟩⟩,⟨⟨Z347,(R (R Z4034 u56 56) u120 120),(R (R Z7297 u16 16) u80 80),Z347⟩,⟨Z1209,Z4884,Z1209,Z1209⟩,⟨(R u103 Z2061 103),(R Z5620 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3011,Z6390,Z3011,Z3011⟩⟩,⟨⟨Z503,(R (R Z4240 u56 56) u120 120),(R (R (R Z7441 u16 16) u80 80) u92 92),Z503⟩,⟨(R Z1407 u92 92),(R Z5088 u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z6552,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z6809,(R u1 Z42 1)⟩,⟨(R Z746 u16 16),(R Z4555 u102 102),(R Z7718 u92 92),(R Z746 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5281 u56 56) u102 102) u120 120),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),(R Z6128 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R (R Z7073 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u93 Z1088 93),Z4771,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z5525,Z1850,Z1850⟩,⟨(R u62 Z2754 62),Z6288,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z380,Z4084,(R Z7342 u64 64),Z380⟩,⟨(R u93 Z1292 93),Z4932,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),Z5662,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3043,Z6426,Z3043,Z3043⟩⟩,⟨⟨Z531,(R Z4342 u86 86),(R (R (R Z7460 u16 16) u64 64) u80 80),Z531⟩,⟨(R u29 Z1473 29),Z5110,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z5960,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,Z6588,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,Z6858,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4599 u102 102),Z7833,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z6164,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3875,(R Z7171 u64 64),Z268⟩,⟨Z1120,(R Z4812 u86 86),Z1120,Z1120⟩,⟨Z1928,Z5550,Z1928,Z1928⟩,⟨(R u103 Z2830 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4136,(R (R Z7403 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1330,Z4973,Z1330,Z1330⟩,⟨Z2189,Z5701,Z2189,Z2189⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6464,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4408 u56 56) u120 120),(R (R (R Z7485 u16 16) u64 64) u80 80),Z556⟩,⟨(R u93 Z1495 93),Z5141,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,Z6660,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z6722,(R u1 Z11 1)⟩,⟨(R Z586 u16 16),Z4475,(R Z7633 u92 92),(R Z586 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5211 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),(R Z6058 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z146,Z3759,(R (R Z6937 u16 16) u80 80),Z146⟩,⟨(R u84 Z968 84),Z4690,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1800,(R Z5458 u86 86),Z1800,Z1800⟩,⟨Z2628,Z6210,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z330 103),Z3998,Z7228,(R u103 Z330 103)⟩,⟨Z1184,Z4848,Z1184,Z1184⟩,⟨(R u103 Z2024 103),Z5601,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2963 62),Z6354,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z488,Z4210,(R (R Z7428 u16 16) u80 80),Z488⟩,⟨Z1369,(R Z5023 u102 102),Z1369,Z1369⟩,⟨(R u44 Z2249 44),(R (R Z5749 u56 56) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3300,(R Z6522 u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z6778 u64 64),(R u65 Z29 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4526,(R Z7666 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1592 93),Z5252,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6102,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3810,Z6998,(R u84 Z179 84)⟩,⟨(R u84 Z1034 84),(R Z4753 u86 86),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1830,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z6250 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z4047,(R (R Z7302 u16 16) u80 80),Z357⟩,⟨(R u84 Z1233 84),(R (R Z4894 u56 56) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5633,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3020 u60 60),(R Z6398 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z507,(R Z4316 u86 86),(R (R Z7445 u16 16) u80 80),Z507⟩,⟨(R Z1411 u92 92),(R Z5092 u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z6560,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z6831 u92 92),(R u65 Z62 65)⟩,⟨Z767,Z4566,Z7742,Z767⟩,⟨(R (R Z1657 u80 80) u92 92),Z5297,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2549 113),Z6136,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R (R Z7078 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1099,(R Z4775 u102 102),Z1099,Z1099⟩,⟨Z1857,Z5531,Z1857,Z1857⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R Z6296 u16 16) u80 80),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z386,Z4094,Z7354,Z386⟩,⟨Z1309,(R Z4954 u86 86),Z1309,Z1309⟩,⟨Z2170,Z5671,Z2170,Z2170⟩,⟨(R u124 Z3080 124),Z6432,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z541,(R (R (R Z4355 u56 56) u86 86) u120 120),(R (R Z7465 u16 16) u80 80),Z541⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5118 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,(R (R Z5970 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3422,(R Z6600 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R Z6882 u64 64),(R u1 Z100 1)⟩,⟨(R Z904 u20 20),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1752,(R (R Z5434 u86 86) u102 102),Z1752,Z1752⟩,⟨(R u49 Z2586 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R (R Z7188 u16 16) u80 80),(R Z294 u86 86)⟩,⟨Z1152,Z4819,Z1152,Z1152⟩,⟨Z1940,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1940,Z1940⟩,⟨(R Z2835 u120 120),(R (R Z6328 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4148,(R (R Z7409 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1343,Z4981,Z1343,Z1343⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨(R (R Z3232 u61 61) u64 64),Z6476,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z560,Z4430,Z7509,Z560⟩,⟨(R u93 Z1499 93),Z5147,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6012,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3467,Z6668,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3538,(R Z6730 u64 64),(R u1 Z16 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4487,(R Z7641 u92 92),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1564 29),(R Z5221 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2504 49),Z6068,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3764,(R (R Z6943 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z979,(R (R Z4694 u56 56) u120 120),Z979,Z979⟩,⟨Z1818,(R (R Z5464 u86 86) u102 102),Z1818,Z1818⟩,⟨(R (R Z2652 u20 20) u60 60),Z6222,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z4006,Z7251,(R u103 Z336 103)⟩,⟨Z1196,(R (R Z4855 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u103 Z2028 103),(R Z5608 u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2975 124),Z6364,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,(R Z4219 u102 102),(R (R Z7432 u16 16) u80 80),Z495⟩,⟨Z1380,Z5041,Z1380,Z1380⟩,⟨(R u44 Z2257 44),(R Z5760 u102 102),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3318,(R (R Z6530 u64 64) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,(R (R Z6784 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z715,Z4532,(R Z7688 u92 92),Z715⟩,⟨Z1606,(R Z5259 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3818,(R Z7035 u64 64),(R u84 Z184 84)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4758,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1834,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1834,Z1834⟩,⟨Z2731,Z6260,Z2731,Z2731⟩⟩,⟨⟨Z365,Z4065,(R Z7319 u64 64),Z365⟩,⟨Z1254,Z4907,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),(R Z6406 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z511,(R Z4326 u86 86),(R (R Z7450 u16 16) u80 80),Z511⟩,⟨Z1419,(R (R (R Z5098 u56 56) u86 86) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z6568 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z6842,(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R (R Z4576 u56 56) u120 120),(R Z7747 u64 64),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5303 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z255,Z3854,(R Z7094 u64 64),Z255⟩,⟨Z1107,(R Z4800 u86 86),Z1107,Z1107⟩,⟨(R Z1866 u108 108),Z5536,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,(R (R Z6304 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z395,(R (R Z4105 u56 56) u120 120),Z7371,Z395⟩,⟨Z1316,(R Z4960 u86 86),Z1316,Z1316⟩,⟨Z2180,(R (R (R Z5676 u56 56) u102 102) u120 120),Z2180,Z2180⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6444,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z545,Z4374,(R (R Z7475 u16 16) u80 80),Z545⟩,⟨(R u93 Z1487 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z5980,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3433,Z6612,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R (R Z6902 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z908,Z4651,Z908,Z908⟩,⟨(R Z1759 u102 102),(R Z5442 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2590 49),Z6180,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3883,(R (R Z7192 u16 16) u80 80),(R (R Z298 u86 86) u102 102)⟩,⟨Z1160,Z4825,Z1160,Z1160⟩,⟨(R Z1949 u46 46),(R (R Z5568 u56 56) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u49 Z2908 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z455,(R Z4156 u102 102),(R (R Z7413 u16 16) u80 80),Z455⟩,⟨Z1353,Z4995,Z1353,Z1353⟩,⟨Z2232,(R Z5718 u102 102),Z2232,Z2232⟩,⟨(R Z3237 u61 61),Z6486,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z564,Z4442,(R Z7538 u64 64),Z564⟩,⟨(R u29 Z1503 29),(R Z5158 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z6024,Z2469,Z2469⟩,⟨Z3493,(R Z6685 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z6759,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4499 u56 56) u120 120),Z7646,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z5230,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6082,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3771,(R Z6958 u64 64),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),(R (R Z4719 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1822,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1822,Z1822⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6234 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z343,(R Z4016 u102 102),(R (R Z7293 u16 16) u80 80),Z343⟩,⟨Z1200,(R (R Z4864 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2043,(R (R Z5613 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u124 Z2988 124),Z6382,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z499,Z4230,(R (R (R Z7436 u16 16) u80 80) u92 92),Z499⟩,⟨Z1400,(R (R Z5053 u56 56) u120 120),Z1400,Z1400⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5779 u56 56) u120 120),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3323,Z6540,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z6791 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),(R (R Z4539 u56 56) u120 120),(R Z7695 u92 92),(R Z721 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5273 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3824,(R (R Z7069 u16 16) u80 80),Z189⟩,⟨(R u29 Z1044 29),(R (R Z4764 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),(R (R Z5517 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2744,Z6272,Z2744,Z2744⟩⟩,⟨⟨(R Z374 u16 16),Z4078,Z7333,(R Z374 u16 16)⟩,⟨Z1278,(R (R Z4917 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z5656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3033 124),Z6414,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z519,(R (R Z4334 u86 86) u102 102),(R (R Z7455 u16 16) u80 80),Z519⟩,⟨(R (R Z1439 u20 20) u60 60),Z5104,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,Z6580,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z6850,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4594 u102 102),(R Z7775 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5419 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z3866,(R Z7136 u64 64),Z263⟩,⟨Z1116,(R (R Z4804 u86 86) u102 102),Z1116,Z1116⟩,⟨(R Z1894 u39 39),Z5544,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6310 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z402,Z4119,(R (R Z7398 u16 16) u80 80),Z402⟩,⟨Z1322,Z4968,Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z5692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6456,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,(R Z4388 u102 102),(R (R Z7480 u16 16) u80 80),Z550⟩,⟨(R u93 Z1491 93),Z5133,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5992,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3455,Z6624,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R Z6921 u92 92),(R u65 Z118 65)⟩,⟨Z929,(R (R Z4660 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1763 u102 102),(R Z5447 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2604 113),Z6188,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z305,Z3974,(R (R Z7197 u16 16) u80 80),Z305⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨(R u103 Z2008 103),(R (R Z5577 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2928 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,(R (R Z4175 u56 56) u120 120),(R (R Z7419 u16 16) u80 80),Z471⟩,⟨(R Z1357 u92 92),(R Z5003 u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2238 u108 108),(R Z5724 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3255,(R Z6498 u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4453 u56 56) u120 120),(R Z7577 u64 64),(R u44 Z569 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5172,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6036,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3500,Z6704,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z6718,(R u1 Z7 1)⟩,⟨(R u44 Z580 44),Z4470,(R Z7604 u64 64),(R u44 Z580 44)⟩,⟨(R u93 Z1529 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),Z6050,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3741,(R (R Z6934 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z959 u20 20),(R (R Z4678 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R Z5454 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6200,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3992 u86 86),Z7224,(R Z323 u39 39)⟩,⟨Z1180,Z4842,Z1180,Z1180⟩,⟨(R u103 Z2016 103),Z5593,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2952 62),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z480,Z4202,(R (R Z7424 u16 16) u80 80),Z480⟩,⟨Z1363,Z5014,Z1363,Z1363⟩,⟨(R u44 Z2244 44),Z5742,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3263,(R Z6516 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z6770,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4515,Z7661,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z6094,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3797,(R Z6982 u92 92),Z176⟩,⟨(R u84 Z1027 84),Z4741,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u44 Z1827 44),(R Z5488 u86 86),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2682 49),Z6244,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,(R (R Z4035 u56 56) u120 120),(R (R Z7298 u16 16) u80 80),Z353⟩,⟨Z1215,(R (R Z4885 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u103 Z2063 103),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3012,Z6392,Z3012,Z3012⟩⟩,⟨⟨Z504,Z4250,(R (R (R Z7442 u16 16) u80 80) u92 92),Z504⟩,⟨(R Z1408 u92 92),(R Z5089 u86 86),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z5806 u102 102),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3337,Z6554,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z6813,(R u1 Z43 1)⟩,⟨(R Z747 u16 16),(R Z4556 u102 102),Z7736,(R Z747 u16 16)⟩,⟨(R Z1654 u92 92),(R Z5284 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R (R Z7074 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1091 u86 86),Z4772,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1851,Z5526,Z1851,Z1851⟩,⟨(R Z2757 u56 56),(R Z6290 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z382,(R Z4086 u102 102),(R Z7343 u92 92),Z382⟩,⟨(R u93 Z1293 93),(R (R Z4933 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2152 44),(R Z5663 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3044,Z6428,Z3044,Z3044⟩⟩,⟨⟨Z534,(R Z4350 u86 86),(R (R Z7462 u16 16) u80 80),Z534⟩,⟨(R u29 Z1474 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,Z6590,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R Z6862 u64 64),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4600 u102 102),Z7834,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5430 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R Z6165 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3876,(R (R Z7173 u16 16) u80 80),Z270⟩,⟨Z1121,Z4814,Z1121,Z1121⟩,⟨Z1934,(R Z5552 u102 102),Z1934,Z1934⟩,⟨Z2831,(R (R Z6318 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),Z4138,(R (R Z7406 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1332,(R (R Z4975 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u44 Z2197 44),(R (R Z5704 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6470,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,Z4422,(R (R Z7486 u16 16) u80 80),Z557⟩,⟨(R u93 Z1496 93),Z5142,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6006,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,Z6662,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,Z6723,(R u1 Z12 1)⟩,⟨Z593,Z4476,(R Z7634 u92 92),Z593⟩,⟨(R u29 Z1555 29),(R (R Z5213 u86 86) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z6060 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z148,Z3761,(R (R Z6938 u16 16) u80 80),Z148⟩,⟨(R u84 Z970 84),Z4691,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1808 103),(R Z5459 u86 86),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6216,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z331,Z3999,Z7229,Z331⟩,⟨Z1190,(R Z4850 u102 102),Z1190,Z1190⟩,⟨(R u103 Z2025 103),Z5602,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2964 62),(R Z6358 u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z489,Z4211,(R (R Z7429 u16 16) u80 80),Z489⟩,⟨Z1370,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2251 44),(R Z5754 u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3309 124),(R Z6524 u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R (R Z6781 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4527,(R Z7681 u64 64),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5253,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6104,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3811,Z7011,(R u84 Z181 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4755,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1831,(R Z5498 u86 86),Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R Z6252 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z4050,(R (R Z7304 u16 16) u80 80),Z359⟩,⟨Z1235,Z4897,Z1235,Z1235⟩,⟨Z2083,(R (R Z5634 u56 56) u120 120),Z2083,Z2083⟩,⟨(R Z3023 u60 60),(R Z6400 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z508,(R Z4318 u86 86),(R (R Z7447 u16 16) u80 80),Z508⟩,⟨Z1412,(R (R Z5093 u86 86) u102 102),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z6562,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z6834 u92 92),(R u65 Z63 65)⟩,⟨Z768,Z4568,Z7743,Z768⟩,⟨(R (R Z1658 u80 80) u92 92),Z5298,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z6138,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3850,(R (R Z7079 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1101,(R (R Z4780 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1860,Z5532,Z1860,Z1860⟩,⟨(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R Z6298 u16 16) u80 80),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z389,Z4095,Z7356,Z389⟩,⟨Z1310,(R Z4955 u86 86),Z1310,Z1310⟩,⟨Z2171,(R Z5673 u102 102),Z2171,Z2171⟩,⟨(R u124 Z3083 124),Z6434,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z542,(R (R (R Z4356 u56 56) u86 86) u120 120),(R (R Z7466 u16 16) u80 80),Z542⟩,⟨(R u93 Z1484 93),Z5120,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3424,Z6606,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R (R Z6886 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z905 u20 20),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1753,(R Z5436 u86 86),Z1753,Z1753⟩,⟨(R u49 Z2587 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3880,(R (R Z7189 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1154,Z4820,Z1154,Z1154⟩,⟨Z1943,(R Z5558 u102 102),Z1943,Z1943⟩,⟨Z2893,(R (R Z6329 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4151,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1350,Z4984,Z1350,Z1350⟩,⟨Z2215,Z5712,Z2215,Z2215⟩,⟨(R (R Z3233 u61 61) u64 64),Z6478,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z561,Z4431,(R Z7511 u64 64),Z561⟩,⟨Z1500,(R Z5148 u102 102),Z1500,Z1500⟩,⟨Z2435,Z6014,Z2435,Z2435⟩,⟨Z3488,Z6674,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R (R Z6733 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z4490,(R (R Z7642 u64 64) u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1565 29),Z5223,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6070,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z163,Z3765,(R (R Z6944 u16 16) u80 80),Z163⟩,⟨Z980,(R (R Z4695 u56 56) u120 120),Z980,Z980⟩,⟨Z1819,(R Z5466 u86 86),Z1819,Z1819⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6224,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z340,Z4007,Z7266,Z340⟩,⟨Z1197,Z4858,Z1197,Z1197⟩,⟨(R u103 Z2029 103),Z5610,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2976 124),Z6366,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,(R Z4220 u102 102),(R (R (R Z7433 u16 16) u64 64) u80 80),Z496⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨(R u44 Z2260 44),(R (R Z5770 u56 56) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3319,Z6534,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z6785 u16 16) u80 80),Z35⟩,⟨(R Z718 u80 80),Z4534,(R Z7689 u92 92),(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z5264 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2522,(R (R Z6112 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3820,(R (R Z7053 u16 16) u80 80),Z185⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4759 u102 102),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u44 Z1835 44),Z5510,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,Z6262,Z2734,Z2734⟩⟩,⟨⟨Z366,Z4070,Z7320,Z366⟩,⟨(R u29 Z1255 29),Z4908,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3030 124),(R Z6408 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z512,(R Z4327 u86 86),(R (R Z7451 u16 16) u80 80),Z512⟩,⟨Z1425,(R Z5101 u86 86),Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z6570,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z6843,(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z4586,(R Z7767 u64 64),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5306,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6150,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z3855,Z7099,Z256⟩,⟨Z1108,(R Z4801 u86 86),Z1108,Z1108⟩,⟨(R Z1868 u108 108),Z5537,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2802,(R (R (R Z6305 u16 16) u80 80) u92 92),Z2802,Z2802⟩⟩,⟨⟨Z398,(R (R Z4106 u56 56) u120 120),(R Z7376 u64 64),Z398⟩,⟨Z1317,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1317,Z1317⟩,⟨Z2182,(R Z5679 u102 102),Z2182,Z2182⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6449 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z546,Z4378,(R (R Z7476 u16 16) u80 80),Z546⟩,⟨(R u93 Z1488 93),(R Z5129 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z5982,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z6614,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,Z6912,(R u65 Z115 65)⟩,⟨(R u84 Z923 84),(R (R Z4657 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1760 u102 102),(R Z5443 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2591 49),Z6182,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3884,(R (R Z7193 u16 16) u80 80),(R (R Z299 u86 86) u102 102)⟩,⟨Z1161,Z4828,Z1161,Z1161⟩,⟨(R Z1950 u46 46),Z5571,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2916 u61 61),(R (R Z6336 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z459,Z4162,(R (R Z7414 u16 16) u80 80),Z459⟩,⟨(R Z1354 u92 92),Z4996,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,(R Z5719 u102 102),Z2235,Z2235⟩,⟨Z3242,Z6488,Z3242,Z3242⟩⟩,⟨⟨Z565,Z4443,Z7552,Z565⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5159 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2475,(R Z6028 u64 64),Z2475,Z2475⟩,⟨Z3495,Z6690,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z6763 u64 64),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4500 u56 56) u120 120),Z7647,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z6084,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3773,(R Z6970 u64 64),(R Z167 u20 20)⟩,⟨(R u84 Z1019 84),(R (R Z4720 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1823 44),(R (R Z5474 u86 86) u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2668 124),(R (R Z6236 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4021,(R (R Z7294 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1201,(R Z4871 u102 102),Z1201,Z1201⟩,⟨Z2045,Z5616,Z2045,Z2045⟩,⟨Z2992,Z6384,Z2992,Z2992⟩⟩,⟨⟨Z500,Z4231,(R (R (R Z7438 u16 16) u80 80) u92 92),Z500⟩,⟨Z1402,(R Z5058 u86 86),Z1402,Z1402⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5785 u56 56) u120 120),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3324,Z6546,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z722,Z4550,(R (R Z7696 u64 64) u92 92),Z722⟩,⟨(R (R Z1631 u16 16) u64 64),Z5276,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6120,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3825,(R (R Z7070 u16 16) u80 80),Z194⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨(R u62 Z2751 62),Z6276,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4079,Z7334,(R Z377 u16 16)⟩,⟨(R u93 Z1281 93),Z4923,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5657,Z2133,Z2133⟩,⟨(R u124 Z3034 124),Z6416,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z522,(R (R Z4335 u86 86) u102 102),(R (R Z7456 u16 16) u80 80),Z522⟩,⟨(R u29 Z1468 29),(R Z5106 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z5954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,Z6582,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z6851,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4595 u102 102),(R Z7795 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5422 u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6158,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z265,Z3868,Z7149,Z265⟩,⟨Z1117,(R Z4806 u86 86),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5545,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z403 u80 80),Z4120,(R (R Z7399 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1323,Z4969,Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z5693,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6458,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,Z4398,(R (R Z7481 u16 16) u80 80),Z551⟩,⟨(R u93 Z1492 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z5994,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3456,Z6654,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z6927,(R u65 Z125 65)⟩,⟨(R Z934 u86 86),Z4670,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1765,(R Z5448 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z6190 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3978,(R (R Z7199 u16 16) u80 80),Z308⟩,⟨Z1169,(R (R Z4834 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u103 Z2009 103),Z5580,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2933 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,(R (R Z4176 u56 56) u120 120),(R (R Z7420 u16 16) u80 80),Z472⟩,⟨Z1358,Z5005,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z5732,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3258,(R Z6500 u92 92),Z3258,Z3258⟩⟩,⟨⟨Z573,(R (R Z4454 u56 56) u120 120),(R Z7578 u92 92),Z573⟩,⟨(R u29 Z1508 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2485 u80 80),Z6038,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3501,(R Z6706 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,(R Z6720 u92 92),(R u1 Z8 1)⟩,⟨(R u44 Z581 44),Z4471,(R Z7611 u64 64),(R u44 Z581 44)⟩,⟨(R u93 Z1532 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z6052,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3756,(R (R (R Z6935 u16 16) u80 80) u92 92),(R u65 Z130 65)⟩,⟨(R Z960 u20 20),(R (R Z4679 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5455 u86 86) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z6202,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z3994,Z7225,Z328⟩,⟨Z1181,Z4844,Z1181,Z1181⟩,⟨(R u103 Z2021 103),(R (R Z5594 u56 56) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2953 62),Z6350,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z483,Z4203,(R (R Z7425 u16 16) u80 80),Z483⟩,⟨Z1364,(R (R Z5017 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u44 Z2246 44),(R (R Z5743 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3296 124),(R Z6518 u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z6771,(R u65 Z27 65)⟩,⟨Z671,(R Z4518 u102 102),Z7662,Z671⟩,⟨(R u93 Z1590 93),Z5246,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6096,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3799,(R Z6984 u92 92),(R u84 Z177 84)⟩,⟨(R u84 Z1028 84),(R (R Z4747 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1828,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2688 49),Z6246,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,(R (R Z4036 u56 56) u120 120),(R (R Z7299 u16 16) u80 80),Z354⟩,⟨(R (R Z1224 u20 20) u56 56),Z4888,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2065 103),(R Z5624 u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3016,Z6394,Z3016,Z3016⟩⟩,⟨⟨Z505,Z4251,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z505⟩,⟨(R Z1409 u92 92),(R Z5090 u86 86),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z6556,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z6817 u64 64),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),Z4563,Z7739,(R Z748 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5292,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R (R Z7076 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1096,Z4773,Z1096,Z1096⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6293 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z383,(R Z4087 u102 102),(R Z7345 u92 92),Z383⟩,⟨Z1304,Z4936,Z1304,Z1304⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨Z3051,Z6429,Z3051,Z3051⟩⟩,⟨⟨Z536,(R (R (R Z4353 u56 56) u86 86) u120 120),(R (R Z7463 u16 16) u80 80),Z536⟩,⟨(R u29 Z1475 29),Z5114,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z5968,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,Z6869,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z5432 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6170,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z3877,Z7176,Z275⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨Z1936,(R Z5553 u102 102),Z1936,Z1936⟩,⟨(R u103 Z2832 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,(R (R Z7407 u16 16) u80 80),(R u1 Z420 1)⟩,⟨Z1333,Z4978,Z1333,Z1333⟩,⟨(R u44 Z2198 44),(R Z5708 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6472,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z558,Z4426,(R (R (R Z7487 u16 16) u64 64) u80 80),Z558⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6008,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3464,Z6664,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,Z6726,(R u1 Z14 1)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z4479 u102 102),(R Z7635 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1556 29),(R Z5216 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2500 49),Z6062,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z150,Z3762,(R (R Z6940 u16 16) u80 80),Z150⟩,⟨(R u84 Z971 84),Z4692,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1809 103),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6218,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z334,Z4002,(R Z7237 u64 64),Z334⟩,⟨Z1193,Z4852,Z1193,Z1193⟩,⟨(R u103 Z2026 103),Z5603,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2965 62),(R Z6360 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,Z4212,(R (R Z7430 u16 16) u80 80),Z491⟩,⟨Z1375,(R Z5028 u102 102),Z1375,Z1375⟩,⟨(R u44 Z2253 44),(R Z5756 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6526 u92 92),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R (R (R Z6782 u16 16) u80 80) u92 92),(R u65 Z31 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4528,(R Z7686 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6106,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3813,(R Z7015 u64 64),Z182⟩,⟨(R (R u84 Z1037 84) u92 92),Z4756,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u44 Z1832 44),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),Z6254,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4055,(R (R Z7305 u16 16) u80 80),Z360⟩,⟨(R u84 Z1244 84),(R (R Z4900 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2084 45),(R (R Z5639 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3026 124),Z6402,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z509,(R Z4319 u86 86),(R (R Z7448 u16 16) u80 80),Z509⟩,⟨Z1414,(R Z5095 u86 86),Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,Z6564,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z6838 u64 64) u92 92),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R (R Z4574 u56 56) u120 120),Z7745,(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5299 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6140,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3852,(R (R Z7080 u16 16) u80 80),Z244⟩,⟨Z1102,Z4783,Z1102,Z1102⟩,⟨Z1863,(R Z5533 u102 102),Z1863,Z1863⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R Z6300 u16 16) u80 80),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z391,Z4099,(R Z7361 u64 64),Z391⟩,⟨Z1311,(R (R Z4957 u86 86) u102 102),Z1311,Z1311⟩,⟨Z2172,(R Z5674 u102 102),Z2172,Z2172⟩,⟨(R u124 Z3089 124),Z6436,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z543,Z4369,(R (R (R Z7467 u16 16) u64 64) u80 80),Z543⟩,⟨(R u93 Z1485 93),Z5121,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z5974,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,Z6608,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R Z6900 u64 64),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),(R Z4619 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,(R Z5438 u86 86),Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3881,(R (R Z7190 u16 16) u80 80),(R (R Z296 u86 86) u102 102)⟩,⟨Z1155,Z4821,Z1155,Z1155⟩,⟨(R Z1946 u46 46),Z5566,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,(R (R Z7411 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1351,(R (R Z4987 u56 56) u120 120),Z1351,Z1351⟩,⟨Z2229,(R (R Z5713 u56 56) u120 120),Z2229,Z2229⟩,⟨(R (R Z3234 u61 61) u64 64),Z6482,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z562,(R Z4434 u102 102),Z7522,Z562⟩,⟨(R u29 Z1501 29),Z5151,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2440 44),Z6016,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3489,Z6676,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z6748,(R u65 Z19 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4491,Z7643,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1566 29),(R Z5226 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6078,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3767,(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨Z988,(R (R Z4696 u56 56) u120 120),Z988,Z988⟩,⟨(R u44 Z1820 44),(R Z5467 u86 86),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6228,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4013 u102 102),(R Z7271 u64 64),(R u103 Z341 103)⟩,⟨Z1198,(R Z4859 u102 102),Z1198,Z1198⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨(R u124 Z2986 124),Z6368,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z497,Z4226,(R (R (R Z7434 u16 16) u80 80) u92 92),Z497⟩,⟨Z1382,(R (R Z5043 u56 56) u120 120),Z1382,Z1382⟩,⟨(R (R u44 Z2265 44) u60 60),Z5773,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3320,Z6536,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z6787 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R (R Z4537 u56 56) u120 120),(R Z7691 u92 92),(R Z719 u80 80)⟩,⟨(R Z1628 u64 64),Z5267,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2523 49),Z6114,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3821,(R Z7067 u64 64),(R u84 Z186 84)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4761,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u44 Z1836 44),(R Z5512 u102 102),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2742 62),Z6264,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z369,Z4074,Z7323,Z369⟩,⟨(R u29 Z1261 29),Z4910,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z5653,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3031 124),Z6410,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z513,(R Z4330 u86 86),(R (R (R Z7452 u16 16) u64 64) u80 80),Z513⟩,⟨(R (R Z1437 u20 20) u60 60),Z5102,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z6572,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z6847 u64 64),(R u65 Z68 65)⟩,⟨Z776,Z4587,Z7770,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5309 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6152,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z3857,Z7113,Z261⟩,⟨Z1111,(R Z4802 u86 86),Z1111,Z1111⟩,⟨(R Z1869 u108 108),(R (R Z5538 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2805,(R (R (R Z6308 u16 16) u80 80) u92 92),Z2805,Z2805⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4107 u56 56) u120 120),Z7383,(R Z400 u80 80)⟩,⟨Z1318,(R Z4965 u86 86),Z1318,Z1318⟩,⟨(R Z2183 u108 108),Z5687,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6452 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z547,Z4382,(R (R Z7477 u16 16) u80 80),Z547⟩,⟨(R u93 Z1489 93),Z5131,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z5988 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,Z6618,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R Z6916 u64 64),(R u65 Z116 65)⟩,⟨(R u84 Z924 84),(R (R Z4658 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1761 u102 102),(R Z5444 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2602 113),Z6184,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3885,(R (R Z7194 u16 16) u80 80),Z300⟩,⟨Z1164,(R Z4829 u102 102),Z1164,Z1164⟩,⟨(R u103 Z2004 103),(R (R Z5573 u56 56) u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2921 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,(R (R Z4173 u56 56) u120 120),(R (R Z7415 u16 16) u80 80),Z460⟩,⟨(R Z1355 u92 92),Z4997,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2236 u108 108),(R Z5720 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3244,(R Z6494 u92 92),Z3244,Z3244⟩⟩,⟨⟨Z567,Z4447,(R Z7567 u92 92),Z567⟩,⟨(R u29 Z1505 29),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u108 108),Z6030,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3496,Z6692,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R (R Z6764 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4511,(R Z7651 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5234,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6086,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3793,Z6974,Z172⟩,⟨(R u84 Z1021 84),Z4733,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,(R (R Z5475 u86 86) u102 102),Z1824,Z1824⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6238,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4023,(R (R Z7295 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1203,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1203,Z1203⟩,⟨Z2048,(R Z5618 u102 102),Z2048,Z2048⟩,⟨(R Z2997 u126 126),Z6386,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,(R (R Z4238 u56 56) u120 120),(R (R (R Z7439 u16 16) u80 80) u92 92),Z501⟩,⟨Z1403,(R Z5064 u102 102),Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,Z6548,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z6801,(R u1 Z40 1)⟩,⟨Z724,Z4551,(R Z7706 u92 92),Z724⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5278 u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6122,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R (R Z7071 u16 16) u80 80) u92 92),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R Z4769 u86 86),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5522,Z1847,Z1847⟩,⟨(R u62 Z2752 62),Z6280,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4080,Z7338,(R Z378 u16 16)⟩,⟨(R u93 Z1286 93),Z4924,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨(R u124 Z3035 124),Z6418,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z524,(R (R Z4336 u86 86) u102 102),(R (R Z7458 u16 16) u80 80),Z524⟩,⟨(R u29 Z1469 29),Z5108,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z5956,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,Z6584,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z6855 u64 64),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4596 u102 102),Z7803,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5424 u86 86),Z1712,Z1712⟩,⟨Z2574,Z6160,Z2574,Z2574⟩⟩,⟨⟨Z266,Z3873,Z7150,Z266⟩,⟨Z1118,(R Z4808 u86 86),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5546,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,(R (R Z6313 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R Z404 u80 80),(R Z4130 u86 86),(R (R (R Z7400 u16 16) u80 80) u92 92),(R Z404 u80 80)⟩,⟨Z1327,(R Z4970 u102 102),Z1327,Z1327⟩,⟨Z2187,(R (R Z5694 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6460,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,(R (R Z4406 u56 56) u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),Z554⟩,⟨(R u93 Z1493 93),Z5138,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z5996,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,Z6656,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z6931 u64 64),(R u65 Z126 65)⟩,⟨Z936,Z4671,Z936,Z936⟩,⟨(R Z1786 u39 39),(R Z5449 u86 86),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6192 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3983,(R (R Z7200 u16 16) u80 80),Z314⟩,⟨Z1170,Z4837,Z1170,Z1170⟩,⟨(R u103 Z2010 103),(R (R Z5583 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2934 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,Z4187,(R (R Z7421 u16 16) u80 80),Z475⟩,⟨(R Z1359 u92 92),Z5006,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z5734 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3259,(R Z6502 u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4455 u56 56) u120 120),Z7588,(R u44 Z574 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5177,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6042 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3503,Z6713,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39308 ok39308)
