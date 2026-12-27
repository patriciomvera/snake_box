import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335440) (lf 9003074039953478221846) (lf 57349)) (node (lf 15772000427) (lf 810734799580200990) (lf 15772000427) (lf 15772000427)) (node (lf 7584096335) (lf 8855401031261475225664) (lf 7584096335) (lf 7584096335)) (node (lf 140203773485231) (lf 1130534361642156102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321394720907) (lf 900805697045331996) (lf 7969885253729721565240) (lf 86321394720907)) (node (lf 12282388627) (lf 963870381587218472) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 8855446078252865290324) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 9076473698983914684424) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3691241495) (lf 1080969473349779520) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564942040) (lf 1130522263121756172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124345056) (lf 9076842996352382992396) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 253981) (lf 8264961085922410414108) (lf 253981) (lf 253981)) (node (lf 15302557900) (lf 8855446057362144362542) (lf 15302557900) (lf 15302557900)) (node (lf 62129453998121) (lf 1130533258909286422) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227975) (lf 8560117993903508357140) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 1134996726899245086) (lf 7305739405685070168100) (lf 1105927)) (node (lf 103915460010125) (lf 9371810767442782191646) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089988771796639890) (lf 963880277192065096) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584194665) (lf 1099005862830047336) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961448981879698046982) (lf 95667175669800) (lf 8781713129760258621496) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 1008918473160097832) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827019) (lf 139654083887216) (lf 1827019) (lf 1827019)) (node (lf 70926889558109) (lf 8707610875103090622472) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 963857191810515078) (lf 14228258900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 8265096202707324796972) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 738668412469018638) (lf 1925351) (lf 1925351)) (node (lf 3490059) (lf 8560027918612425900046) (lf 3490059) (lf 3490059))) (node (node (lf 1351717) (lf 963856087936253980) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9298077846437966217268) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 1044925283906158628) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 9003056024455457079316) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 9002983975657512042532) (lf 11208351879)) (node (lf 61026049777679) (lf 8855401012569777553438) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 1080976068271784012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908614) (lf 864785696119324716) (lf 9003074066341757288518) (lf 783713206245908614)) (node (lf 31339772698647) (lf 1080981565829988392) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186634747998) (lf 9002902895471056437256) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3825377289) (lf 7895918118056491204636) (lf 3825377289) (lf 3825377289)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 1908965) (lf 1107970730014720014) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 8781623034677966864398) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 9371810780636921724982) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 972868789379727398) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162479) (lf 8781388851895389683734) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1138699) (lf 1080969474624847936) (lf 9076626837863919976486) (lf 1138699)) (node (lf 7583834159) (lf 1080958476085461032) (lf 7583834159) (lf 7583834159)) (node (lf 135804250415255) (lf 139651667968076) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 7969660047360073564168) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 918833289694380084) (lf 9003083092232709718120) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 1130538755527983112) (lf 6376054815) (lf 6376054815)) (node (lf 70927023611969) (lf 9445795890026731372552) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1946329101) (lf 6715389547731715719196) (lf 1946329101) (lf 1946329101)) (node (lf 1056833) (lf 8265060175009817395246) (lf 1056833) (lf 1056833)) (node (lf 7986798631) (lf 1071941933398343700) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 9445408587055846572052) (lf 3391797) (lf 3391797))) (node (node (lf 57728185999399) (lf 6420241643651337650206) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611405) (lf 8265060184905422045248) (lf 15906611405) (lf 15906611405)) (node (lf 8855504637150434525356) (lf 1130531062167699512) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506557) (lf 8560181045397803286550) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 774708756574732316) (lf 9076870023447705403414) (lf 1138823)) (node (lf 1417261) (lf 819741998834958366) (lf 1417261) (lf 1417261)) (node (lf 1513271052682756168) (lf 8855446067257749012544) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1080995317913796782) (lf 1153059506604736582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093899) (lf 1080949682140479516) (lf 9002902921859335503928) (lf 112710479093899)) (node (lf 1482805) (lf 954868679756480552) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 123159664394326) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050110474928310) (lf 7305649318299359805448) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30238650327059) (lf 1008916277358231624) (lf 30238650327059) (lf 30238650327059)) (node (lf 12886417590) (lf 8855337969871575646252) (lf 12886417590) (lf 12886417590)) (node (lf 140752589668568) (lf 1130533258238197772) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162371) (lf 6051198666989325418510) (lf 3162371) (lf 3162371))) (node (node (lf 794655) (lf 7527136358968959959068) (lf 794655) (lf 794655)) (node (lf 98531217785703672605851654) (lf 131953073193006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 1130537656955863062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 7969885233938512265236) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764803079) (lf 112161125400616) (lf 8781478931584518651940) (lf 4764803079)) (node (lf 846771849111306380) (lf 7822338308443889827870) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308438262711230546) (lf 116561655005256) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 925801) (lf 1153049058358591592) (lf 925801) (lf 925801))) (node (node (lf 9961593105864873598982) (lf 109960827043880) (lf 9076897063737167347768) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 1144026463994478632) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 85221278965768) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672121417788) (lf 9445480638052814864392) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026205551422750854) (lf 16107307120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 828747553117241358) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 9076536752677232869390) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 1144000075715428380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 116560312827956) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 1071946881670430756) (lf 16040943819) (lf 16040943819)) (node (lf 3162467) (lf 9076861015148939018260) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 131403384971407) (lf 9298239963929923944478) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 8265096220299510841420) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 954857688666898476) (lf 8707908156658962727000) (lf 79724123619464)) (node (lf 65424633159703) (lf 1135030259721961512) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 8707836055084459556872) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 729097) (lf 9297870667660967264284) (lf 729097) (lf 729097)) (node (lf 16980091053) (lf 864786791201767470) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 738675560972320788) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 8781695092272004923406) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981531652258) (lf 9372080982320913285148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906121) (lf 7896125297933001785398) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 1062940781927301158) (lf 130307900154029) (lf 130307900154029)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 131948912164899) (lf 9076689888258703278118) (lf 11476770955)) (node (lf 7583834153) (lf 900815587817930792) (lf 7583834153) (lf 7583834153)) (node (lf 8191327264458147414166) (lf 1080981565829988430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 9002677715489687502856) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704491029) (lf 12080775220) (lf 9076870070726705397868) (lf 5704491029)) (node (lf 1107986675685277846) (lf 7084360466799689891884) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431)) (node (lf 70926084087873) (lf 9445840926023005159432) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 846763051944411276) (lf 8855211860285916020764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906360) (lf 963865983540903982) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257863) (lf 1130538756333289492) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 7969732111551181389844) (lf 3424567) (lf 3424567))) (node (node (lf 7046766629) (lf 774706002561171486) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 9371864829330008408128) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1130534360702631992) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 8560262110191096102934) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 7305658340891777351716) (lf 1335435)) (node (lf 7315234853) (lf 7379562407478526738462) (lf 7315234853) (lf 7315234853)) (node (lf 5839167571) (lf 131954281152576) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1130533263338471512) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 819742003264143390) (lf 8707836081472738623544) (lf 112711552868493)) (node (lf 64325255864341) (lf 1135012667535654952) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866671304) (lf 139652339056726) (lf 123159866671304) (lf 123159866671304)) (node (lf 1040507) (lf 8781388844198808289288) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 954875280852942924) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 7896125292435443646508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876647) (lf 1130537656284774412) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 7305586271203111387150) (lf 3449251) (lf 3449251))) (node (node (lf 6510092317) (lf 8855301932278463594524) (lf 6510092317) (lf 6510092317)) (node (lf 118210990497927) (lf 100067638165556) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 747687708499165220) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342673) (lf 9445624759837960749076) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617434119) (lf 1335336) (lf 8707755005684329529380) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 9298077834343338311710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 9298167929425630068808) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363561) (lf 1130537662727225452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387271) (lf 117657408553000) (lf 8781623065464292442182) (lf 96216999387271)) (node (lf 134702322458773) (lf 639016) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 1130481580922486792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 8707691939896383438856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 466967) (lf 711654505716105244) (lf 466967) (lf 466967)) (node (lf 4094009373) (lf 131952938975276) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 972862741193359374) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 8781397854696597929998) (lf 3408153) (lf 3408153))) (node (node (lf 125355869642914) (lf 116558702215196) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286921) (lf 131953475846196) (lf 5973286921) (lf 5973286921)) (node (lf 1941613) (lf 1107975678689460260) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 9076897043945958047764) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4899282953) (lf 1080959579020197934) (lf 9076861023945032040484) (lf 4899282953)) (node (lf 130853629149326) (lf 783720896249823272) (lf 130853629149326) (lf 130853629149326)) (node (lf 65426780905495) (lf 117661435084876) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798452) (lf 6124958618387998687240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731932296) (lf 1135001673762045996) (lf 9076861052532334362712) (lf 9731932296)) (node (lf 93696104730989123407757334) (lf 1144046255204073512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832738461) (lf 1130531058946473992) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118554334) (lf 8707908112678497615880) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1269787) (lf 864776894657396764) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 8855301942174068244526) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 828747553519894548) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 6789077440436839301140) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 864777994169024542) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 12214452278) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 1130537658029604902) (lf 139104396091597) (lf 139104396091597)) (node (lf 3449251) (lf 7305739397988488773654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624500363) (lf 16107462768) (lf 9445705834526858215462) (lf 13624500363)) (node (lf 1369155863667130408) (lf 1080959575597105192) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 9076798001593970114710) (lf 1080987063388209230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798700558169410289718) (lf 6124994647185017716744) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670547) (lf 1080963975791640630) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 98967589650476) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038111) (lf 1130493675819008012) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002305) (lf 9002749775282748817420) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8117414155484147122316) (lf 7822203199355556839452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295867593) (lf 1135002771931119662) (lf 14295867593) (lf 14295867593)) (node (lf 16040911015) (lf 747682760361295894) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 9076536755975767752724) (lf 3440955) (lf 3440955))) (node (node (lf 3825541129) (lf 9297933719155262193694) (lf 3825541129) (lf 3825541129)) (node (lf 7449731087) (lf 12885540928) (lf 7449731087) (lf 7449731087)) (node (lf 69826438094895) (lf 1153059505665212472) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539327) (lf 9076770944255903072278) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1409359877) (lf 89620801191966) (lf 8781397866791225835556) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 7896071241543333707806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 139650862661696) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 1062977065811017832) (lf 7584211049) (lf 7584211049))) (node (node (lf 918828891648401546) (lf 1008893187614048286) (lf 8707908139066776682552) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 1080973869248479272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 6789149491433807593480) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532423) (lf 117657408553038) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 963864884029276204) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 698140415144149006) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 6125057700878335901710) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 918820091125661724) (lf 1351843) (lf 1351843)) (node (lf 117661167575174) (lf 109963242962996) (lf 117661167575174) (lf 117661167575174)) (node (lf 128108541542600) (lf 891802896575283236) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490135) (lf 9002983966861419020308) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134560903) (lf 864785697394393132) (lf 9445624768634053771300) (lf 10134560903)) (node (lf 4228243495) (lf 10603839518) (lf 4228243495) (lf 4228243495)) (node (lf 14564368533) (lf 139651399532616) (lf 14564368533) (lf 14564368533)) (node (lf 140753663541480) (lf 1130538762238869612) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6420178585566483398790) (lf 138548129792040) (lf 8781695123058330501190) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 1008922871206674472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369941) (lf 1130485978969063432) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 9445561702846107680776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5973155863) (lf 7084261378811794538524) (lf 5973155863) (lf 5973155863)) (node (lf 12953559221) (lf 98967723868206) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 1062934733740933134) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 7969885230639977381902) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 123155772080156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 864791189248278582) (lf 15638012103) (lf 15638012103)) (node (lf 62129722466349) (lf 828753601303609382) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506539) (lf 7305649325995941199894) (lf 3506539) (lf 3506539)))) (node (node (node (lf 109960827576454) (lf 1080962877555081268) (lf 8560118003799113007142) (lf 109960827576454)) (node (lf 4362461229) (lf 918828887084204072) (lf 4362461229) (lf 4362461229)) (node (lf 122610110881991) (lf 9298167931624653324364) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706483601589) (lf 6051198663690790535176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 1080959577745129518) (lf 8781713156148537688168) (lf 12013707411)) (node (lf 101717107859607) (lf 6641611587432091074604) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338127) (lf 1130534357481406472) (lf 6510338127) (lf 6510338127)) (node (lf 70927023841377) (lf 9445777875628221857800) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1302683) (lf 963856087935942684) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 7896107279136445759534) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 1044920335634071572) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 8707538824106122330132) (lf 3178801) (lf 3178801))) (node (node (lf 3825541159) (lf 963857187447570462) (lf 3825541159) (lf 3825541159)) (node (lf 12249124504285601153036) (lf 9371954895824997842998) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307497500845) (lf 891813891691561016) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391869) (lf 8781478923887937257494) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42333143932939) (lf 85771570970652) (lf 9076843010646034153510) (lf 42333143932939)) (node (lf 7717969971) (lf 1008905279020367912) (lf 7717969971) (lf 7717969971)) (node (lf 6510288983) (lf 16912449614) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 8559964864919107715080) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 116558702747794) (lf 918839886764146752) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953542185) (lf 7527136367765052981292) (lf 35737953542185) (lf 35737953542185)) (node (lf 794713) (lf 1130504670935449612) (lf 794713) (lf 794713)) (node (lf 141304224686305) (lf 8707836057283482812428) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 87421510402190) (lf 9371729701549977747484) (lf 87421510402190) (lf 87421510402190)) (node (lf 125358554317000) (lf 116559910174766) (lf 125358554317000) (lf 125358554317000)) (node (lf 9076870068535266164902) (lf 1130512368188047382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 9002758786880050085908) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 6510207053) (lf 8855392024062220468288) (lf 6510207053) (lf 6510207053)) (node (lf 132507192090799) (lf 1130531063107223622) (lf 132507192090799) (lf 132507192090799)) (node (lf 94568939913260) (lf 9003056025554968707094) (lf 94568939913260) (lf 94568939913260)))))) (node (node (node (node (node (lf 90117) (lf 138549405024380) (lf 9076861016248450646038) (lf 90117)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 7583932489) (lf 117660629778496) (lf 7583932489) (lf 7583932489)) (node (lf 140203773452463) (lf 1130537660177088582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95117487743115) (lf 85771571281948) (lf 8560181064089500958776) (lf 95117487743115)) (node (lf 16308953267) (lf 1008906378532012072) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509781) (lf 123159530176596) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365750) (lf 9445408580458776805384) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5838725143) (lf 12886081600) (lf 5838725143) (lf 5838725143)) (node (lf 105565532897460) (lf 900814488709169196) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709958095064) (lf 1044920335097200652) (lf 123709958095064) (lf 123709958095064)) (node (lf 1157564759124345024) (lf 9445777877827245113356) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 4362330141) (lf 100066027552796) (lf 4362330141) (lf 4362330141)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 1071941933532561430) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293511) (lf 8707691946493453205524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 94568939094056) (lf 7969822192339821985828) (lf 1006706695)) (node (lf 130304812884133) (lf 900806792127774750) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 1008916274136858696) (lf 1744981) (lf 1744981)) (node (lf 925805) (lf 1130537662458789992) (lf 925805) (lf 925805))) (node (node (lf 9961593097067773902854) (lf 98965710602280) (lf 9076861034940148318264) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 1080976068271767592) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 9372081028500401651824) (lf 2056415) (lf 2056415)) (node (lf 70926889558077) (lf 8781397851398063046664) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 963870386419851410) (lf 1080981567977685078) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 116559775957036) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 1130493675953225742) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 8707601871202370748430) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 1008892084881047580) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 1080962874132250676) (lf 5973286983) (lf 5973286983)) (node (lf 16040960235) (lf 1130531060825522212) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 9076843000750429503508) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 1080958479508570156) (lf 9076770951952484466724) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 117658348077086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 13690847308) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1153059509691744372) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 900814493138354220) (lf 9076861042636729712710) (lf 783713206178758790)) (node (lf 65424767508519) (lf 14362001448) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305037) (lf 828747552714588168) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634616894) (lf 9076689871766028861448) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5972860937) (lf 8264852999531353325596) (lf 5972860937) (lf 5972860937)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 1130538755930636302) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9002983963562884136974) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 9372026939125384740892) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 8265042165009354391606) (lf 15638143177) (lf 15638143177)) (node (lf 132507057873069) (lf 1130522264866586662) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244399) (lf 9002749780780306956310) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 7969885243834116915238) (lf 1006739467)) (node (lf 4362444841) (lf 11543085096) (lf 4362444841) (lf 4362444841)) (node (lf 122609976533143) (lf 963886874261880910) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513849524) (lf 8559955857719852957704) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1220629) (lf 98965710815284) (lf 9076870068527682142312) (lf 1220629)) (node (lf 135801968320663) (lf 8855220876281263800364) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604047) (lf 1153006725885853704) (lf 8523604047) (lf 8523604047)) (node (lf 70926889525345) (lf 9076870015751124008968) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 33537050976269) (lf 7527046286976412385308) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728441) (lf 8855355985369596788782) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 1130534358286712852) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241161) (lf 6715389548831227346974) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 8855355995265201438784) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368015970476) (lf 1062950677531951160) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539325) (lf 8707754997987748134934) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 810737553593761820) (lf 9076897045045469675542) (lf 1204359)) (node (lf 3020251173) (lf 8855256897381701435422) (lf 3020251173) (lf 3020251173)) (node (lf 1513271053890732108) (lf 123158187999296) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 1144046262788374702) (lf 1044953871208480856) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552835723) (lf 10470162460) (lf 9076689898154307928120) (lf 112711552835723)) (node (lf 64324987412517) (lf 1008911876090232872) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866687700) (lf 131955757547606) (lf 123159866687700) (lf 123159866687700)) (node (lf 9372058511608756486326) (lf 7969732104954111623176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832446984211) (lf 13422952520) (lf 47832446984211) (lf 47832446984211)) (node (lf 12886417588) (lf 109962706092076) (lf 12886417588) (lf 12886417588)) (node (lf 140752589652184) (lf 1071941932861472780) (lf 140752589652184) (lf 140752589652184)) (node (lf 3187075) (lf 9002677718788222386190) (lf 3187075) (lf 3187075))) (node (node (lf 6510092319) (lf 864776895597117468) (lf 6510092319) (lf 6510092319)) (node (lf 98531217821732469624815622) (lf 138550143057966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 1107970730551590934) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178833) (lf 8560181044298291658772) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543626759) (lf 10939383848) (lf 9002839860469435924516) (lf 1543626759)) (node (lf 1062952877763674276) (lf 7896125284738862252062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544200349672429731860) (lf 8265105225299742343240) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1056881) (lf 1153059508886437992) (lf 1056881) (lf 1056881))) (node (node (lf 87420906365067) (lf 112159850332200) (lf 9445831945212029468728) (lf 87420906365067)) (node (lf 134702591025317) (lf 117653516173352) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 698134917183275016) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 7305739390291907379208) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188437) (lf 1135039057157390448) (lf 188437) (lf 188437)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1130504671069667342) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 9445471634152094990350) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 7896161312436369653788) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 117659824472116) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1130534359360454692) (lf 16040943787) (lf 16040943787)) (node (lf 3195235) (lf 9445795896623801139220) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 900815593925050414) (lf 9003056033251550101540) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 9372026940224896368670) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 8855392030659290234956) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 7305541231908302716936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 1008900884195442732) (lf 8781695132953935151192) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 1144037459110920232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353237) (lf 972862740790706184) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 8781623031379431981064) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 729145) (lf 774704900767809564) (lf 729145) (lf 729145)) (node (lf 16980091037) (lf 7822284274044454305838) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 1130493676355878932) (lf 2007269) (lf 2007269)) (node (lf 3162407) (lf 9003056021156922195982) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583015338118) (lf 774706000279437342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296258696) (lf 8855355989767643299894) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091621) (lf 1130533259983028262) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195253) (lf 7969741119849947774998) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13624254603) (lf 14228414548) (lf 8560262118987189125158) (lf 13624254603)) (node (lf 1369129474180087848) (lf 95662746484776) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798002144061571222) (lf 14362001486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 9076464691784659927048) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 864791193677463606) (lf 9076897092324469669996) (lf 5704687637)) (node (lf 1107986675685179542) (lf 7527082324569524437036) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 17114603743) (lf 1130484879725854732) (lf 17114603743) (lf 17114603743)) (node (lf 14167680482238421401696) (lf 6789077436038792790028) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181450428) (lf 1008901980485697582) (lf 17181450428) (lf 17181450428)) (node (lf 15638257831) (lf 1153059503249293332) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 8560027921910960783380) (lf 3506487) (lf 3506487))) (node (node (lf 31338833158153) (lf 8264916051025648255006) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989319) (lf 963875879145553984) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 1098979474550980664) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441023) (lf 8707836062781040951318) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335443) (lf 1080953531236483100) (lf 7969741127546529169444) (lf 1335443)) (node (lf 4094009357) (lf 7527136360068471586846) (lf 4094009357) (lf 4094009357)) (node (lf 5704933395) (lf 9298239982621621616704) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946281) (lf 1071975468972752984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552966797) (lf 864777999537930270) (lf 8781623057767711047736) (lf 112711552966797)) (node (lf 64325524299797) (lf 1144019866924613672) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608356753915930) (lf 131956428636256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 9002749773083725561864) (lf 1007723) (lf 1007723))) (node (node (lf 118208171532435) (lf 1080976070419546188) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 8265060173910305767468) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1107970729880502284) (lf 843843) (lf 843843)) (node (lf 3482023) (lf 7969669057857863204878) (lf 3482023) (lf 3482023))) (node (node (lf 794689) (lf 105563585773596) (lf 794689) (lf 794689)) (node (lf 127007083520135) (lf 7822284277342989189172) (lf 127007083520135) (lf 127007083520135)) (node (lf 1080992019110461640) (lf 1130494776941264932) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375445) (lf 8560262109091584475156) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764917767) (lf 138549404860456) (lf 8781541981979301953572) (lf 4764917767)) (node (lf 1062952877763625100) (lf 963857187447881758) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916693) (lf 9371954905720602493000) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347177) (lf 1108015258624950299) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938927759) (lf 123154966773800) (lf 9076770970644182138950) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 138546787237928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 698139315229851656) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 8781478916191355863048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 729111) (lf 6346391615862070296604) (lf 729111) (lf 729111)) (node (lf 8389107757) (lf 138550008840236) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1130522263255973902) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 7305739393590442262542) (lf 3424537) (lf 3424537))) (node (node (lf 125356406513826) (lf 8265105201110486532124) (lf 125356406513826) (lf 125356406513826)) (node (lf 7047028745) (lf 9298239976024551850036) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478797) (lf 1130538757407031332) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309929) (lf 9445831925420820168724) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205152082650513412) (lf 11678277678) (lf 9076870031144286797860) (lf 9740205152082650513412)) (node (lf 130853629116558) (lf 810742494416699432) (lf 130853629116558) (lf 130853629116558)) (node (lf 103367511432038939215151126) (lf 9298122895628379537484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 6789041405042750504968) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1204243) (lf 864786795630952494) (lf 9076870059731589120088) (lf 1204243)) (node (lf 101717107957927) (lf 16912449576) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 1062934733338279944) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443678942) (lf 8781695088973470040072) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 237595) (lf 918820090991149084) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 105564793733166) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1130504671472320532) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 7305586274501646270484) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174565) (lf 900806791724859422) (lf 31338833174565) (lf 31338833174565)) (node (lf 128656552321162) (lf 8855401025763917086774) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104396091565) (lf 1107976778201088038) (lf 139104396091565) (lf 139104396091565)) (node (lf 3187075) (lf 7969822184643240591382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 8707908129171172032550) (lf 7453250302387237781643)) (node (lf 1369155863667114024) (lf 1144009971319816232) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1777753) (lf 15033172046) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 6789077433839769534472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136283283) (lf 12214992950) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 9297969755648862617644) (lf 3825655861) (lf 3825655861)) (node (lf 17114587295) (lf 747682759690207244) (lf 17114587295) (lf 17114587295)) (node (lf 141304358904033) (lf 9076545758776975998988) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1302559) (lf 7895990175650529263644) (lf 1302559) (lf 1302559)) (node (lf 15369609417) (lf 1144009971320078382) (lf 15369609417) (lf 15369609417)) (node (lf 16577781959) (lf 1130494776001740822) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 6789149498030877360148) (lf 3506491) (lf 3506491))) (node (node (lf 7046897705) (lf 7084333437505344225310) (lf 7046897705) (lf 7046897705)) (node (lf 61028197523471) (lf 1135012667535769664) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 972886381565771846) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244417) (lf 9445705825730765193238) (lf 3244417) (lf 3244417))))) (node (node (node (node (lf 2483101701) (lf 864780749256523806) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 95119232770189) (lf 8855301933377975222302) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 9372081002112122585152) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 1130533264412213352) (lf 7584211049) (lf 7584211049))) (node (node (lf 918828892453707914) (lf 1080950781652107294) (lf 8781695115361749106744) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 13422362664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056413) (lf 139653010145376) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 7305658325498614562824) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 131951059927118) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 1008900880974069804) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1130485979371716622) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 6789140487533087719438) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 8855355975473992138780) (lf 1368227) (lf 1368227)) (node (lf 126457260597382) (lf 8265060178308352278580) (lf 126457260597382) (lf 126457260597382)) (node (lf 131957033582792) (lf 1130512369127571492) (lf 131957033582792) (lf 131957033582792)) (node (lf 3359067) (lf 9445705824631253565460) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208302727) (lf 900814494413422636) (lf 8560262117887677497380) (lf 11208302727)) (node (lf 3154436111) (lf 1144001175227056158) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 9372081006510169096264) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753663525096) (lf 1108016360619688046) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 711647915559436422) (lf 139647641436200) (lf 9003056051943247773766) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 1080980466318344232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369933) (lf 738675560167014408) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 7969885227341442498568) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 172041) (lf 7379409283991684235292) (lf 172041) (lf 172041)) (node (lf 12953559213) (lf 7084369475098456277038) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 1130533258372415502) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8560181040999756775438) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 9298167905236374257692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 8265006136212335362102) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 1130504672680280102) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539307) (lf 7969732112650693017622) (lf 3539307) (lf 3539307)))) (node (node (node (lf 109960827576454) (lf 12080930868) (lf 8707691956389057855526) (lf 109960827576454)) (node (lf 7583686701) (lf 94563234840616) (lf 7583686701) (lf 7583686701)) (node (lf 122610110881943) (lf 131955086458956) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461493) (lf 6124985639985762959368) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 11678122030) (lf 9003074085033454960744) (lf 14161191059)) (node (lf 135802102669479) (lf 6715398563727063498796) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 1098963530357309448) (lf 8523620447) (lf 8523620447)) (node (lf 70927023841345) (lf 8781713103371979554824) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1269907) (lf 1008892084880736284) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 109962840309806) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 1130531059751780372) (lf 7449927751) (lf 7449927751)) (node (lf 3211569) (lf 8781325800401094754324) (lf 3211569) (lf 3211569))) (node (node (lf 2751782921) (lf 1008893184392364062) (lf 2751782921) (lf 2751782921)) (node (lf 15906480331) (lf 131953610063926) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 1130512370469748792) (lf 139104127393965) (lf 139104127393965)) (node (lf 3416479) (lf 9076626829067826954262) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 783712106733486108) (lf 9445777892120896274470) (lf 42334217805837)) (node (lf 12282405043) (lf 12080021544) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 17046683726) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 8707538817509052563464) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 116560313360530) (lf 105562780581952) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362543157) (lf 7822284272944942678060) (lf 4362543157) (lf 4362543157)) (node (lf 1056865) (lf 891797947766325260) (lf 1056865) (lf 1056865)) (node (lf 141304224686273) (lf 8707908114877520871436) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 122056462254230) (lf 7084360458003596869660) (lf 122056462254230) (lf 122056462254230)) (node (lf 14228750536) (lf 8855401021365870575662) (lf 14228750536) (lf 14228750536)) (node (lf 1908841) (lf 1130522263792844822) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 9076545763175022510100) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 9371729702649489375262) (lf 3154485291) (lf 3154485291)) (node (lf 7583948877) (lf 116561118134336) (lf 7583948877) (lf 7583948877)) (node (lf 140203907735783) (lf 1062958374113345606) (lf 140203907735783) (lf 140203907735783)) (node (lf 95668451541038) (lf 9076843001849941131286) (lf 95668451541038) (lf 95668451541038)))))) (node (node (node (node (node (lf 90119) (lf 139648916652158) (lf 9445795897723312766998) (lf 90119)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 7584096333) (lf 9298122889031309770816) (lf 7584096333) (lf 7584096333)) (node (lf 1144046262788374758) (lf 1107994370387132486) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112709673787531) (lf 954848892573876252) (lf 8707755016679445807160) (lf 112709673787531)) (node (lf 16308920467) (lf 12214255656) (lf 16308920467) (lf 16308920467)) (node (lf 119311441764553) (lf 131955623329876) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280234678) (lf 6125057697579801018376) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5838659591) (lf 1135012668878323776) (lf 5838659591) (lf 5838659591)) (node (lf 105565532897460) (lf 7896107278036934131756) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 1130531059214909452) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124213952) (lf 9076861010750892507148) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 6509813789) (lf 9371765730346996776988) (lf 6509813789) (lf 6509813789)) (node (lf 47834058006599) (lf 9298167915131978907694) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040680) (lf 1130534358420930582) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342663) (lf 9002839851673342902292) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 95668450738216) (lf 8560118002699601379364) (lf 1543577607)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158293) (lf 1080973869248528456) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657969257) (lf 1108013062084804712) (lf 8657969257) (lf 8657969257))) (node (node (lf 9961593105863866925062) (lf 100065222246440) (lf 9003083065844430651448) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 13690830888) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 139654889193596) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419772) (lf 9002758780282980319240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 14362476630) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 8265105209906579554348) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 747682759824424974) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 8781388847497343172622) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 1080949679992717340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 12080234548) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 1062939682415673380) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 9445777882225291624468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 9445705833427346587684) (lf 11208417415)) (node (lf 96218744414351) (lf 123155906297886) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 1135019264605536332) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 1153059509825962102) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 918828891647868972) (lf 9445795924111591833670) (lf 79724190736521)) (node (lf 65424767508503) (lf 1080987063388209192) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386013) (lf 1130504670667014152) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186097745982) (lf 9445624753240890982408) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 5973155861) (lf 8855148809891132719132) (lf 5973155861) (lf 5973155861)) (node (lf 16980091061) (lf 7379562416274619760686) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 1153059502846640142) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9076770939857856561166) (lf 3195173) (lf 3195173))) (node (node (lf 127005338427527) (lf 138548935098396) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564270217) (lf 109963377180726) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639757) (lf 1044926383417786406) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309935) (lf 9076536757075279380502) (lf 3309935) (lf 3309935)))) (node (node (node (lf 80396297311661228071944203) (lf 112161125417036) (lf 8560181054193896308774) (lf 80396297311661228071944203)) (node (lf 7583670313) (lf 1135001672419213352) (lf 7583670313) (lf 7583670313)) (node (lf 135804116066455) (lf 1080980466318344270) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 8707529810309797806088) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 954862086713409588) (lf 9445840978799563292776) (lf 46731190509587)) (node (lf 828762948696850582) (lf 95669054717996) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6375989279) (lf 1153059502443986952) (lf 6375989279) (lf 6375989279)) (node (lf 70926889525313) (lf 9445804897225986129928) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 85837127663780156267462668) (lf 7895981168451274506268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953551032) (lf 112161863598126) (lf 12953551032) (lf 12953551032)) (node (lf 16040927463) (lf 1098963531162615828) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 6789140490831622602772) (lf 3359031) (lf 3359031))) (node (node (lf 3825541157) (lf 7084324430306089467934) (lf 3825541157) (lf 3825541157)) (node (lf 15906480269) (lf 112163071557696) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 1130533261190987832) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359103) (lf 9076689879462610255894) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 9445840933719586553878) (lf 1335431)) (node (lf 4094009381) (lf 100066161770526) (lf 4094009381) (lf 4094009381)) (node (lf 1513271053890732104) (lf 9298167925027583557696) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1144046262788341934) (lf 1130531064315183192) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293082253) (lf 86871082598430) (lf 9445624779629170049080) (lf 95118293082253)) (node (lf 31339638464533) (lf 1080969471201902632) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374647496) (lf 9372026971011221946454) (lf 119311374647496) (lf 119311374647496)) (node (lf 2056315) (lf 8560027915313891016712) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 1135017066924834888) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 9371846803936382615596) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1130534357749841932) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 6051207674188580175886) (lf 3195139) (lf 3195139))) (node (node (lf 532509) (lf 7822284264148849655836) (lf 532509) (lf 532509)) (node (lf 98531217821735768159698950) (lf 139649654702126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960214593576) (lf 1130538756467507222) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3244369) (lf 8707754996888236507156) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 123156241842216) (lf 7969885242734605287460) (lf 2617368583)) (node (lf 1062944631225090188) (lf 8855355976573503766558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 117661166649416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96216999387275) (lf 9664315432) (lf 8560262136579375169606) (lf 96216999387275)) (node (lf 134702591025301) (lf 123151745400872) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 1130480481410842632) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 7969822176946659196936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1543675913) (lf 16912613500) (lf 1543675913) (lf 1543675913)) (node (lf 4094074909) (lf 9298167914032467279916) (lf 4094074909) (lf 4094074909)) (node (lf 1089999768121016482) (lf 891797947900542990) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3326223) (lf 7305658328797149446158) (lf 3326223) (lf 3326223))) (node (node (lf 98967590576290) (lf 8265096193911231774748) (lf 98967590576290) (lf 98967590576290)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1098968479434702884) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 9003083046053221351444) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 95668451000366) (lf 9076843009546522525732) (lf 1122313)) (node (lf 96218677297294) (lf 138549069316126) (lf 96218677297294) (lf 96218677297294)) (node (lf 47834326425623) (lf 116561923440716) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 8559919828922833928200) (lf 2007157) (lf 2007157))) (node (node (lf 9731948684) (lf 1080958478233501740) (lf 9076843038133824847960) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 16107044904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 1130522262853320712) (lf 14832803997) (lf 14832803997)) (node (lf 1153061709118619886) (lf 9076770936559321677832) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5973155849) (lf 783712100156768284) (lf 5973155849) (lf 5973155849)) (node (lf 9298023808193998979228) (lf 7896071250339426730030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 9445777878926756741134) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981061849222) (lf 783713199668396062) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 112162400469046) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 1071947981182058534) (lf 132507057823949) (lf 132507057823949)) (node (lf 3252619) (lf 8781397859094644441110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476787339) (lf 15033720928) (lf 8781623047872106397734) (lf 11476787339)) (node (lf 11216124835161132335144) (lf 963865983540641832) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 9076770979996205891734) (lf 1135024762163740750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 65428660084791) (lf 9445399573259522048008) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46732801187861) (lf 918834389206007862) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 8264952087519248678956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321375) (lf 698140415009931276) (lf 15101321375) (lf 15101321375)) (node (lf 141304359002353) (lf 6789140486433576091660) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 990895282651873428) (lf 6641611578635998052380) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17181450424) (lf 1080959575597367342) (lf 17181450424) (lf 17181450424)) (node (lf 16577847527) (lf 738675561106538518) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 8707601874500905631764) (lf 3359035) (lf 3359035))) (node (node (lf 57728185999397) (lf 8855211861385427648542) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449731143) (lf 1008911876090347584) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 1130537659237564472) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473791) (lf 8781623039076013375510) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 8560036937906308562980) (lf 89070240874630)) (node (lf 7315234829) (lf 864777995108745246) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 9372026958916594040896) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 1130534362850115672) (lf 7584211053) (lf 7584211053))) (node (node (lf 774704907479523466) (lf 918821195066474526) (lf 9002983986652628320312) (lf 774704907479523466)) (node (lf 64324987297813) (lf 109956397858856) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 9298240000213807661152) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 9076536749378697986056) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145171) (lf 13691387980) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 8855355984270085161004) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 1130538755796418572) (lf 843811) (lf 843811)) (node (lf 3514795) (lf 9076473702282449567758) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 9371810766343270563868) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 8265006135112823734324) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033582820) (lf 828752501791981604) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424597) (lf 8707836061681529323540) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 783720904101576748) (lf 9002902910864219226148) (lf 4765048839)) (node (lf 1433647) (lf 1008893184392675358) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 131954818023496) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507124990184) (lf 1108015261108060268) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96217938911371) (lf 131951059927080) (lf 9445705852119044259910) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 139646433083432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 1130484879457419272) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 9002839845076273135624) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825393673) (lf 6641539521041959993372) (lf 3825393673) (lf 3825393673)) (node (lf 8389107741) (lf 139649520484396) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 1044920335231418382) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 7969822180245194080270) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 8855401011470265925660) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 138550545711156) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 1153011674963247140) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342697) (lf 6125057705276382412822) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110510650499207) (lf 98966985883700) (lf 7305739406784581795878) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 864785690750451752) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 8855446073854818779212) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576213) (lf 8707502788712033533960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 900815592649981998) (lf 9445804941206451241048) (lf 1543675923)) (node (lf 101717107957911) (lf 17046683688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1130533257969762312) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 9003056017858387312648) (lf 2105473) (lf 2105473))) (node (node (lf 253979) (lf 85767141785628) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 9371810776238875213870) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 891797948303196180) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 7969669061156398088212) (lf 3457325) (lf 3457325))) (node (node (lf 22542605918217) (lf 918821190502776862) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 117659958689846) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309)) (node (lf 3219847) (lf 8560117995003019984918) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155085) (lf 17046986878) (lf 8781695105466144456742) (lf 1155085)) (node (lf 1466419) (lf 900818886352863272) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 16107044942) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 7305586267904576503816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136348821) (lf 1144014370574942262) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 7379517379178834346028) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 1130494775330652172) (lf 1843297) (lf 1843297)) (node (lf 141304358904001) (lf 8707691942095406694412) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 2080563215) (lf 8855220867485170778140) (lf 2080563215) (lf 2080563215)) (node (lf 15369674953) (lf 8265096203806836424750) (lf 15369674953) (lf 15369674953)) (node (lf 16577781927) (lf 1130504671606538262) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 7969741118750436147220) (lf 3522875) (lf 3522875))) (node (node (lf 7046766601) (lf 783713201815928862) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644899552838074382) (lf 1144019866924728384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332299202606) (lf 1130522267014070342) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 89620667826204) (lf 8707908120375079010326) (lf 89620667826204) (lf 89620667826204))))) (node (node (node (node (lf 2483134469) (lf 1008895937332641822) (lf 9076545771971115532324) (lf 2483134469)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 112163608428616) (lf 14430134419) (lf 14430134419)) (node (lf 925807) (lf 1071984265065775208) (lf 925807) (lf 925807))) (node (node (lf 1171471) (lf 10604380190) (lf 9003056044246666379320) (lf 1171471)) (node (lf 101716973740197) (lf 1144024264971190312) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810587) (lf 9372081019704308629600) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 7969741112153366380552) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145159) (lf 1179726) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1080958476085739564) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 738668406630473742) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7305649321597894688782) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 112160655638556) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789254) (lf 8855355988668131672116) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131957033566408) (lf 972867689868099620) (lf 131957033566408) (lf 131957033566408)) (node (lf 3391835) (lf 8707908119275567382548) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 94568939372588) (lf 8707836070477622345764) (lf 13355786375)) (node (lf 7449468967) (lf 8855392005370522796062) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 963882476215320652) (lf 14832803989) (lf 14832803989)) (node (lf 1990771) (lf 1130538762373087342) (lf 1990771) (lf 1990771))) (node (node (lf 783705509597364358) (lf 783720902826508332) (lf 9076843028238220197958) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 14227767336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241755165) (lf 1130493675550572552) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 8560181037701221892104) (lf 2089087) (lf 2089087))) (node (node (lf 466965) (lf 7526983236581629083676) (lf 466965) (lf 466965)) (node (lf 12953559197) (lf 819750794927980590) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 1071941932995690510) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 9076689875064563744782) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 9371954881531346681884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 8855301946572114755638) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 891803996086911014) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195245) (lf 8560027923010472411158) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13422895238) (lf 1135006073083625524) (lf 8781478932684030279718) (lf 13422895238)) (node (lf 4362461225) (lf 963864884028997672) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415303) (lf 9298239989218691383372) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 6789068426640514777096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 1144009972528431150) (lf 9076861061328427384936) (lf 12013723795)) (node (lf 135802102669463) (lf 7379481350381815316524) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054863) (lf 1130537656016338952) (lf 6376054863) (lf 6376054863)) (node (lf 70927023743073) (lf 9003074032256896827400) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1269899) (lf 1080949679992406044) (lf 1269899) (lf 1269899)) (node (lf 8657575997) (lf 918829986730311726) (lf 8657575997) (lf 8657575997)) (node (lf 7449927719) (lf 1062934734143586324) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 9002686729286012026900) (lf 3244337) (lf 3244337))) (node (node (lf 7046766631) (lf 1080950779504033822) (lf 7046766631) (lf 7046766631)) (node (lf 13758980237) (lf 109964048269376) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007368016167116) (lf 1130522266074546232) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3441021) (lf 9445561710542689075222) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9887797121270128132100) (lf 810733704497758236) (lf 9076861025044543668262) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 864791188308672552) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 8855401042256591503444) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 8781325793804024987656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116560313417877) (lf 954868683783176256) (lf 116560313417877) (lf 116560313417877)) (node (lf 3825639465) (lf 8265006130714777223212) (lf 3825639465) (lf 3825639465)) (node (lf 141302345490649) (lf 1130512367516958732) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304224555201) (lf 8781695091172493295628) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 122056462254222) (lf 8264952078723155656732) (lf 122056462254222) (lf 122056462254222)) (node (lf 15302492360) (lf 117659421818926) (lf 15302492360) (lf 15302492360)) (node (lf 62129454227529) (lf 1044920335768289302) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 7305739396888977145876) (lf 3162439) (lf 3162439))) (node (node (lf 11745468587) (lf 7084360459103108497438) (lf 11745468587) (lf 11745468587)) (node (lf 6510207049) (lf 9371900858127027437632) (lf 6510207049) (lf 6510207049)) (node (lf 132507192058031) (lf 1130533262130511942) (lf 132507192058031) (lf 132507192058031)) (node (lf 105564056191040) (lf 9445777883324803252246) (lf 105564056191040) (lf 105564056191040)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620666974236) (lf 9003083047152732979222) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 7084369466302363254814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256589733960) (lf 9371909865326282195008) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 9372026984762366017710) (lf 1130538759688732742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95118293049483) (lf 1008892088102420508) (lf 8781541992974418231352) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 900825483422728232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 8855446079352376918102) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 6789140484234552836104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838921751) (lf 1144019868133081152) (lf 5838921751) (lf 5838921751)) (node (lf 12416630964) (lf 8265042159511796252716) (lf 12416630964) (lf 12416630964)) (node (lf 140752589668572) (lf 1062934733606715404) (lf 140752589668572) (lf 140752589668572)) (node (lf 9482770506746634698944) (lf 5534689832924518449166) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 532511) (lf 7379562406379015110684) (lf 532511) (lf 532511)) (node (lf 98531217821735768226848834) (lf 9371954891426951331886) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 1098963531296833558) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457357) (lf 9076626827968315326484) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 109962102112296) (lf 8707691955289546227748) (lf 2617319431)) (node (lf 130304812884109) (lf 9298059819944828796958) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610133) (lf 13422411848) (lf 64327403610133) (lf 64327403610133)) (node (lf 8657969257) (lf 1130538761970434152) (lf 8657969257) (lf 8657969257))) (node (node (lf 9961593105864873598986) (lf 105562780467240) (lf 9076870042139403075640) (lf 9961593105864873598986)) (node (lf 134702859493557) (lf 1135019264605519912) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728715) (lf 137997836312584) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658288700) (lf 9076545756577952743432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870386419851398) (lf 15033565280) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1126003272882405530) (lf 117659287601196) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990891) (lf 1130494775464869902) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 9002749776382260445198) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 10469621788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528713) (lf 8265096207105371308084) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 1130533259848810532) (lf 15906726059) (lf 15906726059)) (node (lf 3514795) (lf 9003074038853966594068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 1144008874291871788) (lf 8707908128071660404772) (lf 13355901063)) (node (lf 131403384971431) (lf 131951999451166) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 7896161338824648720460) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 5460866824533992112136) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 94567664304172) (lf 9445840960107865620550) (lf 79724123619464)) (node (lf 30239992635415) (lf 15033172008) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 891797947497889800) (lf 15101304989) (lf 15101304989)) (node (lf 115457101795695841518534718) (lf 8560262102494514708488) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 466953) (lf 86871887822876) (lf 466953) (lf 466953)) (node (lf 12684992669) (lf 7527136368864564609070) (lf 12684992669) (lf 12684992669)) (node (lf 1941733) (lf 698140415546802196) (lf 1941733) (lf 1941733)) (node (lf 3227941) (lf 9445705821332718682126) (lf 3227941) (lf 3227941))) (node (node (lf 819750800901554310) (lf 139648446742556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012041) (lf 918834384776822838) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639725) (lf 1130531060959739942) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342703) (lf 9445471638550141501462) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9597722763) (lf 123156241842254) (lf 8781541983078813581350) (lf 9597722763)) (node (lf 7583834157) (lf 819750793317302312) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061571270) (lf 14227767374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 8781316786604770230280) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3557007381) (lf 1080962876280012852) (lf 9003083094431732973676) (lf 3557007381)) (node (lf 1107986675685277862) (lf 9297942734051098345516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8523603999) (lf 698136016963354636) (lf 8523603999) (lf 8523603999)) (node (lf 70926889394241) (lf 9445831918823750402056) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 103914386137229) (lf 8264916049926136627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 9298077843139431333934) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 1130537656821645332) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 7305649324896429572116) (lf 3408183) (lf 3408183))) (node (node (lf 2751766537) (lf 7527046288075924013086) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464460) (lf 9298077853035035983936) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 1071957876786708536) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3383707) (lf 9445624760937472376854) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 89620667285532) (lf 6789149506826970382372) (lf 1204363)) (node (lf 3020201997) (lf 9297978755151535980574) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890715720) (lf 9371954901322555981888) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 1144045712696983726) (lf 1062968269717995608) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479126669) (lf 783713206245113886) (lf 8560262128882793775160) (lf 112710479126669)) (node (lf 64325255864357) (lf 12885426216) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866687688) (lf 138552827412566) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 8707601867903835865096) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546408279781031942) (lf 112159850348620) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 417835) (lf 918828887218683948) (lf 417835) (lf 417835)) (node (lf 876645) (lf 1098963530625744908) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 6789077437138304417806) (lf 3219847) (lf 3219847))) (node (node (lf 794653) (lf 8265006121918684200988) (lf 794653) (lf 794653)) (node (lf 127008023060679) (lf 8264961099116549947444) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1153059503383511062) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293521) (lf 9002902902068126203924) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764852231) (lf 131952334995496) (lf 8560181053094384680996) (lf 4764852231)) (node (lf 1062952877763674252) (lf 112160789856286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564368595) (lf 123158724870216) (lf 14564368595) (lf 14564368595)) (node (lf 141303419363565) (lf 1099008061853302892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365063) (lf 116557896908840) (lf 8707836089169320017990) (lf 87420906365063)) (node (lf 103915996881045) (lf 131948912164904) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 698136016694919176) (lf 1663131) (lf 1663131)) (node (lf 141304224653533) (lf 8560117987306438590472) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188425) (lf 17046831230) (lf 188425) (lf 188425)) (node (lf 8389107765) (lf 9371954890327439704108) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1130512367651176462) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 7969741115451901263886) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682631049378) (lf 8855392004271011168284) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047159881) (lf 9371954894725486215220) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023324234301610) (lf 1130537657895387172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 9076870022348193775636) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2751537159) (lf 1008901984982138926) (lf 9445777891021384646692) (lf 2751537159)) (node (lf 130853629149350) (lf 139648580960286) (lf 130853629149350) (lf 130853629149350)) (node (lf 65427317907527) (lf 8855401037858544992332) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329169461) (lf 6051171642093026263048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731948680) (lf 11543904300) (lf 9445777919608686968920) (lf 9731948680)) (node (lf 93696104703966975552176150) (lf 1135039055815114792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980353229) (lf 1044920334828765192) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118619870) (lf 9445705818034183798792) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10330573028832359645192) (lf 810733698323644444) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (node (lf 1876133) (lf 1130494775867523092) (lf 1876133) (lf 1876133)) (node (lf 3227943) (lf 9076861011850404134926) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707295297670) (lf 819741997224230942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 963870381587415094) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1130534359494672422) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342711) (lf 9076545764274534137878) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13624270987) (lf 1135030262339436640) (lf 9076770953051996094502) (lf 13624270987)) (node (lf 1369155862459154472) (lf 1008901980485435432) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 9076798002144061472918) (lf 1144031961552699470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 6051207670890045292552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626131) (lf 100065222443062) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8855247897879028072492) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 738675560435449868) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002337) (lf 7969732107153134878732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 990895282651873420) (lf 783712102304301084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 11677581358) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1130493676490096662) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 9002749779680795328532) (lf 3391803) (lf 3391803))) (node (node (lf 57727112224777) (lf 94568603549726) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181903) (lf 1080969471202017344) (lf 5302181903) (lf 5302181903)) (node (lf 62129856700463) (lf 1130538758749208632) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506559) (lf 9002983967960930648086) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 8707610890496253411364) (lf 872488965)) (node (lf 59926403915789) (lf 7822284265248361283614) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 138551351017536) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 1153059507812696152) (lf 7584211053) (lf 7584211053))) (node (node (lf 918820095555379338) (lf 86871082909726) (lf 9076770962947600744504) (lf 918820095555379338)) (node (lf 93089501971846011145191444) (lf 963880277192015912) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 9372026976508780085344) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 9445471630853560107016) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488007) (lf 1135019265948090444) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 1153059502712422412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 9445408583757311688718) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 109961632350236) (lf 319523) (lf 319523)) (node (lf 126458200129735) (lf 105565196386356) (lf 126458200129735) (lf 126458200129735)) (node (lf 1080992019110461640) (lf 1130504672546062372) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424599) (lf 8781623037976501747732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9076689887159191650340) (lf 9597689991)) (node (lf 3154468903) (lf 1080950779504345118) (lf 3154468903) (lf 3154468903)) (node (lf 16443449557) (lf 138551887888456) (lf 16443449557) (lf 16443449557)) (node (lf 140753663541484) (lf 1108015258960576620) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96217938911367) (lf 1179688) (lf 8707908146763358076998) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 963886874261880872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820749) (lf 698140414741495816) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 9076626821371245559816) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972877321) (lf 6715326497336932417564) (lf 5972877321) (lf 5972877321)) (node (lf 95509714830349899516968988) (lf 8264952088618760306734) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852630117) (lf 1130531059349127182) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 8781478919489890746382) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 117658213859356) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 139650057355316) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 1153059504323035172) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457387) (lf 6789140491931134230550) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9664798854) (lf 1008905283517022260) (lf 7969822193439333613606) (lf 9664798854)) (node (lf 3154485289) (lf 900814488306286632) (lf 3154485289) (lf 3154485289)) (node (lf 119311441748119) (lf 123158993305676) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 5534689829625983565832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 95667175931950) (lf 9445840970003470270552) (lf 10134659219)) (node (lf 135802102669491) (lf 1144052852273938472) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510338135) (lf 1071941932593037320) (lf 6510338135) (lf 6510338135)) (node (lf 70927023841393) (lf 9076842994153359736840) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1286299) (lf 954848888546983964) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 900815588220796974) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 1130512368053829652) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8559964871516177481748) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241189) (lf 86866653413406) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315496973) (lf 123157516910646) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 1153059504457252902) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375485) (lf 8707691947592964833302) (lf 3375485) (lf 3375485)))) (node (node (node (lf 24740957888523) (lf 711654512695427100) (lf 9003056034351061729318) (lf 24740957888523)) (node (lf 3691421747) (lf 954862082686615592) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 1135039055815114830) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 7969669054559328321544) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 98966516703378) (lf 900825488254632000) (lf 98966516703378) (lf 98966516703378)) (node (lf 3825655849) (lf 8264961094718503436332) (lf 3825655849) (lf 3825655849)) (node (lf 8657838169) (lf 828747552983023628) (lf 8657838169) (lf 8657838169)) (node (lf 141304358772929) (lf 9002902897670079692812) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 86441664369572064459407374) (lf 95667980976156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369674957) (lf 8855392014166615818286) (lf 15369674957) (lf 15369674957)) (node (lf 15503777959) (lf 891797948437413910) (lf 15503777959) (lf 15503777959)) (node (lf 3244349) (lf 8560036929110215540756) (lf 3244349) (lf 3244349))) (node (node (lf 57728185999369) (lf 8855220868584682405918) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231113) (lf 8265096213702441074752) (lf 5302231113) (lf 5302231113)) (node (lf 140203907735787) (lf 1044943975603830854) (lf 140203907735787) (lf 140203907735787)) (node (lf 9664004131) (lf 8781695096670051434518) (lf 9664004131) (lf 9664004131))))) (node (node (node (node (lf 2483200005) (lf 10940039198) (lf 9445480653445977653284) (lf 2483200005)) (node (lf 130303739125901) (lf 9298023791147809767454) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 9298077857433082495048) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 1130534363923857512) (lf 7584194665) (lf 7584194665))) (node (node (lf 43433863667727) (lf 94567664025640) (lf 9445777902016500924472) (lf 43433863667727)) (node (lf 101716973740181) (lf 954875276826345512) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827027) (lf 138554572243056) (lf 1827027) (lf 1827027)) (node (lf 70926889558125) (lf 8560036922513145774088) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 819742003734659206) (lf 139647641436238) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 11543363628) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 738675560569667598) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 7969732108252646506510) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 9298077833243826683932) (lf 1466531) (lf 1466531)) (node (lf 126458200121478) (lf 112162266251316) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449976939) (lf 1130522264732368932) (lf 7449976939) (lf 7449976939)) (node (lf 3440987) (lf 8781695095570539806740) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134610055) (lf 954857689941966892) (lf 8781623046772594769956) (lf 10134610055)) (node (lf 7449468943) (lf 116558836432926) (lf 7449468943) (lf 7449468943)) (node (lf 16443416725) (lf 1008918473160114252) (lf 16443416725) (lf 16443416725)) (node (lf 7986913395) (lf 1153059509289091182) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908618) (lf 810742500590780460) (lf 9445777909713082318918) (lf 783713206245908618)) (node (lf 1499191) (lf 1008923970718318632) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 747682759421771784) (lf 8389369885) (lf 8389369885)) (node (lf 70927023792239) (lf 8707754990291166740488) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 729109) (lf 711654508266242076) (lf 729109) (lf 729109)) (node (lf 16980123837) (lf 7896026214343152943150) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 1130534357884059662) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 8560262105793049591822) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120685952352403462) (lf 131951865233436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 105565330604086) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244397) (lf 8707601875600417259542) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13422952585) (lf 1008911880586788928) (lf 9002839861568947552294) (lf 13422952585)) (node (lf 7583686697) (lf 1008900880973791272) (lf 7583686697) (lf 7583686697)) (node (lf 119311441649815) (lf 138552156323916) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 7305577260705321746440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161207443) (lf 864790094165835828) (lf 9445795942803289505896) (lf 14161207443)) (node (lf 100617327796375) (lf 7895990184446622285868) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 1107970729612066824) (lf 8523604055) (lf 8523604055)) (node (lf 70927023743041) (lf 9076861008551869251592) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 532537) (lf 7822338317239982850094) (lf 532537) (lf 532537)) (node (lf 7986798663) (lf 1130533258775068692) (lf 7986798663) (lf 7986798663)) (node (lf 3309873) (lf 9076473705580984451092) (lf 3309873) (lf 3309873))) (node (node (lf 31338833174537) (lf 10603528222) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 918839882334961728) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 1044936279022436408) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473789) (lf 7969885235038023893014) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9887797121271134789636) (lf 864776900026302492) (lf 9076870032243798425638) (lf 9887797121271134789636)) (node (lf 16308936883) (lf 900819985864507432) (lf 16308936883) (lf 16308936883)) (node (lf 5973385289) (lf 117661971955796) (lf 5973385289) (lf 5973385289)) (node (lf 135805189939383) (lf 9002686722688942260232) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 1008911879311720512) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 8855301941074556616748) (lf 4362543145) (lf 4362543145)) (node (lf 141302345474265) (lf 972862741059141644) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303419248833) (lf 9003056020057410568204) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999886538786652302) (lf 98966515908636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15302557896) (lf 9371909855430677545006) (lf 15302557896) (lf 15302557896)) (node (lf 57731139051561) (lf 1062934734277804054) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211591) (lf 7969822183543728963604) (lf 3211591) (lf 3211591))) (node (node (lf 11611234443) (lf 7527082316872943042590) (lf 11611234443) (lf 11611234443)) (node (lf 7583948873) (lf 8265105220901695832128) (lf 7583948873) (lf 7583948873)) (node (lf 140203907735727) (lf 1071965573368102982) (lf 140203907735727) (lf 140203907735727)) (node (lf 10939924558) (lf 8781713111068560949270) (lf 10939924558) (lf 10939924558)))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182293cc62d0c1149de92885dca4eb08141935273832e158416481bca4e3065c2b181bca4df15ac8c1526d8ad649ae0cd81cca4d30f0c1bf5267847606ea932c2350185498e1b7855f088e0e2a930c4f302f5497e3d98588a4bb152c21b837ea4b710e407c52598d0a1a1c2b6918ea4af1e943a8445b8ada1a2c293860e88af116c22b84b0a4ab468c3d65253847a06ea928c5270cbd11be1dd837e88db11b424f846ea2a701248a9524f882a11aa926c6410a9614b2925c54b086e46b291ac2c9246949262af84510715491e3d2871ca48b00e402e52438ae600f41ce5241818a480291fc53f0b3148d60cb9234a47b08d4060523b832e0b0c0f081bd2382162a91cc74f0e571f34395523788be0e7291ac559006206f2919c3c900bd0af6021839a85730af418982b8a4631304917c4e90a051e260248788a45b11741cb522ba4561b9c3708ad6a4572b2436d8aca824f126c24a86ce8247049c0058122a4530be491341ad833206b2913c2ff172d489606b80f6a447193c4d846698982122428146638cd2147433145e7801e022488245e38bce146c2f15221898a1be428347558f921d5290fc16b01ae441290ec50309d61c0c284521b8aae1622219c433096148660338094a42f190490ac54b0cc1484e307863482fb0c5c276817ca4230a545d8520f8a560052906c0d70241482e2a383e50bcd1ed63bc87b4a413151c89641a7832a007410b81a6a40f035c07d52058b461792901c0670179480603380988d131a5c34a87048d0b1a142918688a3ff0564887d10f096147de07891f6839f15d40e7450b8982130c1c045098a16125428447f18fe21dd6188877b0ee947f616691fb8fd61da63e88768a3f315b43648682a3ef13340b651f58d061a041718468a3e70b74234416f82ae05ba8f8c4ed0a0547be20b864a8f971f543e551ed80ce02ea8f5c29f01ed47a63648604a3cf06740ff8014a37700a48dd51e5858606f28f1c00d0a5947862b1838986de0e228e4c01b2391477e1b780350715477613d8326a3b70c5c1908228a3b3066c2b8852ca3af182c38b51d581be115c21051d3878e164a8e8c5710076072a8e7c05d00be00dc06651cd8476235a8e5c42f235947260ca83a703aa009c0d391c780a61d163a287d50e3147163d8875d8f9a1d728e1c5870376470630587ac8f1f1e943c751bf8fa61d628ded1a30f1546ee1b783892373014c3be87d30e2d46de005800f017546d61d983a5199146ce0fe824ca36310044564ded9bda0a346b351af8fba1e563e88794a35b0f141bf51ab8a5a1a6432384b0a35321e445381831119469e1e18592a34b15942ca495592aa10044ad438786de0e1a3a1c74323471f4c3be4a7f858629fa4c3c195034d24ee4c381871275468609d812f028e3d428cfcd59027604ac66780391af9351e6a38cb7025632ca6a3c13b025e351a352c68f065e1a928cec5650b25190e34c8642a33707f419346438c8612c28ccc65d0d6d465e06b80f8a32b13cc36851938d2e13bc33e86cea3230ccc2dd86a882f705640bd518f89d61a5c37b86d0993b1b5c64d4c97992e303c60486d71819325e64e8c970db6325264ec6df0dca327235cc4cf0d71463634a86b70d7219042a2852c8e1f06642a682ab03651c36003870f0e19462e2d483d2a313011c8c447338fa21cca8c4c4652289461e2a08378a30b150c2cb518383360b640e651818c36154c2c5517f8a6a069a8bec45d073945ee29f8594a2f313241f3517784f60b9a8bac43f01f545ce0078120a2e31f4c3d6516f81ae0492369c6970da545b60cc8014a2d7105425851698772457a3e0c7d30f8134f669f8d3d0961459e8b187aea2cb153c1be51638faa1d128b0c6410d0d457e2b4839aa2bb0364193407382ba01ca8adc56f0aee093a8acc245064d455e2d18604a2ab1a5c0e785710aea1b4a8a9c577073545462ba81cca29f066c0e7514d81ba047a8a5c0d7023d1ce62638738a29303c400a514783fa09428a2c573073d450e2bb839ea26b055c89a5141833615dc0e7513f867a0daa393c7cd0e4d44f619f836aa267055c89947bf8f9a1efa89dc6410cbd1fce3e687f2a27313141a291378d2a1ae23c4c57703991c4e38987888f331e9c3cc47118e221e5a3b5c7990f4e1daa897c157225d44d62689133867a05ba898c33b222d43ce26890f2a25f134c89746cd8d2e1b32897c34b02dd44b62d185dea2571d8c3e887dca25315b4302512783fa093a2cec5190d05166e2cd85190b39449629185270c09448e28c851b0c0944862b68682a2170cc4885511f8fca1f5a360c69109c617ac360511d86760d9288dc2ed0636095288cc19d033e0c9a88bc1fd045d44561e884b0a2271a541a485db0d75440e3479102a22302dc0be510f81be05ea3b0c7db0ec144362088452a21712fc2db86a8a21309ec883c1fd06820c9a440c18d110144160b7816b068603ea881c4bf0d4d1ea62a5837e8c1b1d0c305c7d30e95030630585210c1902fe05f800901811c2e38587a90a2d1d5e3e48756a203035c00a50ff82b205f287ec41508811f663ed87d88e7b1f9c39e50fb8fde1d063d387408fcb1f9c3f250f986720d9287bc1fd21eb0d0411550f382ae024c39cc34702dd1c5638a8738a1e3233c03d891482db055c0b650eda1da316c877c3f918e943b620084051885) (ReplayFast.packedGroup 6 0x1ca9a3cd991b3612c29a2cfbd074a3ee29a1c1751f794d0629e862d0b2d4cfe81781dd20214cde2cd87810c224cda8e1d02f1e3a40448e185592672182c3d685870a624a3c818533da65e478299dc55707114ce6016823b0ab206ea99bc78d08191e3e3c787b2a66b15bc1ce53339e420e9478e53318aae18a41c4932fa37a1032996cf1f075e3c8291cc02d047606ec91c80a8a65718a430e9048a653495c93853278ac608ec90fd21f23c14c962a3837ca3cb155c31491e4a64718a43119046a64318c42cd531fa4523c741f89032a63b020400a530da632158c11d921ea5c3449434052b98dfe0db2949d20d24cf13b487f5249898e0d0c0b7523b898e05aa914c3ef07da3c92052c0a5247206ea8c8d191205a0e9481d521f8f0a1d4c0dd51f583e6076480a51eb8ae2072a8f2c3890f021e3420684f5091d470e314902ea34f0afc09151999ed60e947b35191875e0e8c817517f8aee0e728aac5690739442e2ba91f4a20b011498647c3805a1f0a3f3c55924751f6e0ab921e8fab055c88247d38ab2470a3e8c55923c91f360cd91548f93008c97047bb804e499a3dcc03525251ede1b792488f4f00d495c47a586b648a23d1c0d923d506560ca917e8f431a3c8c8479d8d2a46623bdc541234d1aae34786aa834b06540d241a9832a06a20b2c15302c905de0aa8176837f065c0df41b9832e06e21c5c36f071506ee0cb81ba8d8f1a4436346c38d221b0a3bcc68f22151a9e34786a6871b0dbc1c646a98d1e1aa2362c6910d891cee3bd873a8ee31e9c3b840658f4e0192396c7790e591e0e3d287828eef1f243bb47878f921e1a3b1c7d10ec51dbe3ed876e8e131f6c38447738fce1dca3b2c7e70ec90cde3e683368f1b1f343c647258faa1c92003c7d3000d16863dd85a08f371ee42d047778f6e1682249c7a109251dce3cd84928ee31e8c249476f8f3a124a19bc777066d0c463b983108e431dc418847098ede0c42032c72100c9001e3848006a637149c2ef53198ac600d41f78388a563055c95853178ade0e5a95ec02f25794c5626391f0a463120c9185271806a49c2945c3ab251547be34c91ee834f14e40d351e1806a478235cc6950d7146162b591848e73055c39c40e182b60382325c6990c95081e0ce82068d971a5c36546cf8d2e1b3a368c6970da1072e0cd81ca8393066c0e4416982ae05a20b5c15702d505c60ab8170836706640d941af833206ba0d8c1990361071e0cd81c68b5f1a6c2d746b78d2a1ada35ac6950d691ace34a86b2850f067c143417f82b205fa0bcc15902f11aee34a86baa2070cd48815151808a4542232c57308c949be022926ea32b1a5c8ca514180924502889c4cf22254c4e01780351e314c4618d82e6a61f0c1c19c8308a61b066c09180b3038d4bde05580148467133407d41bd8ab2065c97b81bc845b08b418a8232a6170eec1cd5309844e0c9a8e1c1dd23854c1e2b7839aa4870efc22e9242a2e3168c2ee474b8aae1d2c8b8921aa51f151c94751d1836e260a0e6c03b033647442b8824703994c1601d927e8ea71de43a9477d8d921a123a5c19706de1d2c3be81bd07160afc2218124a60700e402c930181ae465c00a808f09a24bfe1e883e6839b073497ec2d3064d470e0cb823d0c36470a97dd1c10b0d4be61e29244a3cb07848f292f7a38216228a8c19b05c6454297ad2550b0d4bce16d8308a5e3066c16d85750391179e26885e6a4ff066c93f522d8ae648b2977c44718594b961b792e4a5db011c8a1443d8092450a219c43d08654bae0cb81bca5d31b2434041cf808a066c17181ce8f13066c3c452e785b245ba972c4490715494e0cb9252a5c710e4246479f8aee4b7a3cbc4930f2e1f443cf478985b21e22970c55924cd4b7e021839ea4ff15d493f51e98b4647a23dac37109151c7e38f87b50b0d1d7e3da871e8e3b1c7413787a50ebd48de0239236886310c42584465808e11941ce52dd8992110296dc56925b300f41cd47c780920e6a3e1c23b0ac6065c1b783f325b21f0c3e387cd0ef21e043a7872d071a06fc08680a8a5b30fcc2cf86170be51ef63ea87bc8e531f4c39452d78f9a1f0a96ad1bf04dd4b4e061823504dd4b4600780c284e3065c13852cf886e1232966c5f30ea61de43e352698a8249a2965c6f3259313ac2835269887249a23b6c7e70eda0c42963c44309194a062b49280a58b1bd41b552c386820aea933c19703b6499a960c6410d014afe29e85a30c5a178295ec55b07e60e2295dc5270c114ae61609270a56f15a41e0839a8f57066c3c446718ce21eac3a9529d806a4a7295ac0a525671cac3c052b1899a05aa957c595255b146c30452ab8ace1652954c31b049909c60dd8271237f46fc3a552a7862a0932952c56b25470f1c942472f8fa61cba950c46105ba048a94fc2ad08761992152c2a5053e0c9a94ed26324ae47960cb91e4a537167c2de529988861a1291bc569077a48da94bc52500294a5616a8326a5270dbc164924924e2495e92b8782a52314f41dc928f87ca0df2946c3e307ba12c2940c541250145f62b383bd22f94a2e0149262a4fb1ab438147cf8c5a49f23d5c7790f9d145e3ea87ab0a2d4a262f78ca0a50f15a41dc92858a8216623e2c7830be61e943e25283801e026a8f2c56123c94a061dc8592a4ff0b6c0e6527d8b46182293dc62d0aca)) (q (ReplayFast.packedGroup 6 0x468c3c687ad0ee240f42a3850f208a18949ac450f8aae0fbc017838923461eb43b8903d0f024b5c3c686290b061024287853307aa41043568fbd207e168c31785dc9f7b08fc2f946b1a34e34841f78061007617d41d08fbd079215ac81181cb25ce0d7c82686b10a120db45f646b18ad6072c123926b046a367c6ce802f07de18c492a90430abe0e243c0872b0f1a1fcc20684071f76188c1ea82df207a0c9c29e85a30d621772973c06100763ef42b581cb046a469c2fa83c92046348401783ef07424c4c3c0872b25cd4c4e01783ef0712157c8219255a2a204c47dd504d84a20c541b28bf09f7b348401783ef00c200ec2fa83a124aa368c6d090252626015c066932b0ae2072c93582471f7a454416f904d064e157c1c487810f1a10342038611264618ac1ea8227209e1ac42f1532b87de4124995932f25794c4e690802f07de018401d85f507424c4c1c485510abe49ac82682e31f7b04c47de5313805e0fbc030803b0f021cac9898571039608d49735313805e0fbc824823f25cf06240545255a34e34842fa83ef005e0f141d0925520454b8621f8380a4ab07cc92a903aa52708fc46b51a78bea469c030803b25260f1c099813f1f7a4b9c7b552938bea469c1e3814b2049469e69085f507423ed61f7802f0aae0e243c0878d0c523ed28a1c5210bb940de2a9878b0f1a1f043d885f30a1e160a819c2a706c60c2a690c5f51a424d127dcc5ab1ecf01a41034d2180c23d9c3d3902f26e649bc6904f678bea018431487a700760e849b99305206e15547b393530ae249ac16c8d209ecf11cc9aa840d1a421e2c3c682d90f821ec493581c70b0615c411a850f0be640ca791d35b1f711fce015936c8f4f018401d914284f307643d3406180c217d413c83eb878a3c7a13cc5f50742018478c83bb1e3a3c8c98984f9267a0fa41f683eb04f20f1c790427983ba158c0cb858b0f5e1eb43d8860b23461fcc97581bb046a08dc11c82789e4718a4311861d1e423c8c9b78f24837f15b4970406180c217d40df8f67078e40527b3c02f07de0e842ab862907121e043c6840d09f20f1480941bf8bea0f1c2fa83a100c24c643c287530f021cac2b1802f07de08ec22280a9037e07749a141bfa34e02a2030c5f500c20eec80840618bea4cfc1e483c1205a34842fa933f07920f049ba823b205a4d540168039027e3d9c949920d01ae45bc0b982bf05ba40dc2b081bf0e9e1cac050806110da00529bad02d26e7052c8105371a246469299fc5f507420eec99f51a782e6469c0df536f8aca14f43168594a6db05d4054533fa67e4db2784c1dd1e114db6784902ea6d31ca4050535989f610329a2c3c5077640b299bd1e1237a101a999c53d0b294c9e2248918a61b101449451618986140281cca3302022f3a818d1250d153cae26286b29a4311cc9b68fb89a3b0c540b7479b8a66160a3b8c5310c3e160a375c54707011a8601c920c85ab0b54092445b8ade0e7a222c02d261909e615f838b1e4a0dbc68e8d2124c61114794856d08b6458435e86c91e4e3cac29984f70dd61a7c35186a10ee20c443cd82790a2d3ed627c840c9e134ce4314860b26b12a5e27990fe944f168c926478f881a1e3c2c645f58f8617d2511c0f301c117d69228a970bea3c3409581331e1249a478f45f58bea491451383ef2062288c7da5031944e49142fa8a9720620fbc5115031a6321e043c683ef266e166c2478611264d289e92285f5152e455499993530aca3ee40ba923f026640d4816859b091e1234318862d26ae130481c90310d661a7c5135333952e455492285f51f72288e610810302f2288a54bca97248a3c3409581331e124b8c78f51e5820e0e2a8e1c43906fd2a5e92285f5269e2a5c015805f019a470c1f7817502664ccc80a91e520254cce1f7802b26321e04395823b01514c9e27a840ca33310242c383d526d12a5e7dc83ef264d274e54b810313a51cb611d81ba8beb17d439687c31e311cb692285f51e1a1cb4018919922aa3c742b18541265a0f543c8848f0b364a8c79484f50c2215942289229071a46f42055199a666464601e805c8beb1f0c8c8872d248a123c27a9357233217d402f80cd07de05d49a2534b8e561e043a7838d020e06fa9a2c59b00be4a8c996928f0aca023c31b893f0dfe063450a532d8a820df22fac02f07de166c3088fb50a824a8c2b1837d0f2215941ea8fc51f82102c120878b0c16468c3e081bf071a19bc2fa51998e5a49149a78fb902564b8c7b35191a69e1cb4922934525c604ac8cc472d8f861cb49968f1f22aa0e8c78e47c3807601723c8c5670b311cb6922934f2322017c2a0837d07aa4d2c066928f0e5a0e8c809903d0f861e4481f472d82ea00ac8089355206208ec311872d26a61e462b285988e5b02a4205872d0f214db6099902ca6d70cf40b6533787de3eec7da84f9266e4c629b4c52f06f949562ab8629071249542c6536788a2410a9b2cfbb088e3f12993d3271f69470e99f91c2a64f00b47dc8fbd03ba4c9a9b1c06b012d4d8613e80e0967b2da40868b3ca3eb47d481281dd201d4d7e268816a9847308c9ab8a22a6bb1284281535b8892112c81b53598f5a16362c6850d0b154d5e276817ea6ab13e4816535387e20fbc8195351887e1ea29a7c03d0731455601e9154a69b13cc0bf534b9f760e8c7dc534987a2) (ReplayFast.packedGroup 6 0x3ea49c283f11e9e019c021916d025e4de29c2c7f321ba00ac76f801b20a200647d4938321d614cc97a90c321d2154c0de86190b0e1ec43c68409081a0f548b283b709f243429c1c54f087e0ac41c08091035d4e06792907ca6f718d448d537388720dea97ac02b1dbe00a487487f321ba154c0de861907da4b9497a83890a5e14cc00c878121d63ea43c6843f08120f541c052f580563b7c87487f321ba154c0de9372a5cb154c30c83ed25e91fce9bd90c3239e43a49bd90c3037a1fcc78f907c8fe743a49bd90c30ab600ac76f87f3037a38e471a804125ca414400d9372a6f71fcc0219168a6f3035c80152538aba494a3f9d0e900563b7c7a7823f26f2428c9c0860b0e524dec83e926f20060fc43f95381a6f2428c9c0802b1dbe008c0de871700a600ac76f91cf21864d2c7d49269076243429c0c02b1dbe006c00c90511f524dfe2a1937d855206ca9bdc55d0f754dde1479376a6f300ac76f814d028243449348fa8a6ef14ec0d453758ab6005c9b9c3ed23754db61e785aea6cf052486853658056051c76f535b8a824d661e18598a6ab014c8eb81ba814f029c80153538ad20ef42cc534b80563b7c0968143200648dc86853458ad616629a1c12f20054b5e1dc837ca47315dc0e541bd80563b7c0de81e720a1473e01583a71dbd0886015812f1dbd06f60158edf0442428c0de81db20f9088601581f11dbd06f60158edf03ea43742a1926f0366400c15480a7825a3ea2015ce391c6a00ac0de90a3239e48e496b83c921ba07a40ee905120fa08840e680a684430a8c11040a780564b5c1df90c30742473c91c83c921ba077483e803b00ae03147a7802f0aae0fbc1c487810e564cc4874823f0312029a96bc05d248a008401e803b006e400c861907d1e9e158c11d83ef26961fca91cc02b2472430c01e83bf00b948e601592390aae158c86e907d07921f0a91cd1cf00564b5c86e83c92466031402e92451e9e00ec80183ef02ea48e483e52d7a68a4b5c01d803720fa3d3c99c860b0f5a4c0e31483a50b0d473e01583c5239d4bd697a8388a5ef00741078986837b06f486e802b24d24d0a90fc03105824baa0ded30320fa07640158559037a430c01e83bf25ee4d142c287ad0c16487c018900308be4d3a9a2c02b0a66492c875521f8ab206ec11e921e837b0e94015924b21d614cc981907d006a07640de82c1200600e43a580d7268704f47d4532b87920172981c03b25af01741e2802a960f09ec174402b80560eec58351c584de3ed68e2858c960f4644015479b8ade18d23c7c341222d00ae01590d121864c0c86e83a925ae03147da8f4e80572c1c01590510f3606cc1a0878e8f3700ac2a790508f1f2c1c88b822f21a2430c98190dd0752155c3cd87c320fa07749958f4f006e479c314878f0b194cae0ee823b14d14c0e86190d107461e6c9818f4f264700dc02e53039c6a38e40159051260641f42a1879b218643441f784f9267a184430e85970aca43a2981c03b25c946662a181b0960f00ac95990508f37430c868879b1e9e00bc27c93448f370f1c86e85570c5200ac82892d70a9e06c40d9834100aa0e8486880c5045e479c3c7879b0b191e3e3d691a307d6400c06b932a80574b5c86881a100560314782822d003a083c3c790c307462c1c1e390dd03d214d431481950aae457e8b187af0b0d2c1e86892d7005603140d0822d1e0a083c3c790c3074613e401b934310762c1c801813f1f5217d4918930306f51e3e01b83bb260e457c874861d21ba18d41d78b08805700ac80193231e9e434427c80390f1e00b4017907d218615dc985478f80724d143c783ef07e2487c861478fa68a00e4868878f21ba457c86183a315291e3e86883af0c521e3a611c7b30b1900ae7a790d1005613e49a2935321ba4d5461183a32331308e27c817501fe308a9aac3ef23314d4e7a7802b21a213e49a2817501fe0ebc99890c3007a308c1f8921ea68b0e841dd83c721864374998c3ef26614d0e07f90d1218611b422483a316094cfe24f8502a65704fc7d4532383d207440f290dd20fa49bc85152d7a4aa4b5a989c02d0476156413852f78c36487a110c22103594b9e22483a307151e6e01b81f303ba07a4851907d20a2143c38790e921d6186c3cd52e58ad6150c96dd26b039606cc88481b0a5af400c09990d0a56b153c0d952b38a9e06c292ac03900ad487e98390e8a3334b6c861514f807a4ada175c2ef05d60b045404f29818a015a792c55903c606ea790c76705993c7e2b18035047a0fb490f4f1d8baa18d278dc557074a0e243c091a30f1a1eb48cc47a7849615c48a745f581ae4bdc906450f849647aa21ad36508924d9a218c43508610fae01992e480c3143c0308f0d07d604cc78f43eb878a17d2030c50f0f4e3c7403085f507d60e847928f2124de3c6a792d1511e52111c27c855f00763c942b8926b05b23c6e0a58f1a9e4b3c949148619265e0e1a8d3c4491f6d413610f85a71ecd410e01792bd047e4ad281fc27b056540de2ba81ca9f7b11e44924d21840a14b2054d0370811029e0548005014d1dc607080148d6305d42288a328a1f01843589305234e348401783ef007617d41d0850f079215ac937904303963eec11a87708a1f469c69085f5078a143a3b8c7f325661eda312d1bd0711143e01783ef074240ec2ab83890f02))) (q (q (ReplayFast.packedGroup 6 0xb2a9c7c08d02d14e369ae83e6a717010400a4fc98a3a3f229c4c037018540c62e99136927706040c4893b2062242a9c3c5d5012208ba818cc2f206241f44cb5031898e265a508c56d206124ee19d8347127606340c08a108fe31a4433782770fe14e162b98396a7071bf464f53818be21b129bcc66f19150a668958298a6ef1bdc1b5536781ea05b29b2c5bb13811fc63f886c6a687131c9b553378cde1b0a8e7c4e9239d4bde19584b700f603b40b252db8166499a968c4c10a0948fe37b913ea39f120c28251c9816609428aac56b03911e663cc87eea20319ac36150eb92ba06044ee50dd9e7e05d47f450d187a612c2861c9bf21470604523507d811a05ba828c229200708042ee4fc98a4e17727d4c30121f13b7e21d86629ce3150c0d74e39898e44ca71bcb1d188201ec4d24e33830226fa543c4c702dd1e9e02383988e571cac3d38035006639c23d3c72b1d3600c473a472b804a009c0148fc887830f048aa4721807e44022cbc563037506f68e392f6825306bc04980fc821f01043d340a38c521632032c03f25a204a2015c01b238e4bd2000c72b00563b7c00080a30a1e41f401381bd021e414400d8053248e1ecc0328221062243741de93668623156429a820d8c52161a032c20d21860c4403280010146143c83e85630e5600ac76f810f20a2006c01381bd00a61c6438b91630c16261c0dd825b1e0a0f0c86e431180ca043c828853521ba0f0c106d37921a101960879051000238e486e856500ca14ec91f90ea80cb000471c90dd0b2e028c287907d0ac600ac76f8027037a1cac08790510036014c38b860b037608dc11c91a3071649c438c916323760fa4318836f032e02747198e37239206a497b820d04b209dc3908311150e1da4032836d000e0bbc08582cc8b2f38e486e80010aca15042cb4f4f89d61b3a71cc0a3021e4144000850f20fa00ac76f8027037a38e43088f049c731cac0de874b8c522a62395c0a300020e8411091cf218508860219306821f00040158edf1e9e043c1d09307074e430a087cf4f0002043c8619307076e08847d4802b1dbe43442a781b30552053485142219e9e043c86180010ade0e7c0158edf0286434422f8e38821f043c11090dd26fe1caa110c02b1dbe08840a390a2844300ac76f8221055204ec7d442218442400c0878f4f00563b7c00080a30a1e41f401381bd01ae06cc297874a9e9f00ac76f80a3007e4d0a287c0410a1d1cae9b290a2814f0cf41b240a3a5b6029c83e802b1dbe3d3c011938126f2434493490dd0146414400d93768147029c83e92db27024de4868926921ba156421c802b1dbe3d3c011854f25da470c1bf83d521860e8498c83ef0f0246ec99b872b000606240515381a5b6029c83e802b1dbe07540ef81e320a2428c9bf90dca6f300ac0a48edea577148c95d52db9f524b6c9bc90dca6f7153c1bf5379814e41f40158edf03c600647a7802326ef4ce43a8924726970ecc02952db80563b7c00c80a720fa3d3c01192db20a207549a590c30ac61cb43a89247074e014a96dc543000215940158edf0032029c83e8f4f0046076c9a590c30ac61eec2cc87510742491c02940a7814e43749b290a324de4de28c1c4f121fd45d62a191a4855f153c96d40a780563b7c0008571055e3ea4053872f0282428a053c02b1dbe0abc0534e39825a400a397c04523050abe397802b1dbe07d47a780010ae2008c71c8e3526f2011406b81cb24d6091c16c82df064e428c1579051003614d4029871922c64ddc0d490eb051245d2157c2af035a0d1c912472f800215c4015872f1dbd0ac62a682b103654de61109002a3870edc8e1446388c60e7a97ac53525ed4bb62a78380a4bf01ac8c550e980a6308e9238c229e0b155c1d6801b0fe714d422c47c78b56081a397c3a1075a1f1c861471f8a4e146c332458b8a6a154c30d915f25ed10fe00b802300a500063f990dd21d2186c00092470f6610fc87487f321ba154c0de858a80030884801802b1dbe00040108027005241f4861936708be0edc8bf4001887e00ac76f80011e0a005c0de805288b31c7c029443f80563b7c3f983b321b9034e22c8455096100063f990dd00563b7c1d987f321ba034c828853521d2154c0de843f0002491c92f443fa5ea430c0158edf004a009c801907d0292434422f92ec800300040de802b00a63b7a069c0d3021f3ea4015813b1dbd034e0cc800125ea430c87487f321ba154c0de802b1dbe10fc7a780670086005406b9003004a014c92387b301a618642c38533270643aa069c02b1dbe4bd48618199087e3d3c0218067002a035c8018025000206f402987170e5e182c06987f321ba47b405e937902e608d42218f25021e41f415f87aaa6f3010c0158edf017a0e7c11a8577270110fe000802b1dbe008c87487f321ba154c0de861b047e014c38d92470eba1ecc1378587041214cc0d682b121d500063f990dd21d218649bc937b26f24bd4861802b1dbe006c82880191f5243a41f88f4f00ce010c05e916d046a035c801800100563b7c00c8fa90036414497a90c30a9e43a41f88f4f00ce010c8b680d90fe6437430c8553037a38e471a85870a6643ac21f82b10cc606bc1a4821b064d00060158edf00021fcc86e87ad0c163c9483e81370aee43441db839aa6f343a497a90c300563b7c00d90510032) (ReplayFast.packedGroup 6 0x4b4e01483a7002e056c0ae815922da36840f3820f00a606f438d850d0eba46ec1f783fb25a634d28b4d42f22d1519e67b814d19fd45a68b49466a50318b49405467870600ac190815b062e05746818ccf1b8a005c0ed802728ce38748b682291b42083c44f80cb28b606f4286943aa8cf009c0ed815b02ba187411e92530e9e1d741379455841e50ae8b68da0a66b056c0ab82a901ed377e0f88ddea5eb33cc6e68dbd28e63492945c24f287d46e62b585949c770c5c1b24e138ab646ea3fcc1e703e2365232ac01b002e33ba05cc02923724a2a015d4310172168c01583a10642056c18b831d095605742a3916d0452384c6558cbb041e00740f492f5074a0ebc3a38cc719961c9c2b78221266a32bc065845d22be1fe41ea852d06f2179432a864a9c270ecc01540b982b605748b6802b02ba05641d98cab19ae32ec30d820f03d24bd43a3875d289209bc657823501a202e26a0d42b25e900ae71d81f528da00ac67f862928ea50cc6778535003651dc92387b30b0e15442aa94711a8100ae0ad815d22da38eca36802b28aa51ec709862928cd51ee71d802b28aa51b4a3d8d9ca8fb0884065402b802e07d40ae81590aae00a48dd802b26ea0fbc6d48d1f2876030c1258d90a8ab07d425784a5093a12ac9a3802b0b16009c0118dff1b7a143c6964e1383ea00ac2c580270046384c6e094551a6151ee0ac83b7121951e629385e4a8cf07d410792f500561d1c01180250eba09bc11a9467287e3462a3bc053004a519c676547582b605748b68cef19f63c160148f048fa700d43e9547380c6410e1f99042a8e311741cf546f83d24bd271dccab02b6057471d546d82b605740a48cab1c7745b465d81e925ea458c3d7815d02b645b465d81e9014535060fa8d131b6200ac2c58027004638ec6e994551a8151aea3585710ada374aa35ce3b0aea3732a34c5a323b1519e0ad815908be04822c4c5550b11483e0ad815d241d4a5e0ad815d252d5196190815d02b215942b5824f0185518e29085e4a8c314f42cc545f976a1b6c5db545d82b6056409041a78a7218840f485570752069a8afc06300f9069e8af81a688b300a4310853103ea0eb42ab8458a8b70e841d982211bed516606888c4a8af0e9c1d88df2a8ab05740ac824b0185514e8b1875aa8a31d741af8272a89f1d7c029544d997650dc0fa81cb0ad63682a25cce9025a33b2a24c23f04dd511e2b581caa88b08f42ae802704de46fc0dd5443a88608fc11d8dcca88712bc252849d09563494a20c23d1a7950fe0ae8159018550ce0ad815d22d950c6a19815b02ba50c41088215287b45b4677543b82ba0564061823526a9475e8eb8052a8630c5c190822f285e056c0ae916d002a50c44119439a86a0f1ca1bd43703a2079c65f54379b22076c65d5435a86a07a40ee8d90a86b36840e88dc4a86305740ad80150a3e12bc24e9430a8670c5c190822f285e056c0ae8d071b9200540cc8da5041e0744411543187ce0df2a17c15b02ba50b60cd8014a857458c3d78584a85322740c0888a8f3b132c1a2879ca84f17042e6852ca84b1a6c2d484b0a847044c08c8014a84311b423884150921507e1018250a83b172c2df852ca837195c32d852ca83313c408d817aa82f148c28c8664a82b045c0bc5413894e1284235541190fe0614449540f8a3214842f28634921b28940c3890c885b12e432786ab235e10b2a06c5a507a5502e1a586b6885b104423b842c921b24345ee53ef86b24fba9edc4d327b54ff626993fca8133a3c82381e3202d44ae895829a8ccf149c333540788221dcaa02c6f3280717fc3685311a622093aa00c08f225d4ffe26284eb0dde141a9fec34b02d905ae047816a983f131460f53fb8aea07229f9c33f0dfa0daa9f8c4e706b219bc9f853e98082071a3cac7950fb94f4e1ac84e70d894bde3788368927715240d8433186624bdc327873b0fc64f72486ca2512764fa49f9833d031230bc4858b0b098e38e49ef923f02da243460e8c3927a630dc19984bb0dae1aa43eb87e5278e309a60fc6fd226d2436263833d0b6e16e448686fd183d4fe625d86a8a7ef0704183420b84160a5a9fac33906d54fa69f493f3944a06044cb53f1821a1b1c9f7d0fb02ed4fa651293ef27d14f4e37e93d30d6d4fbe9f68c34a5931bdc96453ed867a4fae37f836aa7d30624617490d8b6216dc2dc9137121a023c60f53e78a9206ba9f2c4c32595473e26091cea7c71c540b253e1835e15342a486baa7bf023c89a53dd8b7612ec35553db869644da9ecc7e527451e8625d87a0a7af193c9d853d589d2141a9e9c5070a1213a421d848ca7a313ac36947958f2a10b29e7c6750cf6173c2e1852ca79b15142ee53a389c64e8a9e5c32f0c9e1a9a49dc93b1449114e3cc8452a0630d2481853c98986140a9e3c4e506b24e8a9e2c5ed0d894f0e0418014a78302442ed938ca77f12841f353bd8a8e0dfa9ddc4a707cd4ee604880d0a76f1bcc28453b589d61bbc28253b384ee4ec619782990d4d40c62629030a75f152c1be53ad8ae207229d5c04104a11dfe28b877ea7430d1c9d053a9883203829d3c1c101620932818c6f920614e9637c8508a74717ac36253a1898e41f29cfc4e5013e05da9cec229273715240d9539986764dda9cbc33b0de20daa9cac33b06d54e4e20a8468a723023489742cb836e)) (q (ReplayFast.packedGroup 6 0x474c6578043008200fc655826b22d2084a135c53d197e331c19084a5286e06c49b78cd7049e08f48f485670f2216541d086330ba6338c36883ed16e64cf436c8b708427054401591d3195e00fc65b8041197e010c6638021094a12ac11c8cd70aca18b42d18213199611a42248923016249e2109c1511aaa0e841094239847a4b54929421382a200ac8e98caf007e32dc0208cbf0086331c3dc8f1f19be335c2b3862d0ef5058e058860882a300ac8e98caf0086331c0208cbf0ac6065c1b7803f196e32a46558021001a054466781dd04d608e411e823719ae0e943dc8cdf0ada48a42d885a30a8e49342968cdb0c7a14cc98187af0f5a1ec48b185170c16468ca37827924e247841c58cbb19860afc16383e908864cd42d0877d19661dd4671821302c60a4c1ae86a3066d48a665584af06420c5c24e822f19a60f9c10a83d728b109ae657826b199d47a665b8cbf198e129418e84ab19be0bb4238845105922cfa135c041197e07740108043198e158c0dd874f0eba48a4669815702b245a413591e9016222340c18878a3d3055c0ac89cd030625328e9c02b23a6331c0238cb7009232fc11d809d064209348f45229842a18841375169841245a28e9c02b23a6011465b809d02b2032c1f78175112d47a604e8159018e05d444751d3813a0c8465f824d047646760ab8159018e21ec0c0888ea2d3083c49d8cba9c6f504447f4d998a3e0052015d42f005520fe3198594885b03ac216402b907e00aa673ccf70029209625784a5093a12ac67d820f268d00ae18b8321286608a4a18824d104a00aca218837286a339c107947099df34d411d8dc499cf364411d8d1e906f168c93d402b904a0c841268837062e50cc114802b109a149441a820f26163662426c15b02ba0052412c321049a50cc6798ce719de074411d815b02ba209400a4837a8660c8441f824d106e33cc6738cef03a2212e1f7823b14d520de190883f062e50cc11494310642093441b815b02ba4a5c00a85291096510c93c9435104620ac10783ef1a3d212e4259439104920de0ad815d252e0054294883724f2510c41a884d041e48a241fd4330e3a20fc71b515f90f222ac03d889e9c6f056c0ae8015286a33de0ab8159100e060440c4837862e0c741d083a507464ef46d08e0b086e10e41078e211ab20aec14a8836907f50c4015853d28ca18b48e9471d86424a2a2afc3c90b3106961478a528343076c2b191ba805706840d2883f0abe0fec1fb83d5005645a48af94310642056c18b815d02b245b411492bf19ee1c746ff83f11a5a030ca16824e8e3b12bc252849d095605740ac802907da0fbc6d48d3d03ce083c0618053046a1c7267bd46d19f520fe0ad815d22da19522afc1a522d220fc67d83a703420f54a18802b22be14f418b849d19ee15442ad85630abe342c6798d130b4618b40cd91e9231a177267bd1bb03b6079c0f88cf319de33dc9bf926f289520fe0d2801703420f54015916922be50c4190815b062e055c0ae916d04524afc41f8e370c3a100c6d48dff03ce00a48dd850d037920fe0ae815b22da12bc252849d095620fc9a3820f163d20fe1ea92bf094a18cc368815d02b645b40ab83a7163e083c03d8da91b6a51544d486bf286e1fe493f8db0834b06841ea802b22d2457ca18832102b60c5c0ae8cab198e45b41148cbb257e083c8ce41a182b605740d281a122da32ea392c72500f906860d28cab22d2331c015915f28620c8418b84a5095606841078229107e0794a1b8cc324de49fc65b847119be11449b78b1907da335a41fc3170642068411481a51956083ca18802b22d2457c29e815b02ae20fc65992650c5a159495f859306e203e2932ccc702b605748ceccd707da20f400a483f862e0c840d082291956083c8b48cc7107e335c1f68a5a907f0c5c19081a1045232ac1079431005645a48af853d02b605742d1862d0aca4afc2ef859306e20f0c6658015108620fc315842719c61ab466d4d558a7a46720d2d431005645a48af853d095e056c252849d0956057496983a1074e515c67d926922da35549a381e7041e06949328dff233b18b48ce526582ba056430e944904de499469641a5802e1d6c392916300fe039c0d252d3a2d2056c0ae92d319f650ec0f3943ca8db0fb4685543b82b60574a1e80290036014c38b91a3285e33cc98c85632876339a969d2d328da079c18b8321034208a4a38c15b02ba208c00a546da2d212bc0ad84a5093a12ac0ae9433268e5154a169436a8ab00a400b80530e2e468ca179454a89b18741f68408a5a7005c015916922be056c0ae820f25a61c5c8d1944d22da12bc252849d09564d1c6ca802928aa49bc93f8d6d0f6e36c2a2ac029286e51b2a26d2d30e2e468c107801722d207c4a2a944d286650bca36cd912632158ca1d8d1ea89b083ca265455a2d25152969c20f22d24b4ca2ac029289b50cc6cc52d3841e005c015916922be014c0ed81f125a636f46cc8dd924de4dfca15cd77025a3552969c265041e00ac8b4915f2862056c0ae92d308121e2c8d183890ab645b49b78da8a5a7076c107815b02ba0fb41f7916d1b2236a4a26824b1a3d35866d48de726fe35828afc15b02ba340ca2a8d03199e37dc0ad815d28564b4c01483a7002e05740ac81e726ea014c0de8e1d0e321434392915f1a6a50ec061824b1b89) (q (ReplayFast.packedGroup 6 0x334e22883ed18dd20fe29e883e967b0c8497893ab24fd280622586bf1921215622383ed18d520de42a8837199d21960978cec90ab21546e281d51b4121560f181ef1b2120de65f81d7197501e642a8037064200ec126803d00f20c5c1b2927b10ca017c06688c7286a20dc6a048c78a9208940d8486590aa05640ab80552851215642a8079062e0d9419084a5093a0c74a199297241e017402b883d1246141c28183c9090e50d493581cb05d24ba4128485582b6057401c943310aa50b4a1a4855807201e418b836500ae4adc41e936f1a8249ea289c5131b3920f6062802a901f09041f9826b967a27d203cc079101e00ec01c8d7103ba07446be8d6d04d64662407c07900ba4a5ca1983c7286a1cbc6b681e91af91ca60c088968c1b056c0ae8d988a27382c0eb8dc080f301e4289805d109a066ca1c45138a8e03fc19084a5095600dc01d803d049a50e4a1a936f0f2211c403081d1288634946de8dd319b610fe2288b6880f315240d981b105520894015803b04d601e2188c56d0c1109ae1e3932d0baa166a118cd4111ad01e68cf812b03ba3532032c60d130d001e0328d3904d637ec1f78231000e341c03c8da50642056c18b815d02b208ac0858311121a01541e380151c3207a4415431180ca34e41358dfb07de08c403c8da5062e0c740ac83a507463864707924b24d238bc15d8d5d052a280442a8175109a00e46bf426b84620eec01e928a8463019403c80071a0e0c8418b822b019e042a0dcc15b02ba066c02480148143471c4c3406580f2001c683832102b60c5c0ae822b021603146698065008600540cd8dc90142009c03c8da503ce006c0ac890d00a60ee49238e190f660c42032c15b02ba37ec0328dc903364e2a032c0071a0e0c8403c83170456042c0628cd3074e05644868da50036074401a80530e2e491c30591a30f6601941888e188217055c0ae809480f3056c0ae916d00f209ac6bf4079837237ec08580791b920c8407f843f1a720fbc1268231239910fe01b812f19a509ae0dc8dfb021601e46e4803f007234e466981db088908c6190809d07de08ec025824d00aa2d5a0dcc0471afe010c69c803d19a6042c03c8dc90642093411d81db14d20edc09b8e0e8217042c66980a187660ec40dc8e191c1e35fc93480a0821750cc1d080071a0e00f46fd83a5074638647079199265a02449194079a866010401d8049008a34e46698dfb1afe0fbc03c8543036615ac13585431afe37ec252849d09564dfc15593591aba38bc2208e0f08d211242138c62814304b46ae407999a638640fa8dfb07de05640ba89d6800f01d40038d39014210fc1188cd303b608c466980071a7201d4a188017004e014c38b91a30c161c640cb84af093a01d41f3815702b2010c01f8dfb1afe0dbc2b192710716043408589d5126201e4386443f9b92010401540a18462334c03a80a080cb05641dc83c31bf6383c2b1927125ce0e2c0dd82bf1afe110c11a80648463001c69c80752471001e257849d00ea0f9c0038cd304620fbc6fd803d109a0eec28f837c8463001c66984af093a01d41f38321062e055c25284ab087e00f401c8dfb1afe144c463823122ca0f1423493271c1d144e01e8dfb02b20154486932d074a386221fc4af093a01d41f380750642056c18b815702ba21348b6880f10ca08c403d883c800f0274257849d00ea0f9c190831702ae0134003802b045e032c024924d1bf5042602282d9038d001e6e481db00ea001c050c4af093a0f9c1d383b31bf638642a092d6800f018c0118dc9014235fc00b843f0e2e08ec00340a19b92008c05081b9087e1c5c8d193191bf6144c30592eb057e0422289c5590ac2386471a83b908c906e61d383b3076237ec70c92371c1d042638b91a302b6056498c8dfb008e047a052c2410aba0fc405240a183b63722003c1970e52182c0dd81b90142144c0848006a5174a5c1cd527b82ae056493cd25b24cb262c0c3893ea4b706340c08a14a49b0fbc4635239806e50c2914c043287d47a61d3945aa3a714c40f18586a1e3010406148b39132060444347758eea22cc87851a9897e0cd43544d8b821a19bc6c5516983b63732878c3210056010412780371c6f05646f1c0d1017d36e669a83a51a59350643d8cdb87e20fbc6ff492382b6057400a815702b2248c40681931021248e0c6890f8302206a47dc0492471231e44188c700f6243a447d0f1111521ee25784a5093a12ac69e83ed1a591dd645984a50642055c0ac802b04a2248c01d92f101961b4c3ba88fb19b6234c43d8183111d336e25784a5093a12ac0ac825d1126241c04f85f11a7923ee46b825d11f5248e19088b304a20564066944311a6061c44748b3916603344914cab87de29aa654cd3503ba34925b9c3a52661248e31784a5093a141c0ac815712462dcc43b818b110d2dce0c881831131248e0ac81571c6d22ce316802b008200dc0a8877b02ae056406891a88efb056c0ab925a8ef7076c0fa8dc48eeb056444684af0642129424e84ab04a222b4450809f1a7a510c1f680491a5918f60ab887902b222340c288b28b4315646a0435da8de0cdea29826e858f08ec528429383e236e213cc3a726e909ae09a8de282a30c5c1908151045e32ac6698215095e12741f3821387ae2c5a0a8c21302a2187466b4151a6de0542109c1510056) (ReplayFast.packedGroup 6 0xf54015802101aa000c35f8007077233ec00b80530e2e1c6c305878d26de06f60108dff0c3a494c2048dbd0082350206ac00301aa005c00c81bd0caa33a4934937f28cd06f6003800301aa006c0de928f078605246ce40e58c0a1774072852c837b231c00340d5837a03541c186bf000e143446387831a8200a435f8053000e055c0ae863d0aa514363a1850d0e3a00fc8dd83ed025e360a286c7430ee906f6003936f000503962d18317093a2804364918c81ab001c001936f00521afc02987170c161c64015836f000612bc252849d0956039430d80450eea143428a855b1a1634f46c181bd00c61c3406a81351ac11dd625784a5093a12ac8dd83ed07de34f23a1c55b0ac6373230dc38325ea510c2cb45538e321c5c8b191a3071214342ad89871b5106561f68e1280ef13ec563402581d603a443e4003800e01dc00183a1251d000e03b80030d7e001c0ad815702ba151c1f2928f0702026c10482251b42006c0128dc5033606e400a8df70042010402280531a6a35f438c871722c6468c4c392bd0f6e14ec70e8e2528d61fe2012c01b009a009c02987190e2e458c30589870a1a14ec3dd81bb1c4234d411a843724520f2a001c077000e0f94001855300ee1afc0ad815702ba026c1048025032a1d2492380530042339a012c00702ba055c04d822503721afc6c8802700a61c5c30587c9004a3c922a9c00300ee1afc003815702ba006c0dc862907ca026c10482251b223c248e280258f2608d4914400380ee01340038003004a006c00c83e502ae057404d82251a92151c947838108720f2a012c6bf0aa61c640298029004e008c0128d2d1b7a35dc08782d9028e37622a9d163009a1afc00384af02ae129424e84ab02ba151c1f2928f0702026c1e58437041208940ca93471b5a00a42ab853300a61d7c981442b82ae05741f28096882706543a18388800701dc209819b00061dd46ff85530c361afc003815b02ba005421580210fe51dd635f800702ae057401485572376014c38c916307da1dd41f281950412026a001c19b000e056c0ae800300361dd4215904327161e4a215c4af02ae129424e84ab02ba10ac9a3477582ae05743ba479382ae05742158d1e8f07066c020884c8ea3089404d4413882601dc3a88dff0d7e001c0ab815d0c523c143bacda9085708942154751804e1afc003815702ba186c11c863d841210ae1f2809a882701dc35f80071b7a373430d8f05118e364203bc77500ee039601583210082093c59e407780ee001c2d1802b0eea00fc020877b0d7e47a407284131bee37146be87b906223892209c77b0eea47a4015803f00421afc2098751248e1e0c0298017003233ec6768ce90efa155c1f58cfe88271afc3bd877500ee47a407280070b4600ac01f80410622104c6de8d77246a3812209c02b0eea00fc02080210c52341a072c02b007e010401082350162104c6fb8dbd01ca3c92209c02b0042104c6818dc5002e158c9aa44138c5222d2072c02b00421d449238053002e219203bc0070b4617a40158775007e01043bd80210d7e18446898d25144e334c11a80b10bfe0e9c35f802b00421dec3ba8041007e1844513851d00ee340c6798cdb0aae3c94320860b1a1e1eb4299858680ef00ac3ba809d0ef6008402686bf002e014c38c8717234601dc485877b009a0f2c35f80070362175497684890c7901de1b7802b00421afc003815702b2476c44f888d22be22b445487f710f222ec03b84e50ba20dc41e583590e1a22e4457847301ca12fc209842b0f261cf43f281770f6e1b1a692c02b001a001c2a3852c9a27184435f856d1a0e37dc67d8dbd1aee381400b83b323ae48d2683c6bf19b6005c68383a71b8a35f43dc8e249a0f0eb48744cdb9a0633b46798d13075a1ee2669c775167b013471b4a279bee33ec00b83b321d12806252831d0956192c35686ce8c0f168c364862f0c0d1fe65138e208eeb01343ba477b809a00ac02187758d7e032c45b46bf800e012e02587750ef61fe4463802b009210fe02587750ff2231c01582930ef601040228321094a12ac0fa8df71afa34d450086bf167a094470e84711c4a08fc21f4a0187de37da3fcc1f503ce36823bac04b00f2054466788c703d232ea35fc04b0ef615c4149872f03ea079c6be8da10a9206cc154812d1ab10a4e0fa8dde80974dbc35f88c700f20544025829303e2379a149c0790d7e231c0a8804b00560a4c0248a0100821fe41f98774940307c46ec47f983e234a23bac6bf118e00ac03c815100960a4c02080cb1239012e02585670ff214f435f88c7005606cc25284ab26de4aac3c8883f0eea1b44180868507224d64234404b80961fe603c86bf118e05440158045008e00fc9b7916914021fe40ed8dbc9403076c69247f9805600fc0228321049a0fcca2180c711ad012e35f88c7005601e419081590ff215a42b585650096093c6f1429383b60a4a3fcc31d09561afc8cc853d036606642ca85c30baa14b4325865925d91afe29e8079094a12aca1b856b0ff232ec0f28cc324de20fc65b8ce326de335c59e86d119be1afc5009353198e11c46694a0199be32dc25284ab08d6280466547f980f250dc0f387f90ad620fc6da926f1ada14f425284ab26de2cf46d486d11b621afc66d935308d628046ce4cdb9b6236a46b684af094a12742558471268e))))) (q (q (q (ReplayFast.packedGroup 6 0x324a2e0c5c126d935762ea822c8d73174435c4d598baa08aa6aac4e3270135360cf8cec9a9317fc8ca4d41892a4efa69ec69b04020c9a69cc03700b534d60ad827d220d340e05b8d029a6343fc0338c1e9a5b0ba4694c045039534966448477190534860368c1e9a3f197c15b4d19a84605ea689c5a30455343e28c92ac9a170c6c18a8321198d341e18d83150569340e05a80149a0305ec8ff812499ff081466f4cfb84fe192a679c1b1056933be2db8b1299db09f400a4ce98682441c88c827f0a591c3601d870c90fb19ec43e479389a20d0c3c9816d0ef6179c673c0ef0029337e1278cbf04a1336e1e783d1040d335e24e84af02160f9a669c09902dd331e88c8d21064d32fe020926a997748040b74cb784fe0c9a659c51d0a321a1a657c3272232080429649238682248a655c1ab0459307e0bd90ff167b00fc05e4aab801e0492539c6470a59289e01d81c6940301b410349d38c0e0c448ca4923845622c614e8326911b1b94649488789e61b4a301c6030a5921f633a852c8e37133438d487b84024db243cc3430f2521962da93f8909b0d0c0b6484b83fa08aa2fcc5f90bfa14b21f5c56307d50eae2ac91d281730eac05c483d898a4f02412c3a525c91fe60ee93128fef155c98147f386ae4f1229dc5330b11054629d8150885b0cbc216458b83d2162a3bbc1ef1e090b5606e82d48e5b00b439646938d261dda361c4e70d851c661a987188b2f00d42cb47cf89724f2a3e4c33f25ed118e2b784628f770ccc9ee47b7868e41f23c9c4cd26cd1e1626293b48f07077499c403380661eda3bdc15922210c362a4830c8eeb152c9704753867e307a3a7c4d328151d0e1e3932c8e3b01248bf471b82da05bc03391488d870d64361471989be4cda386c03704a519566808cff096118f637d913c8c3713b437f85068c0f13cc3674553a1fe243228ac24f04a2019c9c5450d8baa08ba27bc4471e2510ae268816e87c3176c35c430d844a06ba168c3db07c212c2167c2d1061a0b3a209c03922dd0fae1f59257243d102672881d11c9d06f60818107141906ee2a29276837306040c4888682a30a540d440a5a5f606ea03bc03f0185000e0038003014a05440dc80772522331a03bc0a5000606f4657807719961afc0ad84a5095605741c183ef0746111465f819b002a011465b846908922aaa0dcc0a5000601dc0a8800703720f2c94741b9800602946678629037a32bc0a886bf000e055c0ae81b9197e08ec99c874f07ca1d7404d820904dd06f600180a5037a010c6638077199600fc65b8449008232fc2b184a5095611a401086bf000e12741d18f1f25ce1ee466b878519be1d4c2b68597046a181c2808ce309ee32220dec0770006029466584a5093a140c27c815b02ae05740ac80151022060440e40a5837a029406ac03710790296190800700ee0354204803b049a00f435f80a51be634c44258dc0814b001c06a8409007600f41d08007251e00841d086bf000e0e8c1d78d2d19f636f46fb80631aaa02946ff44098742102206ac1bd00ee1afc06a815b02ba339a06ac321094a12ac0ac803d00aa00ec01c824d08d229a44e980d4837b001c0de842b005506f603b86bf094a12ac01e803b006e00e42348321049a0564450888d1162040c06acd710476346203bc0d500ee00f41df928a81cb02442ee40d580ee0edc00180e502a101de001800700ee0354947815081ab01dc003840901aa01dc35f8007007600dc0de8dbd1a5a4ce411d86290e9e1d741378547251e08240d88824837b01dc06a8159074a243206ac1bd1bee000c66780770d7e001c1908409007600dc06a8db9049a33bc6554409a51e00aa03bc3c500ed035601d80371b8a111469a407780ee06f400186bf02ae0564667862921d501de204800301aa32fc663815107421afc003854707ca3c7c1c08cd7091218bc03b8ce281ab035435f802b00aa22da06ac6bf000e056c0ae80d5018a0154209882b0029104e18b84a5093a3504317836b0a0e248a204c15b02ba066c204803b002910260de800302a2333c663855703360e8435f800702b6055c0ae854707ca00541c0809b0042010421c8209044a32bc6598cbb07de007c209423187da2ac20dec3c30b36000c35f80070642129418e84ab0c6618b436881bd0ad6159c12780e50056054401b803908e20bb4a218159139a29cc5368d8b14cd06f6a30800681ab055c0ae8095012f175404b4003800e0c840ad815d009a000c06a83a1037a14340cd856b0a2a10249478015008209440658231047e21ec48e451587424d02286c007000603541d08d5501aa06f4a2b8515081208f42864515874e36f2286c00701aa06f4190824f0742000c026928f24d200ac11880cb007e0e9ca15423182b202fc1184409874e37fa0dec003000e0c840dc84090056010c12681bd28860c84126804d2339102606a83a101cb4a3c00340d5881203540728007251e000c1e181491be5102607280032522001a0dec5690f9d03963bd86bf01aa00ac0de8021001a001c001853d009a33ec00b80530e2e182c20480411b7a494c6ff85a30c5a15940724409864234b4065936f1bfe35041289292837b0f540158007000601341908409037a06e4021824d019623549409442837b00ac01080d500061afc0038cfb1aaa005c02987170e36182c3c681bc8813) (ReplayFast.packedGroup 6 0xd640bb4d6182ae378c24d8e049aab1b846b04b73805e2dca2f3c1570bcd0da619e8368883f0d5c6aa4151803e0542142c285083d118e0238462a8eb0c8400185b1062e08ba28ad1c70a291fc61a987f085d703fc17545f5807e17d2a39ca23002951c60c4818f1261516622f9458a2031f94880546ba8d6026aa08c19b282151b60c78946a0db0ad49a882b29e5f41b4797823d1e811a9e19986a6a8d7003c07c546783e607c40f28e8ca8cb002404d54638a960e02a30c437056d516e022920ca8b3011c1ce54578aee14b2a2ac3e50dd5514e8a884669c0b0d041548e04a7f34fe476381dd1d39512e28c839ca8870d1435d543f804e1f9aa1ec0db01f150b60cc942ca877134c35d543580da0c9a2c5c3b30b1506e627a81b894471064511465984fe1962a18c15923b937366e681f103ea3782a17c68308e150b60ce822aa85716c400154118aee509a928c54524a21792a05c53f0a860ad29fcc1db03ea41aa138c027047a076c2ae8270a7bb15041bf4e25868a389243bc66f180506e60dc818f10ed4f661a2941b0d754f2e1618a84a78b37fc9e281dd03e63a629e2cdff1d3e076475753b584fa4ed29e0c51d28f14ed618f827f1b794ec61a18d4d056e0ad40cc8ce6a7574eac74e81d11d154eae0f381db2025073e0e7817aa717459415c4a2384fa288a8f7c51928c5196632c91ee890311e42408c2ca703151c31a537585720adc1a081b0995f0d0465753678136034249cc1890326063c49c49f384fa0aea4e5c9cb13e522c601e805a83ef0a8c45841ed8d2e47720f0d36703c24dd40eb81ef03d907869b381f703c207b29bace8703c6403a9b3d36726ea074c0f581eca6eb41640ea8eaea6cf409480a81df1d194d669ac936703ae07bc74e53679d16078c8095359a0763b1c0ea906a90ff064c0c7887ea6a7152c32f534186360c5415d49e193c2300a460c03f0082379a450c8a111814cde1a1815719db4464676832694ab00f406748c191a6230499b8a54a0db08fc11d906ca67b148c28c865e8857023c21549f393a227cc12b89e4a6730d0c0ab8527140232da99bc257114d278623a8bfa939b06240c98892939727844e682591395278612e826313c13c4e17f82f51149347e7898d1ea66b11e423e8c7e91434cd445e826311412aae0048aaaa66b096412e889e9183095c4605331899a1eda993c18113714c669cd822ea62706044f5530b8fe6447c4325303a23e1aa297dc32705a6093297bc54d0cc147f6266816ea3f700fc0904287850e0c9a707c1570d2e0d2c88c8e0e85c30b74182428785c20a1a7b9d2371b6129ce53984b08d8f3dcc7c081d71ec90a1e06e8649050d0b2e1a9866f0d8e47ec165410d821a47f268cc4f11a310be617c8c0aa49f0d4c36349ad81ce26b2355c4f1249d0a6614c86aaa35715cc8d54d8383f60cac3844cef84ee0bcc6c146ab865e1aaa64ac00f01f5316607d93fc98ab0d2c1b54b299652316459685b919292ca659485b519dd2ca662a8b2887c30d241f052f586920c9a978c54b0cc94ba62a485dca5cf003c00580bca5cb0bcc16646a58fba1a92322c6450cc1107e20f864aa5c314942948605238d4b5e29285290c094b5632784b901d64ec2363c4df0d8d26b607589aca5a70cbc43252bd820e47f2359c5d10d654ade2b4852c8f8f09243e352ad862a0d92949c0eb1f0947f61a9866f23fa1c62948c1c104994a2e0fe9281845649fe2a181b2a4f7150c1164cbf8ad632fa93bc4bf01da4f5a93ac5190cc149361a993a2a47314fc33052378016015a919c3450e9e0da2301cbd7193619bc64446018c02180a679c34519e61aea914c251049e01048f6521f868a197426586baa41f015c05b803902f1480e291859498ab16ec62a51e9871e0f2a8edc3f10d89475e10180892691474e29385210d0d47360228252a38f06740cd824e8d8f19bc36351bb8d3649d28cec24505c9463629085de822f045c0888014a2ff45ac022824c996f1a6465b516b84a209348b4c57124d522364468c0a9c5f13248b5474f9c5e1d3a3e3c06d0f8d457e8af8c989c1f134c9ed8e0f0b4646528afcc9b0db6302a888c6410b3a197a886c41d096143ae43c815709a2179c83ecce71099410e26f866f0e3211dc208810708a53c9678981b105653c4e159854d056d33ce15a854919e53c263f786c699b7336c1934f05899e174435d4e51807e047a727c4f1023605fa71bc5730d0538d62ba868283db3a6474281ed1d3d17062fb85c09b8b15946e24e2f855a4ff2712c4d327fa0ab435d4e198b1e18d2709c03700760932707c607232a15b48c64e05844a05c26f1c341053a378a6ffc1f103ea076c82c4dfb9db207a474b4cc38e5e32fc0bc42938526333c0f98cc29bef0d4c9ec4df39d52077476c4de784f60b926f1c21d064d025e04b82289bbf05ec01f90fe9bb31f5c3f287189ba7480c0bc4dcd998a07cc6684dc98072047a6e2c5670da535f66be8ea89b83159c3414dbd884212c26dcc5670d0e14742ca4db5806e015a6d8c039024936b63b482ce9b534eb49fd86cc9b4b00ec81b4da184a209342b88d9d807649aa6ccd0fb27a5364626f87f29b1711dc8864d8382020b326bfc4bb07ae1aa26bece9703ae3b626bbc1070cde0b3a08cc11902fd22364468c989ae309f406b82b29adb19f43694d618dbe)) (q (ReplayFast.packedGroup 6 0x387c713836f005214dc1f6859f0c7e0e24434877ea2db307c48640bb895a16c48b292b309360f9c048826b1215024e2d8949d256609ac25684a3093612a40cc94cf07ce0244045809326f645b405d91ed0aa502eea6792b3095a126c2d883e70116024c9bd8437087243f4048826b094602ec2309492817752741358323094602ec12794210aa545b6a4e92b5072a117c511916ca84350841ca80bca843128c59e94208177527425181990aee534402080bb2841024e95994cf095a126c2d883e701160244a4e84a3095206641db809323da534c2ba804108e202eea1180baa9a70c8c251824f017a377c05f51ed8ada11c4a11803f23d9024ea678487076e0f0c95984ad093616c41f3809301160244a4e84a309520664a6894d30ada11c4a1188b2a9a7128c2bc846102fe22caa68d49d0a9e1a6c1918699094612a48ec857504a211c4022916d022a071aa67d165090a4bb23afc1e30ab218a43af54cd847a4d5269cd1531b9523567948d2e84ab07cc6ee41df9bb60c7c2b3856b1c0e077c6df405b8bd209ac191805b1a7236fc697825504822352a65c235047a23ec660535583b6009c9aa54c98b6a16dc58b54c78d360c8c34b8605018215c4126533b8ae2183a974cd3703ba349a794c0371e513ed634d869525d12b5e92a82d922091c2e01783ef267519b636d8fb504e516ce8d1860b06de065c93891df0cda19bc3858ad70b662aa26c2cd851599531654d94b589122b1a915ce31118e34426c2c58f0a5935d678f8e2c95274914a494a9183ba07cc6dd4a7f888e37522bed22b0af923fe34c86970aea0b6c34147338946524a2beca9315161b6454841df85ce077c53f450d8e66053a135c3a122ca23fc135857d07420c8c18c84a325665274104856b0aca166c28693870baa093c69880bf1b0a35d46df4d858646093c1d38cd9198232c411e8b3e9aeb33247008dfd1a57009c30b81db047133366668cc9076237d2666c3a707463332286d2b306460c6428648ff91fe09ac2be94b519a123fe135857d236922ce0dc88b29133273447f8187113109aea62857d07424acca4e916504d6017a59fc3ef11ad09ae19180370076093401c83190d2e4e1c060826b1a5e36fc70083f1167d09ae191824d0d2e03041d2826b1ae6346c1f98d84967f187411d8b6c84d70c8c1268697018209ac6938dcf07de1874407c23f16d909ae2518697018205fc1358d3f0c3a08f41f68b6c84d71a5c06084a3063e12a411d83f31c3e159c1f782ed08e209aa1f9c23b07e618745b642c5863e0bb4251817f058a35cc6c28d751a3608ec1f981d914d50b161628d271a56531c6a142c5901e36ec6ea8dcf08a20b1411f8b3e901f203c6f48e3d298f076422882eaa98b0e8402e5329875e0e8c6fc457d87424ca48c8857ca98308f45385329876615fea5e81990a9e515c6e392b303b64ca22bed4bd074233449599165298215fc298857d19aa175456654c18332153ca2b8cc1293a15bc66c84a309361a6c256832523563384a5e8cd107424dec211949d0aa24ad414483af0c32333421b8cdd0c7e194c3e587af03ba1612533ccd919820c8c12781dd14cd52f60cc85430fa1299e11e8a66a9671a6434b857329655146a2887b0a8af1a6c34c9456a8c310e4a3042e38d321a5c2ba82e30d1552ae34c869729794bde25181990a9e126c34d84ad064a46ac6ea83b30292370c97b83b7295637446a7853b00321ecc923812d00a635cc01094c080674bdc6e88533075a00a4a4e88250fee373c3d687b30ada468c9238dd50066014c6b980191a9e0aa4a61c439240d530622f83989c6f1a6434b8e36a97f0ebc66654bd8ae6117434054bb8766028a106c3b304194bde34c869525ed1d7e2c3875f29194a6638b91a32532477a97bc2ab25ed52e66e3869b06461a5c1268d370c1e11142b78df8a96b0e9c6fc53ef8276356a994d49d0ade387c1048027237d358e34c86970d021a0c22182bf1ac54ade27393ee9ac74ca48ef47d18d361a6495b4613802e006467543b5a93a153c34d84ad064a128c24d8199235615bc1da8e3d0c2600021dad49d0ade18647168dcf0a62009c3e883b5296a52ac0a08d62a96f10dc32f54b59bea38542b7949ca96711743454797896e1e5aa58c2c3059235d2a57c3190d2a1a5c1b287029b831a6434b8dc0a94b36ec6f494a524a552b621d865ea957153c8e154a992724c9e9938a44a94f117c3d3459784de1d643ae860b0f62165c2c285331ba152966ed80351b75528e2818688a94315bc307549f8a321a02a4ec69b0d3206642a7852c9a67370c3c18d32a8ff0cfca3f40a583ba00d4052549b8422261a016c02d03ba08ec0524eef84223bba02dc03b00b552662a590fc9257526449585bb122552662dc85b7122d525e19e8168814b15640524f098be21d0478454958baa18daa49c17b12190fae276817a83a7074c1f551bf8c3a08e2136c035047a494c8df826ca9230f3c1f3548f857e182c938548d804e076c02951df8ac6477aa45cead291304cc7395487867a47f20f5c1eb1d1e3ac40e98ea083d7521c0f581df202d521e81381d520b5521601d81caa907002c07c5481812208b2532c5b914c951fe37e86b6a1fb130424190fca57b09dc95e547b867e1bec35c54798ad20e5a9b6c5c526d91e563e7864f0f2951de02094469c0b) (q (ReplayFast.packedGroup 6 0x126c18f8199235615bc1738629014a028c6f494cd1b75028e0a18dcf014647143d8823f0eba349c139813502823c4c0a68d731a9e370c22f85f48287009c3f382391c7902e69598209293a37f46f28dcb0ade0ed401382391c59016e1c1949d256a153c34d8699093612a402d856b23b202e40a183cb26f606546e682ab0125065695991651e3a09ac3a5836e828702e4014949d00b61a6c34c854f23b215ac019826b034237341b781431c5a231c68680a3002e513a0a1c36f0c5209ac1f68143032a2abc15884370c26515431a436f8066386c70f88c704f234120d0c54f26fa4ad415580b900b652742b593ef0172016c34d86990a9e476401981f5028638b446380d1116d050e014803304f22094299922a81731a6c34c854f00b647640198cd519b2231c1f680d11239016ea4e805b017218a430e8cd10aca336205cc05b0c2200cca4e826b0c5218740a18e1f1c5a373c3bf8567118e0dbc71e8017034202e42008e15078653149bd4143a93a154413586970aca386c6e388c71a0a005c91e935480b709aca4e805b075600a40198697028615942b68e1b1b8e389c46381db014a014c38b860b234649c48ef81978cde2b520a1c029293a154413583e91b8e373c0cb83ed03e20e246dd878126fe1e346a7944d02860f546e183c322c90fa6019854f256609ac34d86990332076c78f8e2d1c3e36148b285d515310eae1918cc119a215941278cd907da08f45ab858f16d9016e135805b0756330466c81dd1e3d0eae2bd8383293a15e4019826b0d2e00a40fa81970756014c00b836f118e35d21d5c717291e4a621b7cf1f1a19065e0198dcb1b9e231c13c8cf480b715ec019949d04d615b402d802903ea065c6e588c7014a43a20cbc1f5005252742b68033046e09ac0cb948c846f15ec2a7826b0032029446380011abe1f9c9be8de4832f09ac61140a58a9e09ac00b861326fa1ed202dd49d0ada17a41b780330aa24ad414492b30412153c135868d194e3304670819703ba00d43f38cc505564df466e8cb50c7e14ec29985970f5e1eb411b87cb0a2e468c328865323be478425c8425089e0fa43498492806752742a781990b6200cc1d5805b19a2187c29b80a5199114de668832328ae15bc660863519b2093c0ee94c0814b4acc2d88323063208bc135854f293a00cc1d5805b19a2187c298855300ce154434a86970706203c660853703ba02942b68587046a33843d687b90b6632e40488b3c901f0eac019805b19a2187c2d8854f0d361a648ec863519b21f161f68c748aa7334434d83230d3232c40168cc10aee4764664863519b209443e2880e80b70eac95985b106460c64117949d04d621a402d85711e52531c30885531a5e37e46df85310059154e02d92b30b620c8c18c822f1e52531c308949d0ada15c41d5855104d6154c1f78d271a8634dc97480350a62161c3dc87ad1a36182c8d192f924c634ca2a9d49d00b615b42b892b30b620c8c18c822f10d20eac95a826b09461a5434b831f0952066479494c70c76154c048808322ca4bb487f83c500aa51cc334846702461c1418082e68aa70c8c12684a30d2e0c7c2548553078a119c92a82ed11de235c48f88ad123206dc3378dd480b74acc2d88323063208bc1d591ed0c6a016c79487c5123609ac61292b30946024404692ed134a19a40c78c7080b74acc2d88323063208bc434805b1c0121a695983bb116202448b2405b875616c431a91ed25660c8c18c822f0a9e126c254805b07760f146fc8df510d22abc0f98ddb0e1e4df47018d57088222a62138c6490d3016c1dd83f111a9016e9599165012222c402d43aba56616c41918319045e00cca4e855104d6128ca5e85650ad6188c1278537078e0eac3a147c587de0fb469f453799923364660859f07da08f43e291e08177128c24d94a2806716c4019853701751ed66828cf51a2a50fc67c4537a93a14dca5e879a8a6f4acc1918319045e527413585370aca15ac2c791650122309c454877f07da076c6df477f83b6373a29bd2b306460c64117804d293a09ac25183cb0c6a45942fe83ab8122022c8b640bb806601349598209293a02ec2bf86230a6e0f2c1d545378aca159c2b585371a56128c25484671b7e370c1f68a7f18d114de25184a908ce380471e8e151b9e076c2238ac0817700cc251849b0a0602ea1d5c54f04d612a48b2937b15323734387937d25b902ee30f92b3017607d45628aaf07f22a8c04888b4817716c4a1092b281274df422040338126187c05d81f500664acc2d88323063221a41174093a56616c41918319045e00cca4e877f0ae202ec1e18dc70c46076c4344033a93a1dfc2b880bb078616c42a892b304d612b4251849b0c2217f401984f509124bb41ea83e7012234c405f80931b8e076ca5c40938a62024c0fa858681271ec43c6840e806702ec04987b50c2252743bf856d0ae202ec1db83c30b6215449598209256a09ac18c86950d2e0c7c976843708720adc31d870506b600cc6fc8e231b8e389c0ed82730a6e16cc3ac4033875636fc0fa803287574acc104826b0756078c3d8875d04e550861918319045d47b630f86151c3d1dfe05d83b7078601342d8949d0aa24acc1358323063208bc31a862310d207d40ed8dc70aea3734387877e90d34acc45a8aaf01224bb4551848907f22b123bfcdf91c46) (ReplayFast.packedGroup 6 0x2cc727472da95a0aca2bfc3390afd1c5e82781dd203d1a4e05990fe8d1b4c0c9e9467f862a0b64126466d806608aa0e6d1b3039a4472329c03306460c6411546518de244f2309c0b3152d16f60d180608b67464c987836a8b2f13cc0bd860705ba0db22c6c08d0199160e1a485d30d6905c61a581708aff0c041b34537867214da0b5c4d102d5154e80d81db1d2514de13d8301056d145e13d830105c914461f683ef1e61124e2748466889f07a40e8906a884f13a423444258a72526a1d5c3ed0b3e0eaa1f9c4c509d214021d5c55b07550fa619d92c4876b083c77c43ab806a08f4966925287071bd49fa436f8a3214842f043258e5a14442de42c381d6039c4ab426b94ee03a44a7425580464d2a11fc60b2346479497540a18052006c05042378a6a161a118c3330b6e12d4354420d8c6a08b458441418282277a0d0d3af088106560f489de8287459404892b28283160452340b9817205041d78fe102ea3cea0a0cfdf02ea3ce205cc3a3074a4372054c36d06ca0cfc38040a590ce207404f884e80b71314a3f4033a566016c01983c522ca017402f8037012702440664033814a527404980b90aea2a4405c869702821a1413580a9017252742b680a50af64acc558803306e23c743a54033a93a02e42b68573014a15ec01992b502863ed431c8fa90175050e6fe83ed1c590506a4e80b90cfe15cc2b68575012602a4052826b0946126c54d8ab1150a0dc455283fb07f216345668ac70f5a140437f860b151e0bd4a5240b9a93a09ac25184a9017205045618a9b071e119a0a0c0b901520294049949d04d6128c24d84a9152215dc2338c2d18d60dc462883f90a06322205cc093014a52740a181a10172050c04980a50a9e06640a040b9841a110c0ca80b882830504a2b8a90834315c45484143841a02a402d803304d6128c24d8a9b03420eec1b8814102863ed4552862f0a022ac41fc8ac6841b029404980332566082413586950d2e384412a862903422b3456a8ad31c2a19b43178e16812702a42a7849b09521c3c04941a18886065405c82311be9065602d83bb269d02e605c84a30936140c27c8c72828737f42238000817317a4052857b293a15e430c805b2566082413584a309361a5c0a191c50a0617c427c8aca815302942bd805b25660824a4e854f04d61a6c34c84a30d2e12a423792ed235a02e48ec85750c523c7423380a915a22abc56081410be24712054c4a30a9e016c23791ad0952527405c857508ce0294976869b0d32476431492b30af63c740548c8b0287128c254846703e605041f683f11bb637d47038d2f08962b5c6bc40a98946153c02d846f235a12a4a4e80b90aea119c95980a50af64bb434d869923b23c743148c69015205067008e3d088e3852054c0a50a9e016c97680b90d361a648ec8629256615ec78e83d5256a09ac0a08235015105065138b6d04ba3ea45f740b9a5da02942bd92b3017218a478e8acd256602942bd92ed01723c74314854f00b611bc8d681dd152236fc6e18dcf0e1e4df41f68dd11152353a05cd2ed0a9e016c8d680a500664acc05c8e111b86175431481dd159902e6251854f00b611bc8d684a9293a15b423392ed014a00cc9598697063e02e40a1814126fa0b9c3148a91159a2b0c5428ad50baa19bc00040b98946153c02d846f235a12a4a4e856d08ce4bb405280330aa24acc13586990d2a197c05c41438946153c02d846f235a12a423392ed014a00cc95986990d2a109c32f81428283355c6af8d690282353a0a1ce031c6239046e881418baa18a422381dd158102e60a08e310baa02e20a0c5330c5202e42c185d50f5a37f46e58001234600d493140b98c522aec63e81dd14fe36fa052c05b0066527495a854f2566128c24d84a9014602941e383c51c3637e470688c71a0a02e4387937d1ac2388c2208d5b25da109c2ea8141028615b47138467088e05844d541439b8e0c8c1278e1f0c3a08f45bb41419c1a37e434d8699094612a48ec85751c3e389c23383ed088e318a05cc05b014a0f1c1e28e0d014637e4a4e854f04d61a6c34c84a30952378405c8dc723b215d470f8e2708ce215205cc1d9253a3c7c713856d1c3d02968b2805b01464acc191831900ba017c01b803b270e0934a63859b1b8e37e469b83f31c3d028e1dd919080b7153c02d80a326fa029405c857f293a15441358df91aae15942b580191c0253346df40b9814a153c051937d256a0aac02d949d0aa24acc104826b0d361a6405c8e031aae14cc00c81f50c521d7c1068dbf0f6247643ae8e0104de512409682351a5e35e416c93e8817306642a79457014a028c0fa92f70c5202940cc854f28ae07d4251849b0d3612b419291ab006609ac013823700a6491c3d994ba814b016c9598209293a153c1358199199252f4a2b856f19a233043148cd903ba532c8e240a380b652742a7869b095a0c94251849b063e06640518cc9198a52f4a2b91ab0ade334466082e719c20b0c53340a380b64acc104949d0a9e09ac34d8699014615ac2bb91d91b9a37e46ed8e010c5251448c040a380b64acc104949d014615fc6fc8ddb1b7e15940f88027237e3802051c05b006652742a8826b0af6373405c88c7014633f46ed8dbf002e18a49aa80270fce08f4703856d1c01028e2bd949d0aa24acc104854f04d61a6c25683250946)))) (q (q (ReplayFast.packedGroup 6 0x364c413823f0e4235ba0e9c69b0d2e15c4125860e805b051400f803303a60834109802d1b46084470d4213806632f41088cd4805b007c0a281d3041a00cc1d9802d1b4e14d400d875f1a7100b61d981f50c5200cc298821122a6364c54c802d0c6a0884691420d841a00cc2c481d3042632f40f4862904e6088431a8a6084e70834019858903a6084c65e81e922a632c4191824d058e3302109c62907662c2446186350442033a106c20d03a600cc34d86971b46386c66886230a72079c00d89870e8e1d243df875d248e09cc137835b046a084c1ea929b2942387a109c58906320df41bd851f042634dc02180670e36026a109c0331b46006c0f380230476014c6e383b10e3a38342418688841b074c2c484ad09360f9c1d5820d1c36341431183d7162a2314a3e8634841b074c1d58589006608341098cac841b18a41d9820c842718a41d5849b095a0f9c019820d0766084c66a43ab8066162c1d58da68b1708441078d08841b0834a3e88c283a7162434d86990d2a151c94785df0bca184431794110e660c8c127858b03ba074a2c5c0331982364c6e7858b19e9074e01985590f06074c65e8dab19e20ecc11e801726a9074e29a820f03a632b23c1ca5714a20ecc11e8cd88e6700cc6d18cd11a0a387c6e387b5041e51122c4c03306460c64114928f0cd9074e1d9801b0ebd051634d8699028a066c0e943ab842a33c20a2d287003e05140a885890b3618443188633075600cc18c831f24d2492c97c82bb05da0c1a1d5c03307561cb46c981db19791cb60e881e719810eae0198323063208ac127869707560e9c54e8a69152a295c2f8853e8757330466c83ab19a9162600f81450752054229dc53b0b122dec2f58b7e8b1317c42f78c8c8a7731bc5b485ed18d10ea625484a308ce00cc19183190b3618c4319824f04560ea46e18dd51b9e0e8c1f6844718410ea61d4853b0a7e08f45348a6b070a29b229fc0331b560844716453b8066074412b8d9f1b66111c1d18b58875300cc17181d11b3e36ac6d98447047a2b7a171ca5b14ae0e1452e41519b7e00cc6cd83230632166c318863303a2093c700822b1bfa08f41088a50828b128c25483a8803f2c1c0a88e2b003e051425184a905c60ea62b38dc105d60b749ad846885c72a6c00f8e09094612a4171846708e24be41d442e385c62b0a1d4c3a719c90bae34c86970ace1a02171c01f1c122a6c1c28ab082a3007c70483a5028a0b8c47f8dd702a200cc6db8535003e38246b1856d0fa638fa171c2e319ca054400f8e09075a00cc6db853524360eb40198db70052006ca2742e382a24914722801f1c12363c3e18dd7074a1ee20a8c03303d236da00fcb070752385c00f8e2b0ad24d6a00fc2e31c8a00cc6db85350aaa05446b5801f22c61ebc314858482a30ea470b91c30a3205441d982ea82a3128c29d9492803f00cc6db801f0d321a540d4815105124854721453b8752385c1718e45006636dca2c845f0a324b3c8e18e431ad614ec8b3815088cb08f41ae43a9875215a471583af05c60ea42bb856908ca00cc6db8e2b0a6a14fc72244659c8a375c23984a3063e12a46c7846b05da112c1648bd4875311cc1718e45006636dc25184a9075238ac29a84650b121eb4305872d1b1e11ac91a871d1bad1cb61718e45075238ac0198db70a6a119429fc5890f5a182c3d791630a7e0524672453f808e05140198db70f12375c02c878328de35140628d1688cb0ea41d78e2a87531a6c34c854123c60e6a171c57305c60bae96c8ce485c711946c794ab026e385a0a2c14519ca051c6f841459be20b8c175814486cf00cc34c83190d2a0c7c1b342eb806636dc34c869505120a3c91c8e42828b0b8c0a280331b6e37c40f283190d321a5418f82eb06cf14fc396923885d700cc18c831f056a29ea171cdf1028a0b8c0198db70d2a0a24147828d1c863b7c6b542e3828a492c715814505c6490c704803306320c7c15a83a517310b8e72280331b6e37c40f2831f05c60d9c6eb42e3a2a6382471580331b6e37c40f283a5153505160a28dd722a61a64251869709520b8c885846685c7385c70482eb0e660b8c9778e4485d7066c34d8699075238ac0e9c56b0a8214b20a2ce17006636dc6f881451b1e0bac70483a303a50bae18f81b505ca38dc6c781b51c2e00cc6db8df103ca128c2548e4508d6112c1754145836a00cc6db8df103ca0c7c0a284651c8a0d9e17393ca828b37c470b81b506320d9c1918e09028a2cf471f824f047a0e8c1af8b44828b06d470b8df109460c7c25482e708ce104c0a28d6a967b00cc6db81e50ada0e8c6b14b07806636dc0f381d119ca1f0c6eb4ad783fa442469a815d002a2304948435d83d2083c1ae4ab78d2a1a5c3814aa3810a005253fd1a11cba04ac7394a6794f60bec547426b858609aa23ec47d157211e455b447d88fa11dc55f49e193c2299a53bcc610dc22f92533cbf708ee2ffa499c189031e24ca4d5c0b3228d255e2788692929f13ac36549198936128c28348d5866a0592433c4f310cd22a618091768fe7136c3f94869811a08a2433c6f10da121561808b06909f35f40ea81ef20f5207616a8326901f47d40f281e903a241623f3c70106d519b6191866c8f9712e420880eb0f291ed60f381d103d23a7a3c0d00f03b63a1a3bfc63106d5073619d81cc8e97) (ReplayFast.packedGroup 6 0x39840958e768fa704fc0a481331cad1efe0a3812f1fa5025e19d819d0332004404b942c8f73130c9c645dd8a52147c87983470bba50b23d7c8170b6e2022366c66f0d991eb626291610ba24efa21ac4351e4640b23cac7fd03061fd23c4c1570d2a0d2c88c478390ba16dc42c477190c61d7e37388728d9b09dc97245bf8b7e1b4424a84a1226e0c542d7467990fa1b3229fc6790a7d1d762ff86d28e9315a496f47479256231446685b511a11cce1289469049919b601983230cda08a431785148e4f13b41714725840a4db2385c0b302f11a2e05587208d130cf42638a870b1605b2339d0ff1bbe1c6a32ac41d022611aa2d2c00f00164ec22d0c6790ce614b22c5c3eb06ce499a2c4c4eb0dee1b3a2a5c4ed0ef514fe27786ca8a6313b4933872102f512a61a286b688cb0b64513406580360754013806525d5088e10e8223064d11662b386490a590eae27580c087531314276834b02da2a1c933817b06cf019c39042eb80860e62172c69723fd0b8e2618506858f1a1c0f68680858351541c0854b0d7509b62d281df80d60f4a00fc3a5265e1c2a00cc0191e820fbc858401987da0fc479c4005800a007c00c826d03be0b04a5382c1058e0ecc8c88cc0858f0b04548831f05ca52cc16394b115090b1e6f781311b190b1621c80fa858346d497c83a51bb604c46bc42b5910223da0efc005003e09b40ef428d8d361a5c99d426d803e454c3e191b50f86007c2bd80051b9a2a6a106d2f90ee1054620884b90f29006600280330d320c6434a831f04da054434b8c39041a006400f800500661a6418c84a3063e12a415a8b9922a6442c2338c2d05820ba414642c18af649146e6428d978a19bc1788dee847340dc17481c6841b2a6c0a8c01f00320ebc8a983a51be9006600f81510032007c00281df95222a6a0d2d11f0d850546002801f02a2491418c83651522128c18f82e502f606940ef83af1bb9077e10682c1075e35ea0d2c4a3093629f44e7818b0a062a0a0a8c4a3152502ee05d815115d616d457741518b7616dc5ce40bb97422bcc2dc8bb2803f08e4002801f00660c8c34c83190d2a02ec0ef923902a252bc319822b058a0694163926905190b1e0198323063208ac53a8a53074e0b1c10892871b350b1e9438dfc834b0b140198cc5197a084c0d28cdc858b00cc1628cc503ca32f2162c03303ce07c46cb4151803e00142a0869b0d3205420efc0330d361a6418c831f056a502c1b3815182a21f44296856b0ace33341d481df199105462928598817708e4002801f00660c6418f836502a20ad41b380ba82a308e4922801f000a0c641b280bb0d2a1a6400f9239000a0c641b286970e0a49a42a0837f254a43f455b863107820bac191824f00ba054401b82c4852300e406b8125246203ea146c033051a365c6d782911a950a366f6828f052a354a13cc53d04e718cc2ef4239800a00cc6d18de103ca0c6418f827320da08e2139c0331b460a3c1468e2326a2356a11cc0331b4616245298211041e08e2136d3510a960acc330423f941616dc50742399a0a4a3c70d41d392664c4c4b34145806607a40ee8d9280ff00cc0f481f5197900b634c86950a9652da00cc3b3297d00160a2801f0d361a542c48019005a151c94793bd264a177c1ea86110c5e074c3e18033064612b418c84a309360c7c254824f000a34146788cf51a1a08f41d78655249610e415d8d1119d60a5459c40058646093c0198319093608fc0028da31b260ebc11e8d9f087205bc6a5816112ed0016050801d041e01fc6e3823d047209bc00287250eb501fe107801d28de1d1c3938465041a10e403f81611a9d08fe0198e1f1b56373c0f485350b41074e00c84a303a609b2016c019005a08fc13984a300b243fc2c4869b095a1a64251849b0d2e02cc06280ab07ce0eac0bd837d10762c3456e8b03022e1464a1185f115ea183c582868b0cde38f2139c02d121908fe01680190946074e01c9492814307a40e88dc6805b007c0a28019005a1624191826d007600f401b8273049a02840e9823b117a084459f8dfc83a7074c69b40a1805a00f401d827303a20c8c01b824d094600e42c484a9014208fc2348a5105c608ec69740a1805a0744191803b006e093401e80390b1200cc34d83190d2e0c7c92e80a10c1e14642b6837f05da10e415d830684db017400c41d3874a34ba050c3230d2a1a5c31a824f0e060d6c13681d30c520314050426d9c3637e470f82110c4609b2139cdc7074a36fa11fc21126523842106c3af1b85074e31a862903a62b8c5b6853f04220fc469d41d3895a128c24d84a904765102050c4ad09360f9c1d58b1515c608f471683d71a1900b601984ad0946126c2548da3005a46449a3402d89460e9454940198b12051400f8033005a00640e980a11b4632f41d981f514ad028610680a0846f155c11b40a19c3633446fc853903ce0e9c05041d38032162434d86950a8e4a3c2ef862f03a608fc6688d051bf2387c0f38278847f074c106d1b503d2295a0e9c033041900662c480330d361a5400c8547251e177c308862f03a608366d18cbd1b3633c46d581f504f1074e1078d05195a1ddc67e40198066084c00c8da71c3637f431487768033084c1d580330422188c6d18d9b076607d429887f70aae00a422c87ad104a3c6c00c853f07de352c691806703a6)) (q (ReplayFast.packedGroup 6 0x34008830b266e202a429c01310c609644294809811e03423fac09510c509ce3fa80950ffa202440592db11fe09ca487c4c1091923fe276922091ef502447b907303aa3b4247bc1ef03ae3a82436c343085511f623e886c846708cc0b448c5a0e241140ea8ece909f213c6be901f03c6413a461c4ad07cd201e403886291031304244850090f713b43d78c1e90bf47542584771813e247224ec771093a217a43ac7ab28a521ce26786ba8d974eb49fd86ca90e318e42d1863a8c8b121c91742a1854219120ddc6ad037502f601f80bc90df1f5407c48698a9e4df242ec51906f902f6a1a80bc846f0eb411b4337884a084419b4857869650ea422c43928a920fe16c82d301c120b60ad93c328e920ae56a8ad30db62a3a414c829126206344e848298302061c4a842238066088a172c4f305c91eb637c87ac904f056488347f385e64af22dfc6dd0fe5116637685be833f067c22c465589e219521d4c78907510f7e2738e0484db0f7c13648258b9221ea40dc0331b2520460198da6900b00cc65e48038066368a118c6e3046120066ef8d008ff7150c8dc47f1955602623cac4df0fe11b1618e93b48d1700cc6f142afa93a0aba336c87906f507de01981f68bbb0d4467745298646342a289c4ef0b421b3a141c2830c950ac6158822c812f49843458a96802721143fa8513108a025c009833b068e20fa009c19d033208a4009808d1001004e41f801310a60dac3368824812f144c42285dd100a14a436287fb0bba025a362c8030f2a1b1497048058676177441f4803902621223fac34910221fd22e9c3490ba51ffe0488d5c8a27211428988008f2b1e54409881a8feb06740cf88508a2706640ce8843107e0ceca1685130baa4e5437f863310460294415882907f220b2289c33b285a16c40018513104e14a42ee88030fea46a43eb87e5100a107c3ff48518d2a4bd204bc19b224e209404b869725ad210e1a38868907f204c43145298a52147c0ce819904520394a16452b8a56218a086c277021920ce0cd8881101b07440f4907a9017202c487880c905f066c0cc87818f0207440f38e98904f1a54411c8250129174e2e9942c8ccb066c0ce8664904310bc8ea481f90ea1b7c4384819a85a20fc052481786820aca40ac6f30c0d201e40388749017202c40a401f87de007a409c18d10292046a15942c9017060c40f48078db621ca3fcc4c323e11dfe275877e8f5f13aca02478383ae33023bfc6f322c11d7e13b92d48d8b056428946658bfe093a313c19b033a21aa2c9c4db0d8914ae43986e510e1144e34b9118893b1d7c436447d8dd221c20b8c4d302e109ce13988351092099c428427384e620e4130884284e7096412d886083d717c404f93f0830b10bc9464095830a149428f8595012a20c442283190336067412b88530efe093a0c2c095106202960cd8199028a02846d1409583360674006819f0022025419f8789064e000c01588270b62026c3a9947b030a487c41781eb06ca0314180824d00ba003401580c5094a12ac0ac819b00260eec1e2811f08d209cc99a847d014a32a2139c19b0332144c67b41eb83360664a1b8830830b02543c48011001a06740cf833f064e00ac04d80030b621d4c0ac8789033606640f59437100e20640c2882c83d7000c19f849d0b621aec28f852b0cca0dc4006805c812b147c29581eb0b261fe4422885706720cf41b1866110660d6c292851f03320044139869f012a0314313859907921424411880b0332068c7b7813f2081189e2d8819b0c76189c3c180e70f5e204a139c5b104e620442db88710c7614949514811902e2044260818110422166276850690af164c0ce819f064e066c006819900ba50e44184833802603da3fcc8450ff20d92417c5250a3e1652408c817031e21ba3fcc1eb067a21cc2db88712572215a34fc21504223bc22c9c1eb0b261fe419c869f1021208e42e882c9023147c0cd852b033219842a988308d3f066c0cc88450d3e20c41088e9703b6407a34fc69f10e51fe61b5859383d606740cf8593064e06640cd943702ae056440c88071066208c0c285b710da1bfc417459386c60cf419c819b0a560664418880f247206640cd8553101e149428f80110b322004068809b06e209ce439885910b507ae00191190b261fe41b188310a52147c0cd8199101e09cc0f545539022154a3fcc33d102a0cf400888010ff24d9a435c0b3049921760c788068b27000c88c833d0672149428f859306c621742cc83c90a12215e436818f1029202e42b880a90bb000c88c8339067a21ac42e8844917b404c0ee903a90bb004c07b8831034621740cd81991ec607747b548818336066438b4857831e215a435c33910b51fe60c0818f103e1c9c43646279f663e847bc8f0b0c4e1fe242ec0e7102920ee813820f1de9164e2c9836d106214a428f819b0332203c139902703a2416a2c9c19b033220ec1b685290a3e14ac13992390a4a147c009819901ee04f4147885d10160f240c785932572215a42ec14b1f292166327886a851f3e0c7d3828f1ed920ee4078830904f00340088157012a00aa412c19d033e0ceca16942b064d20460f381d11d4920264048193031e2032404c811031a217a3fbc7f7027e05240a58e5c8fef1fdc756813d1cc11fde0a3813b1efd1f4e3e987f7025e04ec7aa47f78fa6) (q (ReplayFast.packedGroup 6 0x8a268ec53d24f5346e1c7856708d934662778d6c9a2f0f2c2a091a49a2b5064688c30706c9167628e859c9a1b147428c942e80b3016401c803d2725342e20d86770505342690b84409a0f1a642e486528db31b6462e4d0589e205640bd87d100de115a681c1fd06764e748984d018a32450a67ec15b22b933e6828822c99ef18e4438860e80ff01fc6684be981da25da5f3cbe70db22fa2373ccf90dd21b9c64f4ca399ee1ba437086e7194533e660886e3182d33de67b86d90dba304a67bcc150dc6306a67acc190dba3042678ccef0c0d170610085c0899f133c3a74cb199622932677c46124c133ae61487cf173133060ad910c91cb33040458014804b009444280e711c9339e34b919a99cb0d1c0b648578e3e215a5c8c5a900de0f4a430cb9110c22efa188c3110da12e464308b9099c3047408a801497230bec5c84cdd972e305c3278bfa8b87341c11445138b86173c2d085130c5e221a66cc8fd120a1f3c46f4ccd87f22472664c921125a193c47445d984f60bb22e4c5d90b920252660c01523ce4d2265ec41b0c9532e6007841d21a121461408850996b377c8f34c7f89e231fa418c831194d32c651f864f140932b652686e3148d32a649786d91259226e0c4889a912b062444a4ca783122272646d30d122920c6278883118ff43fc0bd80b50a3d31f6114822d0a7a400a418cc7118fa13c40bd8113106231fc05348319bbe0d1c6988831292d31fe278817b0226377c0ac91e71a6244cca4b849b054931f60c989028ebf0bcc3af4835906a407a638c18f111531be00580fa98c7149431b4c4783860bb261dc1bf049d30c66d687ea984b147498d4c23883e31aa610c4b90976311a5eacbd51755307e88f87ce97ab193c63f4bb38b6a16dc5884b7f80be07825b6cbd50202290a5b4c18d136d021e263808696b30cec0fe929522392d5e69a910902492d1689a91f70112045c42942c7996e0b1a26cc4d918dd2cfe19e87e6967b4fa40e3804502f1215642a945b11512c36423806724cd2c269fe8367225d2c1e261861a85bf0b7c06e8045024908862d08220960b1b541b54b038b2218ea57ac203022d2bce33a86d288b317dc22c4a9d89e22a748c14aef89e2147c0bf4aeb81120052571d13506ce4daa56ec347271d2b5e27886ab952643fa29fc5fb0a7d088627784150a3e221c0bf86ab08e212141104aa389e2460c89793fd153b0d9c0bd4a9b8dea44fa54cc41d022603bc9b04a95952605e2214c429235e1eea549c0af01560052429c5f502f1128654884cd02f243fc08884a10ffa214c5394a91815e505253ec6d5227d29d620980ce94e706749584a51815e29423bac33d0ce505c61a584d3058205c43ba83810a8e215a237c03d289611ba536c1b7059d29a6930912f27fa0d9c54b43e18dfa0f8252ec3cf0129296e37b850894af13a49e44a53887205aa528c0ab033a05aa39cc85d072d021e1a38739010e283e298816c939f131438149878dfe4e524b3c4ed098e141a4a8c5b5235124ce1e480ce917b0ce48ee406585920192431d15f10c61b9c3708ca490c7457c4318c16889f113c45e492b843607da43ec64d0d4d218e36c8c188f4b1e9453345c58b8a0252430c2f305ea2e5a42dc4c50d75214e3fe8d1d00e521265d68c830c9e3262423c4ed1083045c0bd483983b6079c80e48338896111c7e84823904630cc3718c3a9063005407b80fb010e47f2417c34702dd20b613b93d690471b7436b8c30903f02cc12948199fa23f6c2238fd2801b00344164513801a144a04bc00d012d0d9e00683668cf3003433c45a1801a1682298c00d0a61162e006858a8ce700343394689801a1a22106c00d0419202e0068ad68ffb003498e47f5801a2a8a390c00d0e411f460068d188f2700343e84789801a41f23a7c00d27b11c6e0068a728ccb00346734117801a045a300c00d0c01189e00690ea8bf300343c945f5801a340a2e9c00d10f9157e00693ce8a5b003438d4525801a17e228fc00d28451276006941c88fb0034a134273801a506a0cec00d2291066e00693c2833300342fa40a5801a4c0204ac00d0a59005600680148063088c0d84013806249ca006c09508fa003436a883104e6127400987fd238e189c31880a51255004e00686d5002611f400686d5106209cc1328860812b149428f819b106206644078599001a16543198095078e20ba04ac831033a066417f82fd10c6216c87a8094893b003436a885288fb00344188525012a0cec40c882280f312540bd4011898e140a006c01106b6003424e88310a4a147c0cd819d03321654407883306160c2440f847d068a07b4262913700f250da139c83104c6004a008c49d0f1209ca006c49d0ba60254431849d0ba6199400693a50939003624e85d3012a20c43a7855f03360664407819d06160d1431d80790d2a00340088cec8abf149428f855e8ccb20c413186648e9f12742e988310fea1d3c17f882e8e9f127434a85d3012a0c2c1a2819d061250c43a7880a8d67133c359483583ce3aa2409c1db1d2d199604a88311072004c420825d0dc220d43328846900f07a47bb44098812076c0f38f18893b12749ca80948a5707640f28e84893b201c424852b093a218c4098931898e4b2a424c8310a4a147c009883304c6095c2ca86651091201e41888070026098c431492b833a) (ReplayFast.packedGroup 6 0x16961a185a50ffa2a4c0b7849521fd1f36083866f1b15128654884a1015614b4539819d06261ff408b93a8839313ec0e447c984062f8a0bfc347011a37740bf475d868e02346f645ff89e602cc2ff875d269a454412941c98326072226bcaab269910162798d21152d0fe6180903e83931f240e48d4509ae20c43e68d7915363234279821b1bbe2a5c34b861301560fe433294971bc64cdc3398f6687f313cc3ba8a9b07f210146328ba30f9631da3e6c4d71062063c6e18a9b07f231a23e4cd531aae135a3b9c773079a2fba339c7c71bc90fa608381031121086e2798ddf24c22a5c0ac8697067e219c3e487c7103907260e4821b1206135c6d18189068202340b480971439086e0e4818909ae20c46d183470436249446f889309e629a433989050f9623f210dc34709ae20c40469331272205a404b89fd1432285c3e58a1e8393062426b8697106213d41f48def113635b40ab8879272e4cd424581c9113a13cc9308ddf15562d5c99b87cd0cca525c10d8f7318db4eac45b41c98676364c6eb808d014e525c1548cf918fa14640e4844f13bd226e1f4833b03121a5c6b6815718da226c2798a9724c2377c09280dd19ce02f2636d3971bae31b26b6c3e91ad937be7d484d707d206246f78df92619226e202889a9bf3135c9cb8831011a525c04b8c6d94864cc46364def831e222c26b83e91bde37d654b92611be302ac08b4def8312063c20289449bdb498454b819902d137a62908cde9bcb474c4434c69880a31a26b1c08d068e49849988d629bc7045c93042c78ada0b1a6f0c20323b905fe3db8169092a03bc549817e9bbb02341a3882f02d22a4424d80ef23ce50c226bc19309ad333618d8315056d2bd657a943089af135c66644538cde114a6edc1b71aed29d624a8a749baf02343db9497092a377c8b7817a89af135c20290ee9bab02cc6ad4dcfa7222cfa6e0c18f132935b60c78d6c9b773ea459c4941831e06244a044d789ae35120bfc17f0827104c063487790ee2efa6add0ff02f212546e044d79af220c426b8d5b184702cc349870b092a370453aca7526d52c8e0c48a4289af06246118d5b0c7a36ec6e784d707f231ea26bc63d09ae0fe463c44d79b76374443c84d71baa041c38c866f0fd21fac3ec87110f42362c5914dd587f22f426e8c307014d373e7d48a911b2e373c5c58b3304ae2b4a6e7c3f9174a1f2c6334c6d949a28fc3e58a049847290c31e8dbb1922308c3f487d907f22c643d08c6c9b9b02cc8bf870a9b870fe44d04dc19522128408887fd0fa936fe02a80ca9b7702343db9497092a43fc0bd80ab0e412d663858693094602cc0ac91b3228e2d6402285fd24d5308e6118b7c89b3135c26c4db38dba316a418c8311b6636ec4ab89149b7706246d98a2e9b6f16e46094db3999a356c2788693106136be6608c58949327b42dd8a489b5b070c1834ca38bfa328a6d5c1c504a5369e0788d55815a02c400a4cf5976a1e8457846e989ea33d46aa86e91941368e0c7899294cf299c17e92269b3f07f46c988429b37277c0d189ee9b2f0cf4a4391f70ff9364e0468d229a2b21e41834be381360332418c831122a2f8c6c98d1510622a8a6c9c8311b1f063c4ce4d75831e062449e483197c620c46ba941921da1bd46b54d85831227e26bacbe31062355e6b98189153610145234831906224540c78d5717c620c468a899c9aaf20c4551c189145d246e660801490632f8c4188d791aea29f41fc8aa3080a246a551c3f909e21dd4a0c8aa30d5610146ab4d7da7fa1a5419e8157117a33f462c4d75880a20c40c48a469abf1b744df4d5d8e024e52418c83111b620c45f18d5d1a2a06244fc883197c618f45f18831031e44fc6ba483197c635e44188ccd1a2b0cf468a4831831220c452781890daa29340c489ef0f42357c3eb4d7b83fe030a418c83117c60cec6bc8d5b1a2b1aac68a4d5b8312356a6bcc18f1aeb0fe44d34d73831251b26b7c5b926c935b61fc8405134935ae1b5930f06d9210e19e808d2632210a536c2f714d935a605587d09ac7481c0b44d61854a029a655c5cf1955357e3f2841f147116b62d683d293e316d42dc89f09abb063c4bb4ca38b1e18e24fdc27319f516b62d6832693eb26944ba85f1138522364fa85eb13f5152636b930a8063152401847a586b61e923e5c4770f9508de0f782368d9b0d4c36646e78dce223264bcca3192d11be1dd846e91630eec4584d23a23a07f4a3a833b1a45248e32989228d9b041c36645f982ae17e235ac6ed08b21ad26adc3f914711ad61a28d4f04e6125c35a85cb093a168467d4d5797b631dc5d1875f18c92f8e0c98be29aa7062450aca1307f228526a7c34504e61ada4c5c9910802262a6a2c3f917e12f8e5f883f917c9144e2898be307f22fba289c401080a2f7a110c4f510c506ae1a085131a8a08bc0d581ff040208826a5c3450cb61ad25c9c0e917253516289822c9a87066c06646ab89e22a643554d3f8312287269dc26d10ad247e0c48a1291af246c46b85ed123d34e62f68bee9a27344c3074771913a1dc446d40658ac2019269bc1f503b641ea699c1f503ce413a683c1fd0386341c97e4d318bee0252697cc75171217c46504d279a3616522b1d1e704510e362b1838c9a27080468946af97161b8c5c444ef89de1b2423845c78d5e171c8684d2383ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c4b083391f520d5c9c3809103f2033404e824323a2257a4b0c41f0fd61da41b282ef11822e044b2894b1bb625825c0c25712bd2306278918302f602ac28f46e98b061ae69ef81708b0705c443689928443063c0c988c104420ce436a817119521ae489f85828443064c0c788c10dd2064c0c7822111812d8e2f78bf4918323044814b5d96ba20c2460c33902b213d433c892f111621e4879862709a24dac0b78b5d266a122c6ef892509462304342891d0be22d8c5af90d296c73ee46b048c186022304a0a4b5f8cde23ca5aec4d126d62a740b74b05868a2c12431c6d509ea4fd443147cda226176c3e69480895b12b466d4b0f977250645f54893812e05aa32ac1c9174117066fa866509e6377c9308d4d152e0d0c43c93390ce6347a0d5c341270e07fc0488cab0b821ffc27981ab0b422bbc9bd8b0f15260edc32a46e98daa1ba41a286b911252d5ea008678962b4a2463d4b0f95de147c238841d1525224e4498e0f02e12b1695a87fe8ce71a5c0ac82d50ce60c9a143c1590d2e46543038a97050e4982551c277069e360c7904a9f811e0332545c355273d29b637a859681db1f3c32780ed225529765289182943345e41bb8a5c94070c4c17649eb9d6204ec7c142878f8e0a1a48fc03f22e601da47cc04702411bb64f5891f14051ad602a80148ccf151433385e488b3286435a86ed08b11e661188799249d1e562b680948df71bec47c8b8104ba2b1237dcb4f1812097c54546b5943211643ca86fb2729116660584590d691f3615580a88ddb176c048822d22261c3c88e44d78a32448c66f4459a7222862118c4df0f99049e3768127068a465411885fb09ad07ee19581fb08b11d86056941e8e1333043fa420b86561d8410587089433286431e8a6d181529de131825914dd29b65958263158d245e3fa891694532a445148178943328646494a5594f209dc5414a2b9456051c0988e7c94573acc0978fd891530c0413d940b0b2a46e42b388a8945304443fa80cc94332cac1328ac6940f0cfc68849ff8822114a4edc2052251247e0d189da922f0f9c1e8801485f30be45d64913864e091c17647958f2a315a267c5d7099d1e564898c928d6b06344dc467ba5520bb2269c34b09a64f8229fc1cb05d9144e05980ce88b317c43ca42318dda14fc35a412788b21bb411881270cf6144a489c3fb18e52446693859a85f30be456348f984d2098453748ed8bd61a32226c5bb0d190fd622683f491c3131437e850691bf12ec3464687a5b6463c2c486f70ada4aec2cb86869137205467793b6912b37643d04891866a137c2a444dd89ba501a43ec4c10881174e2e98f4e90af0c541018cd2893b195c24e46d98db20e5a428c343109a03bc3bac7fd02dd1d96379896682ff1aac0bf46d38ba61b4a15ec39b057a2952370c30b23ba0c2236cc2eb0db11b760fe88508db315bc8a98252839b07348a344d789ae181a33cc5a5039224522d2c1c903262f940c485bf0b4a05c40e48831112628bc279875d24c21a4c6ef8aab1a9a199433c46738ce6081a2dfc6d9112616fc0b881c914d222522dfc1c90db216fc0c988f88b7f20c436c8893124a05c40e4889109e61dd42df46d98b4a05c4418889109e6224c6b192610d26377c5558125012e03740c98171039220c45f2867982b21a5c19e9497064e081c7dc8de48b4b05c434b88930b4a2a5c33c8343286201b46f1467982e216944498a69032613cc0e488310cf2249447088f9122e1f2c3ba89108cf316940b888931062072453484a118a216fe62f88df173d16960e485a50326247a118c6ed08b2353c28c82308b4b224c2d28301014d16964498171039220c40c98189112a28ac4ff8a130ca22a6c4ea8a31145a1f2c514933104ca279a289c6750ba612746a542318bf619e20b8ca070dc205c40c9851282e308c437081c9106216946288d8f039236cc0e4876510f205c22d2c891046207246c785a51229132e265865d19e51696269912f272212845488dd5010235f48268f670f12215a118c6e10326144c0e486e10db2136c41886dd0b4a16fc489823111da21f444d48ed91da1c643f981070cde1fac470871110f2362c488487d9bae21f438c8401178d08c64928c531792375c1a98c3d16224e8c88f82309227313c5e587190fe6041c33787eb173a1c4443c8d8b189516fe0c7899b080226622d2c1c90b4a16fc44dc401188916fe2d281c90dc21b746c7891509ea373c6ea887d0b7e10045ae487d8fd21f641188401161d169641881c90dc21b746c786d909ea313c62e8913096a12846e78a911baa31046258b1516c61f2c20f8b9d0fd20c042d287d910f91b760e486e11aea13d459f46d98dba1b623b2cb9f0fe62f32229c719020e114a370ca071136224c0e486e1143229b2366c7650d9929b636a913f17cd286650c8a769137226c44981c903262f9450cc6fb18a9226e0c981c911363182503c1c918c1226e449889b039220c46288be5112620c40e484db112224547d4887918462f3438c81070cde1fac3b487111b162d7c5368a9e9137072444d8b9f031207243f98a2f122a2f340e484a118be237e3e58c4c913720c462848938392363a448c1c91545086e9ca821a8b07357c4e344d78d0e46542fb8d490c0e056434b86410c92160c19382071402135a433c1b71f9520760838103140d) (ReplayFast.packedGroup 6 0x1bd40dc8a6d1ad506e637a84fb03720da44a085b306d929a623e83e683f307e4128447588ea26da50fcb5f125d0cae01c812085370cac0d182fd053527fe21594a893f70c4c17449e1922e2e4a429c8531831252e0ed9010922f039c075898c8853193c21448fd8802063c1b489be8fcf02442ed8349222d12060598a2886d312043f386790312064c0c7836927be21b44fe43698cf213d4a54893506d2062a3f3c679090206ac44680b711b21f9a240c4810f9619e42218189032623f49ef8a1d0cf243cc9ef88d901922bec5a58257151103260b5808f019123f6240818f0f9623f44d883710cf123f64d383fd132d23ae0c48193143d12060c7867911d64f7c24048eb8326305c0c781930cf250044c948d981662a7a1b4c3690122348a01bc08f153e00dc06848c5815e05e4357c039019d17e635785f913ed13e627c90d491772d242008b509153090c5b148a58a32146c909488d8baa1ffc3bd80910f1d0b2e13b82ca8bfb19bc2fe44c98992245a076c32d01d921fe19c88a888a7137c229482d897220b2429c44310ed1b8e3718c9c8fe30cf45ae4789a66a34923bdcac525651d5e29189fa8dbb056c36e423984722cda0c5c2890315171e34a85c68e0b34148c146f182b632e2374c31504a117e6357888c876b0ed410a8eee876b0ed481e45f59b3603b451f44f38b7636da26ac14114491206a3d89c485e315cc96f42cb85e20b2a23cc8d70be217ac46c44758eae271a0a8c47502a109ce5fa84011829072612c825d129502de1b481c90cf221fc43c82890316273427a85f90f1211e426a84f3016e5054492819313c2241c47589ff11f9072633c828903160da427a81c910da184c4ab870b01661ba4514868504e61bc432c86b9091e12043d390d70bea064c43b8bf48dd30da443681930dd11bc634286f1032621dc6e044d98a5216ba1b4c289031629a41b4895718460a240c5836914d2255c7d4870b0166184c55584d9019e49145f18705031e271c4db83711306114c20889b08e0b0dc499a45fd98621c621b4c289031629a419c836909e62a5c930877b016a31c45ae85f90cca05a47d487f086d329a4144818b067213d4638887916ba483c49283690c7a43e499a848b0e0a19e431384d1001602dc2fe936b10a6330c1548a15275617a445d88a50f3222ba1b4cc7114d20ce45ae82890316483c43c84f5266a122c54c870106d23b3c33c813b025e189c7cd8ff3008a0aa446288b6953321e419c8b5d09ea122c99a82890316483c34a93fd225e03bc4298af5024a1fc402284cf036231b2534cca70b4a35ca4b0c07312c11c1618087050afd12b625784ac94a316c400182d0947710bc1684705a1f21c1250ac03f2399262e0ae8de089b710dc26d496584ce0994453435d8c520d72039c203015a0f44042807292c31ad406780d101621fd24aace1300b924e66d080ce899f146428d84ce901b46dc8fd478989a2179c3c44717901a1c5a26dd2b308720ae226cc4db09b122f61f280cc910f0e9c8564867892e4eea418cd331bf51d7669b8df28de313d4245933521ad1ae6651847d1606318a2fec5fd1b5517fe01d805684e702cc13985ff0e09196e21e86b904a509ce1a285d11e0a196c32b85250e4a094c31a856b04e51ae61269125224615bc29445f59e8e0fbc85a4479953217d48eb8aee8317062c11c81ab08f206240b8875d031e1ae223cc75d06724b143ae8479031e062422184f510621b54656857f1b521bc49198123037a51c42458867126d20c633c875d031e062435cc6b9194d1d760c9818909ea27340e48a148de31bc43ce45a5a7be16920c5c18b03562c8a0c5c18903151abe35785f10bde292a357c6af1475062e418818b03561d749ef946c8ebb06ac44e46b9a7be251a357c5ed146d19ce0688655a64603322dfc60f0aca18ea0c8c0cd271203420c5c1ab0b7e19cc0c58a430ce606440c58655128d19ce60189390cab21b441845bf8356273211cc1ab1b09086e11c8516839321b4a5441ab8356064c2df8655167219cc0e4883102e2086c3578678839307245a345bf83561ae42df838316711ae60d58655167205c4339c18f10da25da32ac1ab11b516fe0d5819316a506ae35c81ab0eba221c33988310b7e195410dc6f1043516fe45e86e30b7d22f60e48b9c8ce706ac3ae867327be1f9a444c52324e9221e35c875d03562a6c3f3486399ea2e7a35cc1ab0d721f9e0c7897e8d7319cc35c875c8193128452880f102f236c4064475d8356064c5cb4673835623a22e0c33315e108869038c6f1ba507b60d6880e835708840c981ed0b8206ac33983830eb9160e2798db90b06221a3aec75d0fcd19ce2e0817f1b4506ae355883103561f9a2e0c4050b820ce47d48a97015613cc6ef92610ce6025c6a68f248b8310146d18a69152e02ac2798ddf0b811f9e0c787cd934e10044df46e9831e262a202cd69152d07b60f68221080a4fd437a818f1106100444445839b8a4aba202c33909e61a5c0ac8a9716ba49846ef840525ce22f409241ed844213cc0ac887f152e49846ef84050686189c97381ed10620492121c5f11a7108860c9818f0442160c1218b0510c5090e37489c702e2160c37484f5048651ec3e6896b04ae51ec27a895512b9090e19c84f504861f9a3abc66f1305090e0b883391f52269c2f8841f0fda)) (q (ReplayFast.packedGroup 6 0x1e603c84f102f6044c8c18a9302dd1c865908b0f0ebe08e2344c1b7037114fe3428eb680f301e40b7c689031505a64f58147027a399203cc16902de01e40bc416f80f229d487f40799bae02cc057807882d30cf429f816902de125487f819902f514fe5488dd50ffa023404081171bc61c8414082070a4e1484340853e80f3365c9ef833d00f21ff40408721040e2d3e28d838080f305a40b7916f00f11c8619e8157169e43fc0bd80dd0e420c9c24d936a969f0cf424a84a319fa4daa5a6c33b1ab12d2e20f890896930fbc2034b478a82151c31d4b45868233b25a0c949036e2be259dc6230c3a18a486c4b37a02a076c7464b2fa6f65202596c3c706fd26b6275850b0a0500de01b89ac965700dc9934a55806e295237dc0370df529de01b8a7688b300dc22c4849806e212200fc037003d2ca601b94b4964b00dc5944b23806e2dca570c03715c12c8601b8b84880f00dc20349bb806e26ea58dc037187d2c4e01b8c56881f00dc207440d806e1032587c0371681260601b8980960b00dc5c74afd806e2f0a57cc03717752bde01b8bd895df00dc6244aed806e2fda571c03716e92b2e01b8b24959300dc61549b3806e26ca563c03717fd2afe01b8c88957300dc6434943806e250a556c03718192a8601b8be0953300dc6044a89806e2bb2541c037173529e601b8ba694df00dc5ca4a5f806e2eba465c0371195297601b8af694af00dc5964a45806e2c6a51ac0371625285e01b8afc940f00dc55f49fd806e29e24f2c03714dd278e01b8a5e93a700dc54149d1806e2b224c7c037131d26f601b89bc92fb00dc4be49cd806e2b2a4e4c0371571256e01b895a937300dc550440b806e102a4d1c0371345266601b8aac932700dc5b04985806e2daa4a4c037169d250601b8c80924f00dc649490f806e28d2484c03718e5241e01b8c0e920b00dc5c34901806e2cba47ec037186523d601b8908905f3e4c7ba81d71ed108ce0058233105d23c684781d720ad23ae81191a72041239e0f481e719a1238e20183ff1331236e0c6818124b6284c1fd8a1a91b326440c38944919b063444547e7919a06343f348cd9326061c4a348bb89124bb245ac903109b061c44e483b8e064d0c38047f189d6142448785068fdb264c3f3c18114391f3660b8187031a25223c3c48714ad1dbe292852904a11c4e96d89d28ddb1a6434d80948dcb097c12e89008cf300dc4dc42159076084410a8eec8c07131c42643f589761a3c2708155079a107c3f487ed0fde1dbc389874107e916ce5268a2f066228fa1ecc4bf00f61e842dd83cd0fbe1e1c1ec45a58086116a2c9c3fb17490fd626f8a8b0be2027c1fa44fb806e2bb459687cf164113e67f781751e8508fe11f89e280d701ac04c44f5806e1bb217cc03705f112d601b8c2e8803307c36143fd806e2f5a1b4c36907fa1b9436d8ca087fb304436b8c1886d3327c65286df182d0d5e01b8ac684e700dc5954243806e2912110c037175906e601b8b82835700dc30141938b6e16d457c418f806e320a0c5c037124d062601b8c0a82e300dc5f64151806e326205bcc9b006f064c0c78401006e02dc0a8888b1ae6255c27d817106d226da0b8c0b30e161a740dc84f50e0202a41b58315239209342b8872e82a3222c0dc817103161f345628977170225aa05bc993006f10040dc84fb035600dc2d2817121e602dc47481b902e213449b580e30312169427d82430fe224940a882730fe62bbc4794037837205c40d588d90356100427d89cd0cf2023c436807321e605ac071818913fa279401b8a73142e1f3c32787dd0ec60a6c4e841ab8372062c0d585a502e2090c11085a506e224741fe890a84e716944a042438b4a329a0d5c40109f634fc0d589030cf209cc121836901922fec3af8357167650645a643578f9e1d7c3eb87e5083e2c3a121c273120634fc0c58401117606e427d8679018213d434e870702d6023c0d5832f096a0d5c12185930fd21f6435485b109f23504a61817a84e713ec48186791a7e06ac20081b904e6241c6038a5d28322ff43af88f4859717c4165448184862a22200c4010b66271420084fb090210044c985b38b662b8c2d984fb120a19e41b488eb180a29742f387d08b6713ec4c28481a8f619e2200c9c9080227144e484010b66222c45a888b09f619e43f380b7067e0d941838d7309f6120433c48b5916a062c50348b59ae650644db84fb11fa269a2d9c9c9132610062d98ae30b66304c2008bf28b6713ec2d98985160a1fc449288b5164602dc46688e70fe623c2466c4fb11e61fcc20088e2916b16cc3f8912f037213ec27a8fbd164602dc26988cd241e05c40448a99022e35f42458179048a4eac8d888b4919b2c8c2d988db166e22d412b88cc966f096c4674b2389f643cc33c4b058b66329a4c2c5b3120523d60dc8bc111ea16944c249c9837225045828c1b0b4a2722582c1b90b66271a581c09122612bee2f589a695eb1a546d74aef913a2a644904ae38b4a24b246cc8d912052a6619e8b4495132d442f58b48819329740644907837213ec1b48193120d0886268913504424daa4a0c1b9125d224e06d80fa8b6713ec5ab41b9837213ec33c8193031e06244c98a1d1126240a0dcc4fb0372329c27d8679031e222c54b84d115c649820dcc67927be063c0dc87cc8b4b13ec2d241b99536) (q (ReplayFast.packedGroup 6 0x9944e940a9816602a43854b4984be184413984591ab9097e1ab825f0c2606e2380c25b03711b8e308869d0e0201e49ca86e312d609944ad46e3a72a1b8c522890115c2107c3f487d90c4646a2371c9090ef21f5c3f2825b161e4934482407d80fa1b8a557c26506ad29c60738164942703f41858f8091b73ff476c812d1f490bfe17f8c108c2b1854850861f2135185630a86192131078e0f1906503aa40ba0f1c1ef03c640422d4c5a907cd18964c483a51d8d008e01183ef0c4a236a4c4c887075e0e8c75e488787660ec4443493d8d2e0da400248db874e2d222f8ca71155e17c456848d99962061c66e435586aa24f40c68a128ee7236c46c926507f624f40c3898889031dcc2408c14932320a44c88b511cfa04cc7654b51825e05247dd81d503de3f2c7f48b218a8246e24c8c5f9030e1dcc4c84b1b9636052c0988fec9637424c0998fd891e31104375885a905f125c99f46c78d8e04fc09e88f120451b1e417814b0d8d2a3e1858b1489cb13945474b1594ce29fa573c2bb04f60c220ebc1d726b12b7e21c919695b748c4322837e906720cc8454ad9a496444a54cc44708923fea4d7c2ff0fd926464d78990937723644d7c18d0302286a4a4c94910a5268e17f82f7177d22ee45d916486ab061c1aa4949831a11d2272c2ff05ea2a121aac1811311075e09f81491cb6398c0eb8e58813f0d54272809f02ee17c46cc487396de17ac5c64855936e300c0c18a428ee712044548b548e672a4c9ab4723a77a0dec3d48872893312649ae466d830e3042270d245019d10ae0c0842b124e26fc64584c70c8a19b2215c929030e060462d8723124e1ccc37b86d5085626fc9a193a109c2110c0b98ca116620d6444a87a117b61f5c88088548e671b54270815513222a6443c93a117f22bfc20884b708561a3c3d087730fad1c8e0c393f518210c4627581fd04020c447a7467f8cfe1c1e0c38a468dcf2ec407589ae8cff24a44df892725b62e249d082591661188637e857e89531314254442b924e4e0c608441388b2054203ec6d508b21844373861300f9018e031870b248a144c03143ad8e1602cc22c80a98e0202a433f836a80c7184422c870100c601f69ca8adb15bd018e3cc806312922b6487983ff1629018e30884590e0e325c3cc8235016610ac8919125082607f4126873322a62b64104879902e618441ea809129021f0c8c283ad1e9a42fc7818ed9005e018c00b862100f9104e573841308561e644d1845913761844891912d0e0e325c3859225163616dc7d5826701ce29ba209c0b30f32255c6ad817915b205ac047841288571e648e48ad9062a10ac4d589a31636099c3914b1b831a285a57ac45915e92b9e22c861115ce2bd638093f495cf2b9c37d49a387fe268a4ddcaad031a26ea4a4c94915e91bee30886fa962b05c40c689a295eb2b841308a169293096c13389488e470ffc0b84621a6d21c8a1d6c621218a18841d68ee095cf1c2c922851295bf2b8413289e495b7097c12d89e295b30ffc2018b1a90ef17b458a485390ee214c6034ad787fe100c5ef4799896a101413087989523044c56b49cf8fca107c6134973831a265a3ccc4b509be2f72349c509139e140a343c693092a1eda26fd26701561f4426f4549963e0fec58b44df8c221a1c9f9840509be29242a487f90f320244448c3c501a11e6612d825f14c5152603c8549272a1b543cc8a9118f51e662f68973112236441fd87e918be31343ec87cf173e3ea43cc8bcc92e731ac1fd8c508a932b644b98c6a89bf4fcc03c840509be1c9c9ca854915b325cc4484a9187f631824b9c3fb04b62c5a448cc7918f6269c4488c4289bf137c2a4cc2d07fe31aa26fc6d524ce02bc9f98079080a2a4463c8c7b134e137c6c883350fd215243ec8c430ef225cc58f4a91a4ce02bc20283ff04b60fec5858c1d12e70244378c05d01a1101696d8405149225cc5b74405880a1c9c96d86f0880b4b6c20286f196422d4a202d2db16de130c20286f725b62e343788b7d0c8a25ca378c40525b64fcc37886d50dae1c9c5b883fb16cd1bc6378841108ee114c20293f325b62e2c5a187cb1b7525ce1ff8b5a880b101452492db12e62d6a524c4ed0cd125ce96d83ff16dd101620286f1a5b62de2211c18d130510162028a4925b62d42202ca49152210144b9941908464b6c30893a10d561bc41b48ad904ce2b6a56ccadf0ebe099c56c4adf84ce2b9a378c6ab098e13b434a940118b22bd48978d3b0de125ce96d818d12e64e841338ade880b2a4420292db16f92a465488b53a5b62dba548ca911492498454b84ed1bbe110c96d8b211be245bc0b58b51831a25da590c3fb16c92a4693380ab25b62e342f5879925b6211c5a14a75a4ce13b46f8817a94af10442294a49a5b62d4a465ca5708b2232a518c4e90dfe0b8a516c273034608824f8c24313d701e433c49e78a3246324cfca47149a16d4517496392c616dc4cf499b93e2279c2db8a3092d3292451648b392d235bc4cd4747800616c466b431f8206041c50542b382b6355418b8365000616c41908317056651d41158f29286600fc18f82a91a8d0c7e00185b106420c5c95a822a8567000c2d8831705661d4c9f580030b62335c3a342b382ae0564459410b805650cc1908317000616c4115810a85330c7c01982b282df0bcc13b864f0531) (ReplayFast.packedGroup 6 0x7e407381810cc6366c9598f6e89774b6c0758fa90d3a0d660c08cb085072af43278a7a81db074c07582830daa3ea41b1815f01fa0bbc076430f864e0a040cd429b82ba0acc5f1418f84064bea076c69d0cc608840c787cb01da1d2c55f428383a603ac13ad2db06c61b547d482ef04ea060451f4275a5b61a74331815f01fa03b40fcc181140903b6074864f01da49dc6b38d65030209d48cd8d9a81d703ac14186ff0daa162496d869d03a60bbc7d4824b1b3e38e49ef883b00ea038c1098219051e07e41454297a5a62a941328b1685172b541328b348433084c5d88c5b159a2cc42dd87a111661f743ef87630eaa0a5c187821884270cbc2e041f986b2139c0e98fa901d6162414186d50dfe092c9ef8e390d3a367c2f1883b02ae0d8c05d81f9013a369c6aa924106ce12ec06c87d705da1cf43f2824502ee4f1c97e812f04262c7a0fccfa903a603ac2c482830daa1bfc12584c70d3a20ec6cf81ad27be055c1b180cf03f2365c01c866683f302ec071858918de481c07d805d0cf6036432281c32376018430281f9051502ee34e8ba501762e7c2f588de85170d640aa868f09761f5c3ee87e50eda1d8c9e3828b15620a6c58f44bba5a61f3c626424ba5b6257c4e3897f128e26fc19783590976269c9d187e90fb21f3c4d89231136e040c125809d019a033c04881ad0b7a25aa25dc99d0b6a12ec57d868c850744fc9ca896b0506257c13289be850744fc7d4897f01d64e54284913f050625ac4d3899d0b760fdc4cb8487091226dc21689b0850703ac284836b062a4e9c89f939512d61a747d4877b09860b8c9ea849f05061b644cb895f134e26dc02883850346124602e8e8885071ae42448663050503ae075913f0cf103ae075867902eb367c557827281d7249c36a869d1f5203ac07f866702ea19e46cf81ad1b2e2124331827304420d5c0d18f27025e04ac749829b1e521d8c34f86a482eb03fc385849102ea250a248c0ff0cce1c2c7d48d9f035a365c4248663092204cc27a4491813a12441e280ce89eb05d427a904081d7074c34e8fa913d613ec04e86790cc203ac3338d971092198c3c4848b1fdd03ae6cf8fa9035a0b641298631019e00e43508d971092198c3c4848b089e3e644fe80eb1391198604e8661023a04543fe80cc8cc3074c6cf8fa9035a055c04e83630d3a199c33d8d9703860b4c42486631b123f0c65e89130ede401c33083f1133119860f381e91cfe3fe42c8805c89f7074c1b192c51f5213ec33386790d3a367c9ef81ad1b2e02dc42486608ccf074c7d493f7016219ea330c69d0cce09cc3308a83034626e2333cf0d1f8602c429686628cc31a742dd87bb0fae1cf41ef84f51f7e3c347e180b10a5a199a27dc363258a19e405b8d9f0daa3ea44f893df0d3a0f7c39f87410fb21fbc9e985e9142a365c42484fb0d4e1e8425c8aee83a7029c0e9836d06ca0c4c18a82e92392094407f809d0cc219e436a86ff0dee26fc4e389470496269a330c66103a60d9418a91c906da24f437f90a2927b074c1b28315239221960c082428cc3074c88e8365062a472419fc181051f27bc13289de84974adc9e341d386da029c7d4836506260cfc19d82e705d2070c125886500e60a3c1ab81ad1452033c670806109ea074c0d1818112f90a3e0d686ff0dee033c670922500c244948ab912326e2198449e8a6314f62b4c566895f0b6e0a3a49ec95b0c4622ce5d881a3166121967d48365067606b419f83290daa17a449e89510dfe1bdc43288b326e2256a459c365067e0cec4a886ff25b6029c2dcc5b912d2060445945b9a9922ccc2dc8c5e90cb21944bdc97b1302299455349818b6e16d452c497b98b629842dd8ace90cb4b6c4328c5b15a22b3c46f89dc90cb4b6c053897b10ca254e4ea83fb13ad21969e987e90fb226048d4886512a5260655383fb156525ee55483fb1569256e4ad81e503e6411a4a8c36506763ea418982e7049606b405380cf12a20d5a4add09903d2409a4a8c951145a01824a8ce4f16550a3e073828e927b18bc2f145a38b4647bc30749178ad2503a483c69512791d7e09d812f1ec11c86736812b1d0504e6494813912051c064f0891712f51bee07380eb13611b9e5d880e70dcd1b8e0c68902829b30dc36d8c3882731b7c49741378cc603f40128cc91f0904d609a81391f6e04dc74341398272053473741359f76408c09a8e8a8baf29bc5568aed0ebe2be22e2c72115c5097e0748a78841311640c541718bae171208bc18d0cf1025e04b8adc80c7018c03e86fa80c7045c13980630d0e0634134895a80c7045c03e84590c22184c64b80b30826241c50b868703fa263c1048af900c605c492687e90fb2254455080911b7e45aa104c07d022e285c3a58ac7135607f44358571082611643088613192e05640b89123224a455c376910914de1f2c576820907f62a82104c0911431045e03e84590c22184c64b89570e16099c4838171158e082457c83fb154201cc08b4209882601f444a924d0fe62a843f48a6f0fb221b43bc898e80fb11640a8807d0e022d2203ec07d04be116430880a880fb097c104807d0dc5082612f80790c22255c57a807d041226f44be89b30fe62602104c07d0c22097c57a80b312ae2d24484877904121f5c52f8df71609082610487790fae1f945a8924d019e4acc2de89cc96a3)))) (q (q (ReplayFast.packedGroup 6 0x48c406392db0152048c16b8a2302690c4e650937917b50b5e16b8d5501990b5e054831305ae35548b54313815248c496d83130246288c1d6431386260eb64b08d5512aa033a189d23101524b6c09180c7026b4ea41898d10818f031c09a8e1306e2017209ac43902690b763118000826b031c06780b101a21fd40798367039a1bdc37f86d527e602a49e484a3035a33f41b1920b24620dc42cd813505ba2cec08793c515aa29ec54287f315850b764598acc818f0b741d680b11c26031a1d6c2dd27e6073437f85e30dee02a406684d7036203446aa805d01e61224183832d0a922cc2196c3b50296085216ec0a905ae365c04d80ad22d50b5e0589465049a21e49fb80a685070a0c569424b8df62bc2106c12f02763d4a0fcc103020e28220e6c0a91ad50696308868508ea25ac0008d6f12c505d652786d7149902a67d480a902ea4fcc0d286d5227e4e541b6836b05b60b7416b8315062e0c6412693a703f2073424f8509041a10e407e420d81c235520e6c24d015a093c36a82e31722073412585090a0e125c106432999620604161d2231389092e36a824f05c6092c2f193c1168e1492125c6d5049e09341718b91039a1f4c2b6824b26b618ea13acf5d025e39a2125c24f05c630ec89191cf090e0de20fcc175034a1b541b5831501520db416d824d015a093c18c831705ae0b749ca913f03f24fcc96d8fa90cfa1ebc27582e31722073412586d5259206b43f884970982038433186b50aa632c43158e3284971b5427582e30bc625ec96487f1092e130407082c30d6a074e7ac812f1cc9073607e843125a106960ba93f325b602a47d481a5247e1bdc33e87af273213ac1b682e305b60b742f181cd03a625ec0c09005020625620e9c95313b907369cc86f709f606b438b8a5b07921fc20d2c17527e64b6c0d281d3015205d40d292db0cd6092c13a81cc852f1474a4f427583020692125c1f9034a0cb4054817525b619ac125829705de09d49ca81810be9092e0ba92db015219ac12587d70fca0ca495c83ad15aa1b0c4ef432999421b0c523424b82ea069496d91a90b62428c0ba81a506524b6c0548fa9130e4ae49f586ff075a18ec0d683150a124e9c594917d092106960d281f902ea4fcc96d80a90cd627144a389c70d861fa43ec87cf1362092c4df92b9075a257a125c175034a4fcc4e28fa90c22092a194c1a503f205d49f980a90cd60ca420089c5138e1b0c3f487d90f9e48c44d8440183020ca619481a502ea4b6c054866b128e073652781cd02ea4fcc96d8a4d0c221de48d489ef0b622c0c4cf41cda5b61f5c3f281cc865305d427481a503f24fcc96d80a90cd648c414b82db2186261c9f586ff06520c5417193d5049e12cc2f4840113de16cc4a34401830225ac4e289c7089a267214bc36d25724e0c6508a4708023212147c88925810a2e4ee8ad1157610045674219849a276c12941cd8d8228e20d2c1751c7201d49a180e3014e0bbc6cf93df27da4fcc7d481a50432327a0d2cd9f02ea4fcc9ef81f925b602a433581cd051e0a2c0d2829683f305d49f992db015219ac7d481f9097613d45d8897f140a4f7c6cf923f10c6069414544f583f205d47d493ed12fd12ee0fc8fa90daa44fc4bf41f982ea4b6c7d481f887b31bb466343ad81520b6c0ba8fa9130e1bfc33081ad246213ec284856d0e2e1a041e4851d0f2105d60ba8b2b061f05d418780a909ea4ab4385915110d505d60ba8413015219ac9ef913f1b3e02dc0af89f10daa1b0c3f487d916260cfe3d08272861f05d422c8b3f0cf205d41d6886482eb05d489f8613165505d6054867d0c26104c22c8fa90dea1b2418782db06c6449c1298865016219e49ef81750a5a2c945d88ab9085a2502187c613014e2caa0c7c22105fa0d5a075c81b03b62012054c0eb08b202a40a840eba7e603ac0c7830f193e4fb44e2430fa5b64fcc07581d3830229320c7c0eb27e64b6c526818f039b2b4c6cf82651665063e0c089c481db2ec44ee81a313d903ae7d480eb01da12fc19a858925b607342f4818f00ea074c5278a0501ce059439d87e3061e02c451c85bd0bd61aa452385b10dfe18da187d2db1f5209441299147062a07044f793eb0b7a1de452341d3830203aa0e6c1d3031f3ea407580ed031e073433386f083a7063c2d88fa901d603b425f83350b124b6c03a84bb0cce16f4354868d0fc2281438a8a70839b16c425f833525b6122428486d50d521f8438a81cd00ea05940c080e71409073624485090dfe4fcc1b88d030bc5063e0e980eb01da057c96d830f06e2122428486d50dfe0d8c0c79117067e31d459883d918b5063e244850906c619a425284a306e23ea40c780cf256a019c425809a831f03140e6818f01350c3e7d480eb01da199c2de80050d3e44c419d81fd001a0c3a34fcfa901d603b433392310db24b6c0d684908ccf02c435786668cc34fac37f8637062a142431c853d049e12246d685988b83131422c45bd8daa4e548e792db0a1206b424486d9092307e40c08d9b13be290c51c8a2500a20e1424844bb8302293a054c1d301d612ec054815f10ca13d605984f516b228a43e440a98d3a02a443244fb8eba39c441a81d1102512ee309886501d503b607581d301da12ec0af836b062a2cac27ac0b302f20b6443544bb81da3ea434e80eb02be03f496d93950976) (ReplayFast.packedGroup 6 0x12ee30e8629213512d62e084c503151296a648b010dfa2cca248c5472359113621e92df04990e161c280c8888b2cb44048380876b3e1409d8eb487330ed41cc44418dfe0732200c63108b604d21fcc47717f50fce50f89248797198c13582831f090ed622d8e19073d0eb6496892f0db6240a187c9a309c9014602880c8826b0f2c09a80c885ab011c22d40b3a5b6018c49380b30e1643fc54b8957075a01e45ac830f03561a141da82d50a26122c555924507422f8c0898d6b103e118c318837303621e24227906f1e8a111485942d58166033c96d8063075a0c3c4ab80b3124e2d6403c870b15560b5492243b5a5b60eb41878365062a37321d6d2db06ae06240c682630cf21a1c13943758baa18ea064c3ad18720dd40648bdc86eb242c1ba890d186a12d437f80790c7a1c9c4c3861b27ea265c61b8c1d161613045cc833118510eb648684b5075a1bcc61a879912150eb6485890d096a1e6461a889b0fe10536275814c86eb1e64486414d8dee0b8a064c14d096a243448592db16b60dd460e8c27083e1fa43ec84b5121624343cc8c3511fe30dc0c6899710da0324675437592e612d4485890d0f3230d447f8c3725b62d6c0a693a116161e844e787d6829b12d435e86d5029a131442c890c84bf040c0808a80806f00dc12f897c86b33d5c7a98b231e0d0cb67878fd116463f52089c2d9008a044c93543278dc6222a15ac62921bd06d61be949906f5044e15a81b524de0b6402291e90aee15d409a832709e2044c23390ff105e2a4c0c54327823e037c23384e909690ad60da82d9008a119439782b510ea125425184a509d213c46e49255229a452c922830706121164007851906724dac69a8327036209149a0933d05ab0dc45f142b585b2011406f811f036a1054397851908ca147c2ff8073070106d621e926f05b206d407f82ef06b20dd41e5832d056a0b545648afd11fa17f4411845911e90b5615a832d24de0dd41e5835905b201141d681590f3214248f8849b076a499c1b1812505aa456497343b589da184434943ada4de0dd41e5835912190ad6196926f06ea0f2c1ac84b5121a1e6498a8a5b05690cb616c926f06ea0f2c1ac81b501fe12d428482ef06590dd693782d9008a36c46ce8465024648dc8b4910513564b6c0318459124e18d445e91ee86b349bc1d0924502690cb636a8c35096a30b45e286f30bfa30e203eca6d00fa249a191c41f1331086e13d821a85af0ce41fc42138df20fca05dc0bb17520c8c16b40bb842602ec424893128be3374191cba517520c8c4bf80e902a62ed410986a30daa02ec25c868f109214240c08cb1160e261c5cf8af1079a01ec0b2873509ba2f541fb848717310c8e53e82138176212419186ff227e25fc1ac832301762ed45d484b910922c1c4c38079173e2bc4109886312fe1f84074807b27c50c8e474884919ba236496d8b39064625fc9d0825915e102ee47483ad06ea32c45d88bb510920cb491f93a127be2edc10986d701750cb61d68375065a32c21d6ccdd17620eb41da8b9f21e6099c57843b58b262ec21d6c32312fd0dd65d8884909be23a2196c18112fd0c8e0c68cdc85af3374191864f05ad0c8e0c6897e85af06344e242a19762327c3278c8485374e844a34249801a2d1211fc18d0311045e08b8188840b498401f8a96823306dc08c41a584120542038c071064d0466118876b1aed044627880af0231043e18d919c81cb50c40bd8111196902b607280ad01a201740548e13062a3442072c0b927e6073405680c70dfe178c0688e3925b602a406681ad060e039419685492185039618384870792048c86186630bc62cec0878549101e0854141897b02624002056c0d1018e02e40e686f70dfe1b549f980a9015a033405880e500ba11cc2f192db090e0f2459d842b147a29045058a57149503968918380815b0ce487c80c727e6073437f80d11c7202e437b92db0152033414d882f015a02c402e86b504fa039425184e919da048c12280e105520eec2f181a481cb09f441785e30a06126c67682450492039411f80e108d20aa40d2c1a50e8608141da844f14c1069634281a505ba15241da81330302266c52184471fc508fe8a5812308ce167488881b1268103968a780e4840b10ac51e8477148103962f18b3b0856291a063d11d03fa073437b86ff27e602a426b8307018e348c34d80e50ca505066f483d2818f02a40fe81cd0dee1bfc26b911d274202e49f983071a6a348c07c8d55012214546d0917f22e2351c49140b9839a1b5405480b903fa447406383a1000a0c1c69a8d551271031e05c911d274207f419d93f325b6243426084890cd220bc25184a5064e0dd43d182a1088102e605c80c7062a0d940548d148173073437f80c7017212240a084fd01521bdc1018323064208140668be30f86094c89191cb2519081618d92db1aaa48c409184392751050605c923101524b6c09180c70636033c21c93a91aa902e691880c7062a080c0e686ff25b602e406780d1016214b40a086d9121a166c09a414186e2026a05cd23101524b6c0e686f7018e0c541b28203040a1bfc9f98123060e4acc43c8a231aaa005435a8be30cb600ec2cd83770bbe243434280b902820b5c1d19065217a42dc7f082c9047d0b5e34290ad1fd2113c8668f3f0d620e1456141359312221c3128eba818f)) (q (ReplayFast.packedGroup 6 0x1e664768bce84b30964601479784b24f7c601478f84c23242279cc8b04b24fb460142598f1e131c3db8b27016609645be44458a821112130c4f304c248fc3cac78f1805098691f8c0304c210123c7c187148513ce4988c8a88670df4219851909e600241cd477b95ce0c2a3bcc3b31c151dbe75c83a707664234943909e8edb061c51c476b9c8e0f5c73247679cc60e9472f4763a25e178a3afca8d030e27723adc12f1fe91d6626388508eaf1d5c76442e7a31210f41734757874e42ba3aad385262e1e9c88d473f8e7e305a3a5c74b12d51d3e27487ab10ea109a2ddcc5b18ee16ec58e407180e212c23a5c9ef03062c023a0c70101fa33747c2473f97ca16ec5804197832e2b0a39dcaab01351cb60c689c68d9f3b8c097813b20123ebca41916e89e7146c1bb83d28327305c0c984f315fd074e0e9813b025639ea279c5b709e6316a163c2c70d9d0e761db9373036a0e72390c3b3219d1c6e51f8181030e263238cc1811441189606286248e2f3e5409e90908e2304f409f812b1fa5125e24a849723e6119a20fd0fb083d00de331803701fa3e62385c5d50dfe02446a082e28e0f247c06740eb8e5a03aa15ac62305691bee1f683ef1e6d10362ad83ed0c3a1032378c5271ece32da1e5c0fd07951bbe21483851d7513de37784f70896114479c44f789ee3c42377cf3d1e8a112478a428b85162ec2372c6e5075e0e8c79d46e59e720e9479f449d893a1292371c5d30bee1b420cbc1971509103620683888dbf13a4717440da37a1032338c013059219c2203d1bd080d1b769a782eb019d1b6676a83a721751b260c089a48d8727e40c089768d832064360908108a2425a360c44910651aee13d834128ea07f43c7803104511abe3578ff1025e3b32358d3ab029204cc3da8e6e8d5f05240998e808d5324b448a888b12420cc446746a7948606044db4213890e084a351c6a312011a962dd82728d47107c522469f8312061c12145878c821e522c0c64d21fa0a0a064cc8b01922b0a25bc4b712510b1e16386d0896f032445b41a189820682086cc1518022ec450d810d17790e8645386e511a5014e1d0805288f70e842c344078742101a207c3a1081d10361d0840c87170e841c5438987420e221c3c3a1070d03262c080c887ff0ffc06443f787ee03221d8c3b1019110a623d80c8874f0e9c06443a5874a03221d1c3a301910ece1d980c8875f0ebc064420b896e10a20aac20b02a9170e1a085c2889b456c226421b8602086a1a3c75f0e41008e1d3802284670d1c119469b83fa215a349c9ff11311a4630888a88d0f031490c46678a4e1d5a2eed22108b116b625a874e89cf4e9422c429986320a6226fc541165912a626f8062894b12a41044405880a018a23fc8ff08b111e625a9442879b1bb465743518dda1c6a192c6ed19d10bde379894e85e7131c3ea42bf844a03da137ca7715c209744f1423b8a2a03e2118c47f0191082e54c8fe908a243320f5c2110a7208ec137875b0eb21ef4305832482ab3f84856844b2179046623c892881eb16b4258409f813e199c492409f898e4d0c3db809f0daa07349ef84e70d220d44080815501c60afc252811916ca2b945b783cd03d603d45bc823108221e5a0f5c35102aa2ce413b85dd05e6082c3b341198d2204040aa81eb163e04645d282f31545046607a8c6715620bdc08c44a589ce2df46358f0915150afe3378b2716fa095c561409fa47e0afc34280790246040425281cd201a19bc5be809f18d512969ef84c70f6e1bf437f86870dfe1bf49ef84c70f6e48fc1ad84a48d0f327c5988c5b112a322a252c2bf0d0a12943378b2704ca2b0a252c5e300021294132897a8ccf4d0c53e87190fe61fac388823111d203d44904661933625a232ec6350cb72cec49446439a1619dc321941307a2338231ec50b15b501262bb804909d20e7a312c3670fed186e48182fb11d1184e0ac88b488f311e446b85ef11b917f612e826916ed17d601c9267024117b66aa82528bd317b44d44349869205240998e7c86933fb40978eca81cb11642d980e50bd217d49d08349091217f406445c183362a4c06645b3a7e61162072c45927e603941a4c4590b8247c42d9422580160172072c3490bd2116434a9031044a4ffc2fa80e5090e03249d085fd95ae063447140e5a74212341e485fd0c5203043b984ed0c36184c18780e514cd186e18580e50611184e30e909a8bfb02cc3f345f588b24e84818845927e613122b1c19b0ac517a6112845915b220f2037c06f0199171e1e3859a8b7b1c1c60845b388b24e8428486fd0fcd164e697887710e514b62fc81030a751456007800b01850b064308a7e844b089429684370581089611285150a93116437e836c858303442e0834901220b0228ac4590b8247c49d0903101a202443b9422581a2170428a911306920b04296845900b6033c41788f1044a355436e80f3060908960678515069214b488985c108b220bc47883670d7608948f886b700b6116481886ef01824e844c8452d8b820d2435d85b100061adc889845909fa034404182c1085e171a28ac5c10692145421b93b90582034228ac5c10692034404882c10cba0c2c289c4590dfa142227dc1d1100d13d630e8fec89e3287436f8a4e8807100c06444e597620bec60844dd935e20a226bc80f105113164df818d1821) (q (ReplayFast.packedGroup 6 0x8a449581ab02a201741e480c50b22163c03083cd03a219643c4906e84530344655822d00ba0aac2c78285079905160c58063124e05b41c1803700ea02840ff87d103561a1487c8151010e19e40ac814512560aa41144145847e062c031892702da0e0c01b8075014207fc3e881ab0d0a23142e08151028a113a11fc075014207fc0b6818b0fa223142e090f906720564247848b01e60f1421b80d1125627ca114c22902c23bcc0ee8f0084533e8c0ee8f7a843f062c0318927014201d410f80d1043a05b49fa863303fe0e0c01b8151118a17043e8805d0d0a06ac0a283c5089d051609f878901e613ec7b840a180ea05b40c593f521f20ce401b815100c6249c462815903ee248c11486330106028203ac16d03160ce401b8151118a02cc0ac814501a2033c07580ab00ea413467640758316051406780ab006e05b40a880eb067223140ac8ced0316018c4938145019e05b419c80b302b20344378807507524fd436a803702a206940438679097e082418d8a010f8e146c29086350b3208fc54e82bb0c9a197c88184850fc24eac38a813f11a908fe01b816d0672062c059815900c6249c0a280d10de20e0c0678a010a421a0c3e383a902a205cc11f88c503560e6441c8ee307da3b0a0a2c3a902da062c0318927070600dc0a888c5028a03148c1806100ba1a140d581d103d20f1c83c4145831605b49fa8063124e0ce401b8151118a056406680ab080e100c31980a199da05140508802847f062c11f82571489100e203818b019a02ac0b68339006e05444628159085a100c676881103a2372a201c413080510b6676849b1185104e35281a4880f062c0318927019a02cc50087c70a42169c95186348807062c059822113250ea60c5816d21f202cc0ac81f707520334500851b03610ea60c580b3118e46647dc8616871345548a08a2702690cd601b8307223905d60ba8a46865f03042c98b1a829305243df42f9880e0e22177c08f0bce0642143c41d084d09de201892882cb233c4b2892881cf039c1d883af199d039e3bc8cca80f701ec13b8929066a062c37f8915097a057c479898727ea223c47480e70d5205948e787350d9a249203dc07b0302227203dc18b04ee24a437f857f066a245425e815f09da0fac4c3941906da03fc467892505de01ec47488b70d52039c440816508520144286873684ef24541fd891c84732c3c13b8238847f2614059890e844328d412b89b882a302cc59e4117816606e203ec6f3050d00de0a8803700fa062a01bc037022e12840c541518316054401b84a1022d05460598fa9037200dc250867906ae0be411f84130442039c0a880b7066a2d2c3f487d91afe2c4a11fc0b303721b549ca823e85f3018c4938fa9016606e41ab8ac5047f095c1394151897e235439a87e5169602da01bc037124e018c0c54037847e021c0a8869d283200da11fc0870cf23ea411f4151831611fc0a842918df2139c2e8826f878618ea01bc84909161e2401b420b8b4a245c96f416fa8aa03420b6c087022d05063a19381070103d623b892081df122421c8437271501c603880f4816b0fec4944089830e240a043c16f010e134405a8a8702da022429840b5810e13b426883191bbe02d457583dd23fd02d61a1808726be13b4137817a810f05bc05a860301de021c3558a930e6617d40674087816a0d0c26380871976499a05ac16f09da02d40a0923b21fe02ac29841898b7631942168c76828305bc2638b0d02823ca40be9357052205b20a0c16f016a02040c48079161a0c0c0598087098e06b42768a67019e2a4c0a091ff04da053a0a0d3e914ce1e040a04189898e0c64507414f82d23ac41b3812f1fad05065318a6702820844743414194ce04bc09d8a6304223edc1b38f64816b021c0b783eb01fe0624276807911420ea4933854b016a0be40a086d5065e249490084290c3648ec53980e3041601440a787310fb2336413188d111921f2c45f432f80f2021c63f88a0828305bc03c80871142152c263869b09da06241f583a924ce0be465d8319016a055c282832f124a506422b918b02810cbe963920114e50be60d6830b0cd2198c5338cc920563ad40f388b685631ddc84e420b915e1044455889f1172082c451426f81ae131c16291f0831349541f5416f810e05bc0c580b304dd05fe26691f70ee9025e48089cd0346297a043c087012e062a0b7c0790311025e03c933115ba11643db80e3092a12cc0bf82f9192a2104209816f13fa274c4e4882d012e15f20b7c17f0166023422c8add266201e4209809718de071c18182f901c617142eb86db15da29bc5a0864f065e05bc82f85b105611b6e36d825d1209175e57c86db15ed17162eb825d0b890e861d08269125119c642281348c7f130c97f43e387c61c2230bc6351676249a2f0c01b03ce014a2dac18112d515862b0863f0ce108f630b859f047a15742f9438d806a0e3215ec519057913ce2da87cc84c32fe40c38a3c84b71b9c1508fa6813f131c3db826109e618443cb8259095217843c7825b10f23ea46488c8f06662ecc36b8c211486027c3cc478f96320fec58845e1898e4dac3db86fd0ea6016c2a485450bc2149c94f850884b713cc3c7825b16f91e3e26387b709e61e5c3c7825926d6038c25480b9014e073405482ef0daa323c1998bab176630845ea93b31486) (ReplayFast.packedGroup 6 0x1bc42e082bf02ea1bcc0e682cd0752125437889f90b1a277c12b89ee857f125416683a90de21bcc27086dd1fce06f4097812b0afe3b1415f8f908de7125416683a90dea1bc437983f70fda0b345298be48df328cc0c089a08def21541c292788deb0b343788187031a28e44a383f714a628ba379c76d17e1096612c885489c3073448f84e08de30cfc16682cb06de1232374c04d0766236a21dc43b0e3e198c07e8c950d2a12d49ed815707be0f4c0c7439d90ba0e72371c41909191b7e9fe8ce50bc50cae2fa8a93065509b609d812b1cfd03a60c085f9147e13540748f9e80df09b4037940c8db749e41fb83548da7121c3b146cd8852006202cc3fb00b1119e3308187032511267e7844920d1107e1fd82c30c2e107c2ce84668d5714ac1bd46a9916a121425b44d9812a149426c46a58c52188c864408d811a079c0e88ea088131dc420443ff87fe24a20aec27302ba44522a2c54522751a8e68d91e883931ba41b241839396060c0e4826312d518fe31f83af074a42c231fd0cb074642e20e4c1830392253201bc63f006d0e761ce80368d3f1d3c01b469d8eca00da34dd139006d1a4e795803684b3096401b409f813e00da347c759006d1a26924803680fb01f401b468394ea00da077c0ef006d0a4614880368cf31b8c01b4213842600da213c427006d06860d080368cd31b7c01b45818b0200da1f0c3e1006d196638580368093012401b464f8f0e00da220c441006d1936518803685e70bcc01b45f58bea00da322c87d006d174e2e9803685ef0bdc01b414d829a00da063c0c7006d06d60da8036815b02b401b40b9817200da31ec8bb006d18869ea80368023004401b4311862200da30bc82f006d180e4d680368933126401b45d7949200da2e2c621006d17063f880368b7f296c01b45bb8e2600da2d4c7f9006d169e47080368b4b2c1c01b458d930e00da2c5cb0d006d16269f680368afb259c01b454b908e00da298c85b006d14ae9e480368a1b21ec01b450b8c8a00da284c881006d141e3dc80368a0b1ebc01b4503902a00da280c77f006d13fe2c4803687570eac01b44fd8f5a00da27dc58b006d13b6393803685c70b8c01b44eb923200da274d399006d138e9a1803687d70fac01b405b80b600da268d3f3006d13368b08036898f3d3c01b44c38ea600da260d2c9006d12fe8188036897b38e401b44b3a4ce00da250d3e5006d12568e7803689274edc01b448f8f0a00da245d21d006d12269bb8036890f4e8401b4485a57200da241d23b006d116698a8036886348c401b442da4b200da20fc50b006d05f60be8036882747c401b4407a44200da201c669006d0ff68c7803687f713a401b43df89fa00da1e6c483006d0ea624480368707121c01b436f898200da1abc6f9006d0d4e3798036869f13ac01b433f89da00da19ac6ff006d0c8e37e8036859f1bdc01b42cd8a1200da165c507006d0b0e28180368537140401b428789fe00da13bc4c7006d09ce2618036848700dc14d89ee847f0dbc0728d0084731694067423394ce0c2c25d422da7a200da114c03709d60dcc3694221806e15c426194690b52025210fc03719c20a1a104c61d1dc9058e01b84e901a2033c308863d07ca0f7428c851b1676058c1f141ff94764ef20fdc3c701a106e62498036836f3f945918f1483574ffc01b41a5858602ea0c7c4b10862224a0c5c037000a1b5448c4177807a116a0b6c6291251054e13b891480eb20143c18cd080c70524a454037806e2cac031818b27be242403a892707f62c4a0a8ccbf019d05162d3824e822f1e040f8852a816f0344048919881434e6c407409d918e466431d408d9d1e076c80b4075811a01d403186d51ad501d605080751536018a03ac07502be028203ac037048602340d280630cf202dc03a83fd0202062c9ef8b130f4209cc6cf858d03720274484841f07bd01d604683fd016e0d4c03187d713e2040403a890881ff16fc31b408d80c6023436a913f0141023604680a1806e2caa046c0a100c6062c05481b9011a4f7c07f87d70fca045c12b86a2822f0c8c4e640ff81fe0cfc11040ff8412274412b88ca8143018c01b8a9b165502360508341031600dc7d494a90d2621e40468cab070102860c58063006e02a4121818b006e060433c808d0b1a210c1198d7a812f023c92f407589c61cf43f291db02ed018e34f8037831623040c5816d00c6249c01b80750cd606ac37a860680eb01d407f81510142025c0c580b3069e06e203ac075031d03fe0a280750316021c33c8153006e02cc07f9261022e274c4f2899913fa281c4f181fb1399045e07f926100ea0514050811704ae2a245228acb05962402050c18b028a00dc05980a0812f062c0a280370166054404b80a1961e095c52e409782a2025c0504151828a01d4043867902a6062c01b81a50d1e02cc4e989e513fa2a8c4f1414580ea0cd40b64097828a045c3b487eb00ea00dc0c5816d02a2018c4938335035a35ac18386d50dea403c5a58096822f045c0c54145831602cc34440a180ea00dc0c580b3059e0b3411c81b714a901d61ab818b02da43e40318927070600dc0a888c502b201d4050831b03fe087c2e087d10d0a06ac0a28229125620e41168e9503a23a9a116c15900ea062c0b690f900c6249c46280a10636087c2e08037070607fc3e88685028a))))) (q (q (q (ReplayFast.packedGroup 6 0x492c46c90da829f123403cc3c500f103ee2de80d9810e131203cc0d900f20e0c1d480d1019e063c07d80fd02ce066404f8487011e06b431183a901fa021c21d8531054225ec330810303ce3f0a07dc18f01b201e41d4824101f62b3437381f103ce053c26180e5061606b47b2414f8cc60a8495a814e8483188c03c418f81b201e41d482410c4603ec373818f0cc60a847344241819e034406c807907060ea407e81670332027c243808f010e188c21d8531054219840818e7e831f130c26240fb82be138c9fe848702d619fc0c940d98752184406c80cf076e0f0c31d863506ae0cd407d4169803610943a285e0829f04ec7b740fb8cc64ad4287830b14ce37fc1419089056240aa06cc25b019e03441c183a90616036407e819901f6027c0b4866314ce021c7398eb5020632c206cc30b162a0c2c06880cf00ce0ea401f801502b6037c0b4866301b233740a781870c6a32c493f80b3050651dc08b414f8616053a0b4c35705221b0a0a7c0cf01a2019c1d4866301b233740a78cc506c2236475c833f050e509425883dd07a5053e17d80ba81b30ed409e8e6880f309041e28383075201e407e8c6f192a09dc0678199029e0364165857d01860d3c0e683691dc204bc80240d980f2053c1d48c6f01fa0f1406887fd01b2036c0b3808f04ee090400383df031e1c0c038c69700e1053e1d48c6f01fa0f1406887fd02ce033c0b48335029d05a624384eb0c6e1f1c67e4079878a034403c816884cf131c1b48ee102763eaa03cc267078a0e0c1d4818f00f2074c0e6870684cf05a412dc33504dd05a61e2830b02d1092e38086e704ce092a120c4c3078a053e1858a6701a2053c067418f89860ea4331838301a2033c120807904b60a84658818f02d20a241c281f50505063e06780d1000e0a1c1ef80fd240e027c04781031b02063c30e8b911ffd096e09d812f1f4e481c80040798986198c27d80790952096a144c3bd075209042618663059e0a249b890c121ce00a6014840c870b1d6c1b3813b1f390a2606783a9098649fc1418307015251dc04642418986198c76e82a1059e18a430e8ed126e23b6a0dacc8b190a327c65084110f96114c5d88fa917b5005e00b83a70369005e0da81a9002e0ec43ab926902763e320dac1a9002e001c75f8cd507461d5c0da824102ea4f72120c3df27ba0344217928d265906d600b8ebf07461d5c0d493dd079a24941c2891c8353005c0d48ebf074a3b420d4c3b3074e42da096c1611105005e0da82410afe156c8a9843320e6076c8a99073000e18fca53922d1fea0004009874d22c60e741fd8455079a04b4946937b1f3a3bec82391c3002e14bc28c81a907360a24637439d8c7e529c7fa839d087204b47ce463f87624322219d47908624f720dac2410afe001c39c83fb086606d22bfce1b0a821e4a2adc241250e3b42120c3b304820ebc764424184820f349bd845f1cf6117400084430af6454c75088f70ac2497476e42418e3a3a841758e55294e48b498b8e7b00023b6c164824107e22f443aa8b6e886710cc1bd439d872e14641bf403d83a60e747ac81331f2a0ea401e87431f3900f61d2803d1f190e761ce83a9073a074c095855b0e863fd22adc3a5007a3f8a1cec13f02563faa01ec03d07390fde1858a6714260e947be409986de055c67292b1251a02621e0c3df02e90a5e1d783b11dad08f6071805e83d705d407186f30c4212320d0d0bf07663b12071c23d03d60df431f855b013e0dec1b784130c2e068435082c3069e4d3c1e080e3074a0a5c0aa40e3847a07ac992863f0ab6027c243815f06f6185c0d080e30caa0dbc2099165269e42bc81686cd0422040c58b83f70afd18fe0f5837b06de104c36d81eb06f60dbc161834f059a104c11e932506fa156c9a783c1066a02e4891863f167627d4352c1810bf119560f5837b06de104c32a41eb83d616a432ac55b0852027c21486a683d70f5411e855b269e0f0432a80c5251e1b2485790ad0d4a1f0c83181dd028607aa364c3c1047a156c9a78655018a1b94047928f059a16a437b83350d4a0fbc3648a368cab195411e46cd9f121a847ef46ab86161764184459f8c5205521e0c3c10b3e166a1e0c23d0f861d0c2cd86ab04a6156c1e086cd047a1d0c2cd85f30b52156c12c46cd88521b347978b6e8d57031416686330a0d17ce19a82cc8b3f18c41664415882a50f22adc3fb08621aaa11ec23d019d13ce5608c0104ba2dea0f5cf39205a07ac831441988320ec41d18ec488333b3c1d390b48817056c20c928c847b0b340688067251e1bcc20984f3026a150499683d50dea184431886fd047a0e9c858840b268a418a205d28f215e34ac1088143205908f67648ecb1d76167c2ad83ed08161e2c3e0823d0be63a7411a90f08dfb034437984f3059a1bd419a8135265a02440478413251e0ec41d18ebf0e9608440a18e888deb1bcc279859b02691bce1b786f184e60dea279c2c307f61b72233c13f1f3d0d56233848706aa13cc4dd46c3801e03949ed809a8457055c18b83210c1a08aca32457f927e121c4f444e18902061c2fc41758de6134424a82cd07521bc40ba82bf813e1a9a0bac495059a0ea43788175147205d4379913f0302269a0bac495059a0ea437886f302ea06040e6836b227e257c19d896b04ae1b0a0bac6f3227e0b341d48385092a) (ReplayFast.packedGroup 6 0x245405a891c845708ac0958036802715542c291c10025078e3da81e31d120e9474641e3874e078a083c107103a040c0c68936806f0ac401b42b3863e2f4c0808a40813f027c4924037806e39d2158c3a707663f8214ac42125190a461e783d1012a0e5400a42118bd617bc4bc4017802e24ba0a9c06b019e03340488742823b14f408e40bb865202ea08dce7d02763d6a036c12b1ccd01ae108811b017e01b4033807721e2031406180210086054c7d4809109d2121c28a85230a3214842b3856507a601ac329822f0b360a4414a89110d5e0d243528474852b001c1ef82870706520c6a38dbc85230f0c166422f866a18da035c091067601aa0a9c091067649fc1088153250201ae035823e82a708442b3833b09d2054c18d904d05da16342cd80790d4608bc14882dd052a14ec2f88435275607442244295a0a63b8c83f81d102d10a463118312845f00040468196842316342a0859482a71594689411b80da0cec06382b303fa48a408d936f2515046e0fe90f926de248a036c06d1a46340a036c33b017e064468e80d1001201b4117811b023a4cac2f9411d847e165208dc6590b8d046609183e907e60464804411584220e9c1d99082806f0e9473c4025800e054c0be83fb023a045401b802504ee062c1bd82910905009697c817d000e054c096845f023a045401b822b02364dec01282d7116900de9b98adf29861994575803684571d9c11583a71f150a461ee837f0c1a147442f4037a77a00da115c3b30ecd054e003817d02a61bc4310415382fa117c1fd8153025a001c9bd82870f524ef41bf82950fb62b7c15c822b090a04b497c800726f6169c25e829115be0ae214ac28706120cd426091230cb90a463318cc9096e1b62115c02507ed05f6003848c82a704b400386f306f61ea41ee837f0a3a47540c5815302fa4a3419f812282fb05640914153800e0dfc9bd845702b20c7418b877d0c1a1c8c15d8045060e2dfc2c086a91c4104b697c800701a203be1bf851d23aa0dec067818b007e183494680d587be07aa04cc7f506f501ee19a8acc80d70cd41b54017911601ec49640078752001c02f83cd085e035436a83df000a026419a8353002e057415888b50a960c2418783f30a7d005e1d480070562035404c8335000e184c003842f087203541ef83a90daa001403580ef0752035400389150872017c04c83cd264a005c8b28335086e1dac1eb812d1c9622d409e82eb1c9205f43bd412d800e24541d4805f264a005c1eb83a5265a3932035c36f02ae4ac4672806b096102661d4800702a6026400383a907fe0144456409981aa0f7c2178439000e0ea436a800502ba02642cd805f0456333c73180ef07fe04b4726422b800e0ea425b40ef885e0dbc258818526c5035606a800708720dbc165833f09c650a206ac42f086e0ea4003805f06de03bc06a86950f3a1a4c35986b70616299c1ed83170ede12c41a7813881ab03bc1bb80d5079a001c1d48291256a0c2c53385c100be1dbc415836904562dfa148c439086e0ea4003805f079a0a44184830f09b633343b78341056e0c741d6834f058d0a46077837701aa0f340038439085e10dc1d4805f04f60a4415b82bb00664acc2e0829506d2068438e82b50b62087400186e0856b1d7415a8acc852b0dd49594291800e0ea402f836f062e0a440d083ad069e1b44a1285d28343068414a83a71db10a461e683a90e3a48b43d385d881df03541e6800707524594077830b0f3a0ac402f88b70522213c76c871d052b0e940d040ef8752001c02f80ef14ce459406a83cd052a1c7410882b180a222da14ac3a9000e017c0f088b6852317041d6422b8ede1c74108805110560d3ca0186790d95084675583a51d5d03561d480d52659060e19f82ca81ab0ea42cd84370d6615042cc85650f220bdc2b5800700be525495980d509b6045c533882b0edd03561d485410b3215942cd94952566001c3a38637086e10e4217877b06320b44064c33f1169001e0c183c10752062c06a80cd030a035406680cf075208941e685f5152a017401d8183012208440ba831d062e0c84001824d256616c40308439086e001c15d877b059e0cd42cd80c1233e2cec0648bb106b20a546c340d5830608ac0ad800301aa16c421c84c9051300fc6a3422b83060ea40c5867307820612108c3a903bf0f3436e40c98192040c26a418387524c940c583c106de060c217916506fa146c11581df0961060e1d48672800f0f041448183087210bc21b83a9031619cc0a1928d01220ae40018a671aa237ac6ca8007052a08445744289878210bc1d48e3b0172062c946815d03220344462805c8307060c1d48907085e4a343394183887210dc18e83170006518495a8a670c4636546a892111bd5001e3ff835b06160ea4529800707520d6c0c1822500ba491401d8a9509ad060e0ba83df0752062c1ad80d1019e10bc946840b1aaa05640c140078316166c9ee92b5265a150421781750ffe16641ef8633264215ac95a87a506b60c2c1448215251a001c1088d9485130d6c1858a63022e097411285ed15c909be1ad818d030e1c6c65892931269096e12d866f171a02cc527425b968602cc506424184ee0b2a0b3c07902ce188c00b416789be059c0c7c62b0569059e26f8b3b00f20dfc28d85190c4618448918609059e06ac059862909be)) (q (ReplayFast.packedGroup 6 0x151c35f826d03624dec2e480070cd215cc14793f884db454c05180eb04e61ed4137826d00a23a32073c0e70cb90a3e3d382971249039e8a980a3278a03ac2b780e70a36153c41b810b12522d1c19a835306120c2c3079109119e098c48140e7a60e002c98b83fb22a6028c075837f052238bc1e680e684eb042c494426f8146001c246937b106e034a136c3af27f1042e3da8629166d00ae0ad802b0fea042a12ec70306d220c203fc8e700fe07d4401425587760172120d46704823a1c0fa90248483079c0f48eae8417082c09a423180b6154c15080bb095233220c7c0bb04da09d209dc18f0275082610482b3046108263158208846f05d40ca401b80363fea118c68506263a02111c2730dda0e7c04a800b079e36f210ec3df05a108463b884f683f3147490141ef93ea08442f4896e835f07e481c41a784e618820a4c729110503d60a48bf101ea069c4d38181123a28e423f836b02ea13b49ca8c790672319c6218b1f06622e920d3c14917e203d489f414981ea061c0c68a390afa269a07ac33517e2061c0c68a39010e269a02cc61700b208740a480f5124a0fec0d7846880b30524a4480590c2e069c1fd83bb08d1069e10e81492912069c0f7846f0d8107be1f582be834f0524a448059078e04cc0a4948900b2015410e81ef1faa45147e8832d25da1bac0628fb71fae069c775421d80b20874201834f0292522402a836f082607bc38881331ea2088c118877301e205fc3fe834b0da60d547eb423181720cba111c48504461fb44148187031a098c121422390f203c43fe80a0843b0dbc0f784130562121445a41ef80b20dc402c864f0a5607bc19f82bf00b2193c29581ef067e11dc51f818703020fe49ef89b083df03d4492405988520524a4481ef01c60164118892083df038c49241af916252220cfc41b082e12320c9c41d0dc501661e6805882d33a040008fc5107205a20a5d05503b63aaa09bc1370c6205d40a580e5257e04dc3188565056a053c273414b896a04dc3188620823f5194941811e826f159407292bf026e45ec23c413781ca4afc2cd8079091e4dc2029d0910266111c7eb8463210901360a5871706be064a013c4150371006e00d83c51d01006e1d98383009a3f1429a81ef003611ec11b8559004d01360fa804d026e402c29983b30706006c23d85590aae009a00dc3b30f621e3400d8fc50c7a0f5420740279f9e10f47f2401b87660e0c3d992470036095478a83b300a61ddc0138fe50f3e3f3a09bce8107660ea42a6819f0556198c10e8137061a06bc00084bf0c3e24a210ece8107660ea418584bd01fa04ea0cfc1471fb5063e097812b1cd504ee740813b1ebd04b6a2a83a9251d00b60968159067e03440678067007e0d9c5498d4d005a037c946837d07520e02096c0d1025a048c13d8fa907520e040479197005a063c1ef870712c2056c06f928c831f18ec0c789ba805b0c640164199867e1a0c3628801063200cc016c02d0575065619a816f0c7504de0d6809125d9049e03c822327cd040e331882b050642aa050c30b026e067c06880cd01420d5c25f84e7225e0f2441486390a1e07b2050c127033e04dc12c8a67019a0344185807d04260ea4050828f11124b7c360819909061f9a050c3a901a2100c24f92b506e2096432286a1078e0eec47586c101423f4c8478103032902860998fd10fce3f5477581a7090e02847eb42138426124403c42138cc6084c1fc8cdd2129084e3318187147e32c423b9094833f22d409bc30b067e100c203819f010e186c09b419f867e101c2018663024e0c2c03e80b3010e033453383cb01fa02ac3a08841031a1a1423a8f8704ba25c45f4896c824f0c2c109850b086209dc093941910c204dc6b480cc824f142c13b843101fa084c331830b14ce09bc3a040a1a3de4f04340407d86a60d3c284812706b6090405085910cf20c2c07e807d033e0b320e7c3f11e65067e1c183c902460b02050c353098e0d4c31c85fb10e2067c2d88003069e0904093835b0a0a028413985cd0baa174423e8351069a192425640a186a6067c1a785090dd501f6093835b033e0d4c1a785090a0a1a748ca85030c5a01f423f83eb039e0b8453380a1079501f60cf869d024e0d6c10e85cb0b9e0d3403e421d86a60d3c2819261232a17dc33c85a106b1049e0cf8353069e049c2a38678824f049c1a9819f070a140c8ca85f709260e0c6598376824f0d4c1a78509033e0e1409385030a8a124c1c1815906b614141a0855f058e413410e83090b850e161a7835304820d6c3f34377894206ac2f24361837a2db21adc353069e067c32883fd05c613a45a3920485ef0a0c1358fa11e162c8c7c7419f86a60d3c1b085910cf235ac0cf836106b624cc249419f86a60d3c1b085910cf20c3c18482410a1214140cf8607047614547288493079229fa0cfc3610b1e0d6c17b83530c6e1644293819f0b0e0d3c12085090a0a124c03c9375232e0fac11d435b86c20d4c1a785910cf20ddc8ca85030bee16841ad4377916a0d4c1a783610b2219e46b5436186a618ea1add26106b32aac2864329854a03f218fc47d09b10a5e1d88297075e112c73c431d866a18e218bc6d9074a0ecc76042fb866a18ea17bc3530c7618dc2c88d3085d70344067945500860e6215bd0c7074e3ba215ac49d0d3506260c48bb08563) (q (ReplayFast.packedGroup 6 0xf14209407380e6087c10d80550126039c019804904e60524794891f01860dc42f392ff078a175449d85f304b20aac2278da5048d0526039821f0126086c0a48a9f0fcd086e039821f012622d40a4c335078a0b32049c07300660124073823d0126086c91b8db5043e0dc413982c30756052417983e516750526492823b0032052211dc477147e0604442421b812601cc10f80e7047a0dcc1b8803304e60bbc161860307562cec1f280cd123e08ec10d81330285086e27a812b0a5a3e5a049c073043e24a402a804901ce08f41b98371006609cc13780931e52247c28a82f305860eac12b82611b4a071c0aa81e9137610d410d92b484c3012422792b504da26ec2bc821b0859024e0198073043e08f402480e706e224a4137826902460a5c13084770126119417f801f9e6a423c00f9080852f087c1b983710066144c7d4865f04ae024c5d882a108ca0bf484a426f813e26d40c08a4084d30154015837304d236940e3815503d207cc03086c125664df4169809111ca0384018886684d30dc404942618bfa2fe2049c257089e024c959425788ee321211ec073078a087a112c22504ae16d44f6422593ee06044ba40fb846603ea10fc17d047907be2fc818103dd01ce073807282db4c7c0e885111e5a0fc4833407380e60e0c0b68033000e017c177821f0942088e24888a52359087e0038491235a343c0d8cb3b137505b60398033000e0e0c02f82ef044a03e40a6864d0182124459d80c101d226fa039c3fb0a5500e60de8fd0806706c401c822300660f1402c4033844600e4019888d256601cc05981b10092039c071837106e61ad429283090c6a087c23e81c302d9088e01c8033111a4acc03980b303620124073880f0076017400a83c506e6149431a847d0aea070c187822302461b043ca4223883a1a7a0a1c61d0c523fda019c0390362039c019805d0ce6016401d8143101d016611280e30ce61f0c6aa800724ba023c95380f926f61dea019c039016606c402480e704e60f141b8864f00b200cc12c84770e36098404787db0b3d00ce1e28057007202cc0d880e70066088a129c08f137500ce01c83c500ae01cc35a83730362039c0194247886a07a40aa403384e60c242458725006602540e1844e844709cc245940103ad016601c8371078a02cc0d880e704e601640b692b301ca122a0b6c44f101e0964185847710da1c6a02cc05706e60f140d882730aea0254392848a80af00e402a802b00e61ad41b983c50092039c139860102da088c140803300ae15b404a915707b20f3c1f38f29254e01848a8930503d2079402c908e80af00e403986b500660a0402483c506e60154015860102da0dc405981b101ce091c2b8850f04421bb4030808f03d2079402b86a105b2423c09f8f80848f0bb422786a102d60aac12c4223809200e403983c506e61ad402a860102da02cc8b48a110362039c01981230092203c181886d04b2167c4dd416d883a087c89081b8806700cc95a8d352565015e8b4824705020ba430b8329107d00e602480e700be17fc02b8db5078a0dcc12980390a4a18043278925043205b40aa41b18092039c111805f0bfe015c6da83c506e607848d98253007206c4300821908da01840f481551249088e02480e704e602cc0a685b3017202a422080c72566088c1e283730c9e12641008123085a0f9c794806103d2055415f422386fe0174891870c840348242ef89e719fd078619a86b883af26ec4d784ba81cf0f1c26f805f010b001c0714075925209a4481404981ce0edc051808500ea0ee4137852b01a2012413a40a581a209d203ac0e707720214073837301160e3c2bb8074811709cc04a83cf14d101d607380a304de20dc1b88373010a01d46a0879b044501d607381d7014609bc0f08075106e0dc41b98085076e13f432f847d0ae60e4c045800f08420b4419f88f90d55022e0f08075106e005404582d1067e034445a408b8612037c06d8a030ef5021607383bb010a080405282970116039c1b983e50c6a1494450408584020a5c0738273010a0ad41b8837307ba0a4417542b5876e039a100c0a5052e09bc07383bb048208041c18309087a09d40858085011e152c4dd420181ce09bc14b80a5077609cc1b983dd040216a4042808f052210f408589ba8403039c14b826f0776080413a42ab88ee1c6a052c0e70776039c1db80a483af01f418e83350ade1ae467b40a5852e09bc07383e505f60f941b8852b0092075c08586b11252011c05242978772039a100c0490a5501d603a81f5100607546e3408b814609bc07383b904e6022c1db837307ba0a4421e883706e20a5c0218393012a088c1008825069e0aac8d98b4d01810aae19f809111690a5e05183e501ce0ee4139808b076e0dcc1ee82910122116c32e429187f647a41c886ed123509be073827300664acc14883dd011609bc1fd8391123509be959829107ca039c1dc826f10d20dcc1db80a3052e09b416a87d2852f02442b7865c85234acc0738373052e0e3c1c98290852f09cc04a85c929210a4607383b904de0edc1cf929705210a3e381828e8523141c959868b25690a3e1b4875c84df039c13783bf070610f49e2426f8a5601241dd93c484db025441281b081d70cd41ba40e7a50e028c8a9827301ce038c075826f07ba0342073c0a322a603ac07385b107b6) (ReplayFast.packedGroup 6 0xd0429385230a3a00d41498324806b0c2438792f31a0e12ac3254009805a006c0fc869904820c2c18482d904fe0b6c01b8009038200ac01a825d184a08b448982a70c960a1443387f5116900d60e086990cae0d14142898b0029002601b801b03f2090434c85270a464aec47d81cb006a002412e82070b5a0d1421f92fc806f006c0fc8699006e4aec01a825d0cae444a01bd0f700964422016c01b03f2149c29193c506160c2401692bb006a0a3c32b85ad22260f9495980a4806b0d3c579402d806a0e0c00d81f9278a0c2418580370d5601141a78af3008e093401f880d28ba07dc016404783fa1f1c95980cf04e9011600d81f9278a0c2c29385230c0a0a3c893824f142a195c959920d268100de00d81f90d32149c29186410c8e19d40df828f049e12942d68321043900d600d81f9278a0c2409a8371006e4acc01a93f9021619dc33a825705e208642794037803614740fc93c506120c2c34c85270a4609cc01b92bb04520a3c2ed85ac806f0c2c1a08135061207f4370898b095e0a44226403580360dc40fc8135278a0c2429192b327f250e40858257006a4b7c1cf84f3008e19ea01ac27307f6190a00dc037003601740248135016e00dc02e801b0092011409a854100a246e42ca85511a2e0dc41ea93ab00fe00d402d8074806b095c207878b23460e2c039804f006a3a8a03fc14903ce252a039c3ed070d016e1f280d0806f011402e801b009204d42a08051006e345c8dc83a1224e0592022c04500a3006c13982c3003600dc02880e30191014600d82730826017400d8049026a163c2a0808b07ba0c7c04a847d06e2140407a803704e6142c16686810c620d5c2d7826d26a60c6c18a80510ef6016c355836702d9016e09a944724de51dca4180cf0422027a028c1171a5a0e2201bc01b04e6104c2f9805b00a2017400d8049006e0dc416683231a2e4d4c039854123724aac16783490d5e164c127831b05da187418940738a8246e4091887f256a481c271823080b7193c028c037003601441fd859b066a1332028c01b01c601740248051008a03d43778924808b166c01bc05d0036012409a401b806e006c01283730296017402285a503c20c7419a80eb017e18ec95994690811011602e814b00fe00941c1803700360dcc0038099017a01143be805b085a13fc039809f21e64acc12080db067a0c1c14f83d9038a189a06dc0c1023101ce07c9483236e45a40e3914709a2080432e405b9f521df413980fd058a0cf425e80db06d60f741ef84b0808b0174003814b004a0e0c00d8037013201fc05e804509c6040403982d725e2016c0c7407380ba00941c1801b006e10b4003814b013201fc05e804500e5040601b805d000e052c01283830036026403f80bd008a0dcc95992b507c2197c29b842d00e713fc03940458246011416f82d9241a090495992b50b8a0cec68f40bd800e056419f83eb0966475428782d10cb9026602e814b00fe00941c1803700360dcc13a93c525664ad49be82a3053a0c0421684ff013205641f584b3104e02f204cc12300e70fcc09d4037806e006c45a4037867e00940038273059600dc0398ab70612152c0bd91d502b900de19f8159004a0dcc02e814b000e00dc03f82d123aa05ea01bc14b00ba09cc31a8525006e4f14184858b25fe152a01bc50f0ae234a40bc401b804a052c003805d00360654068803707ca1a0c31a8309043500de02e814b000e006c0ca80d1011e1f9a00dc025003601cc1848683004a006c039830b0296017401693b9256500b606880cf10da0f9401b89ba803700941b983830296001c02e93b9019e053495980d104820f940a7802d06020fac216803705660c4c00d40378216143c59d40258296001c02e804902fa4dec01283fb006e05a412081e3022a0fac0b181a7059e38d423881930202033c068809901624fa2080c3ff11de040444b41a7834e05f20b1c14b009201740b4800726f6090403f81e3022a05f418092f1062e016c1508163199104560be8007022a0c2c0f8941903b21c0c68c850f019e22d20f8c1a123260da40ecc4cf06fd04561878309022905a60a58025000e4dec02e804902d2078c287857108fa18ec19a80cf02f222d20b4d3bd0c69052e1e1800727b9052674481d11d35023616e82b302d101d6311808c80e701cc02e814900ea052c0e181c1005607641b991b880eb017402480750ae2070401581d90786345a0ecc2af0481052e9e281172622093c2a185670a51052602e822103e6076402481f10296087c0a44221964207cc02e824103ea03441d041f5a5660f94048865a83e7017402483711a2e01d468783ab070647ac14691a50442002c149829483b301740fa81d900ea143c06784b31169076617f861d03ca07cc0ec8e911da61fec75141f580ba012475581f51d660fb430e8c7483eb3aac68b80750a1e394c59183c31d5d01d69e29175022d01ce187805d009201d411d80731d56052c0fa81e721061fec810423b80ba012468b83c30437017412093c506e64acc048822080e701cc0a4821f043612ec63a421f881a013c01a8e98843749b4010840c82933acc0fa81e703b6426c81487fb20b901ce1f68eb303ea076c37d909b197e417202ec27300e6017402f92371b6a142c2fa817882230cac54a405d84e601cc209809302fa044402e409384e6)))) (q (q (ReplayFast.packedGroup 6 0x166028808300b101ee254807b002501ce041805107fa12a4059807300260cd42f84073810601441fe84a90166034403985f30be101ce02884fb009e12d4043801d0bae0a1c9fa939500f2198c2f180f500e60a0c13583ed1f1d020e02883fd0106014404280d1096602ac04380b3013616342c9408580a202cc00983350b25020e02883fd096602ac25483eb009e021c00e85d70106004c14383350d06147c8cb83130d0a3ebc09f90d2810723141f580b3010601d408494470481020e00e85d725d901d603a81db03ce406203ace9103a23a8a028c683009e01441438013019e03441f58367015e02ac00e8383096a126c04380b302b21cec09280dd00ea01e4124808306221a1413386230989020e00e807d0c6e16ac07f4075a09a4c22039c3b7003901461f58683016600742eb805100fa2a5c055830f0612147c2c183810dd6343c30a80d880a32a44028406f819e18940684051810e00742eb919706122524342830f00a204fc84b40518d0a01d2027c05108260074027807900de021c2eb81830a160b94341868500e60cd41ab830510c2198c3a08949031a06948544073882600742858683009e01e403782e50d0a021c2eb80fd030606ec03980e506460c14430824b00eb25247c340738d0a00742eb80fd0e0612a437382a106263ec2027c183010e0cfc0ac8051001e09f402780d1013603941a0807305ca01d438190f909f647fc69e892b25864f34329407580e601440078087009e034404d83410d06060c19a80750ea20c246b883ea80eb0cfc0ac8653221d01ce028800f003a175c5a783d2809f013c209405188262a4c028406984e6007428587070152048a032c2cd003a142c24b8309059e107a013c01d004e175c22c9196804f035c00e80551b9248341fd8011244a465c0138fa904f619f438180e509950176007819080b706f44ec405989522b3200cc12d0269000e00e80cf00a2003431a80cd209a128c1dd80cd0c6a089c041801d019e01546a185b10006231c2f98141003233b41854019806e299c6a680f3102d003602880cd003a033c02a801300b20394006819b00ba231c11f8fc9044e0e7c375854706de175c04a86030916031ca42805b00ca113c797801914d50196099814301ba34f202dc6d500b6316a02ec05901ca033c0098b3b18b601743818a971375017659d80cf01ca004c36a82cf018e12cc02dd0a3134a270c4da89c112ea0fd44a2405980a2033c0668be3001e01a4088805916760944851822512b901662f185130ee50146067804f878a0072025c2f50845012614e82a901c100ee2f58691132a101438c402b8d1e1f9a00ec0e3003a001c1bd401d809e038c0c582e3003a12ac0cf8821032607fc00d8a9510ce023c01582cf105100ae01580e3003a10bc246804f094e062c25581ff10ce0f8c01d808f287a064c0cf8821152a006c024804b0c6a2cec2f680e912b9012e00e80e3085e062c02784ab03fe219c047943d00562cbc34391cb0a9e146c28c819f0036492c171804b0092448c30785dd066a016415c82f6803b038c0c5804f05c6012c0ae8085091a0dfc02e8051066a1f9c042805101c6062c01580490942088c11a804f14a20b8c19a85dd0c22012c0ae848d06fe017428e801b26f6492c047886d11b200741d28ef706ba40d200ed04b21b63bfc00e833680a3013c0c5804b02ba038c042848d06fe01745288b2f26f600ac92582e304e60124028805b2802023c43687db0e06059c15084e509de34641828215211242941f68b1c80bb013ca0c851f24c2343202dc0490316013c025802b14a202141bf87e700a3147400d851b0a32038c246804f05c61b5413987050982169c3028b3b248a11c4335859d1f520a2a015c0d1011e013c0c5804b0092038c0158185251a03bca1e822a8057033c3be82890055013e06a80e28097038c0ef82bd06fd012604293dc808b0cd40ba403781ea1bec0e79086804b06ac8ab4013859a0f140f5400583d6017c0238023006e00141d9857b0342004c246937b088611747749153109e3aa492e85611dcd004e24a8396800b00dc0238023076615ec0d085730aee15bc291800519c63b947548ee90c3201147738533002600948b2884e808b14642918437282e197c2468379096a1a6c1ed80d2806f011c01180451db2012401b8007230d012602292851db100de291856b0aca15a42b3801b1d523b9476282b705920fb42288036808b01140239269068d0116023804526e61ba2022c0470046011497186e8808b38a40d0800507f6125422e8455251a4dec87282d11e06413c8a980450351011e20c804700920ebc1d88ed88093106402387211d9d011ea3c83fb092a0a6c1399186808b41ec29c821700c9008e0118045008e3f9c1d380e71d05011e022802328f212549ee404580463ff41d983a51d06028c7f3402380460b32017c02f07de0be2011c3c507863ff41db8fe70aae0ea47418347028e3f7402283d504e60dcc01182cb1e2e0cfc023867101a246dc43740479a82401430f87771f8e0aa409440458c7a0e047e385470eee187c802404189e2291a01bd27124ae0e3201ac035048617cc50e826313bd00d62f9818d143900b6016902103ce3aaa016c3ed2052079c7594009803607e4291802d00124acc95a80352576072c0fa804101960e8201ac01b04fe) (ReplayFast.packedGroup 6 0x9e05480cf016209dc4288dd0801f031c05480b9039a000c067802700d6093c18a8365088a0cd419182cf003a000c06880cf009e003c017864f0d0a1d24395803126fe03f4156943d011a33ec00d8196806300741e187d2805f16e4a3581d2804f02a40a8400f80d2047a006c01d023a023c0fd4003803a0f1c001801d00aa0952001c01d00261b54027800307f60e0c327850b0862185c00886eb28c612d40a0842703724bb43b98b3b00ca009c3359151059e1b1c15c828a800700740178013059e000c7d48685009e048c19c8031063a003c02a800d0ec21ad46a6815b006e2b34159831303ba06dc6c691591f9d00de0918036801b07bc513800d006f0d840a1400d959a0acc0ee8fcc800700bc018801306460b3c18e800f009e00dc00680c703de000c33180bb0c521b9c7d64003805e0034063833b0062007402a804f08060dc400192b50a2a158a006c037005e00c400e801306460c74007804f035a003402480b906e2247c2f185b9007901260278663017618a456686e703d23dba006c037005e00c400e801306460c74007800d00c20dc433181e905ed00de0178031063a007402780f701fa02e41b88515001900c600e801306460c7402a804f04ee121c6cb84bd10a2027c0d693df09c6014433180c50bc61a840308b3b01da095c15084f8805f007402a807b04ee2144018802f003900c613b801d00aa214407d402f8142299c18580c5006d003e00e8055001e42e430e802f006203d41f88f3b018a0284019c68f00f500c600e8055009e1d7c4dd8277090e21440d68bb1205e03b40d1818715fd00be00790b90c3a004c027831d059e00bc054852d03de3f8435084e2805f048c1598fe0801f00740098055009e003c0188033064600bc02e90751fee04c4099812b2136432c7cf83a9050e014407c943d01fa012428b904903a20162028c01d090e21449ef805080bb00740098323059e1b5402a83ed00ba09dc2438d9710a2027c9ef85e31676062202ec3ed009e1be40f780b901521a140d78a99028606d2017c01d002600cc191800f0062013c350812309c602a47d4891f001a0f541b880bb0cc63d2c83b90e10aba00ba019c00f0062007402a804f00ba1a8409080df01060fb41f78f9f08ce02447a4813d21961a3c48f909b254220a43b99127006601cc3338c248107013c93c808b1676020a048cf9f027a0c2c84d405d801e00c402e8091090e024c18581ec8127013c119875e8123013c11989ba80bb00c400e8055009e1a3c4dd882924f22cec0a183ed012604ac83a8f9f03a20aa48244031803a0154009804f01ea18d419a809907da0fbc83a8e1d1e920314050827b0d1e20a40e880312091003e009804f012a369400780f5066a0fb41f790e31e92247c7fb845104b1003e00e8095290a146402a81c71b4a004c05183231f5206cc00780a506c6017459d807902aa322a02ec5210a32007402a804f0bbe08fc048805d0ac502964fd8364801f0074a428013064601540e38fa91112148c02786a1123e048416c84e3001e44745f1837100360bda051c01d00aa071c6d2822d009e096427090e308a23fdc35082d91f3e04f484d4095809e02546ce85750132028c184822d024616cc06389e716760acc1898ffa814708b400e80a30a92031c0e490f913ce031403c85070159028e0278123003a004c36a805504b20554143807b061e057c42884bb0cfe043204cc01301ea0cd418483ed061e426a04ac01d00aa013c05487610d6a056c140809501ea18d41f683ef0062387c8248f49018a09140508efd0d1e1aec107882912d607940b0909b054a3e7a04ac1c30152007402a804f04b2025459d89bb04ee214403c8099260a1cbc0aa4099803a013c59d875f137609dc02a885117620bf43e2909a812b02a40278095012620a43af808b09761a840988142812b00743b086b5038602a402a8013009e4c14116870324fa0c2c142868f02e21dca049c04f04b2007402a80930d4202544dd827710a22ec417e8fd5213604142064095828604c425d4093809e075c045c27702d61b7a00cc01901a102160bb823880d714f402781cd088216cc035912d028a09e201fc0d1007e10c4a2a403f8c2e0b3406780d100ce013c03b803f06ce048c1f294550a8e02a43fb86450c06044c35687030802449c319820a810728dc0c38bee80f7013c3f34073809e06c202dc14300b3097c02d40518bc601e2027c04f0d060074327833f02b2014434b820524c2049406f928d003a013c44885a880a30144027801d0d0613b436a80870bae01640c6872d1306410c4d84059809e014400e864f010e2da2028c04f09da02cc02880c10c5e0164027801d0c9e021c06883dd07d616a400e807904e6175c8cb819880a3013c27685a908e61b5400e864f0bae014419185a5095206d2028c051009e007432786830d0a02cc24088530c22016406780af038e0c3c1848eb704e2418202cc09300390146027801d0c9e1a0c342805110a60c3c18490a680a3013c2d4801d0c9e1a0c34280870166175c2d284a906261b3c03d8a27079241fc0ee90e2809f013c25a80b300a2016403980c1059e13fc2df8cf10b76165c8e94073803a01f42f98335272a168c9fa807880b3014402784b5010e00742eb808300e601ec06884fb00b20cd4117939527ea4944141826b1f59)) (q (ReplayFast.packedGroup 6 0x4494800d09a20014008c6d71259001600088f30016000413980050a16100c492904312410016002800300020ffa007c0030002002c35e89290dae04e42d3892c801b0004481400b80020cfca148001000624a415890f3119e099445b400580022472001c001000a000c0438326800b000400286d50006021c2d284d1059a002c00b40058006021c00685a509a200140008016801b000c0438001064d0016000807d06a6140c02f8047000a11840be400b866a0db403e848909fe05f433e930e8007000c19a913f00130004a1440038006000444e400381120006001801d0012055c13b850b001a003c00880010d1e1a2443c83430016015404b80cf01624aec1d580c108421b140384011801e003400484870006178c11f8024800300240068003003a01e400883ab0002029c05483068003007403c800f001a000c00482770a1602140008135026e122a000c003001a002400e807900220d3c891800f0702007402a800900f2004430b82cd00260204007800d04ee142c04f84870006013c0ce817f27fa191468483552066000402680528027003c006801d001209dc89784bd0da601e4245400f801a000c0048487011e50044369209003a01e4283400d801200742c4800d011e21b4050400d8012162400e807d0c2209dc285809f00060214243804f001a18bc1ab8631001e015442880a10616299c03c8081018a084c01a801f033a061c09f873f1f05003e001801d04ee142c04280cf026a0ea403c83810d1e146428d80b10c1d0036001801d001209dc28580850026003416683c30039002600e800900f60cd42f98013078608da006c0190c750026001801d00120344009807b059e0c8c0609123224a02b405480c70c9e015c8908197225a003a004c07b0006007400480c12246449411a81cd0b6602a406391f9225a00340628da104062f8c32780570062003e16e8acc801b000c00e8009018202a40e6912523f2031c11a804f001a185c00783fb0c9e047c235400f809e048c01886ae801b000c0049123018216cc063912d039a0074054912523f202e411a804f0706048c018802f05ba006c5664009809e00741a781ab059e16fc27f84e9029a100c2f1801306da4a840174003809e000c06780d100ce00240618043001a006431a800f002a008c1fe81ee802b003c00180cf01a2019c02780090186010c0068135003a006403c8b3b0c6a057c047842b0cfe286c1fe85f8801f000c06780d100ce013c00480c30086003409a801d003201e41d48b3b0c6a01dc8788515145600a407c82a9090e023c712842b13ba198447b400d8006033c027800901a2019c03b90f10186145400e800d001e0ff400a834900520e0c1d4937f01f2027c6378fa90d0a06f40104015802a003c1fe80090b2500560078335227e0052010cfc11cfa3f3480481d5032d005600180d1009e003c0a9801d066a027402280f50c22033c03380090186010c010807721e21454a3280f907aa103c3c5860b002a009c014c11b025e01b2013c3ed24a6083474d401580fe0fb403a400f80f6003418588790889003600180cf01a2019c02780090186010c03b90f1001e00346f38a2b002a03d418783ed007d005600180cf01a2019c027800900ee43c4007800d1bce0c3c014400f8006033c0688067009e002403b836d059e0cd405381ef1455003600180cf01a2019c027800900ee030c00e8a67151e009c1d48c6e801300cc00a8039003a0e0c0048003019e02c4027812105020b9c01b80d106ce003c006868f053220a426e92791a6a00ea006c0150012007401983830006033c058804f0242056c1408127001e299c03c83a900720ef429e800d022e00b407a91b8801b013c00e8829001a2c2403e86330205002600e8033070600e400a800f0006033c058810f005628ac12780370386002407a83ed007a299c01fcfd1025e3aaa01ec0150072000c067810f049e070c00e803301620e0c0158037001e00242c886ed01ea013c347880b1052137401dd1990059002600e804f266601e43478009105100ce0078003019e02c40198039001e000c53380268073003c00180cf016200cc185400980121dca01bc00f0006033c058801d003201e4347802280570e7c8a2844d0636311a011c04f0c6a06c200ac023002a003c00180cf0162013c01b802900560c1201bc04f00562182014c003009e00740138383077a048c5158037025e00a47e840379ce61874159402780de018a011c015001e000c067804f003a03d4184830f00f609dc285825902461d2451583ed007100560078003019e02c40118635003a033c0688067009e05bc1d4803f002a1f4c07887e68047003c027801d00460fec1c1864f00221dca011c04f0246003c0018037004e082409780230c5619b40204037801e000c06880cf009e00741a7822d08060bc465980191676094c1c04027809e048c00782590006033c0588703004e0c1434789bb020e050a013c0e5096a003c00180cf0162013c515802710a2134c430824109761d7a013c04f24f226ec01d804b0975003e11a8003009e07341678335017202a4063800f004e00f40918685006200dc09d90f901f900f606780d100ce0074327809a806f000c068804f02461a14018813b01fa0ab401b943d28d633ec00d40378246016c5664031809e11d40c0825b1485) (q (ReplayFast.packedGroup 2 0x14481814d000224740008009113a1344496892f00225064492800d000e24843e58fa911d10026001800b000224a449785eb001a003c00485a721e624b446785b706661a3425c8007124100260b98008801f0004007892e801b002c2954005800a00340008273098224ba008c0030002004449440058006) (ReplayFast.packedGroup 1 0x891d0006000400280b5122900160038087000223340024007800a000442640058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h66 h76 h80 h84 h88 h95 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u40 (R u24 (R u16 Z373 16) 24) 40)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7389,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z5239 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2038 40),Z5739,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2828,Z6588,Z2828,Z2828⟩⟩,⟨⟨Z275,(R Z4758 u8 8),Z7698,Z275⟩,⟨(R u93 Z1292 93),(R Z5357 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2260 12),Z5843,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3046 u124 124),Z6777,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4855 u8 8),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1440,(R (R Z5461 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2482 u104 104),Z6076,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3311 u124 124),Z7025,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5133,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5577,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2647,Z6276,Z2647,Z2647⟩,⟨Z3645,Z7242,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4246,Z7513,Z88⟩,⟨Z1138,Z5267,Z1138,Z1138⟩,⟨(R Z2133 u97 97),(R Z5762 u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2853 24),Z6662,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4785 u8 8) u84 84),Z7723,(R Z321 u8 8)⟩,⟨Z1337,(R Z5385 u84 84),Z1337,Z1337⟩,⟨(R u109 Z2319 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3170,Z6813,Z3170,Z3170⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4886 u8 8) u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z5489,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6115,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3368,Z7089,Z3368,Z3368⟩⟩,⟨⟨Z883,(R Z5166 u103 103),Z883,Z883⟩,⟨Z1818,Z5623,Z1818,Z1818⟩,⟨Z2705,Z6378,Z2705,Z2705⟩,⟨Z3738,Z7280,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,Z7549,(R u65 Z126 65)⟩,⟨Z1167,Z5299,Z1167,Z1167⟩,⟨Z2185,(R Z5792 u103 103),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4802 u8 8),Z7788,(R Z351 u103 103)⟩,⟨Z1368,(R Z5404 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2356 109),Z5980,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3232,Z6853,Z3232,Z3232⟩⟩,⟨⟨(R u12 Z579 12),Z5067,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6162,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3465,Z7154,Z3465,Z3465⟩⟩,⟨⟨Z979,Z5188,Z979,Z979⟩,⟨Z1854,Z5662,Z1854,Z1854⟩,⟨Z2763,Z6422,Z2763,Z2763⟩,⟨Z3818,Z7316,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z194,Z4538,Z7586,Z194⟩,⟨(R u24 Z1210 24),(R Z5323 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2225,(R (R Z5815 u60 60) u124 124),Z2225,Z2225⟩,⟨(R Z2994 u124 124),Z6757,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z455,(R Z4829 u8 8),Z7837,Z455⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨(R u45 Z2395 45),Z6024,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3274,Z6877,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z682 16),Z5090,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5554,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u49 Z2590 49),Z6218,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,Z7187,Z3564,Z3564⟩⟩,⟨⟨Z998,Z5208,Z998,Z998⟩,⟨(R u98 Z1967 98),Z5720,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2783,Z6512,Z2783,Z2783⟩,⟨Z3878,Z7364,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,Z7393,(R u65 Z24 65)⟩,⟨Z1095,(R Z5250 u103 103),Z1095,Z1095⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5743,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R Z2836 u103 103),Z6600,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z282,(R Z4764 u8 8),Z7702,Z282⟩,⟨Z1307,(R Z5366 u84 84),Z1307,Z1307⟩,⟨Z2279,(R (R Z5854 u60 60) u124 124),Z2279,Z2279⟩,⟨(R Z3050 u124 124),Z6797,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z524,(R Z4863 u8 8),Z524,Z524⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5469,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6084,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3317,Z7039,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5139,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1788,(R (R Z5581 u60 60) u124 124),Z1788,Z1788⟩,⟨(R Z2652 u60 60),Z6284,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3684,Z7258,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4278 u84 84),Z7518,(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z5278,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2157 u34 34),(R (R Z5771 u60 60) u124 124),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6670,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4789 u8 8) u84 84),Z7730,(R Z325 u8 8)⟩,⟨Z1347,(R Z5389 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2323 109),Z5875,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3182,Z6817,Z3182,Z3182⟩⟩,⟨⟨Z564,(R (R (R Z4898 u8 8) u60 60) u124 124),Z564,Z564⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u113 Z2517 113),Z6126,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,Z7093,Z3382,Z3382⟩⟩,⟨⟨Z907,(R Z5171 u103 103),Z907,Z907⟩,⟨Z1826,(R (R Z5635 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2719 113),Z6386,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3765,Z7285,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4378,Z7553,(R u65 Z130 65)⟩,⟨Z1190,Z5308,Z1190,Z1190⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6720,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4806 u8 8),Z7818,(R (R Z401 u80 80) u104 104)⟩,⟨Z1380,(R Z5410 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2360 109),Z5996,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,Z6864,Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z5071,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1535 93),(R Z5534 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7159,Z3495,Z3495⟩⟩,⟨⟨(R Z984 u84 84),Z5192,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨Z2770,Z6430,Z2770,Z2770⟩,⟨Z3830,Z7323,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4633 u103 103),Z7603,(R u65 Z226 65)⟩,⟨(R u24 Z1219 24),(R Z5330 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2237,(R Z5824 u103 103),Z2237,Z2237⟩,⟨(R Z2998 u124 124),Z6761,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4835 u8 8) u60 60) u124 124),Z7844,(R u12 Z472 12)⟩,⟨(R Z1409 u95 95),Z5432,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3284,Z6883,Z3284,Z3284⟩⟩,⟨⟨(R Z718 u80 80),Z5098,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5560 u103 103),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u113 Z2604 113),Z6228,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,Z7208,Z3575,Z3575⟩⟩,⟨⟨(R u24 Z1002 24),(R Z5214 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u40 Z1978 40),Z5724,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2787,Z6520,Z2787,Z2787⟩,⟨Z3882,Z7377,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,Z7492,(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),Z5258,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2084 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z6636,Z2840,Z2840⟩⟩,⟨⟨Z289,(R Z4772 u8 8),Z7713,Z289⟩,⟨Z1323,(R Z5371 u84 84),Z1323,Z1323⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5861 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6802,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z550,(R Z4869 u8 8),Z550,Z550⟩,⟨(R u29 Z1483 29),Z5475,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2495 49),Z6092,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z793 16),Z5144,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1800,(R (R Z5595 u60 60) u124 124),Z1800,Z1800⟩,⟨Z2666,Z6350,Z2666,Z2666⟩,⟨Z3696,Z7264,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7534,(R u1 Z102 1)⟩,⟨Z1146,Z5283,Z1146,Z1146⟩,⟨Z2166,Z5781,Z2166,Z2166⟩,⟨Z2871,Z6680,Z2871,Z2871⟩⟩,⟨⟨Z332,(R (R Z4793 u8 8) u84 84),Z7778,Z332⟩,⟨Z1353,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2328 109),Z5960,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,Z6834,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z5057 u84 84),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),Z6142,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3433,Z7103,Z3433,Z3433⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R (R Z5175 u60 60) u124 124),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u40 Z1836 40),(R (R Z5647 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2734,Z6394,Z2734,Z2734⟩,⟨Z3795,Z7290,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4406,Z7559,(R u12 Z161 12)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5313 u84 84),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2209,(R (R Z5804 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z2968 u60 60),Z6735,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4811 u8 8),Z7825,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R Z5414 u84 84),Z1385,Z1385⟩,⟨(R u109 Z2364 109),Z6008,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3261 u95 95),Z6869,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z618,(R Z5077 u84 84),Z618,Z618⟩,⟨(R u29 Z1565 29),Z5538,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6190,Z2575,Z2575⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩,⟨⟨(R u24 Z990 24),(R Z5197 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6440,Z2774,Z2774⟩,⟨Z3861,Z7344,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4710 u60 60) u124 124),Z7617,(R u65 Z239 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5336 u84 84),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2241,(R Z5828 u103 103),Z2241,Z2241⟩,⟨(R Z3023 u60 60),Z6766,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z492,(R Z4845 u8 8),Z492,Z492⟩,⟨Z1415,(R (R Z5440 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2421 109),Z6048,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3294,Z6956,Z3294,Z3294⟩⟩,⟨⟨Z722,Z5108,Z722,Z722⟩,⟨(R u98 Z1749 98),(R Z5564 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2614 113),Z6242,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3593,Z7213,Z3593,Z3593⟩⟩,⟨⟨(R u24 Z1006 24),Z5220,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u40 Z1987 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2807,Z6532,Z2807,Z2807⟩,⟨Z3886,Z7381,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4190 u84 84),Z7497,(R u1 Z37 1)⟩,⟨Z1120,Z5262,Z1120,Z1120⟩,⟨(R u109 Z2116 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2846 40),Z6654,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4779 u8 8),Z7718,(R Z296 u66 66)⟩,⟨Z1330,(R Z5378 u84 84),Z1330,Z1330⟩,⟨(R u109 Z2315 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6807,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z556,(R (R Z4877 u8 8) u103 103),Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z5482 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6106,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5157 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5614 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6366,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3722,Z7275,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4326,Z7538,(R u65 Z116 65)⟩,⟨(R u24 Z1153 24),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u98 Z2177 98),(R (R Z5787 u60 60) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6684,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z347,(R (R Z4797 u8 8) u84 84),Z7783,Z347⟩,⟨Z1357,(R Z5398 u84 84),Z1357,Z1357⟩,⟨(R u45 Z2335 45),Z5968,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,Z6838,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z575 12),Z5062,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6150,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,Z7138,Z3456,Z3456⟩⟩,⟨⟨Z957,(R (R Z5184 u60 60) u124 124),Z957,Z957⟩,⟨(R u98 Z1847 98),(R Z5655 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2750,Z6406,Z2750,Z2750⟩,⟨Z3808,Z7311,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4454,Z7582,(R (R Z189 u66 66) u76 76)⟩,⟨(R u24 Z1203 24),(R Z5318 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨Z2982,Z6750,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),(R Z4822 u8 8),Z7833,(R u65 Z440 65)⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨(R u45 Z2384 45),Z6016,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3267,Z6873,Z3267,Z3267⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5082 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5545,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),Z6210,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3545,Z7183,Z3545,Z3545⟩⟩,⟨⟨(R u24 Z994 24),(R Z5202 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1949 u34 34),Z5701,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2779,Z6498,Z2779,Z2779⟩,⟨Z3874,Z7349,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z256,(R (R Z4752 u8 8) u84 84),Z7621,Z256⟩,⟨(R u29 Z1267 29),(R Z5347 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u12 Z2249 12),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,Z6773,Z3042,Z3042⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4850 u8 8),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1424,Z5455,Z1424,Z1424⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6060,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3304,Z7017,Z3304,Z3304⟩⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z5114,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5569 u60 60) u124 124),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩,⟨⟨Z1042,(R (R Z5232 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u40 Z2032 40),Z5734,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2817,Z6580,Z2817,Z2817⟩,⟨(R Z3990 u8 8),Z7385,(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4042 u8 8),Z7390,(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2042 40),(R (R Z5740 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2831,Z6592,Z2831,Z2831⟩⟩,⟨⟨Z276,(R (R Z4760 u8 8) u103 103),Z7699,Z276⟩,⟨(R u93 Z1293 93),(R Z5358 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2269,(R (R Z5844 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z3047 u124 124),Z6778,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5465 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6078,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨(R Z3312 u124 124),Z7026,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5135 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1765,(R (R Z5578 u60 60) u124 124),Z1765,Z1765⟩,⟨(R Z2649 u60 60),Z6278,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4254 u84 84),Z7515,(R u1 Z89 1)⟩,⟨Z1139,(R Z5269 u103 103),Z1139,Z1139⟩,⟨Z2136,(R Z5763 u103 103),Z2136,Z2136⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6664,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4786 u8 8) u84 84),Z7725,(R Z322 u8 8)⟩,⟨Z1344,(R Z5386 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2320 109),Z5871,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3171,Z6814,Z3171,Z3171⟩⟩,⟨⟨(R Z561 u76 76),(R Z4890 u8 8),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z6116,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7090,Z3372,Z3372⟩⟩,⟨⟨Z894,(R Z5167 u103 103),Z894,Z894⟩,⟨(R u40 Z1823 40),(R Z5628 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2708 113),Z6380,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,Z7281,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4354,Z7550,(R u65 Z127 65)⟩,⟨Z1174,(R (R Z5300 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2189,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6708,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4803 u8 8),Z7789,(R Z352 u103 103)⟩,⟨Z1369,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2357 109),Z5986,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3234,Z6854,Z3234,Z3234⟩⟩,⟨⟨(R u12 Z580 12),Z5068,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1532 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z6164,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7155,Z3488,Z3488⟩⟩,⟨⟨Z980,Z5189,Z980,Z980⟩,⟨(R u98 Z1858 98),Z5667,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2764,Z6424,Z2764,Z2764⟩,⟨Z3821,Z7317,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4542 u60 60) u124 124),Z7598,(R u1 Z195 1)⟩,⟨(R u24 Z1212 24),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2233,(R Z5817 u103 103),Z2233,Z2233⟩,⟨(R Z2995 u124 124),Z6758,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z459,(R (R Z4830 u8 8) u103 103),Z7838,Z459⟩,⟨Z1406,Z5427,Z1406,Z1406⟩,⟨(R u45 Z2396 45),Z6026,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3278,Z6879,Z3278,Z3278⟩⟩,⟨⟨Z688,Z5093,Z688,Z688⟩,⟨Z1645,Z5555,Z1645,Z1645⟩,⟨(R u49 Z2591 49),Z6220,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,Z7202,Z3566,Z3566⟩⟩,⟨⟨Z999,Z5210,Z999,Z999⟩,⟨(R u98 Z1968 98),Z5721,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2784,Z6514,Z2784,Z2784⟩,⟨Z3879,Z7365,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,Z7395,(R u65 Z25 65)⟩,⟨(R u24 Z1096 24),Z5254,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u40 (R Z2054 u8 8) 40),(R (R Z5744 u60 60) u124 124),(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R Z2837 u103 103),Z6630,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z283,(R (R (R Z4765 u8 8) u60 60) u124 124),Z7703,Z283⟩,⟨Z1316,(R Z5368 u84 84),Z1316,Z1316⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5857 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3051,Z6799,Z3051,Z3051⟩⟩,⟨⟨Z528,(R (R (R Z4865 u8 8) u60 60) u124 124),Z528,Z528⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5470 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6086,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z787 16),(R Z5140 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1789,(R (R Z5584 u60 60) u124 124),Z1789,Z1789⟩,⟨(R Z2653 u60 60),Z6286,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3689,Z7259,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4282 u84 84) u103 103),Z7519,(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z5279,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2158 u34 34),Z5774,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u40 (R u24 Z2860 24) 40),Z6672,(R u40 (R u24 Z2860 24) 40),(R u40 (R u24 Z2860 24) 40)⟩⟩,⟨⟨Z328,(R (R Z4790 u8 8) u84 84),Z7731,Z328⟩,⟨Z1348,(R (R Z5391 u84 84) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2324 109),Z5954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z6830,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4899 u8 8),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z6128,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z7094,Z3385,Z3385⟩⟩,⟨⟨Z927,Z5172,Z927,Z927⟩,⟨Z1827,(R (R Z5640 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2720 113),Z6388,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3767,Z7286,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,Z4382,Z7554,Z139⟩,⟨Z1193,Z5309,Z1193,Z1193⟩,⟨Z2199,Z5798,Z2199,Z2199⟩,⟨Z2942,Z6722,Z2942,Z2942⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4808 u8 8),Z7819,(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,(R Z5411 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2361 109),Z6002,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3258,Z6865,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z5073 u84 84),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1536 93),Z5535,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6180,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3498,Z7160,Z3498,Z3498⟩⟩,⟨⟨(R Z985 u84 84),(R Z5193 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1869 u104 104),Z5676,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2771,Z6432,Z2771,Z2771⟩,⟨Z3843,Z7325,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4662 u60 60) u124 124),Z7612,(R u65 Z227 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5332 u84 84) u103 103),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2238,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2238,Z2238⟩,⟨Z2999,Z6762,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z475 12),(R Z4838 u8 8),Z7846,(R u12 Z475 12)⟩,⟨(R Z1411 u95 95),Z5434,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2411 109),Z6036,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3285 u60 60),Z6921,(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5099 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R Z5561 u103 103),(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2605 113),Z6232,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3578,Z7209,Z3578,Z3578⟩⟩,⟨⟨Z1003,Z5217,Z1003,Z1003⟩,⟨(R u40 Z1982 40),(R Z5726 u103 103),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2795,Z6522,Z2795,Z2795⟩,⟨Z3883,Z7378,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4174,Z7494,(R u65 Z31 65)⟩,⟨(R u24 Z1109 24),Z5259,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u45 Z2090 45),Z5748,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2841,Z6638,Z2841,Z2841⟩⟩,⟨⟨Z293,(R Z4773 u8 8),Z7714,Z293⟩,⟨Z1326,(R Z5372 u84 84),Z1326,Z1326⟩,⟨(R u45 Z2312 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6803,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z551,(R Z4872 u8 8),Z551,Z551⟩,⟨(R u93 Z1485 93),Z5476,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6094,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3335,Z7061,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5145 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1801,Z5601,Z1801,Z1801⟩,⟨(R Z2675 u124 124),Z6352,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3707,Z7272,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4306 u84 84),Z7535,(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z5286 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z2171 98),Z5782,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2877,Z6681,Z2877,Z2877⟩⟩,⟨⟨Z334,(R (R Z4794 u8 8) u84 84),Z7780,Z334⟩,⟨Z1354,(R (R Z5395 u84 84) u103 103),Z1354,Z1354⟩,⟨Z2329,Z5962,Z2329,Z2329⟩,⟨Z3205,Z6835,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5058,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1509 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),Z6144,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7119,Z3434,Z3434⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z5178,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u40 Z1837 40),Z5648,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2742,Z6396,Z2742,Z2742⟩,⟨Z3799,Z7291,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4410 u60 60) u124 124),Z7562,(R Z164 u8 8)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5314 u84 84),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨(R Z2970 u60 60),Z6737,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z406,(R Z4815 u8 8),Z7828,Z406⟩,⟨Z1388,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2365 109),Z6010,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3263 u95 95),Z6870,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5079 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6192,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,Z7179,Z3506,Z3506⟩⟩,⟨⟨Z991,(R Z5198 u84 84),Z991,Z991⟩,⟨(R (R Z1920 u97 97) u103 103),Z5694,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2775,Z6442,Z2775,Z2775⟩,⟨Z3866,Z7346,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4722 u60 60) u124 124),Z7618,Z244⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5339 u84 84),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2242,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2242,Z2242⟩,⟨Z3037,Z6768,Z3037,Z3037⟩⟩,⟨⟨Z495,(R (R (R Z4846 u8 8) u60 60) u124 124),Z495,Z495⟩,⟨(R u12 Z1416 12),Z5441,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2424 109),Z6050,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3298,Z6969,Z3298,Z3298⟩⟩,⟨⟨Z724,Z5109,Z724,Z724⟩,⟨(R u98 Z1750 98),(R Z5565 u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2615 113),Z6244,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩,⟨⟨(R u24 Z1007 24),Z5224,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1996,(R Z5730 u103 103),Z1996,Z1996⟩,⟨Z2810,Z6574,Z2810,Z2810⟩,⟨Z3889,Z7382,Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4210,Z7498,(R u1 Z38 1)⟩,⟨Z1127,Z5264,Z1127,Z1127⟩,⟨(R u109 Z2121 109),Z5752,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),Z6656,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4780 u8 8),Z7719,(R Z298 u66 66)⟩,⟨Z1333,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1333,Z1333⟩,⟨(R u109 Z2316 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6809,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z557,(R (R Z4879 u8 8) u103 103),Z557,Z557⟩,⟨(R u93 Z1493 93),(R Z5483 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z6108,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5161,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5620,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6368,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3733,Z7277,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4330,Z7546,(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),(R Z5291 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2178,Z5788,Z2178,Z2178⟩,⟨(R (R Z2892 u88 88) u104 104),Z6694,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4798 u8 8) u84 84),Z7784,(R Z348 u103 103)⟩,⟨Z1358,(R Z5399 u84 84),Z1358,Z1358⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z6849,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z5063,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1528 93),Z5521,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z6152,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,Z7139,Z3458,Z3458⟩⟩,⟨⟨Z959,Z5185,Z959,Z959⟩,⟨(R u98 Z1848 98),Z5658,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2754,Z6408,Z2754,Z2754⟩,⟨Z3809,Z7313,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4458 u60 60) u124 124),Z7583,(R (R Z190 u66 66) u84 84)⟩,⟨(R u24 Z1205 24),(R (R Z5319 u84 84) u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2222,(R (R Z5811 u60 60) u124 124),Z2222,Z2222⟩,⟨Z2990,Z6751,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4823 u8 8) u60 60) u124 124),Z7834,(R u65 Z441 65)⟩,⟨Z1395,Z5419,Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z6018,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3268,Z6874,Z3268,Z3268⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5083 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z5548 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6212,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3546,Z7184,Z3546,Z3546⟩⟩,⟨⟨(R u24 Z995 24),(R Z5203 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u98 Z1956 98),(R (R Z5702 u60 60) u124 124),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2780,Z6500,Z2780,Z2780⟩,⟨Z3875,Z7351,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z267,(R Z4754 u8 8),Z7622,Z267⟩,⟨(R u93 Z1281 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2251 12),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,Z6774,Z3043,Z3043⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z4851 u8 8) u103 103),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u12 Z1425 12),Z5457,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6066,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3305,Z7022,Z3305,Z3305⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5116,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5573,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2628,Z6268,Z2628,Z2628⟩,⟨Z3620,Z7225,Z3620,Z3620⟩⟩,⟨⟨(R u29 Z1044 29),Z5234,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2033 40),(R (R Z5735 u60 60) u124 124),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2818,Z6582,Z2818,Z2818⟩,⟨(R Z3994 u8 8),Z7386,(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4046 u8 8),Z7391,(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2044 40),Z5741,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2834 u103 103),Z6594,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z277,(R Z4761 u8 8),Z7700,Z277⟩,⟨(R u93 Z1299 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2270,(R (R Z5847 u60 60) u124 124),Z2270,Z2270⟩,⟨(R Z3048 u124 124),Z6793,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4857 u8 8),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5467,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2484 u80 80),Z6080,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3313 u124 124),Z7029,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),Z5137,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1770,Z5579,Z1770,Z1770⟩,⟨(R Z2650 u60 60),Z6280,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3651,Z7245,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4258 u84 84),Z7516,(R u1 Z90 1)⟩,⟨Z1140,(R (R Z5274 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2146,(R Z5764 u103 103),Z2146,Z2146⟩,⟨(R u40 Z2857 40),Z6666,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4787 u8 8) u84 84),Z7727,(R Z323 u8 8)⟩,⟨Z1345,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2321 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3180,Z6815,Z3180,Z3180⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4891 u8 8) u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z5494,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩,⟨⟨Z904,(R Z5168 u103 103),Z904,Z904⟩,⟨(R u40 Z1824 40),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2713 113),Z6382,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,Z7282,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4358 u60 60) u124 124),Z7551,(R u65 Z128 65)⟩,⟨Z1186,(R (R Z5304 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2191,(R Z5794 u103 103),Z2191,Z2191⟩,⟨(R u113 Z2928 113),Z6712,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R Z4804 u8 8),Z7790,Z380⟩,⟨Z1370,(R Z5408 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2358 109),Z5988,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3235,Z6855,Z3235,Z3235⟩⟩,⟨⟨(R u12 Z581 12),Z5069,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),Z5532,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),Z6168,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7156,Z3489,Z3489⟩⟩,⟨⟨Z981,(R (R Z5190 u60 60) u124 124),Z981,Z981⟩,⟨(R u98 Z1859 98),(R (R Z5669 u60 60) u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2768,Z6426,Z2768,Z2768⟩,⟨Z3824,Z7318,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z218,(R Z4590 u103 103),Z7599,Z218⟩,⟨(R u24 Z1214 24),(R Z5325 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2235,(R Z5819 u103 103),Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z6759,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z466,(R Z4831 u8 8),Z7842,Z466⟩,⟨(R Z1407 u95 95),(R (R Z5428 u60 60) u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2397 45),Z6028,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3279,Z6880,Z3279,Z3279⟩⟩,⟨⟨Z696,Z5096,Z696,Z696⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z5556 u60 60) u124 124),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2602 113),Z6222,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,Z7204,Z3572,Z3572⟩⟩,⟨⟨(R u24 Z1000 24),Z5211,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u98 Z1969 98),(R (R Z5722 u60 60) u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2785,Z6516,Z2785,Z2785⟩,⟨Z3880,Z7368,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,Z7397,(R u65 Z26 65)⟩,⟨(R u24 Z1106 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z5745,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R Z2838 u103 103),Z6632,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z287,(R (R Z4768 u8 8) u84 84),Z7704,Z287⟩,⟨Z1321,(R Z5369 u84 84),Z1321,Z1321⟩,⟨(R (R Z2292 u76 76) u124 124),Z5859,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩,⟨⟨Z531,(R Z4866 u8 8),Z531,Z531⟩,⟨(R u29 Z1473 29),Z5472,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6088,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5141,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1791,(R (R Z5585 u60 60) u124 124),Z1791,Z1791⟩,⟨(R Z2654 u60 60),Z6288,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3691,Z7260,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4294 u84 84),Z7532,(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z5281,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2159,(R (R Z5776 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨Z329,(R (R (R Z4791 u8 8) u84 84) u103 103),Z7776,Z329⟩,⟨Z1349,(R (R Z5392 u84 84) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z5956,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,Z6832,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1506 29),Z5501,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6134,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3390,Z7098,Z3390,Z3390⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z5173,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨Z1828,(R (R Z5644 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6390,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3793,Z7287,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,(R Z4390 u103 103),Z7555,Z141⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R Z5310 u60 60) u124 124),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2204,(R (R Z5799 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2946,Z6725,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4809 u8 8),Z7821,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2362 109),Z6004,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3259 u95 95),Z6867,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u12 Z585 12),(R Z5074 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1552,Z5536,Z1552,Z1552⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩,⟨⟨(R Z986 u84 84),(R Z5194 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1873 45),(R (R Z5677 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2772,Z6434,Z2772,Z2772⟩,⟨Z3854,Z7328,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4698 u60 60) u124 124),Z7614,(R u65 Z232 65)⟩,⟨(R u24 Z1223 24),(R Z5334 u84 84),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2239,(R Z5826 u103 103),Z2239,Z2239⟩,⟨Z3015,Z6763,Z3015,Z3015⟩⟩,⟨⟨Z478,(R Z4840 u8 8),Z478,Z478⟩,⟨(R Z1412 u95 95),Z5438,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2412 109),Z6038,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3292,Z6948,Z3292,Z3292⟩⟩,⟨⟨(R Z720 u80 80),Z5102,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R Z5562 u103 103),(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2612 113),Z6238,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩,⟨⟨Z1004,Z5218,Z1004,Z1004⟩,⟨(R u40 Z1983 40),(R Z5727 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2796,Z6524,Z2796,Z2796⟩,⟨Z3884,Z7379,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4178 u60 60) u124 124),Z7495,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u24 Z1111 24),(R Z5260 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2110 109),Z5749,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2843 40),Z6640,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4775 u8 8),Z7715,(R Z294 u66 66)⟩,⟨Z1327,(R (R Z5374 u84 84) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2313 109),Z5864,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6804,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z554,(R (R (R Z4873 u8 8) u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1486 93),Z5477,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z6096,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3337,Z7066,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,Z5603,Z1811,Z1811⟩,⟨(R (R Z2676 u84 84) u124 124),Z6358,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3710,Z7273,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4314,Z7536,(R u1 Z104 1)⟩,⟨Z1148,(R Z5287 u103 103),Z1148,Z1148⟩,⟨Z2175,(R (R Z5783 u60 60) u124 124),Z2175,Z2175⟩,⟨(R (R Z2889 u88 88) u104 104),Z6682,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z340,(R (R Z4795 u8 8) u84 84),Z7781,Z340⟩,⟨Z1355,(R (R Z5396 u84 84) u103 103),Z1355,Z1355⟩,⟨(R u45 Z2332 45),Z5964,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,Z6836,Z3206,Z3206⟩⟩,⟨⟨(R u12 Z573 12),Z5060,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1510 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),Z6146,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z7121,Z3451,Z3451⟩⟩,⟨⟨Z936,Z5179,Z936,Z936⟩,⟨Z1838,(R (R Z5650 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2748,Z6398,Z2748,Z2748⟩,⟨Z3800,Z7307,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z174,(R Z4438 u103 103),Z7579,Z174⟩,⟨(R Z1200 u95 95),(R Z5316 u84 84),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2217,Z5807,Z2217,Z2217⟩,⟨Z2978,Z6743,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),(R Z4816 u8 8),Z7829,(R u1 Z408 1)⟩,⟨Z1389,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1389,Z1389⟩,⟨Z2382,Z6012,Z2382,Z2382⟩,⟨Z3264,Z6871,Z3264,Z3264⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5080 u84 84) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5541,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),Z6198,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3531,Z7181,Z3531,Z3531⟩⟩,⟨⟨Z992,(R Z5199 u84 84),Z992,Z992⟩,⟨Z1924,(R (R Z5695 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2776,Z6444,Z2776,Z2776⟩,⟨Z3868,Z7347,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4726 u60 60) u124 124),Z7619,Z247⟩,⟨Z1254,(R Z5342 u84 84),Z1254,Z1254⟩,⟨Z2243,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2243,Z2243⟩,⟨Z3038,Z6770,Z3038,Z3038⟩⟩,⟨⟨Z504,(R Z4848 u8 8),Z504,Z504⟩,⟨(R u12 Z1419 12),Z5444,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2435,Z6052,Z2435,Z2435⟩,⟨Z3299,Z6987,Z3299,Z3299⟩⟩,⟨⟨(R u16 Z729 16),Z5111,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u98 Z1752 98),Z5567,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2616 113),Z6252,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3596,Z7220,Z3596,Z3596⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5227 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2003,(R Z5731 u103 103),Z2003,Z2003⟩,⟨Z2812,Z6576,Z2812,Z2812⟩,⟨(R Z3978 u8 8),Z7383,(R Z3978 u8 8),(R Z3978 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4234,Z7499,(R u1 Z41 1)⟩,⟨Z1128,(R (R Z5265 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6658,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z300,(R (R (R Z4781 u8 8) u60 60) u124 124),Z7720,Z300⟩,⟨Z1335,(R Z5381 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2317 109),Z5868,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z6811,Z3158,Z3158⟩⟩,⟨⟨Z558,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z558,Z558⟩,⟨(R u93 Z1494 93),(R Z5484 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),Z6113,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5162 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1815 u97 97),Z5621,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6374,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3735,Z7278,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4338 u103 103),Z7547,(R u65 Z118 65)⟩,⟨(R u24 Z1155 24),Z5294,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u98 Z2180 98),(R Z5790 u103 103),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R Z349 u103 103),(R Z4799 u8 8),Z7785,(R Z349 u103 103)⟩,⟨Z1359,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2338 45),Z5976,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5064,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1529 93),(R Z5524 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z6154,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z7143,Z3460,Z3460⟩⟩,⟨⟨Z960,Z5186,Z960,Z960⟩,⟨Z1852,Z5659,Z1852,Z1852⟩,⟨Z2757,Z6414,Z2757,Z2757⟩,⟨Z3811,Z7314,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4462,Z7584,(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u24 Z1206 24),(R Z5321 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2223,Z5812,Z2223,Z2223⟩,⟨Z2991,Z6753,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4825 u8 8),Z7835,(R u65 Z446 65)⟩,⟨Z1396,Z5421,Z1396,Z1396⟩,⟨(R u45 Z2393 45),Z6020,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3272,Z6875,Z3272,Z3272⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5084 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u24 Z1621 24),(R Z5551 u103 103),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2588 49),Z6214,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,Z7185,Z3547,Z3547⟩⟩,⟨⟨(R u24 Z996 24),(R Z5204 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u98 Z1957 98),(R (R Z5714 u60 60) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2781,Z6508,Z2781,Z2781⟩,⟨Z3876,Z7352,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4755 u8 8),Z7625,(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5352 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2255 12),Z5839,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,Z6775,Z3044,Z3044⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z4852 u8 8),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u12 Z1427 12),Z5459,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2467,Z6068,Z2467,Z2467⟩,⟨Z3306,Z7023,Z3306,Z3306⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z5122,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z5574 u60 60) u124 124),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2640,Z6270,Z2640,Z2640⟩,⟨Z3642,Z7239,Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1070 93),Z5236,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2035 40),Z5737,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2820,Z6584,Z2820,Z2820⟩,⟨(R Z4006 u8 8),Z7387,(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4126 u84 84),Z7392,(R u1 Z18 1)⟩,⟨Z1091,Z5247,Z1091,Z1091⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5742,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z2835,Z6596,Z2835,Z2835⟩⟩,⟨⟨Z281,(R Z4763 u8 8),Z7701,Z281⟩,⟨Z1304,(R Z5363 u84 84),Z1304,Z1304⟩,⟨Z2273,Z5853,Z2273,Z2273⟩,⟨(R Z3049 u124 124),Z6795,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4858 u8 8),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5468,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6082,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3314,Z7037,Z3314,Z3314⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5138,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1786,Z5580,Z1786,Z1786⟩,⟨Z2651,Z6282,Z2651,Z2651⟩,⟨Z3675,Z7246,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4274 u84 84),Z7517,(R u1 Z91 1)⟩,⟨Z1141,Z5275,Z1141,Z1141⟩,⟨Z2152,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2152,Z2152⟩,⟨(R u24 Z2858 24),Z6668,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4788 u8 8) u84 84),Z7728,(R Z324 u8 8)⟩,⟨Z1346,(R Z5388 u84 84),Z1346,Z1346⟩,⟨(R u109 Z2322 109),Z5874,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3181,Z6816,Z3181,Z3181⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4895 u8 8) u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R u93 Z1499 93) u95 95),(R (R Z5496 u60 60) u124 124),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u113 Z2515 113),Z6120,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7092,Z3375,Z3375⟩⟩,⟨⟨Z906,(R (R (R Z5169 u60 60) u103 103) u124 124),Z906,Z906⟩,⟨(R u40 Z1825 40),Z5633,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2714 113),Z6384,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3763,Z7284,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,Z7552,(R u65 Z129 65)⟩,⟨Z1187,(R (R Z5307 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2197,Z5796,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z6714,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4805 u8 8) u103 103),Z7796,(R (R Z400 u80 80) u88 88)⟩,⟨Z1374,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1374,Z1374⟩,⟨(R u109 Z2359 109),Z5994,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3237,Z6863,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z5070 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1534 93),Z5533,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6170,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3491,Z7157,Z3491,Z3491⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5191 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u98 Z1860 98),(R Z5672 u103 103),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2769,Z6428,Z2769,Z2769⟩,⟨Z3825,Z7319,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4630 u103 103),Z7601,(R u65 Z221 65)⟩,⟨(R u24 Z1216 24),(R Z5328 u84 84),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2236,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨Z2997,Z6760,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z471 12),(R Z4834 u8 8),Z7843,(R u12 Z471 12)⟩,⟨(R Z1408 u95 95),Z5429,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2398 45),Z6030,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3280,Z6882,Z3280,Z3280⟩⟩,⟨⟨Z714,Z5097,Z714,Z714⟩,⟨(R (R Z1654 u88 88) u95 95),Z5557,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2603 113),Z6224,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,Z7206,Z3574,Z3574⟩⟩,⟨⟨(R u24 Z1001 24),Z5213,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1974 u104 104),Z5723,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,Z6518,Z2786,Z2786⟩,⟨Z3881,Z7369,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4158 u103 103),Z7490,(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),Z5256,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5746,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R Z2839 u103 103),Z6634,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z288,(R Z4770 u8 8),Z7712,Z288⟩,⟨Z1322,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1322,Z1322⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5860 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6801,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z538,(R (R Z4868 u8 8) u103 103),Z538,Z538⟩,⟨(R u29 Z1477 29),(R Z5473 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z6090,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5143,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1799,Z5593,Z1799,Z1799⟩,⟨Z2660,Z6292,Z2660,Z2660⟩,⟨Z3694,Z7262,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4298 u84 84),Z7533,(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R Z5282 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z2164 98),(R (R Z5780 u60 60) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2868,Z6678,Z2868,Z2868⟩⟩,⟨⟨Z331,(R (R Z4792 u8 8) u84 84),Z7777,Z331⟩,⟨Z1350,(R (R Z5393 u84 84) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z5958,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3198,Z6833,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1507 29),Z5502,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6136,Z2522,Z2522⟩,⟨Z3422,Z7100,Z3422,Z3422⟩⟩,⟨⟨(R Z931 u84 84),Z5174,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u40 Z1835 40),Z5646,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2731,Z6392,Z2731,Z2731⟩,⟨Z3794,Z7288,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4402,Z7556,(R u12 Z149 12)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z5311 u60 60) u124 124),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2206,Z5803,Z2206,Z2206⟩,⟨Z2965,Z6734,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z4810 u8 8) u60 60) u124 124),Z7822,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R Z5413 u84 84),Z1384,Z1384⟩,⟨(R u109 Z2363 109),Z6006,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3260 u95 95),Z6868,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u12 Z589 12),(R Z5075 u84 84),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6184,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3501,Z7165,Z3501,Z3501⟩⟩,⟨⟨Z988,(R Z5196 u84 84),Z988,Z988⟩,⟨(R u109 Z1905 109),(R Z5681 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6436,Z2773,Z2773⟩,⟨Z3857,Z7330,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4702,Z7616,(R u65 Z233 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5335 u84 84),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2240,(R Z5827 u103 103),Z2240,Z2240⟩,⟨Z3018,Z6765,Z3018,Z3018⟩⟩,⟨⟨Z491,(R (R Z4841 u8 8) u103 103),Z491,Z491⟩,⟨Z1413,Z5439,Z1413,Z1413⟩,⟨(R u109 Z2420 109),Z6046,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3293,Z6952,Z3293,Z3293⟩⟩,⟨⟨(R Z721 u80 80),(R Z5107 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),Z6240,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,Z7212,Z3591,Z3591⟩⟩,⟨⟨Z1005,(R (R Z5219 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u40 Z1984 40),(R Z5728 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2797,Z6528,Z2797,Z2797⟩,⟨Z3885,Z7380,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4182,Z7496,(R u1 Z36 1)⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨(R u109 Z2115 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2844 24),Z6652,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z4776 u8 8) u103 103),Z7716,(R Z295 u66 66)⟩,⟨Z1328,(R Z5376 u84 84),Z1328,Z1328⟩,⟨(R u109 Z2314 109),Z5865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6805,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z555,(R Z4874 u8 8),Z555,Z555⟩,⟨(R u93 Z1487 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6100,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,Z7067,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5605 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2677 u84 84),Z6360,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3719,Z7274,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,Z7537,(R u65 Z115 65)⟩,⟨(R u24 Z1149 24),(R Z5288 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u98 Z2176 98),(R (R Z5786 u60 60) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6683,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z343,(R (R (R (R Z4796 u8 8) u60 60) u84 84) u124 124),Z7782,Z343⟩,⟨Z1356,(R Z5397 u84 84),Z1356,Z1356⟩,⟨(R u45 Z2334 45),Z5966,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z6837,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z574 12),Z5061,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1526,Z5516,Z1526,Z1526⟩,⟨(R u49 Z2527 49),Z6148,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,Z7124,Z3454,Z3454⟩⟩,⟨⟨Z941,(R (R Z5180 u60 60) u124 124),Z941,Z941⟩,⟨(R u98 Z1846 98),(R (R Z5651 u60 60) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2749,Z6400,Z2749,Z2749⟩,⟨Z3806,Z7309,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4450,Z7581,(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u24 Z1202 24),(R Z5317 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2219,(R (R Z5808 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2979,Z6748,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4818 u8 8) u103 103),Z7832,(R u65 Z434 65)⟩,⟨Z1390,(R Z5417 u84 84),Z1390,Z1390⟩,⟨(R u45 Z2383 45),Z6014,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3266,Z6872,Z3266,Z3266⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5081 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5543 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z6200,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3540,Z7182,Z3540,Z3540⟩⟩,⟨⟨Z993,(R (R Z5200 u84 84) u103 103),Z993,Z993⟩,⟨(R u40 Z1940 40),(R (R Z5699 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2777,Z6448,Z2777,Z2777⟩,⟨Z3873,Z7348,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z255,(R Z4751 u8 8),Z7620,Z255⟩,⟨(R u29 Z1255 29),(R Z5345 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2246 12),(R Z5833 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3041,Z6772,Z3041,Z3041⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z4849 u8 8),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u12 Z1421 12),Z5449,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u40 Z2452 40),Z6058,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3300,Z7006,Z3300,Z3300⟩⟩,⟨⟨Z750,(R (R Z5112 u60 60) u124 124),Z750,Z750⟩,⟨(R u98 Z1755 98),Z5568,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2617 113),Z6258,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3601,Z7221,Z3601,Z3601⟩⟩,⟨⟨Z1009,Z5231,Z1009,Z1009⟩,⟨(R u40 Z2031 40),Z5733,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2815,Z6578,Z2815,Z2815⟩,⟨(R (R Z3985 u8 8) u84 84),Z7384,(R (R Z3985 u8 8) u84 84),(R (R Z3985 u8 8) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4242 u60 60) u124 124),Z7500,(R u1 Z43 1)⟩,⟨Z1131,Z5266,Z1131,Z1131⟩,⟨(R u109 Z2128 109),Z5759,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2852 40),Z6660,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z320,(R (R Z4784 u8 8) u84 84),Z7722,Z320⟩,⟨Z1336,(R Z5383 u84 84),Z1336,Z1336⟩,⟨(R u109 Z2318 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3169,Z6812,Z3169,Z3169⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4882 u8 8) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z6114,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z7088,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5163,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5622 u60 60) u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z6376,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3737,Z7279,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4342,Z7548,(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),(R (R Z5295 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u98 Z2182 98),(R Z5791 u103 103),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u49 Z2895 49),Z6700,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4800 u8 8),Z7786,(R Z350 u103 103)⟩,⟨Z1360,(R Z5403 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2339 45),Z5978,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3216,Z6851,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z5065 u103 103),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1530 93),Z5526,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),Z6156,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z7152,Z3462,Z3462⟩⟩,⟨⟨Z962,(R (R Z5187 u60 60) u124 124),Z962,Z962⟩,⟨Z1853,(R (R Z5660 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2762,Z6416,Z2762,Z2762⟩,⟨Z3813,Z7315,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4534,Z7585,(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R u24 Z1208 24),(R Z5322 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2224,(R (R Z5814 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z2993 u124 124),Z6755,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4827 u8 8),Z7836,(R u65 Z447 65)⟩,⟨Z1400,Z5425,Z1400,Z1400⟩,⟨(R u45 Z2394 45),Z6022,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3273,Z6876,Z3273,Z3273⟩⟩,⟨⟨Z671,(R (R (R Z5085 u60 60) u84 84) u124 124),Z671,Z671⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5552,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2589 49),Z6216,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3550,Z7186,Z3550,Z3550⟩⟩,⟨⟨Z997,(R (R (R Z5205 u60 60) u84 84) u124 124),Z997,Z997⟩,⟨Z1960,(R Z5717 u103 103),Z1960,Z1960⟩,⟨Z2782,Z6510,Z2782,Z2782⟩,⟨Z3877,Z7363,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),(R Z4757 u8 8),Z7628,(R Z273 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5353 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2257 12),(R (R Z5840 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3045,Z6776,Z3045,Z3045⟩⟩,⟨⟨Z512,(R Z4854 u8 8),Z512,Z512⟩,⟨(R u12 Z1430 12),Z5460,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2473,Z6074,Z2473,Z2473⟩,⟨Z3310,Z7024,Z3310,Z3310⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z5124 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5576,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2644,Z6274,Z2644,Z2644⟩,⟨Z3644,Z7241,Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1076 93),Z5238,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2036 40),Z5738,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2822,Z6586,Z2822,Z2822⟩,⟨(R (R Z4018 u8 8) u103 103),Z7388,(R (R Z4018 u8 8) u103 103),(R (R Z4018 u8 8) u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
