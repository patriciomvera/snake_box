import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 9371909845535072895004) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 1044925283906158628) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577781927) (lf 8707691946493453205524) (lf 16577781927) (lf 16577781927))) (node (node (lf 13745036271623) (lf 13087653934) (lf 13745036271623) (lf 13745036271623)) (node (lf 103915728511117) (lf 7896017206044386557996) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 16845930564) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852433461) (lf 11811553312) (lf 7852433461) (lf 7852433461))) (node (node (lf 44532435656717) (lf 139648916504652) (lf 44532435656717) (lf 44532435656717)) (node (lf 64325255864357) (lf 882790748243132424) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003847) (lf 8707493781512778776584) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099733975230) (lf 6789194543922755797030) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759301641) (lf 109956263641104) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515673) (lf 1130494775867523092) (lf 1515673) (lf 1515673)) (node (lf 1585320401457250336) (lf 8707691942095406694412) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 17181491270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 1335312) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 11677564974) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 1130531060959739942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 10066591766) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 17047249022) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 8265042160611307880494) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879407022094) (lf 1130531063107223622) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114783959) (lf 1044943972181000224) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 810733698323546128) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 738675560435449868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 9127067656) (lf 778267) (lf 778267)) (node (lf 3482023) (lf 107763951239216) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 1130538756333289492) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 9529720846) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 17181818990) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 734172511369134104) (lf 10000343173) (lf 10000343173)) (node (lf 15637880969) (lf 116560447045686) (lf 15637880969) (lf 15637880969)) (node (lf 1035937878814244998) (lf 1130517867491098672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735087) (lf 107762206408726) (lf 8523735087) (lf 8523735087))) (node (node (lf 95118293049477) (lf 95668450983982) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 7379562420672666271798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 1130537660848177232) (lf 6510223433) (lf 6510223433)) (node (lf 16577798329) (lf 1071986461069115424) (lf 16577798329) (lf 16577798329))) (node (node (lf 117110136316053) (lf 17046683664) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 1071941932861472780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 7674737322161552801800) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 1153056756349190192) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 8265006119719660945432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 1130537656955863062) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1153029266276384782) (lf 7315693605) (lf 7315693605)) (lf 3473755))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 15033172044) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 882806692436803640) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726385) (lf 1062939679260966944) (lf 7315726385) (lf 7315726385))) (node (node (lf 11678113926) (lf 1008906383028650038) (lf 11678113926) (lf 11678113926)) (node (lf 12953460909) (lf 9371954905720602493000) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 1130534363923857512) (lf 1744981) (lf 1744981)) (node (lf 208914994659388) (lf 101166076067876) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118207768879239) (lf 1144009971319816208) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 882790748645785614) (lf 12416639157) (lf 12416639157)) (node (lf 123160135106716) (lf 6051198665889813790732) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359023) (lf 108864805060676) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 774704902915325980) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 2056224) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 792714901499150356) (lf 7449944167) (lf 7449944167)) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151800) (lf 140748494503963) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 7674737328758622568468) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740205138888510980100) (lf 12886237248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 8265006130714777223212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 1130533261996294212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547861) (lf 1098975073886666784) (lf 16443547861) (lf 16443547861))) (node (node (lf 44533509398537) (lf 1144030864524427348) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025196665124454420) (lf 16845438984) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 6789068426640514777096) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067201) (lf 107763280150566) (lf 17249067201) (lf 17249067201))) (node (node (lf 31338296188937) (lf 139646433067024) (lf 31338296188937) (lf 31338296188937)) (node (lf 516147) (lf 1130504671472320532) (lf 516147) (lf 516147)) (node (lf 1153045214564942032) (lf 17181016076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 134154378182736) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 107213926793232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 139649654702126) (lf 15637815463) (lf 15637815463)) (node (lf 1026937276696404162) (lf 1130534359494672422) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315497005) (lf 7231862349700968775702) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624500363) (lf 819749701120606252) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 9371909855430677545006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 663629) (lf 1130537660177088582) (lf 663629) (lf 663629)) (node (lf 16577650871) (lf 13959299104) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 954848888546885648) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 828747552983023628) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 7305658325498614562824) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 8707800048277673082928) (lf 3178761) (lf 3178761))) (node (node (lf 1286299) (lf 10201169944) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 1130500273559961622) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1098956382188863502) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 1153052362329145452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 783715955561054232) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279761125512) (lf 109964048269376) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453701) (lf 1130531061630828592) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712696983726) (lf 1153035863883120662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 94568470126730) (lf 1144009973803499566) (lf 94568470126730) (lf 94568470126730)) (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 1712328) (lf 16846258284) (lf 1712328) (lf 1712328)) (node (lf 17248886969) (lf 7305658340891777351716) (lf 17248886969) (lf 17248886969))) (node (node (lf 6641530511650192507012) (lf 900814488306286608) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 1107970729880502284) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 108863999754296) (lf 3260709) (lf 3260709))) (node (node (lf 35736342732825) (lf 95667980976156) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559213) (lf 137999849668640) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1153035863346249742) (lf 15906709733) (lf 15906709733)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 139652204838996) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 936849887965347896) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385143260479536) (lf 828753594659684384) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 26939175854093) (lf 954868685058244672) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 137999849668635) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 1130538761970434152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1720444884563640414) (lf 7305793448880598712356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 819738705199775878) (lf 954862082686615568) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 10403037198) (lf 12416639129) (lf 12416639129)) (node (lf 8523620447) (lf 792710503452639244) (lf 8523620447) (lf 8523620447)) (node (lf 3244337) (lf 127556503011396) (lf 3244337) (lf 3244337))) (node (node (lf 10773348927599370608674) (lf 8264925057125391384604) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 134150821412896) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 1062930883167911956) (lf 7449927719) (lf 7449927719)) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 116559775957036) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 1130511269750145062) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 17181081620) (lf 1908965) (lf 1908965))) (node (node (lf 10268778631) (lf 1335372) (lf 10268778631) (lf 10268778631)) (node (lf 8707709974640019669132) (lf 1144008871808434220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747527) (lf 1107993270875504708) (lf 7449747527) (lf 7449747527)) (node (lf 2023543) (lf 12348489760) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 783709901133381648) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1071941932593037320) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 6789077433839769534472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162371) (lf 1153035864956862502) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 10403086356) (lf 1564861) (lf 1564861)) (node (lf 140752589652176) (lf 82472901722126) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195205) (lf 1153051260938453072) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 100066497314832) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 12080218164) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276495052932) (lf 140748628738075) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906717868) (lf 9076536757075279380502) (lf 15906717868) (lf 15906717868))) (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221927) (lf 819754093328646196) (lf 131403519221927) (lf 131403519221927)) (node (lf 794705) (lf 13959913552) (lf 794705) (lf 794705)) (node (lf 140204310323383) (lf 15570108448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108257235091) (lf 12080021520) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 891797947766325260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 8707655911099364409352) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 130853695766576) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 139648178307096) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 1130512368188047382) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 90169483231246) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 89620398833688) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 123158187999296) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1071953478740197424) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983726) (lf 135249997512726) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25839664226311) (lf 900827139937992756) (lf 25839664226311) (lf 25839664226311)) (node (lf 35737416605713) (lf 9371954895824997842998) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 16846323828) (lf 1728595) (lf 1728595)) (node (lf 135256306679992) (lf 1153012775078117412) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822230220957683957892) (lf 1144008871808172048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 698140415144149006) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 17180983304) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 1153035866164822072) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 109961632350236) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 138001057775648) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 1153049057485979662) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 900827138327379996) (lf 10134610055) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 7084333445201925619756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249747652) (lf 1071957876786708536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986913395) (lf 11140382752) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898505) (lf 954873085252239432) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 698136016694919176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1130537662861443182) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884494345342271550) (lf 8560181053094384680996) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 963870386017198214) (lf 100060658843664) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288703129) (lf 1062934733740933134) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 936825693675978764) (lf 15101321431) (lf 15101321431)) (node (lf 3211577) (lf 17181474884) (lf 3211577) (lf 3211577))) (node (node (lf 11611185285) (lf 8264961085922410414108) (lf 11611185285) (lf 11611185285)) (node (lf 35737953509409) (lf 747687708499165220) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040927463) (lf 6125057704176870785044) (lf 16040927463) (lf 16040927463)) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 83567380201488) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1130517866820010022) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1153056754470141972) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189316623) (lf 7379517380278345973806) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862215) (lf 1130517868967493702) (lf 7449862215) (lf 7449862215)) (node (lf 17114783987) (lf 936856480001851424) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161191059) (lf 1143997876691730448) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 698136016963354636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 8707538817509052563464) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 8707691961886615994416) (lf 3293443) (lf 3293443))) (node (node (lf 101165338640532) (lf 8264843990133075312664) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 1071941933398343700) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 792711602964267022) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 135255500439656) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 13086851088) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 139650057355316) (lf 15637880997) (lf 15637880997)) (node (lf 127008023060679) (lf 1130511270421233712) (lf 127008023060679) (lf 127008023060679)) (node (lf 1040495) (lf 96767089967126) (lf 1040495) (lf 1040495))) (node (node (lf 80999653353768227677749252) (lf 819750800632234030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 7896071253637961613364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 1071971070926241872) (lf 5436448841) (lf 5436448841)) (node (lf 16577896681) (lf 16509747232) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657349) (lf 622608) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 1044920335097200652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1153022668803866632) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 8781713125362212110384) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663780156267462668) (lf 7084360455804573614104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532541) (lf 1044920335768289302) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 8781442890692871716878) (lf 7852597349) (lf 7852597349)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 123158724870216) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1107982275759226928) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944145) (lf 828752495148040224) (lf 7449944145) (lf 7449944145))) (node (node (lf 95667109314694) (lf 1144013272338382900) (lf 95667109314694) (lf 95667109314694)) (node (lf 11215908654132681342992) (lf 963875879145537600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 2097403) (lf 14295916691) (lf 14295916691)) (node (lf 2056435) (lf 8707655926492527198244) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 95662612267024) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937314840) (lf 1130494775464869902) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761885) (lf 6493893502061884063756) (lf 761885) (lf 761885)) (node (lf 3375405) (lf 9003074058645175894072) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293649) (lf 123155772080156) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362592303) (lf 138001997414432) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 6789077440436839301140) (lf 16443547813) (lf 16443547813)) (lf 3260777))) (node (node (node (lf 13355901063) (lf 1144021518205829148) (lf 13355901063) (lf 13355901063)) (node (lf 97318390292621) (lf 7084360466799689891884) (lf 97318390292621) (lf 97318390292621)) (node (lf 630859) (lf 891820488761327684) (lf 630859) (lf 630859)) (node (lf 16577880275) (lf 828759092217905184) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 116561319460940) (lf 18143082815497) (lf 18143082815497)) (node (lf 29140480991253) (lf 1130494775062216712) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 1130538762775740532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310388959) (lf 135250937036836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 13745439023113) (lf 105558217064464) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1130538755930636302) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457348688) (lf 140746883858444) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 127556637229126) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499013) (lf 963856087936237596) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238511067168) (lf 891802896575283236) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577847527) (lf 8707601874500905631764) (lf 16577847527) (lf 16577847527)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 9371954881531346681884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695665) (lf 1062939682415673380) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 8781478922788425629716) (lf 15503777959) (lf 15503777959))) (node (node (lf 40133315338247) (lf 12080930868) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304007577741) (lf 9371756731943835041836) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1044942876092203076) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724904574675183108148) (lf 1044931877552914464) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44533509398541) (lf 139651063988300) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 1130511267736879112) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 639585916024897544) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099197104318) (lf 9076590809066900946982) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 18143619751945) (lf 1144024264971190288) (lf 18143619751945) (lf 18143619751945)) (node (lf 516157) (lf 792714901499109396) (lf 516157) (lf 516157)) (node (lf 1585320401323032608) (lf 114358605185036) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375425) (lf 1153051260267364422) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 1597456) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 116559910174766) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115941660810297348) (lf 1062940781927301158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893005) (lf 140747554947094) (lf 893005) (lf 893005))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 1008901980485681198) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1062958374113345606) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 1062958370958917664) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944596496403) (lf 819740897712504848) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 747682759690207244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 614427) (lf 1062924286098145288) (lf 614427) (lf 614427)) (node (lf 3514795) (lf 1153029268558086192) (lf 3514795) (lf 3514795))) (node (node (lf 237595) (lf 100065759117336) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 747682760361295894) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1044913185855111182) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 17181868148) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 10939990040) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 117659958689846) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 11812429872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485231) (lf 8707745990788493377558) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907278172292) (lf 107214061273134) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 864791189114060854) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 15570526312) (lf 5436416017) (lf 5436416017)) (node (lf 17248985321) (lf 1099008059235991584) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626117) (lf 783720896249823248) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 1130534357749841932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 108860778528776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 7674728341350577111096) (lf 3178789) (lf 3178789))) (node (node (lf 990895282651873420) (lf 1008889885857775640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499757) (lf 1130538756467507222) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 108861181181966) (lf 7852564549) (lf 7852564549)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 878296495806578716) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 17046683724) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 1130511270958104632) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315529777) (lf 1098968476816801824) (lf 7315529777) (lf 7315529777))) (node (node (lf 95667109314694) (lf 900825489529700416) (lf 95667109314694) (lf 95667109314694)) (node (lf 105564995961004) (lf 1008922871206674508) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327135158341) (lf 1099005862830047336) (lf 64327135158341) (lf 64327135158341)) (node (lf 208914457788476) (lf 8707691955289546227748) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 118209782161559) (lf 819754091852234768) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 1130511268139532302) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 8707529812508821061644) (lf 1826911) (lf 1826911)) (node (lf 3408175) (lf 1153030369411907652) (lf 3408175) (lf 3408175))) (node (node (lf 1400995) (lf 7895981168451274506268) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 129749620097051) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 828743699054985236) (lf 7986815079) (lf 7986815079)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 105564659515436) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231151792) (lf 140748495478820) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257865) (lf 114359142055956) (lf 15638257865) (lf 15638257865))) (node (node (lf 9740205143286557491204) (lf 13087801408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 8265042159511796252716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 1071964473856475204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547829) (lf 1107982273275625504) (lf 16443547829) (lf 16443547829))) (node (node (lf 44533509529617) (lf 702645106632753168) (lf 44533509529617) (lf 44533509529617)) (node (lf 99517816152213) (lf 1130531058946473992) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 81372987424776) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358772929) (lf 1153029267886997542) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10330320810210796666888) (lf 1008922871206674448) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516139) (lf 882790749048438804) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 8781713105571002810380) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 135253889826896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 95668450738192) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 100067638165556) (lf 12416508041) (lf 12416508041)) (node (lf 954873085387358340) (lf 1130537658029604902) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906717924) (lf 7305649325995941199894) (lf 15906717924) (lf 15906717924))) (node (node (lf 7453250302387237781643) (lf 864785697394393132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 9371954891426951331886) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448785) (lf 1107994370387132486) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421719) (lf 1044949469739221024) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801187861) (lf 1144000075715018768) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 1130504670935449612) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1153012773199069192) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1153035865627951152) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 882790749182656534) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 1107963581577822222) (lf 1925315) (lf 1925315)) (lf 3408207))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230536) (lf 12885524544) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259987013) (lf 1062946276330831899) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 127553416003606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774704907278172292) (lf 819754099167117364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622097) (lf 954863182198439990) (lf 35737416622097) (lf 35737416622097)) (node (lf 1835217) (lf 15973179502) (lf 1835217) (lf 1835217)) (node (lf 140753999134952) (lf 91270471270436) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7822122132367603810436) (lf 94563100622864) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 1130538755796418572) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 129751499767816) (lf 794717) (lf 794717)) (node (lf 3309861) (lf 1153030368606601272) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 98966515908636) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559197) (lf 96760244731931) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 130851414065166) (lf 16443580645) (lf 16443580645)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 123159664394326) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 12349300792) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385143260282928) (lf 882796790993436704) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 44531361898509) (lf 1008911880586788928) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 138004682096667) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 1071986464089030764) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720444884563640382) (lf 107763145932836) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963853893275631750) (lf 1008905279020367888) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515703) (lf 16845488142) (lf 1515703) (lf 1515703)) (node (lf 778327) (lf 828739301008474124) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 129755526299716) (lf 3424565) (lf 3424565))) (node (node (lf 10773348923200854310916) (lf 9371729701549977747484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 138005084799008) (lf 17114325175) (lf 17114325175)) (node (lf 7986798663) (lf 1098959680723746836) (lf 7986798663) (lf 7986798663)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 117659287601196) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 891803996086911014) (lf 581699) (lf 581699)) (node (lf 1908937) (lf 9003074038853966594068) (lf 1908937) (lf 1908937))) (node (node (lf 110511187370119) (lf 1597516) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 8265096202707324796972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436399631) (lf 1130538759554515012) (lf 5436399631) (lf 5436399631)) (node (lf 69826975031351) (lf 1062950674377408544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 810731499300257808) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1130534357481406472) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 7305586267904576503816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 127554489745446) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 6346382606463792283672) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 16845537300) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 1153003977508569102) (lf 942181) (lf 942181)) (node (lf 3227973) (lf 1153052360450097232) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 105564055535632) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 116560312827956) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 140748629696550) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 6494001593950499291158) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 42333143965709) (lf 1008900885470511148) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 8264961099116549947444) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223377) (lf 16846028880) (lf 6510223377) (lf 6510223377)) (node (lf 140204310192311) (lf 15838576672) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626131) (lf 12214255632) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 936833944040112140) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 8781442887394336833544) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 135251742343216) (lf 3244303) (lf 3244303))) (node (node (lf 85835946946058649289785356) (lf 7084324427007554584600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575925) (lf 936833944711200790) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 8560027918612425900046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063))) (node (node (node (lf 1105927) (lf 954852741401444376) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1130534360165761072) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 17181098006) (lf 7449976937) (lf 7449976937))) (node (node (lf 3154255887) (lf 954862087988478004) (lf 3154255887) (lf 3154255887)) (node (lf 4362477613) (lf 900825483691229248) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 16510050422) (lf 5839167571) (lf 5839167571)) (node (lf 140753999036600) (lf 6789194542823244169252) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 7822230220957885309060) (lf 819750793317302288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271937331252) (lf 85221680873486) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241820701) (lf 1153055654153191432) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 130854232637496) (lf 3260711) (lf 3260711))) (node (node (lf 35736342700049) (lf 10469605404) (lf 35736342700049) (lf 35736342700049)) (node (lf 864795044384964764) (lf 107762541953056) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676933) (lf 1153051256509267982) (lf 15906676933) (lf 15906676933)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 107212853313564) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 7895990184446622285868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1130534360702631992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 1044926379994693664) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940249612303) (lf 963880284506996808) (lf 26940249612303) (lf 26940249612303)) (node (lf 1482805) (lf 1130485978969063432) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1108016360619688046) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304358953199) (lf 8707755005684329529380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870385950048390) (lf 954863182198259728) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 1130533258372415502) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 9395503116) (lf 17114603743) (lf 17114603743)) (node (lf 3227961) (lf 1153055658179723332) (lf 3227961) (lf 3227961))) (node (node (lf 15369347237) (lf 7822284264148849655836) (lf 15369347237) (lf 15369347237)) (node (lf 11806208975238779568176) (lf 792723704772952100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 7305649324896429572116) (lf 16577798375) (lf 16577798375)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 107212584452112) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 11141341222) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 747680004065984534) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004101) (lf 15033720928) (lf 13490004101) (lf 13490004101)) (node (lf 61026184060967) (lf 8264961095818015064110) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449665551) (lf 13288824902) (lf 7449665551) (lf 7449665551)) (node (lf 16577880279) (lf 13153894432) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 10469212176) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 698139315498287116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 792708304429383688) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 9002839867066505691184) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 9371648634557661675544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1130534358286712852) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 882783596853854222) (lf 1990885) (lf 1990885)) (node (lf 3227975) (lf 130857722298476) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 116561319460880) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 105565330604086) (lf 15637717129) (lf 15637717129)) (node (lf 118210990497927) (lf 891809493645049904) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523735087) (lf 9076590800270807924758) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 864786796906020910) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 8265006135112823734324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 1130534362313244752) (lf 6510223437) (lf 6510223437)) (node (lf 16577896633) (lf 2097184) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516339658901) (lf 14227767312) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 1130531059214909452) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 9003074054247129382960) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 8264952076524132401176) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 1130531059885998102) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1153018271159943182) (lf 7047258181) (lf 7047258181)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 1144003925751349272) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 139651399532616) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 1130538758212337712) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944113) (lf 891802890870751264) (lf 7449944113) (lf 7449944113))) (node (node (lf 9597698182) (lf 864791194952532022) (lf 9597698182) (lf 9597698182)) (node (lf 11879702701) (lf 1008911876090331200) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 1062977065811017832) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 1153018272636338212) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 954858784151683088) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 792718756098211854) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 78074720927756) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 1153051259327840312) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 139648446742556) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 114359611818016) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 82473304375316) (lf 15369543845) (lf 15369543845)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 7379508371979579588652) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772246155) (lf 1130512371275055172) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 882802288551657504) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 117660831105100) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 792718755695558664) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 630578716770140168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 17181212708) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31337759301653) (lf 954868679756480528) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 137998641659924) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600452128) (lf 90169349013516) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473723) (lf 129755660517446) (lf 3473723) (lf 3473723))) (node (node (lf 125906229502117) (lf 1008892084881031196) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208974138999439392) (lf 1130512369127571492) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16040911047) (lf 6789194534027151147028) (lf 16040911047) (lf 16040911047)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 10847144912193109418018) (lf 95669054717996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 1071946881670430756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 1153022669609173012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 819749695282135084) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 1130531062973005892) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662549) (lf 1062946276330831904) (lf 16443662549) (lf 16443662549))) (node (node (lf 26940249612297) (lf 1008922875703066708) (lf 26940249612297) (lf 26940249612297)) (node (lf 64324987297813) (lf 891797947497889800) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 78074452492296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9408965512754617893054) (lf 1153018272770555942) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338296188949) (lf 116553870311440) (lf 31338296188949) (lf 31338296188949)) (node (lf 499755) (lf 792718756500865044) (lf 499755) (lf 499755)) (node (lf 141302345490641) (lf 8707800028486463782924) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 127557308317776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 94568939094032) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 117659421818926) (lf 12416589991) (lf 12416589991)) (node (lf 125908377215173) (lf 1130533259983028262) (lf 125908377215173) (lf 125908377215173)) (node (lf 892973) (lf 6125057705276382412822) (lf 892973) (lf 892973))) (node (node (lf 13624254603) (lf 878297596391964716) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1144009971320061998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448841) (lf 1071965573368102982) (lf 5436448841) (lf 5436448841)) (node (lf 16577781975) (lf 1071965570347876384) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 864776894657298448) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 1130494775330652172) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 140746615422984) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 108863462883376) (lf 3547567) (lf 3547567))) (node (node (lf 221203) (lf 105563317338136) (lf 221203) (lf 221203)) (node (lf 1466523) (lf 1130494776001740822) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1062927584633028622) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 1153051262549065832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230564) (lf 123157516910646) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575395639430) (lf 16845766704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773452463) (lf 108861718052886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85771370446980) (lf 1008901984982138926) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622125) (lf 7822284278442500816950) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 16846225512) (lf 6510223377) (lf 6510223377)) (node (lf 17248985273) (lf 140753326932000) (lf 17248985273) (lf 17248985273))) (node (node (lf 117108525670533) (lf 810742494416699408) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1098963530625744908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 9371909843336049639448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499741) (lf 140754333909014) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 114358739402766) (lf 7852564517) (lf 7852564517)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 117661971955796) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 891813891691561016) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047094321) (lf 140748494503968) (lf 7047094321) (lf 7047094321))) (node (node (lf 9346855575561) (lf 105564055633984) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 137998641618964) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1130537662458789992) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711431637323710524) (lf 9076626836764408348708) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118209782145171) (lf 864790088797028368) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 891797947900542990) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 8707538819708075819020) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 114362363281476) (lf 3457327) (lf 3457327))) (node (node (lf 1466531) (lf 9371720694350722990108) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 138004547862560) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 9932374036) (lf 7047274567) (lf 7047274567)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 109962706092076) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231119024) (lf 792724804284579878) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908967) (lf 8560226080294565445652) (lf 1908967) (lf 1908967))) (node (node (lf 9740205143287027277830) (lf 13423108168) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 954857684640301100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1130534361507938372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443416757) (lf 140749299908640) (lf 16443416757) (lf 16443416757))) (node (node (lf 82209907429036952849072136) (lf 10200743952) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973625493) (lf 1062934733338279944) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 6124994647185017716744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248821441) (lf 108862791794726) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345598996) (lf 1144030862041055248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516123) (lf 891797948303196180) (lf 516123) (lf 516123)) (node (lf 140752589668572) (lf 1153051256375050252) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 17181573200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 107214061027344) (lf 872488965) (lf 872488965)) (node (lf 15637880999) (lf 105565196386356) (lf 15637880999) (lf 15637880999)) (node (lf 1026930679425286276) (lf 1107976778201088038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307833233580) (lf 90170020102166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 94568939356204) (lf 1155085) (lf 1155085)) (node (lf 131403519221931) (lf 7084369478396991160372) (lf 131403519221931) (lf 131403519221931)) (node (lf 663625) (lf 1130538759688732742) (lf 663625) (lf 663625)) (node (lf 140204310421687) (lf 1062963868517138464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86321931657363) (lf 11543085072) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 882790748511567884) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056413) (lf 7674638242969750470664) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 127555160834096) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 1130511268676403222) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 140747018076174) (lf 1925283) (lf 1925283)) (lf 3457359))) (node (node (node (lf 11074183301) (lf 819744752580083736) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432214152) (lf 116561118134336) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 40136939708425) (lf 1062946279485440048) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663150) (lf 129752439291926) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 94568470126724) (lf 864790095440904244) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362477615) (lf 1008906378532192310) (lf 4362477615) (lf 4362477615)) (node (lf 15034097864) (lf 16846274670) (lf 15034097864) (lf 15034097864)) (node (lf 1153056760913526968) (lf 8707610890496253411364) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7822230220957885309074) (lf 954857684640038928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 140747891376140) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 130851011411976) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 114361557975096) (lf 3326245) (lf 3326245))) (node (node (lf 35736342732817) (lf 100066027552796) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058221) (lf 96767425511456) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 135249460641806) (lf 15638241477) (lf 15638241477)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 11208302727) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 139652339056726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 16845832248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657385142991847472) (lf 891803990382395424) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 18143082831881) (lf 1144019869408149568) (lf 18143082831881) (lf 18143082831881)) (node (lf 12282388627) (lf 138005084799003) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130534364192292972) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 1153029267752779812) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963870386017198226) (lf 1144013269854748688) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639129) (lf 1044920335231418382) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 882782497342226444) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 134153572876356) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927598900822020) (lf 7084360458003596869660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 17181138976) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 1107966880112705556) (lf 7986798631) (lf 7986798631)) (lf 3162487)))) (node (node (node (node (lf 1597573) (lf 83565232717840) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 123156845821996) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1130512369261789222) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1153051256911921172) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 14228414548) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 140754334285892) (lf 7449747471) (lf 7449747471)) (node (lf 13798732086116386390070) (lf 1098979471933243424) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10134659219) (lf 864774695634010128) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1130537656016338952) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 82472499068936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 17181229094) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 6420169582758764707864) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 1044920335634071572) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 738668406630514702) (lf 942183) (lf 942183)) (node (lf 3293509) (lf 129757942218856) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 107215269134352) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 117659824472116) (lf 15637815461) (lf 15637815461)) (node (lf 5839069255) (lf 1130504673351368752) (lf 5839069255) (lf 5839069255)) (node (lf 15906668716) (lf 7305658333195195957270) (lf 15906668716) (lf 15906668716))) (node (node (lf 42334217707533) (lf 1144008874291871788) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 864790089602433076) (lf 131403384938639) (lf 131403384938639)) (node (lf 663569) (lf 1044949473161969744) (lf 663569) (lf 663569)) (node (lf 9372058511608756486326) (lf 15972810784) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108525670547) (lf 12885426192) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 10403020812) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 1153018270757289992) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 17181311024) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 774702703892070424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 10403102742) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 963859940656201752) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 13422395464) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 1098975073886666779) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976913) (lf 747687700647411744) (lf 7449976913) (lf 7449976913))) (node (node (lf 3154239499) (lf 1008905283517022260) (lf 3154239499) (lf 3154239499)) (node (lf 3288702993) (lf 9371846814931498893376) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 16846340214) (lf 14430150867) (lf 14430150867)) (node (lf 140753864818872) (lf 7305703376888051138596) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1237015) (lf 864786790262095888) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 738675560569667598) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761933) (lf 639588115048153100) (lf 761933) (lf 761933)) (node (lf 3309863) (lf 17181376568) (lf 3309863) (lf 3309863))) (node (node (lf 53328528744465) (lf 116558702215196) (lf 53328528744465) (lf 53328528744465)) (node (lf 1564735) (lf 138001863180320) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 9076870019049658892302) (lf 15906676901) (lf 15906676901)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 954852741669879836) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 8264925065921484406828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747592) (lf 1130537659237564472) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577896691) (lf 1071947978161569824) (lf 16577896691) (lf 16577896691))) (node (node (lf 44532435656719) (lf 1144024269602144328) (lf 44532435656719) (lf 44532435656719)) (node (lf 31339638579237) (lf 85221278220296) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 1130538762373087342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304358887647) (lf 114360215797796) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1253401) (lf 1008906378532012048) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1071941932995690510) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 1062926485121400844) (lf 17114587351) (lf 17114587351)) (node (lf 3277113) (lf 114362497499206) (lf 3277113) (lf 3277113))) (node (node (lf 12148056197) (lf 8265006121918684200988) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779568160) (lf 1130504672546062372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 90169885884436) (lf 15638257863) (lf 15638257863)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 89620666875920) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 105564793733166) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 16845684774) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 792716001010778134) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490135177) (lf 15033983072) (lf 13490135177) (lf 13490135177)) (node (lf 61026184060943) (lf 9371765740242601426990) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879407054918) (lf 16845946950) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880247) (lf 1062957271447273504) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 774704900767711248) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 698140415009931276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 828737101985218568) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 9076626843361478115376) (lf 3416479) (lf 3416479))) (node (node (lf 101165338640520) (lf 94568200896536) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564843) (lf 1098963531162615828) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 891790796242812942) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 135255768875116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 123156241842192) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 109963377180726) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575462789314) (lf 1130512369932877872) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 909359) (lf 101165136543766) (lf 909359) (lf 909359))) (node (node (lf 81000834017453136196747268) (lf 900815593925050414) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715651726) (lf 9371810779537410097204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 1098992666072973339) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001705) (lf 1062977062656868384) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 14362001424) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 1062934733606715404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 107761266884616) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 1153051258790969392) (lf 3391773) (lf 3391773))) (node (node (lf 846763051944411276) (lf 8264961083723387158552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 1130533258909286422) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 8781478919489890746382) (lf 7047258149) (lf 7047258149)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (node (lf 15771984011) (lf 14227767372) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 140749299908635) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449747505) (lf 936838887815544864) (lf 7449747505) (lf 7449747505))) (node (node (lf 95667109314694) (lf 900827140072210486) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751783085) (lf 1144019866924712000) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (node (lf 208914994790492) (lf 7231952429390097743908) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 118207768879251) (lf 963865983540641808) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 828747553117241358) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 8707502790911056789516) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 1153052358839484472) (lf 3457325) (lf 3457325))) (node (node (lf 319523) (lf 6420241642551826022428) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 138002668584992) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 738671705165398036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 13087637548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 810742496027377708) (lf 97318390243469) (lf 97318390243469)) (node (lf 128656485138570) (lf 936856485035114564) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224480056519836713138) (lf 891809487940616224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 123156241842252) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286613) (lf 1130500272620437512) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653250196) (lf 6493884492663606050824) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445881521099734106334) (lf 8781695104366632828964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18143619768329) (lf 1008911876090232848) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581241) (lf 738675560972320788) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348640) (lf 7674638245168773726220) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506491) (lf 134153707094086) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436549) (lf 1144000075715411996) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 11007123492) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911015) (lf 8707655917696434176020) (lf 16040911015) (lf 16040911015)) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 10847144907794593103878) (lf 98967589650476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595545776) (lf 1130537657895387172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841))) (node (node (lf 9739988966106397196292) (lf 12215148598) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1062957274601717828) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 1071953475719790624) (lf 16443662517) (lf 16443662517))) (node (node (lf 44532435656713) (lf 1008922877850550356) (lf 44532435656713) (lf 44532435656713)) (node (lf 93091568025198314593337364) (lf 10402988040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 8707502788712033533960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067233) (lf 1153022670817132582) (lf 17249067233) (lf 17249067233))) (node (node (lf 31337759285257) (lf 123151745384464) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 1130500273425743892) (lf 499739) (lf 499739)) (node (lf 141302345474257) (lf 129751768203276) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473729) (lf 129756331606096) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 94562496643088) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 123156980039726) (lf 11879637129) (lf 11879637129)) (node (lf 117111478853765) (lf 1071947981182058534) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315497005) (lf 6789140491931134230550) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 810742501865848876) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8265096203806836424750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 1130534361642156102) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 140750776483872) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 900805692213133328) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 792718755963994124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1153011673687425032) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 114361021104176) (lf 3383707) (lf 3383707))) (node (node (lf 221195) (lf 109961363914776) (lf 221195) (lf 221195)) (node (lf 2056371) (lf 792718756635082774) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1071934784021987342) (lf 1892515) (lf 1892515)) (node (lf 3539277) (lf 1153052362060709992) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000375941) (lf 774708756306296856) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 139650191573046) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1646665) (lf 1044931880975925296) (lf 1646665) (lf 1646665)) (node (lf 139654017663206) (lf 114359276273686) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 94567463469188) (lf 1008913530592428078) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189365777) (lf 8265006136212335362102) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034097864) (lf 15838961772) (lf 15034097864) (lf 15034097864)) (node (lf 16443580601) (lf 140753461166112) (lf 16443580601) (lf 16443580601))) (node (node (lf 117110136348821) (lf 819749693805658128) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1130537656284774412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 7674737348549831868472) (lf 3227941) (lf 3227941))) (node (node (lf 18143888220177) (lf 94568469331996) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953559221) (lf 90170355646496) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 8781587005880947834894) (lf 6778560549) (lf 6778560549)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 123159530176596) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1130512370469748792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479568) (lf 792724797103849504) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 18143082831885) (lf 107215269232704) (lf 18143082831885) (lf 18143082831885)) (node (lf 12282405043) (lf 16844587035) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1108013062084804712) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 1153022670682914852) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145159) (lf 98961147199504) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 936833944174329870) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 738667307118886924) (lf 794719) (lf 794719)) (node (lf 3522863) (lf 8560226106682844512324) (lf 3522863) (lf 3522863))) (node (node (lf 1351717) (lf 7895990175650529263644) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 138004682096672) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 1044916484389994516) (lf 7047274535) (lf 7047274535)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 11543347244) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620096901296) (lf 882796796832153638) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241481) (lf 130851816718356) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205143287027277828) (lf 13423370312) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8707709976289488486540) (lf 1008900880974053420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1130537660042870852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1103514964915290292) (lf 936849882931986464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 82209907429036952849055752) (lf 774702701744422928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 1130533257969762312) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 6493929528659879837704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304291655872) (lf 114360350015526) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10330428900450345598984) (lf 1144037459110920208) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11584834534455200006170) (lf 936833944576983060) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668560) (lf 675618011578810382) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 1153049061915164752) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 98966985670672) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 109963242962996) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 1130538757541249062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307833233580) (lf 8560027923010472411158) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 42333143932939) (lf 107213927055404) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 7379517383576880857140) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 140754334302278) (lf 5436416017) (lf 5436416017)) (node (lf 140204310323415) (lf 140751447654432) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516071190675) (lf 11677319184) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 1130511268005314572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 96766150443016) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 129754184122416) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 891797948437413910) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 6493992582353198022670) (lf 1990851) (lf 1990851)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 1130533260654116912) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017630382) (lf 130851950936086) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171471) (lf 900818892459933748) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 8265096208204882935862) (lf 3288719377) (lf 3288719377)) (node (lf 15034097864) (lf 16375832692) (lf 15034097864) (lf 15034097864)) (node (lf 140753999134904) (lf 8781397866791225835556) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 7822230218758660702340) (lf 1008900880973791248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 698139315632504846) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 135249057988616) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 8560226100085774745656) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777233) (lf 105563585773596) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058205) (lf 138000520839200) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 17181032462) (lf 15638241445) (lf 15638241445)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 878307490923020316) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035209) (lf 1130531062167699512) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657384043480219696) (lf 936839987327189024) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 26939175854089) (lf 1144021520621748288) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308953267) (lf 698134917183275016) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 1130537662727225452) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720444884026638398) (lf 108862657576996) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7896026202252887867526) (lf 864791188308672528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 1130531059349127182) (lf 12953526453) (lf 12953526453)) (node (lf 1040479) (lf 891789696731185164) (lf 1040479) (lf 1040479)) (node (lf 3178809) (lf 135253084520516) (lf 3178809) (lf 3178809))) (node (node (lf 12148121765) (lf 8264952078723155656732) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 17181925408) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 140747420729364) (lf 6912794663) (lf 6912794663)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 89620398407696) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 139649520484396) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 936839992360697894) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1153055654958497812) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 14362632278) (lf 10268778629) (lf 10268778629)) (node (lf 26941189349415) (lf 8264952088618760306734) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449698375) (lf 936857584546742342) (lf 7449698375) (lf 7449698375)) (node (lf 13798700558169410289718) (lf 140749836845088) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013707411) (lf 954846689523597328) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1130538755527983112) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 8559964864919107715080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 101166881374256) (lf 3285391) (lf 3285391))) (node (node (lf 84122707067016) (lf 7084252369413516525592) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 1130531059751780372) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 747675606019473422) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 130857453863016) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 109962102112272) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 123157382692916) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 882802294390292528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 6789194535126662774806) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1144021519279570988) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 7822284277342989189172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 1062963868517138459) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001717) (lf 16375513120) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283283) (lf 13422362640) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 16845471756) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 101164197019656) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 1153049059767681072) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 8264925054926368129048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 16845553686) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 96766553096206) (lf 7315726437) (lf 7315726437)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 1008895936929988632) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1130537658700693552) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976881) (lf 792723697592205344) (lf 7449976881) (lf 7449976881))) (node (node (lf 9961448974183116652550) (lf 1008913530995081268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477585) (lf 954868679756578880) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 2097307) (lf 16309199059) (lf 16309199059)) (node (lf 2089211) (lf 96768029491236) (lf 2089211) (lf 2089211))) (node (node (lf 47832447000599) (lf 900815587817930768) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937331224) (lf 747682759824424974) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241755165) (lf 6051171644292049518604) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 1153049060304551992) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293657) (lf 117658213859356) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592311) (lf 108862053597216) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1153052356020912142) (lf 16443547845) (lf 16443547845)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1008895937198424092) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 6715425585324827770924) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 1130538758749208632) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443662547) (lf 1098969576328445984) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398543) (lf 116559171977292) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864371) (lf 1130493675550572552) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 140754334629998) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304358887615) (lf 127554355527716) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143619768341) (lf 1144014369366392848) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515701) (lf 1130534357884059662) (lf 1515701) (lf 1515701)) (node (lf 1843297) (lf 1098955282677235724) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))) (node (node (lf 15369412773) (lf 8265042150715703230492) (lf 15369412773) (lf 15369412773)) (node (lf 11806208975238779502624) (lf 882795697320525860) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638257831) (lf 8560027921910960783380) (lf 15638257831) (lf 15638257831)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 107212852920336) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 109962840309806) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 1044926383417786406) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 828744798566613014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900803497552822404) (lf 17046986878) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 8265006131814288850990) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407054862) (lf 1044943975603830854) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114783975) (lf 13288128544) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 783712100156669968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 85221546655756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 936823494652723208) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 1153022671488221232) (lf 3449251) (lf 3449251))) (node (node (lf 101165338624136) (lf 95667712540696) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564827) (lf 1130537656821645332) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 936826793187606542) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 17181802604) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 139651063988240) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 12214435894) (lf 15637815433) (lf 15637815433)) (node (lf 963880284776317062) (lf 936845489918836784) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735143) (lf 1153022669743390742) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293049483) (lf 900827139535339566) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 1008905279020564532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 1098992668690514000) (lf 5436448785) (lf 5436448785)) (node (lf 17249001657) (lf 140753058463776) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108257235077) (lf 15033171984) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 1130533258238197772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1153029265873731592) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 1153052358302613552) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 7822284261949826400280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499765) (lf 1130534358420930582) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 1153022669206519822) (lf 7315693637) (lf 7315693637)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 14362001484) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 140749300785200) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726417) (lf 11006148640) (lf 7315726417) (lf 7315726417))) (node (node (lf 11678113930) (lf 954863187500105782) (lf 11678113930) (lf 11678113930)) (node (lf 12953460911) (lf 9371954901322555981888) (lf 12953460911) (lf 12953460911)) (node (lf 8929188018558074372242) (lf 1071984265065775208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 208914994790460) (lf 7305739405685070168100) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615582834823) (lf 1008901980485435408) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 1130504671069667342) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832803997) (lf 666609712812425228) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7674737355146901635140) (lf 3522861) (lf 3522861))) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 1269792) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 747678904554356756) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 7822230229749414133804) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 13154607172) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 936845484885409824) (lf 2007157) (lf 2007157))) (node (node (lf 26940249612301) (lf 123158389325900) (lf 26940249612301) (lf 26940249612301)) (node (lf 31339638464533) (lf 1130504670667014152) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 7674476113383164837896) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 9003074047650059616292) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31338296188951) (lf 1144019866924613648) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526425) (lf 1130493676355878932) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600452128) (lf 8707655913298387664908) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 135253218738246) (lf 3522875) (lf 3522875))) (node (node (lf 8412526040113556504708) (lf 8265096193911231774748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 16845668388) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781959) (lf 101165002326036) (lf 16577781959) (lf 16577781959)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p28355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fae3ef87eaa11b0b9c1d7508b872e0ea41445089809e052a843c1e10bfa16ca842c64f0e51420e04487458e8a1fdc39547698fde1da2840c64f0fa92e7e63a82ff173d41fe3ff87b18fe61ec233cc5b30db219e42a1507d87b20fca83dc54b0db910862088420a0f31fd43cb507783b607aa83ac06b013d41ce122824d041a027a083c0f9020e04146be4dd9830605f40c48dd8a0e30adc325506f841a192a836c3bf0dbd19de36c8676a0c710442dd8455084119de33b8542a0bb0bfc2de803903d9400e1aa8e758e9e1fd43b74e739ce6040c0748d9e9ce7355407b8d70819b04540a540c98192003c0664dab9b5615f2737c3d920c539b61e186290dc539761dc854b0aca076470dc57f1b570fdc6cbc7cf0fa21e22247c5731b2d122e245851b091d368e2a385789b3715543118fc29b2f1b5c38589c187ce1c0a207c1d5039e26420a9c153133207344e04153838e074c4fa414d829a00440a9440d881e0e442064d8f809e10aa38ac01f0032036a389c00b0e2a1c4a3bac61908f91ce605280c681c301e4070471b8afe1c5e37785f79f7a1f1a222c2dd20050abe3f9873881c3105c28585ff0889020e1f6870480131734214400780b2016c02a80f901f6001c6ce8e7d1cda014c00440818b7a07aa003c0fb01f2015c02c805500a6001c6c78e1b1c3a002615780e0800f03ec07c80fd00b201540298007001239fc6cf85f701c1002600380fb01f2020c02c805500a602042fb8e7100a6180c114902f01c20cec6d18da71b56178c823864b08ba18546cd80091b4917de2fb8d97056639d22fbc2b1055e369a040cd991cce3a1c15a80e0800f17dc07d80f901fa0204041805900aa014c00380010e3639fc6cf8e6f055e08a48178eab067208742f08e8f1cba16f430487d70fb21c5438b87450eea07ac1ab825f07de0b8a38dc0f900b20154029905d0e3639cc836822901c2368a739d02b1ce541b615782291b451c6e82e80f90106016402a805320da1c6c0708d968e37014c30180e10e3541b682e80f90106016402a8e71055e180c029871ba08e11746cd871b043a365237fc36d0da513be1f586fe89d713ac27785428b271a5c2c98608a0d70bbc1d75069882e118c2fa8442a0cf0b9c19f5065809e053a831c3b907ed417e8268770a097007c0b54ea18fea1f52735c1a920951c1636b87049cb71f7c3ba45f79cd60c9407d80f90106016402d805500a6001c0008d9d1cfa39b415781e10436165c2d085df0bee08747508e5b0b7a18243eb87150e8a07ac12f826b0c5e3a8a735ce6b00b203e47384e6b864a03ec07c80fd00aa014c8178e6b1cfe0abc6cf4e6b80a60c94817860301f603e402c805520be39ac830c45d208d417e1928053205e03e4041805520ba0ac41578229043a369c6d1871b1b29417607d80f91d01416e20a81df00a200a282cc45f0e99415e2e98430a0ab4144304505396ee2dd42a15051a09a1f5a827c5db00a210b23cac7c50f2941363fb8744a057118c3a6c5f5208d1c6e2f085bb000e00048158609016a1f740f5871b0e9902ae0d680aa8013121c00440a7814e036a825c54307320712824c417087d411e20b8440a087105c8214fd183e200a23d6cfd10f59411630a86469cd7366c73d82af1cd5410e3018440a083078410d503f822a05a27d8c55d1f6140f61e881c0a077051409a8028826304c409f80288383157c0e050398bfe40de20b8444a06b1ee42bf503386f60f241708404a063105c3018444a05f0784301821aa05b0f2420447938f261cbe3f7872ea05717840045025835240923d4c8090f511e463fb87908f6720243d950298e7a1f22390c7210f59409e3fe875a8f733efc3e447b78fa21ee238fc71f0f6d40961e581c2a0471e543e2874aa0430df480fc6130da51bfe36b86fe8013002400085bb0842182480ec7910fee1f5a80dc1ad01b5406616b82cd12ad405e30a862ca0030b7c8004807900e19aa80ac76b0fe61ffa809c5f90c8d404612982b8a01f168c2d48646a01b165c2cc8646a0171c8c4015009815a18847fe4807900e20243f047e58e421f927f4c3c11fd1401e7de87f8a00b15bc31c86e8a0070f24202500186f610127ffc1e303ca0eba7fec253051d3ece31c8fb29fb30f5c7ec4ffb8e4e0fd27fcc7850e7b1ff439e4ff78e4e0fca7fac1ef079a0a227f9c4190836150a7f8c4d309d13fbe26985069f833f043374fed85ae0fda7f5c62504e53fa62ac8fe78c4a1b8a7f2c2e71fc7094c1e683ae9f77068c2ac81b48ff70b4c16b89488e4f3efc3c2471d8786189433587e10fc61c9c38e87a90ff61b8c28c8fba9fc327444d38a2f1fbf0f3c09d83fa9fbb073449b4fdb838606fc1e7814e9fb30b941984fd78ab21b827eac5d7085d3f4e3a1864f8fea1d3a326c64d0b42193a06fc0df002e03823c5c81307e61c96392878a8ecf1c943b34fc99f921bba7e8c7e7101d3f3e1b48fcd81223f2e0af819c9f93203c3b2c7e70ec93f1e15387e10ec320243b04fc589aa13da7e1c66b0dc63f063f18fbf8ffa1fea7dec809100d3eee28d849e9f730dbc7dbc3c708093ed61e6828a9f670f6c2b786ef07ee201c40487829f630f440e147238e461cfa7d7c4b11f5b159c2bf41c1835204f40e043fb835207021fcc3fb07060fe27d5c09d033d160e166863d0cd916062c185190b01) (q (ReplayFast.packedGroup 6 0x457e2e9842ca2bb0fa419f51478e1a1032899c7070b1d449e32f8ef2a21b15740df4d5781ea04046ab50fd8a6213da878ceef08923baa875c6c30819436e2fa8442a1af15342be50ab80b243aa82ec45320b93fae0d490d69fb706a47ed4fd98bce451a404c05922651ff61e190da8feb014485547f387863faa3f3c05522851f46194910c8f9f01648814675882a19d23e2c06721f91f0e20990f08f83019c893408183b602020b8c18902e106d60d181b483d3076c0f441ed83b607b20dbc1a3036d06e60d181b88367068c0d9478d86963f62101c1dd040510de2098436840f0774103420583ba08123a0c78d0e811dee3e8877a8f7f1f443e747a58fa21e9238cc7c50e311e763e2879c8f471f9c3d147358fce1cd23b5c7f30ed51de63fe87788e231ff438847a18ffa1e823ddc8090f75002e3fa800a8a4b1efc29247bd8f8214923ddc7bb0a491dee3e185248ef31ef4292438f8ef60e3a388c779071d002e388800a8e331c64005511f8352447a882c067220943a620b90e8a1a7077c86944d78db2135a0f5c5c103d51dd620c87749b1f10546c7444587ca11124e0c6d71381415e20a9056801310540044fb183523ec208fc1ab023d19f636c867c8dfb1b5c37e47018dae1c02381c6d70e0511f620c847c837b06a40de41bf835206fa0e2c1a9038907fe0ef81fe885710542154431882a10c230fc6db0c3d110e20b844285e3079417844df8836137a7ebc3c51fad10b620a842c8853105421451378bfe44da817c07b205d413e20a904ea2b70e8c1ce833ea28b135428642938b7608262f381dd228a0822146c28d072a0a4a8acc06f206d455e2ff9046887f105c27f843ea2ab052400f80c2a2a717ec82351518bc645148794ea18c2a18aa3a7c5e50e9e3a8486a4fe58ba644623bec3e91fc91cfe39f838f0fa21df28a7c5fd0c8d4536179814e8f2f14a4286474f83ba104c3a78797041210dc19284ff02dd452e2ba8082a2930fbc1ac471b8ad21c6a8a3c08f228b4204304511b83c20922863c283218d1fc603d90308847104421147dd83ba08223c0c1dd0bce446a3abc0e50111086e03b81e10676086a2c9c5e703ba08243ab87810fba1fc42c9451583ba14528a1c5e72205450607d8088a27f16e486a509b8c2a426a89ec6170a8544ee80e90d4a27317d42239046a26f105c03c850b0885044e0318112a26b17d4220c41700de1102886c0590bda4432899c3292006023a398c7f50e6144c600f80e28eef20243bb838ea25f18442d942ad855a0eba881c1dd220544b61e783aea257172480b51298b52192a893c32722094496020809ea247184c04f5121882e17d42338440a21b023c3388697221a1d5a27ec6a9068513e627c852909f91e6e3548512885f105421747338e661e6a88fc55f037d44762cc864aa2370c9c1045119882a012c216408f83ba023a88bc5a50b4e00a2825d04b01b543f6209832f21e2441487e879ca22b105c2e4804b08be10b2889c16303394446323910f8d3216ca886c7810fe11fb63fa87eca12b077402c808f8bda4252046c08d0002023a885c4110066108a884c6150c95441e12d83aea20b07742f78208a2070a641035101852a038a87fc2b301bd1f7e3ed86088503179c19387df210243e213cc28104f20eba87ec7c50ea943ee14180c6a1f316dc30450f78bf21ad42d48650a1eb41e43ea45158536081a289c5130a621452821c07b20853f5626a85108ceb19d42eb85b282b310547ea400380ae0564001808aa1e70cbc3ef50f18bd6140c21b505da1aa016c3ed872d81160d163e2872c86870d0c1cd83448fdf076c82e47df83ba1f7a399c7ef0e6543be008800d02d143b6006816aa1d70774103908501151f7e2f38063041110f620b843c82270774089817b064e08240ac87530e6f1f7c39b50e980ea1102191c6a10d4605b218fc32307260c7a873c55b21cb15c42c550e3827a157c27b4a7987720f0c53c50e19d2205c60c38de482db05c400c816c89df1a8c27746958faa1fd43f68694a1bf3794748817b1c41437608a81488c6b156c2c546318c6a166431850db8aaa02d4736862904e64366400875d8fce1d7286bc1bf022a3f6a3afc78d0ebd43562f28608a1a7176c0ff471d8c7212d416a871ca1a318e46cd50cf9086074c44450cd8c723f0a865c3e90679432608a816a9b8f12d46e350c78ba618d2862c99f03aa289a6e3c0d30c7a371a85ec6d70c993f267e482a68eb742f43ad41eb83b600d413581eaa18704540a750c18146036285fc0a3018d42f63fe880aa15b04d485650bb83c2086e300821aa1731c342c750b7895619041678d9aa16b10542ad8430a15f0b842c8c37d0819103e20790ae8b1f1644293858ea167204c3bfc38f0f1a1dfa198c331101a1db63f9876ca16310542eb84310abe13c41fd50af935e071c4ec50ad8abe0fea855c4150bb6416c09a8430a15342a485581d9134942ae4d790a983aa074c52841c38352070a853c37d0809429637b90a387ca1922850d0a103a607344c850a1934a071c4e74d599ab2371407980e71af9054e2078152a13f028c06247f7835a06a406244d789ae19f23f4c7f70fd1427605180da9ab303d4080810b1ab1426e3798646a133078c12a8028a12f3ee41bd8148a12b0ca4104509387ca1012848c01b0b65423e2098067086d) (ReplayFast.packedGroup 6 0x19ac28f91d30fc522361bf8445143e2954446888f241e28bc1e4893705c20efc20283e7216e296a908c63b1b35483e1e483710276067c0de8199007e02fc0358029241b07bc1748318a41707bc18c52098ba610ba3bdc77b1005481e7fb86e0a3fb0b948fe520587e6480e39386e2a403188c36f51ff88f212228fec681202947ee2ae8fb107f6011c05f812d005147e61729015877e405437051f78aba0fea8fac6390ddd47ce1bd8091033947c609d831ca3df07bc18d51b387920b748d951ed89aa143a8f5c67f063947a623c849ea3cf048418f51e580e600a28f1c63b100d47861bf840ca3bf1c348eec4c90b1d476e25f8d9aa3b3200c3df8578a3af0f9c384840aa3ab01e481f4807900e1bba8e9c7a109191c4e2fc8712a3a30f8c1b38404a39f269c0e98936a39b274452481c9134d472e3118a54a1671a4c17290b2a3930f8c1b38408a38f0f8450f51c58c420a3a8e1c6410ddd470609281b4a02b405418351bf8dde1eb424f51bd89aa13ca8ddc3e70e16102a8dbc70d236d46e60a383faa36f0dcc20651b5883e3dba859d0b30de146ce1f2840aa3630f9415e4e2f8aba38ba8d7c6930dd946b638687aea35715c42c651a98776153c05b91a7825606e23d7c55b0b19164638685908ecf1d9c3d747b78f6e20428d2c5ff0881468e3d28802a34311f42a1519f90021e8c246519d809e457a7dbc3e306b63eda812c367228d38d610582b69a5315748124d138aba070a686c07920910d961f183650811015e02b8d1300ce01946864d1380ae34a40318d1280af015c02c805b1c69466e2e38eeaa33306448644efda18e0c0477e519780aa03bc0435195830e3ba43a2808ca3271d94153519189fe44c28c7c5ef040d463677580fb2105462e08b82f0a26301c48988172a31300c407d908322e90ad615a80e2800f022c003808c871f0a9c3b2838ea30f15cc380518580ea454a2e1c4e70b85460e019905ca3031f041939002a2ff179c304517d89fe10f2150c0a101ad0a7e2de80310bce01543958729209a193c04081ed0fce458c3ee82e507760a7c150917b8eee1d6413951298b4644a26f9c5c71be545de025842aa2eb16f4775516d8bb601442184775814a1dd28b5c03301151d5e01680550ead1f7e1a287dea2cf117488c51658b761ef28a8c5cd08d244620acc04f02b11ef621184210a9e134c24687a30f7945362e28eeaa24f173477845158bd2145282cc07b20b144862f487cea18f0c0486350fb80f21d32874c5c708413bce2fa8ef29def17a401680e51ded431e2e281eca0c7171c8b2503183da3bf682f83549df317a402c80f11def0a8c0449085040d3bce23190e89de3117c2164eeb806a099483b4ee980760bfc0f64ee580c60c9c3ee4ee18f62149276fc03d08963b2c0f64edd85ce0fa41a04ed78a4e144276ac3cd1ff9047e0ae811e9d9f0f947dc4ecba09a1f5c86a4ec98a62162a718c043051938b62e390772046108a715c4831271389e1e48405073a0a3a712c06f22410a4e19382929bef01a484e4df5856643026f9c03d084607b4270914c902b193c6f89105003e20526f8c5ef00ce193c88082069b5f38ac71644678fae1e44255906280bb119c02e8daf1de936ce1b284049b630b9c18c425b84b616ca233d17708cd358627884309aaf16843154467a2da119c77a86651aad119e77784671ded355e02e806d044e40c476a48198d1a13ca3c9c5f1221116fe2df80a1006e09a405d879308411e3e279814e8f030fac1d74713a01e1ad2208c0630f0103562fd903680bb45b4309916d1dea017406a41118ab613d202ec05d1dea199476b405da2da3bd402e80d59b66124c7788db3012a206202ecdb101aa45b477a805d1d9202546b0405d8222017411e8edd0b76025422391511dca124c81c8ede80bb0174223832705263baa088c46122d503566d8916d1dea0354713823d012a111c23090391c4903568b68095013a111c77a8d570f1e459c77a8ec91c62017c77a80d502de0c946f887dc81ab017c77a8111022a37c4103805f03ba3bd42498ee91be610442dd803b0c121f5c06a87129be3193c3ea84931dd235ee2dd86088f1f355c3c7916d1dea459c77a8ec9012a02742238ef51af60c946f8816e9af7431c6bd4df18136007c87d8ef50926449a6bdc05f041216dc2498ef29aaf08f48b68095088e11847708ef51032355c6b0c495206e17ec7674d5780be3bac2dd8fd901c23be23c7cef50f1e45aa33ac6150ce91e3e11e916d012a027477a84610f1d206624a90370bf63bf240ac32502dd1e3e3c790c91bea3b840c28e5e8f1f355c0b588151032044408a8eeb1af637c46b08df700be028401b878e9af73bac40a881900763b2c6bd8ef700be45d26d7c22f1b5d04de09b811ea2f316e43045161806e45828bbc4931de9170e2e18422a2eb02843c75173808a45c62e6842c9d93124c7644e318bce17bc7784daf9b5e36ca717c3cb07f538ae2818ef88f1f1e3c8b04e298a66162a713c4931c5538967178e271c5238c471285bb00be3f628b6d16d1b6145be1698fb2a2db45a477a916b89263bba0acc4f102b145a60379048a2cf124c7784bfb97f22fec2a1516589061082878c06b02d536568788ef48f1f002c3c74d579aae36540758d669b5f19941138daea287017c8a151638bce081a8b0c48320c5))) (q (q (ReplayFast.packedGroup 6 0x2cf467588630572308c14d88c3016e219a431c2230cb6336a414c47f072e0ea414781ab073e06b45868c03194621f415c81e1005220a443192878cae2d02431c487250d20a660181a910c620a459e487d98064a240d680e3035606b494a81e110f94a1e20a86571915300e60192871679300e132826918054a5694a829d0532309a94ac5410a6e14bc29e8b570536414a626c1ad01c52c361cb83a9051e31345868b2688ff0e5c1d4828f08fe3134593928f161b2fcc13581ab035a328c2428487187e30dc20a802903c2167c586842ca51f2c9c626839707520a3c0d581a9035a077c82d8029186e121c4578873016220e2945cc0f05322d8223fc47f072e0ea4147928b035606b43ce826704d22c840ef8029203616ac2d283a9073e41c2880d08501111e761cb83a9051e1e72651c1ab035a22b44578028990f321c24284811659321e599848718f921f643e80288f3b06ac0d6887d10f600a223fc1ab035a2cf423f802903be300c132879c96e31b0c380479d967a0e5c1d4828f0f392c36234846b048d2296230845f048d1e760d48861115a02cc412447f872e0ea4147928b18462cf431b81ad082a105c6438ca3006e17bc033847f180609942e390770f3a1d0a23fcc23082e328c03385ef082a321c01b81ad08fe336c11d8b0d01f6113404487290f3b193c8818b7088ff308c20b8ca300ce17bc20a8c87006e0ea40d081a9073e112c2dd91010f2a1e74211842122c210dc2a7847f09a615ac3bc87ab093e033c14c82b710ce02dc452510180ce17bc0d6875522862dc6103910116e14a2e0d581ad03c200a420a841725162cf46438ca3006e4a3c601822104462c3466d80fb08b24a4e02d85e50b764a463ef8088a51f06a413288af10c620a60598828a5174a2c1338623115d4a2e20a928b04d222bc2438bf704464a363308c82a5172c84111866116714a260d581ad114a228c014528784ce2c827bbc1d91eed4a1605b81b6a507082c1b4824aa503106c20b850ea4ff174c2e884f2a4fb078c0f082b6a4f715348e0527983a2075c485527789aa13d293ac31724d149ce2a492189f93094406982c707c219047e445398a9a073c93890290af914ce25985670a9a073c93890290afd09d629c85330a2109c613a838504e149c61e080b1036d41fe49a8f77839e273a7b3c86d039e20ca6a3cf671a8e11347bb421184220d0a7f8c5510d021b9483f8ff0a4df04ec18f5261876a0b14930526d8ba218b4935c5a90d1d49a62ec81fea4cf0834121526587da0afe35085750e010aee15f839d0575498e09e911ea4830f3c9204e6d8a924764736526184a209ca92fc20b06851dee3bd86e2a4bb04f427a525b8c4a0b4c8fa525982c2067292bc2d30c4e12a48fa52558ae61c1c929c3ed0e0549462ae8fdea49f02b4246524d87ce1c2c921524b84a20b1c3fe52498d020c1a800c3e52001491e1f283cb248b0dfc3868408a46b0dfc91a5243878e0dc420447b18f621ffa920c13b037948fe25d88068ecf0a9c3b3849ea3d704848f551a9878246a43408741100a48a291ec3e3080948ee2aa86e2a46f09448bd4339867201dc81f52338592478a916c3c70811471e3bb875904dd464e1b984089fbb1a8c3804a57a452402c0dc4a1f8ab646aa446cfdd14920df44464a0d891a147c2bc488d911a283431283c31fba29248c9840d238e10141ea83e507ce296c50f880b1f7e295c3714a1f943e18ec37785692465471e91b8a5b1fba29244468a0d079627447f487f90ec23ef41c88393247628f48e3833f0d2240128e3c2010416287c8e38251059248b291dd23714b63f74524888d141a0f2c4e88fe90ff23ef491cc3df134d48de7ee8a4923261c24206523587961022919c70d14b1464e1618fdd14920b7c50f89372466464c52d52339fba29241f3888d141a18941e1923308120f2c4e88fe9016220043ae9224a4673f743848a48a32722345068a1f04a218941e1863b238e464c28c86e31f861fe407a8761054d464e31d86ef100e203c07a9192a4630f9c915522f87ca0b7c205522d8c760a92915c37d0811489612882c904e53f764468a0d126e3f740ec89d1244a2962914c6290aaa1b92912c55d2449489e03f8248a44b488c52d82d1096a18948fa52238ae61c1c2c652218aaa39b290fc6bf0a2548762ec86d0a43712c42bc521988f2123290bc5730b1947d61ed8639239f15bc40351cb8dc643343fc4a578aaa2952446c88d239e0e0452b47b18f6213a2866cfbd134d3f861ed86ec94af223452b8fe114b1295e52b8a5b111a15cc383858d0b1e128c52a83b9239647d440087e5219a366c33383f10c0e3d6c7ae86d50c2a174431550cd8c6e18f438183ed143d3f860ec893694af05d4446921713a240f452a8a570a9e24dc16b81d9097e29642ae8fe10766472c8665217911a48561ed83b7134e202c7df8a550aae485a8fac545242d269e2b791f4911b22344e889a7242a29626d9c3e31b65485e8e586e2934f22344e88a49126e071c4d39217228f0dfc8a35217926e485c52d8a4905ba287c31d870d01be19340698dd6a42f22344e88a4907920f9c90b8a590e16102449b81c706fe269a90bc88d13a248560e78936911b2234524521390221efc907c4a70af1474e1df86810dc1223644689a7126e07548ef8a58a16f1edc2834a2f900e) (ReplayFast.packedGroup 6 0x1e4c4328265129245d43a5879517e245849454bf182062094831494996da0a6460f486597e20a645aa44fba0b60e7c1d482b7072e313414481a909f6228c43280b7118113ee4168c4320b6040c1cf83a9056e13ec07181ab035a418c82889490051418e0d581ad082a0114014505b873e0ea415b84fb105a038c6218b3116462c6407b8299082e06ac0d68949105600a24a4c959094a026c4ab44fb905a406c82d83a92036445c1cb8c4d051220b40718c4309f6418c4a4928784ca002a27dc39f07520adc08181ab035a011427d80290b5a20ac32592949293124c5aa49279302249c05b89489dd70ea41cf8eeaa4eb199459c5117872e0ea46268289000a16742d5862ea22309945fb506389262d8282dc4931631313641680e318862cd40d681ab03be010c014905b189a08dc5e98397073e101463083f11115414620b8b3118f231362418892905b2ccc621882d01fe2f6a416d01b182e2ccc0718c43075206ac1cb839f035a0adc5b38299105a20ac014804305123bd4132894296232c445984c038b923a82588c49116811e762a083a90a6e0e7c297853d035a0ae43ce4b058922322a578cc7f08ae32c2468c3a9072e0a2431748718112421428a46ab805a1aac60b8c0f17e2466c81190628d5700b402c80890e561ca4826864f0a2a30148cd8c8a81c71aac661887107520e5c1cf8c030512038c58888d1160a088c15c849b189a2bc2605c49b16ad038e43880e31886302c1d4839f057a06b40d5839718060a240ef81f1044600a494a882c9f5f365c7d748d183be06ac0d688d09dd70ae46264cf3805a00cc59640e3872e0ea4601828910e206b41d4839f01c6088c15c4c038c620012586c361063921c6002861510e22c6c5864b21806200b45904b1b8b9218b2586c6ab198523c6026927490e31aac4388cc291a3105c7e848718be2001430a839707520a246798537073e2344601853d0be206b40d5839707520a2482d80050baa077c30a852f074a1b0c279867d0b66005436183a91fea21c2468c5f1000a18541cb83a90512175467981ad0356416c0ef852f074a14f436086b909e63bac0148871063a2c6c323819d0d421a8c0b94871835606a40a8861311e2234458688709dd717c40ef8015222133ce0d681ab20b6111c8a98ceb960e2c0663f844d19351aae00283a903560e5c0d686ab18462c0482d8289190d2c0622391531602336e22c8c7e96032c142258b00997f02dc4a14ca38cb6322a648c49b16c11aae3558c239886196c6654b9d80aa2da23efc65b19491aae0028b0718462cd464886ab035a06ac82d8c7f0b7600b40ef86071936105c2fd91530052426c5ce804d19a631ac5c885e3030e1f7c00346ab8c2a17540ef8537073e326c20b85fb0b6640dc32386ab0e01324661181ad0356416c63f8b0718862cd407d802d2525308e6118b34990f174c80b4c23960e310c5fe91890cb6016402a8ccb1836219c5b44c0b81de03ec58c4c038e02191a5cec0050baa077c30a83a50a7a20a423985fb0b66426c362867c972b013c86e4b71a0a217025a2cb450bfa17e46164b4599e618046134b3d80b610da58dc1ab035201340a548c38c2a421a431c1df03c20912414c415082e11ca413c5bb0b7a30dc0288bf28b83178c30445bf86020ca446544fb835606b488b447f8d322dc433e41eb96b6126c62841db89362d6a091c5a10c6502ee3a28086800b0014621400b8206120c4a54005998e11fc1cb83a9051e001405d8041001609a40918487172206a44f081b117bd048e0228c7e8177001458340b9835227840d8894b02062f6a005caef008a010c0208c030cc22ce400586c31699002e58d8b21165a0e5c29783a50a7a2d1419084fb10c5001659a882908fe001405d85c1104e016c20980fb04d200ac05086610b7e320c028804f18022e540ed81eb0e861d1c3a5800b0e5e0d1405c8123010d16fe07d844d0b7d17062e08661193d21f62438459084117062fd9047088e11742e08827a03619845b645c181f616fc94640bb800a02ec2428661196902ee07d8269072e0ea4147894a800b03ec134882908fe00ac1cb83a9051e06a41d2887d03ce076c2e08eeb0e861d2c1a28b3d173a0014209805b231a021c226845118fa32fc0278321171e0c144ef8a7d015e048c00540058b823bac3a583450e8e1cbc3a181db01f609a4015839707520a3c6058447000a021c01581a9129624744138485190e02bc027800b02462e3a002c00500aa02ec24288c298171704775874b068a1d1c39780fb04d246343ab8005017612146438b67192e117c8c24b9d90fa1704775874b068a20a423f802b035a40ac5ce918d0eae016c02c82b596ca0ad46094b9d8b823bac3a5834501f600ac64d805b089a021c63f804f1722335c0c386c918d52cf63618cd6951b326c2288cb091872d9c8c28c9690fb03ec134847f00560e5c1d4828f035606b443e88c320b601340fa8239167a2a342438c61181e2e2c0c38059010e1ca4327808f0d723242546c1a913c229f4297853d172204ac27a8a8c967b14bc0d4853d09f6188c53e89e1151a2c36340812b1739230e03f82430d92302a43ec22317f9219e0d682b48b7f121c2df486389ce0c1453f48298cae332a3cec0e320a511fe0d581ad08fe20a40ef928f00521e744318269250d218e1d481a9073e)) (q (ReplayFast.packedGroup 6 0x32c41390d48933331c12f828701022fca24bc1a9035a1f1214fc05b035206b414f802b01890a7e0d481ad018a179405681a10352012c0248827186e2fcc064825f01021d0c3a590790f2a10dc21084790ad612ac8b241eb8cea07ac14f8c3b18a2016c3fb802b0bca02b40d081a90096012461b8bf30922032412f80810e861d2c83c8795086e126424b9164853f150429b852f0a7a03bc32d90530fee003480d41eb8cea07ac3e787df198e06a40d6805b0bca022439587290f22413483c84370cb621c414f808115df097c06547bd8ad616ec33287bd084121c62b580ad0342012c0248c8b180a16ec87486650f7b11e43de47e7850e3bd23e7ccc7005600c432d829f835206b43ce8c0483d70a7c3e781ea8f8b00ac3e247cf80e6406a14fc3a9073e0ae414f8c3b18a2126c06f8b5a8f8b00c45f9879d850e032a14fc7c500b219d405681a10cb61fdc006802b00920224602829f0f391f1666d8c0c8ceb001433a80730f8a1f3c77c8c0c8f9f001433a80730f8a331c3f387cf10e22bbc0168b05164d2bbe002805301c60224394864f22c618f46654871800a014c0718c471672307c66f802d10e11f163f38cc70f8a1f3e5778c5916ea327a3e2c675198e1854002807100e61f9c02980e30f8a1f3c5988c13175e00b404487290c9e458c879829520b632aa3e7c0e3000a014c3f3867500e601c466386150f8a2c843e785f921362d32590c02d01121ca43279079176a331c30a87c31642458c14a905b19a52c8631b8cc7168a30b484d8c328f8b327c59c8c1f177200b42f787c50112339c394905120b51f3e59c8b1d16462d2422987c48ceb1f9c33a87cf193e2d9461d8b31198e2dd43ab87290c9e450c609800516421f7a5bac44708b2413c63c47cf8cea1f3c6418b5b1802196c5ba4c018c6e3002641c49b1803331c2ea8ea119952db62dd84208f9f001402980e3188e2ce45b6802d18b20224394864f18022ee403b8c1f0bde1f3a600cb6d000a1f9c03f815500fa331c24d8cdf164317f430a906e8ceb1f9c002805301c6331c1d4839f16422bbc044872b209a300433a820d056d300664f8c3b0f2602045fc4675800a01fc123821500a6331c3f38aef0cea300401b81eb23122c12600d109198d19d6002807f048e085403b80e300a62c8466387e715de022439490790e56413400d8c4718022ce45b68bb92336463424d87c31906171466f8ce70cea338a577d08b15de316464f845918f2321c3ef4c5988a6330a0f5c1eb18751f9e002807f00f61f9c1234c1788ba457a5c7c5e90a2a081c1518b5a8fcf0e7c0028075075201ec15b807900a6038c6638b8f123a317c3f38c51186e30345ad8c47164e116477b47e7982e1f9c5ba865b16d91f9e62c87290c9e3be43f3912119bd3be660f8cdb8cb6309a62fc45d209d305e223904f174f336c6614b8f800a038c5d38b8f1986116c6584b8f80ea01ec0298b8f16722db44a49022971f014c03d807900ea1994599cb671666305c62c80a105322e3a62cc08d0eae44425d3c39f000a01d41d4807b056e01e46638c0d16b6311c5938ba7187e00b422d8ef90eae314439486150bf6193c8798c590c921bcc62f5035a06a1b8a8b0cc1705322d9a88bc36106f205b2842c283019131c68428c70a2232c7c0be8b1ca10b126c5ae50838352222c0e6885e89f706a47bb84faa0ff42844865063835606b42d585ad0051416e2fc864aa0a30a543278206a0471d5c0508b8f971e1ca265ac29903020c9c8cb9085040531360d581ad03c201ec0144bf18b8e00f4841907697bf01640444b8f8e62035a493c29912b113ee0d48927035213ea5aacc3f1972145460b4b2d8ab20f143714aef988e114c61d449389262bba588c1c910852bee3ae878695eb12545a04493892a124c6524aef8a8214dc297853d16ce414c2488b6493bf2d5c6138495182d249e48d81d1127d24762fd9108905b1a8428640e381c600144168b2701f2039c57d806916b520b608280ff01e62bbc0348b1881c700145e68b1f01d203ec5a9806915e9001648e80e3000a0274621839703520e7c493840521422c7c074882c924f24740718005013a06a41be90a117bd24760718005013606ac0d68823104200a2416d01b16a513ee83f897c800b132400240b998fe330c2258c9a806f301424d8b548017174c022846b0859001607184fb03c200dc59980050016185462183a903560e5c0d6822b04420a245f880b90052167431740b99dea31a41cb81a9074a01045c7831901720bfc4ef80b3128900de07184fb03c2418c62183a903560e5c0d483a5035a20b4081822f045608841448037082e00a4020809b012e0c644938b1108aa2cb45c5891d121e04944a24b1199064a1c60040378cca320c6008c9f090600dc13285c720ee11248118420905b038c27d8c43045e49d2005cc43105a002c59c8b058cb62d02005cc4301c613ec4168221160a2c440058c4d0f25002e62180e309f60784831882d072e0ea41108289160a002c588c1e1035606b420b86030052026c8234b059972196c65a400b9622002c5828c78989b09942488c0497e32ccc1328ef4965b4444596486586da058c3548340905b13ec11780e289f7406c27d47938a8214dc297853d166209945fd44fb872e0ea46268289105a038c6218005073e0adc82d84fb252a) (ReplayFast.packedGroup 6 0x2e6006904680930c9c1044037806e2c1c0ed8049000b1fdc0024049812a310c1cb800501c60e7c03683a900d20adc497804900de331c4a489370172002c0d0844f193501261cb800500de14dc29e806b0a1e331c0f580490476032a024c06f0091032e002806f00d20e7c03683a9056e038c94a80cb12ae257421a8792872f076c3fb42a182e6066214fd0831045076e006803f000906868b08c3e8197038c1d48397128608ec1444081807a171c83b40499876314403481da806f331c01b81a10196020458080491519032e0d08447188600dc0408cc7075214dc1cf853d082e17d462680cb000a01e403a82b709264a5414f843d13be1444665839f07520adc07183a50d820cf44a982a1092a2ecc1938c6885432d441938b5c853f105c01b8c4d1836020462181a1006e032c002807900ea331c2f885f5088e2da402985370a7a0a7c360851108790a7e5da8cb518d5032e6638417006e3134040807f035206b4065828704861b2466b41a1988600dc6638081075206ac1cf81ad034217c414f8417189a118c77982b7123a4a5445e802900a61fdc94a80e301121ca4327873108d22e3c59182a116ad11a62a085370a5e14f45a082a120a506860d0829f853e326a0d0c4972036105c01b8c4d0342016402a8b5683430e7c20b8037189a0ea415b8c43035a06ac24b802903be418c0d08081198e44542fa864b08d1125e0d08081198e445420b8037189a310c1d481a9073e06b40298075056e124c3ce8468892717d48844469892e11a432e8c7d16aa00cc8804469835206b46028c8b15de2fc20d0c29f188600dc66380810b920014071801d0cea068462680751de21cb4845912b0d562bd458c41a1806e310c14f800501c619d4029801b003a331c04085c9166200b404487290c9e11a40398c130a2a0684652446988d2124a396c03718860a7c00280e30cea014c00e8cc7010217241d4839f189a01e403a8ef1056e33cc11c872d16462c7458c8cb516511cb63968e2b181d1cb63ca872d17561d2c5a8479598c22d743a5c483124d1cb61cf83a506920c9c65a833d16c2120c4b8467580a6007464b8c4d00f201d4599429f853e00b459a829f00622ff46638037035206b43ce45f1806200cc0d481ad009233cc3ce8bf6853f00dc3fb829e893301cc84e449782121e5223fc01d21210a7e0028cc701020a7c234807100e6006c2e485f1003a18542d9805b01c6022439490790c9e192c3238295231e2e8c3e18699185911a62f8861507520e7c83885c90c2a088c468429f98860a7c665849b16d10a7e02d80e301121ca4327800500e6332c28a8c1a83d7006c00e85c9034318542f885b30c8e14dc1cf83a50a7a11fa024c46922bd00de621800d000a0124023804b005602040d081eb053e126433a822d0f32016c638872d0e96125c01b474b9922322a396c00d000a011c5cc849b169d125e24b81870e5a1d2a3cccc79171a2fe45b28c650b8e03bc8ca4675801a42740024499801a00140258b00853f02046018cc683d707ac0d08cc701021724750800d1826309c7758c0a83d70684006800500960204663820100b22c046018eeb252a07ac394864f0a2a081c2f78ca483d700ac04480ef16d106860068005010201fc0d0820103d6012c63f804b15e20164024802b198e0a7c394864f0a2a32c40848bfd19962fc412f912a853f0a7c04441a18102003481581a1053f042465841a18102003400280490342306c025829f045a31fc5fe8c6b0b8e465224bc5c71dd10ad615a8913024e248215ac12b0252242a14fc00d000a011c5c841eb801a001402481ab0a6e14f4834824307021b041b581690a21068600691390103331c33a8081088e3f945d34081998619d403f8cc7035206b40d08417053e02040158033006200bc62681eb01961ef43f34081834219d404082b5092e1e6420b8c4d009631fa24bc6750342020420b8497189a012c6518c36892f19d40d0829f01020ad466384970f7a32e432d8c3e892f30dc607849700b230dc5b080ef093202223dec5d322cd126661b92950931020633a8081056b00343fb40818102068415a8799998e0ea41cf891d20360ada15ac0811886125c94a82b500aa1264077808889331ca432791631df1125e06782b58cb60ad2040c1a10102125c03d901b16b603b45e64497892e01ec0778498892f01ec43384968f2b03bc5b3449796d203bc62140818cea068420b8c4d0092011c03d8cc701022e145be865b1732219c5a7805517e2097c31840818342105c62686750092125c3958791209a170c6118cc717fa333c04085d104be405a24cd01b056a196c5ad449780f60224046805503062e7443382b50cb62f3215ac5410a6e14bc29e901b20a50a7e332829f0cea012c251807f179a11dc446429f8342105c626867500fe331c0d481ad01960a1c12341eb97ee2e2c2ea828703fe0c3412541a18cea07ac14f81a1005600c466381a9035a032c1438bfc83431fdc24b8049008e012c00680ad0a8214dc297853d04be0ad43c8904d01022fec5fb81a1020a2f1a15ac2b503561cac3cc8089011603bc082817517ae179421b84ff203605ac5a7817916a10ad60d6805b00b2015415a4497835203220d0c1a100b61794044872920f21ef421b429f998e06a40d68c3b00b60a7c24b80890e560d1482687db0932)))) (q (q (q (ReplayFast.packedGroup 6 0xebc33f824f0dc215140e280ad0b071fcc50a451b973a0aa416b83b907ee1e147df85830f86146a2c1c2a905c60bcc37382090b051bde312825104dd160e5ce82d707720fdc3c2873d151613342578e7e85530aa416b82e707520f341dc83f70f0a3efc3de89d91292303459c42a9944e27fc5f88b8d01be2d4c31b8b9d079a0b5c17986e704121b5c1dc83f7055236b410086f70b0627da4ffc2f30dce08244ff8bf182762e7416b83b907ee1e147df8c0d0dc22c7633f8c0e93ff037c5c684cd173a0b5c6d38d9f07720fdc3c28fbf17e2195437149f7973a0b5c1dc83f70f0a3efc4ff458382420ee43c187850f0e1d8439e87350fca0a9c7dd824f13ee0ebc261858306160434303922693ff0ee44ff8c0e85530f641548b1d1cdd31360fd868b063d311e3c2873d1653285459489d8951727dc5948a8a984f13548714c0d8aaa29825fbc5590dc52fce2a88fbf0dc52f5e0d582e91fc52d462ac83c516a206d25b3cf111c920c9c7a84b57a442468c4634b51a0163f5a59cc67f0dc12a8e099814300512a4e0598bf2951f3fe41fb48c78aaa18a45ab48298046036a1d4c3d9144d08261d48bf7146e29bc10483b905ae20a43518b9d181920a616b83b910522e741fb87830ec22e745c680df144e291431e8dbd05520ca46ea482985ce0fac19f8201171a289c1ec8e6f0c7a1e0c3b082a88de718f451342098752082434ac59722390e7e1009066841329bc51b8bf707522d4437b86f30dae082416b9017073e184c1dc8b9d07ee1e147df8a930da10e7e17182d7088e0c94173833f03c217f4309839f0d291ac61dc851b100a1c947378a7516722a8a34ace891d163a0c33885e30d2a170228dcb33151e2d9c358439f87721a1c54988050e4a39bc53a88c70c4a2c9c2d98cc713d2186c89642098dee1bcc36b82d70412184c1dc863705ae2e741fb87830f521e147df86d10cfe1a34370851b0a32154455380d3096a127a104c3cd05ce0d0419f807703de249c30983190d1a1a1c12b8829044e064410442578bfa07841cf85b304ae0ebc148804720c5082608a8613088e093404d814b03520ebc84c841504112d465a88bd6959b0ee44e1834f15992f5e30986d517ae1b4a607c1ef063d2f5e35085f90d1a2f5a5fdcec71d7e194c76243a994de28dc5fb8bfb181e309a12dc3a3072a0ea412d4c0f85ae0ee43518c0e9887132c23a4c3f87460e5418d4c3b813a0932613c2d707da0ee46138bc707ee1e147df8c33152719fc3468a92986f184c36a467d85d619f2549c6df0dc218942a88a9297fb183c5fe4c338c261b42616c89d0b65309e1738c2384160cfa60dc625151d27fe33f868d0dc23f5c2a889fe97f7132c5fd8c1a983f1a848a54b518b32167c2ce868b16a1306e36b82d718270ee43be8c0f978e30361fb87851f7e30325ebc4cb16d22f5c2184c0d96662982605c2e90051301616d82d71d1930062e885c90da12ff634586d097f712d45ed4bf9879a3f8c7ff82eb0b652b8e2a88ae297ef0ddc51b4bf38f462d525f8c55913b12f5e5b4800d008a40dc23a46b195c6488454946ad879e06a417383ed0dae1ac4356825a97670fec5d981c284b73ffc12d83ae978f0f5c5224bb985960b4453a4b9d87b22e725dac07508e52ece02380c6975f070c1fd8047217d2eae7fc83f8974f0b4459c4ba39ce635a473f80eb1b312e761eb8a9a973303f46b44b9188fe16cc01180dc971f037c6cc8b8d81a6289a5c5c49b1d45012e0258430970b007c0b74b7d89963aba5bac6231d892da623b915908e12d9e2a88fe696cb051c0e24b6187722cca4e1cb3313852d7632285b296b70b2c7374b57816a2d562559218964318a45904b518daa1b3c3078468969f0f5c7fd4b4d8e4a0fd25a4cfd7024219fc27c4b459fa61f725a0c4b50cd52ce61dc92210ffa20141c5872507ed2cde3ae92608f870f3c3e14b358c4612fc7e08b338c4648ea598c14109f12ca62ac9270964f3fa42ac900b24e108662d9869d04320cfa591c6251d891a7634e86a70b652c8605a8272963b1d843c14b19879e0fea586c1ef04992c161f092329603016465a4af58b8e3b7a3e2c68d0f892bc61f091c28b8316e42e040cb8b8a032a577c4d524b92a36253927293bf072c93d495d8ade3f224abc1d924f125261e791f092870ef48e04007805a001a493c3cd23dd1f9e01e8e2c80bf017c88143c187821f9a3cac3df0f2915061e2854089f715dc27d491d807a43a22e1c067231d0ce62a891d2807700ec2e1419383260ce2468c06b233122f61e192288f87157c8dc406580ca1f0a438cff720d9219e1e581c083d7175c0f5446d88da45ca028c05121a5209e2a484bb0afd1f9e2ab92848fbf413c7f282888f9f05140e247c585ce051c58647bd878a156439e8fbf036a47ac7eb479d8aa2049c1e281b48f33082c86547958ada46ba3c9c57307d61c02104ce8d1cae39ec35b86c30b8e08247458e830fae1702249c55709251d2e1e891fa8e630ba42f8472d8aca435a394cb37166a150a196cfbd0dde1bac290832d0eed1aae1f48e348ceb0e8c1c981ef051517c615c82bd014647922a0c559036d125e03990ba892702cc0db44698d3e443a1cfc5d111850e5e02c916284131e448268df283d7013c6b041db88da44d20d0c06b022a06440b740e38bf6191a065c30503d9) (ReplayFast.packedGroup 6 0x299c1ef83c30c4a15448e54cf38cfe479a673c5cf0b960c7a671c2d705aa2a220fec5d10c59050e0a181fd063d337e03b82ba99b7078c0f082b899af0f0c16a86250fe6325e86c86de9773036c93e4b8f8baa18b2378c6930de11a1e173868b0d0e086254fc6db220d29d631c84b5239d23fe4688242873f0ddc1cf46b189ba150a2c1c3b507ed0e7e050839f05c6160c1678b8e8b0731fc0508a7505aa1f0c1cf86b1153d0e7e1cf87090b0523f6312863b19d91f1647e88ff00511d962b686930f2a134c0ab90b6873f160c63f83cf01421c3c50a8a270eca0f8c3e28a6f078609441638a670c4a18ec2a8839f0ff21b8a3b2ca4518fa29bc1e18251058e189431d832d192e1fe415386e30eca14644078af084e3488486c82708b0702842c18bb905c62e3a669c3eb1fb9332e18c85d9063932461e1827321b21b925dccbb919962a7a2c1cc7f079e1cbc2c1476186360ebc0f3824f04dd160e0508c7f079e285464883c3144e0b1c1288a6f0c4a18ec66b839f0eb21fe42c18cd30dc50e7e63e8fbd0ec20cb437582a5148a1a441cf4cd78c7609441e1839b07c60c6c52281e7065a1d6437b4c9198fe0f3c3978c9099a702b42a889f714cd32460508a15144e29bc163825118fa0f0c312863b19a61fe440087610eba1f941538c910b0509c605a862904e1334e33f86e50aa21a345334ccf8082052a665c2cb058e2a2265cc557016628ba645cc8b0dc5325e31287590fc2325a196c3e10ec20cb265ac3db07ed32ae0388168994b202c4d34ca38e4e0fda64fc7271fad325e3f98c9181d619aa645c5190ddd22f61e188bd21b22c82568c3dd07c22b42643c7f91f7a311a641c0a1142931fe0508bf097b72f6c5434c698e8231a263ec3e114dd31e629d852d09e931c67fc83f498d7094c16d828a945f12fc16783e10c7628ba56fc56f237d2b362a983b7024e06d2154c2a914a107e61e681f914052a9e2d285ab0c8d1cc61e681f90e611d1e2fe864881432b3405083e5154d0e761e2849281430284566839d07ce29421cec0a1073a1d1c56f467d878a3eea1cec373159a0f8c1ce839b079a0b8463581ef124e0a2c2e8840d0d8609340368d572081136e26d869b0d0e19f2635c2e1159a0e6c0f7892721d609125b2c44b1a812b360508b65159931a640286e498cb0f340a180c1037931463fc8fbd0f290a8e7338d9905463a1a616c06b02d12b360508acd079a10145284b9d807e027a5b2c37314a12c76384840895c7137c2a1430b86160eba566c2e1154f02845284aa19eaa394c547c1811aa1270e17386a3067d1d1e54f863b0e1e30b239ac61304911cc601f82888e5f0f9c204420985c23ee20fdc2e10819062e7988f2d0ca63cba087c4470c110436126824500da42ea050c3ef014102f61f68a8e814315141bb82a905e60824050825303f606a41e681ef05b60a2c7fa80c120e6172431586db0b5616b430a87311fc60fb453740a186ee0ee40c582d707b60fdc3c28fbf0f063ef40fd83cd03de02841738927063219fc0a386e10a321544377863b154d028615481fb0772062c16b83db07ee1e147df86e70e1e270c56681ef07720b5c1ed83f70f0e1cd43c28fbf0f063ef40d7825f05e63b9c57180a1010a146c55040a19e3e34e411f82271eae3c1c2de85e703d21d1c826872f0fae182459984c3021e043401a80a101792b8e77384470c262b8c1248f57205e16f47a58ecb03d12b8e2238f1f047e089c7ab8f070b7a179c82a81e8831707ec1e682a905e608240f78b6505ce0d7449383190242051c16b83b915c61ffc40282af0e4a2d6c1fb89b715562a841ea80850d462c740c54ae38cfe1b842aa8ae296cb0aa416b83b9173a2d941fb87851f7e2b365998acc96cb0ddc179820914b2133c2618e8e9407030414449f78abe2d924ccc3f70f06095e7de851a83f70b5c6288e8105b60ddc1e682a914061b5c0f7899905ce1a8c1f581fb124e0c641a0833f0d1a1a1c08a8077029605ac00a857504ae1c124ccc3a9055226643c283b913ee2762501ca0315560ee44fb87851cdd27c61748115063126661fc83f7076e26641a789f098c30ee43704c598d661c12628cfb3076e2762623c56d15e130b63268ec698271a340a0831e981f0b5c7d94c0d8bf21ad25fcc64501052a3e322864317f1252654784928d5b02c46b442a986f20aa228dc56f23850aa61dc82a905ae303428d82e707d2252433f86ad07b60fdc3c1878504163ef47df833f0dc21a4428c86ec8d5b303428d82e712920f3c09d83190bb20aa41f4889d04160cfc3568a6e8a37146c16b83b9178e0fdc3c28fbf142a48845304c0d8a362fc650a8b2713b12f6e59389f096a7058421d851295c3107c245473187360e8c3984a8b83ca302a28dc2d70a360aa4179820915162b8438784c305ae133c16d8f2a95170b5c54586d7055206a46094a8b85ae2a2a59cd00b0a812a2e36b82f304120aa45458bc70efa296426184cd17b52c760aa834095170ee41fb87851f7e0aa45458b1d166627ea58ecfbf0e7a15642a086e3015a188476a4a8b85b60aa24ffc6450c8630b24fbcfbf0e7a3eec7eb812116390aa6154854585ae146e1dc8fb285530aa453741fb879a07ec345831a865b0cb415242a98552146c17383eb05ae1b5c1dc83a907ee1e148138fbf188e06a41e7813b1292)) (q (ReplayFast.packedGroup 6 0x3445b383ed057e095c1778b410d461a6434f8b8d2152227412d8cab1e55096e1f68bb90dae184c30884cd096a1d8412d839f057208bc67f4b8d85de3a325b3c2ef01be2e346dd4b418796475a177c2ef05b62fc425a84cb0c623e4224bc62516810bbe1778d2d202a125c85483810da6184c44684cf09863e3224bcb8d01a21a84854838104ae3714655888d099e29142618dc9092e44c45b34dc58702184c11f888d099e067426191311b8932ae1c08c37013a3eac0ce812d03d605cc03c847293ff3fdc65542ef81a20fac35184ef06d63d6c1588ed503ca0bbc369861113fd3d6e06884ef21fe2e3425a84cb1b9134b612b80d1079648c2501c1f114051bce06081390379095e12b86f30ec533fe0838cff01fe34b271ac877039a23aa379c2570de603441f383c91c6a1022648c00f001a036a1a3c1e5004a006c0b583468de71bcc3b182568de741b406883e7248628dc50a825720da27641bd840d05be289c1288f5b0c4a0b0c068855901621bcc64890550cfe291435186cea0ab0f7482a506d881e095a068c0d114dd127e2b780d3093d154e1de8552a0d30e040ce45538aa6469a0fdc37f03f5415612882e507760e3c073917a9eb7068c4ec40d181a20ee416b8e2b14c103460688a508f171744347476394a207344ec42f98f161e52153c3b906960ce4393907c81a31d8c15380d123660d8c17c8a2714c218ec16784bf0aaa188c51791db0cd6039c1c28fc69c6b0dfc2074e2b8c72476a3b1c1fb01a338d41bf8a1501a20f0c153840d05860b7c7ad40d19c6a0f8c9218a37064a189420682c305be289c1f08e2b0a3a202c3b187e301a138d61538a1520aa0d9c5228e35142941561e1840f0796102420683e307ca0b0c7adca45144e18ec3128251065a1d643f09225020219aa715ce2b20aa3d6a3e7c55f07a203043e744ab87be12aa831c3c923911dfe1dd826106020bd43bf4c598d5205aa153ca6f054e0fbc05082d720c60ee462c5063854e3c4616b8f1098373ef454340d184a20342388c3b90dc519e62ff86788def09441dd8710893f190424f46e5877e1b92375c36b0f310c1e1a683068cd3003c00f814e8b27193430242a7854e294217dcfbf16650a9e8578c1a854b409c38882fb04dd034631d8c470dd60a94153866b0cd2034426185928a3b18941e18fbf0dee14743715055a02e185476f46f784a20f0c813871105ea1bda828d00d1d41306e3188ec517e3188c60d425784ae40545f882db14a20b5c7404bb98042006c5dc4fbb83e60a22795c4b5099a3caa69ccd391f75408e14486150baa18aa80dc1250292378280acb8d01be402625a84cb1b3d0366010801b01b13fde00f801901b93f9e3508fd48e0b1a8c3824fdd8e12472212bc25717e21d9e1e482e123ad148615387670ec614843884fc98c420a327e2c6b31fa92fce1e28bf29f83011c0a4425784ae29ba7aec67b09ba0bc212bc2570142276451b83bd14a23d447d94f5785de0cfa7a8c2d714a13d2e16d820b07d24042798c465013d3cbe27a84f70d1210b277bd123048537ce34991b4952f169c2d6864693d3007c00880c4936f007c06249998d021544094901484af095c5f886f187ca0f2416d90a6895715b4378425794de095c1d480a1133227a454b83b70ab23bac4db8381076e0fbc0508a970e1e3bdc2558e969333028451b825707520ecc165899884af29bc0508a3717e2289c7978a5113b20b841e483bd034631f4522855905ca095c2a080ad1e62202c7df8df30e213cc663e851a9e5f29441b583c905c248f24a4c3b712913a8e7dd8fd702423a8a788c3b31f653c1e1df8b329df3338c80583389def0f6c7f64ef18c261d325a6c3c516993bae1a88c711285095e12b873a969b202c4098dbd169912ae6de8784893f11e4255849e955718e431e8aaa9dd300fc0624edf8b2e1922198c15706610bb617683408f1b1a4c3c64ed586d60cfa724c2451c92092a62ccfb315752b461f58c58880f0f8c1b18406953717d42d942f995a22a6c1ef8aaa84db0be41364ecb8c26092a75fc3eb0d461c243804ea38cfe3f1204bc09724d139ce02391549b7b0f146de4e49808649a271ac3df0c4a0b5453a433187be1a4c19887949c5b0b7c206477f8efe201436f4a9395262002155c2ab22b538ae31d8f5c9be7093c8e286e29bab173c1464dbd8e7a3efc7dd83031fad369e09592489ac31a2434287609a730c147eb4ce3877a154c09581b499071e1463fc3d707e92fbe1e285590e7a3efc5f74c69808205225f9c39d20162cca5f7c54120121b8a5f6c3e505ba101a5edc6890b652d7625f9210965315641e28c690a812c76232850e959f008400980c4958f03c468d4a8787b6269a3b0c64316b909ce1da8272893300340a5439f857a126415c42a9802e003406340a185520d741cf82a907d2028410589c2814329bc154839f07d22b1c0508a5107721c3c5f78bed19c60b9c5438cb5142a0f3c3c28625153e409c76281fd0ec12a1e50a8a5116520f0c5434ac785520e7c16f8fb685530ddc1544a879ff232d2154c0a1163a338c1548a87158e0f0c5e3862517b60fdc3e1878517e62b3a154c0a1163a338c1548c83078631fc3e18a51135e299c5e3834f0c4a154490242a985522c761cf8d3907da0f1c58e4d41a07e0fea69cc0a118fe1f0c5228a1514de) (ReplayFast.packedGroup 6 0x19c61108233188a1b6c36b82950ce230bc14d8cf50d2f17ec3284671844230741108233046e354c622829b052a0e9c1d0833f00d61fb4390809d082e1b6c36c86d703be03745c284ff08721a5c2d986510ce217646784721844208cc11b8c4505360e9c1d0833f019e10cc36b8ac90ade032c40787210cca12826a9c2331aa631126bdc659187a17ec6294d5384421f5460b8d2a8f1f064408a878e9a7f17e43284d358db61b640ef84150bb616ca695c23b1989349614a8650982f010c36d86d903be349420b8d2b0bb616cc2fd86610cb619946768c17197534ae20b86db0db2077c69585b30bbe17ec6bd865b191934ae2ea85d91a56179c3308c249a5719848bc8cee9a4b349464e87451901349e2f285e718293496330866500152c0632d8ca6951f199465d400b9992002c65947e9994232142268b0a8ee316ec2dc8c8e8edf12ec31190348e8b16ec22590d48e370f2c0de45958c761c6a100c3c30c4a40d205ec6d70179076e35e820103b608bc78a41db83b6111c36086bd0b2a3dc48988d508b2b1af40ed872b040216541148f148e5745847c045958d7a1ae436081db040245848b185951de61cac3b78d531a6a349c01e8301218e1d2472d877106b11cae0198dcf1f463c5479a919704461cac77d904d218d16567b98f0b1a7e3d8c11182291de63bb47918dc10062465c3a290c684031af435c86c103b61654100477187e23492100c201088e3dc47d18f8d0ee245846a88f81006644c489b8ef31ca6373c1938b011dfa08d477d4771847608fc77d8f35007a431c3a1864f0ee244dc7c085ef0b86017c14a80df1b9d1dc686387430c9e394c3e0832700c63e041018ef30532373a2cac4470946458c8ad823b047e08bc89b8f151ee23e8c77d8f351ca600f41938063218e1d0c327851504063e8414c91851b9d076e35e917303b6165478a476f8476088c6954595845e41648b241db8d7a45cc0ed846d22c9076e35e86b91f46076c223904f1df5076e36086bd088e44dc72983270c220c042e281db1c2210bc2708595151e0d522cac7710ede1fa432785949c2300ac0278e111df945d635e8cd8a2e7111c2645003a00644128b3c04f085945966a88f8108a23e32708cd51030e38428add15b1f01385e17f83011c2d2c060198f151e6a2c0472951639aa23dc422b8f8ca2c335442268f70a2b73dc42248f8ca2b31aa40b45141805a4502847c5ef211d1b0636086bd1ea9165634185951dc945562ad84f2a29710248e483e70d6944f62b891eca27314c42c45135898213144c0449980321262898c44d03023e0489b8e52a25b0f1c869840890e30ecc169862510e107162ae81c48263003c0068099026144ae93f862b0db644f2198c2e50661448e1698582a2430b841e48db2a23b0ee416986252406160a88dc2d307e544566cb8580a2230d2c1f94d598bea10f23d8c3390d021ec266dc72507f1270e1b089c297470e0461b451b9ab22e8a065c3e10a3500e601c80ca93bf0ef44ef474f80ce1d3a40ac071102917c666d85f08ef70ee43bd50b387be42ca81ac54b206904be1db812ea21f1aa428647178ad21c5c2be51098742150a883cd3d08aa3522881c1630f3544061c883409b3328ec3ca8a5298e336644444c1386f2304a097cc71036d047e097811ea1d315a42b28a6ca0ef175c2184d1f8ad22502681d00b24412b1e30185b282132b1c68f8d030212367a12ec25d0c3d41ce8398d3d20ee352286bc4871cf5434e1cd8391063542de2b483db1c3542be2c08d9707f1429e00f8011018d35c62438d70a13704640a5508383be420a849c3c7212527de1e789f6826f136409b4085810a063a848c4591ec92a8e55183faa1170edc0db5073a0e63da42268f78a107078c14550778896350a839c45308b23d8265ac3b9196941c63108036823f137408f506f8a92151c4c24cff84ce09946c24cfda44224b22e5c5cb0b9e0c6a5ccc3db19452b8e8b6831a820f15dc207890d0396246a081c10319fe041c080810b19f9040e0818b9885d70ba41d382eb15c52a2e1e78a8b063a0c6c0ef8aa2a0db077c88d414186ea05047d55055a0aa24b26aac1df1aa9415648d83c11271407e05989c6a02b10b400985b290573f2441582c510493f2616882cb114504de17481369e57167c2d68632823f0ba408f41238b2e048a68fcac701de03dc68f4d9983a221726aac1e1048533ee39e83c081fb3dd47c284531a8903c62e984288097174c02540eb81fa03ac6b880e51a3d03ae07580f119f503f66cf8d5501fa340a563cd99158e39fa4abc0b50162274a3c0c6d705ce1e020a9c57712ae054c49281cb1229346e6e28f2a8207040c6b880fb1a3d040e081810919f52e6673f8b991a353d6e7bb893503a2246a605c3cf03523ffc60583ae9ea31c9c1fc4f2b9416287416389349b9319fc651c3b9194631826e2cdc5140a0b2c4964dc5858a0b444974dbba496292a5edc577215224340eb8934970b005c5c246858d0a2f6a3add2250eb62bc2696c3db14dd04c6098819e97ef0f1439e8fbf0a822fdc0568fc899572bc45c8d00716652e3631e8db896cf1744577d26b0c551cbe0af821706851b362e485d10d9903460688d2d1ea11a7e09e81c485df157c577425b87961cba12bc0d917210346068825705de2d0412d8b8d21520e0480f8f2a84b7))) (q (q (ReplayFast.packedGroup 6 0x31b402f8607049606841ac827f000600bc08a8c1d024600b42db85b9052633ba016c02d08a645fc82e87db02ea0d143a7875700e22daa13fc02f09e245b2091cc6d00be181c1258359024609fc0c48be0824734d42db85b9168e33bc13e812284ff31b402f8607049606841ac8c1d08a6016c2198d350bbe000c7ec917f0faa1f6c3278345040e023414a80d30bde17e421f827f04fa2cfc3298b42887f45fc3ec8e5b00a20bcc21f45ef8c0a2d2c5bc80711be900be60e85b51a6a177c2f7802f172517be22986d720ba42ac2db863d052a19341498cec8b6b061c5c9443fa2920b8a0d0c05f0c0e092c149841d0b86194c66441138dae2a9a043c3ab074218dc14d82b90c2622fa001c00318d900ae01685b710f9000e0d0823500be000c1ac802b18422eec02c85ed212a06043aa83450b6a3214019808b088e1fa440482f30226021c93481ff19ca165c8be87d0822700340268b97087e044a2dac235184242543aa83450302021c02882f31011021e11a8c2100b209f416d8b3b005a021c07280df16dd00ae0d0800300560a4c2da8653184916d6149835900b242543aa83450ca62ef40c0880905e616d402b8c888b6b0a4c028827d167e00b404380f917c900ae00181a106b2178c149802b184a2e9461485b70bde18243ea907900ca16d22f7c4530b6b038c60a402b8526178c02c808f0c9e1f540158bbf177a43e422980e317610a4e36d829280570164047864f0faa1d541a285e30302202417985ef1fb2022c00390f90b6a00ac0ff827f04fa2cfa2f7c18100b2023c3aa834500ae114c2e140e38db61b5c07145c3993a320466685fb1a690d6602f8b08852709fc5c740498c8e2c4a001c1a1046a017c0018b09183a01242ff8cd480af11648b54049882e1b6c36c81df1a6a16cc2da8057198a01640248bb680af331422c8c808007068411a83a707420cf402f83591a6a081402b85ef00062c2c57c82931605000e2f780030b8517be36c86d717762f0c5d88bad1a4e1ad427f843721ea1d12001c3270302000c3e084111941000e36c86d70ea61d5439b83450006022c27f80330d6a324a2e1cc21174a305460881810a2f16ec8c14359983a177c02f8057034208d41ac85f919d22c5c5e18cad08a610440c087550c9e0d143ea8007011645e45a5802f19f209f44788ba086b3177c02f8057034208d41d383a1067a18141ac832717622efc28b87d50c9e18f42e143598bbe1f7432787d50ea6396c2cb823500be1b6c64e851706b20a5416d862d0bde17cc5858b130ca62c3a2f7c5df00be17bc58590f9161d17be2cb85df030242ac2f783548be7017c0c0845306aa1fa417980508bdf0bcc01581fe8a2f2bcc5dd845322f22f1435b8bc086b31b5c1ac8a9d0c7233321acc63d19990bf666284531611068602f824b0c1a077c1d383a1067a017c12585cf03421b6c36c8d350b66105c10286130a6a14ec20b8517074e0e8419e86d711ba23cc47a869318ee30bc1938bc2840b2c2464e844d1901068636d86d90a6a1b5c2f986b5250216ca02fc221046608dc02f84471a5608140d091a5074e0e8419e86d90a6a1b5c29d850f0d6a17e417e41a19a56017c1198359034117a67ad8763127d054e0a989af14a207244ec420580be111c102913706b3105c6958237046608ec36d86d903be1b442ec85b30bf60bf6622865b19990a7632d8cba840b08cc02f81a11a55080e352850c834303dc64e844f188a198400540f7993a112c64040638cb633da02fc23b01ee017c0d08ca080bf03dc11d8d530c9e08dc6378221184208cc6248063177641e436b80670bde170c882908f0a2a017c14a8325102a13fc87b8ce0834308ec1108233046e03dc62484171aa6193c6378c2100c62eec36d853f075a14d429681df034233842f4829b040a080c194867919d1080e6708c490baa195c66e41a181c20a72031c6db0dae018c77283270a2a177c1018d2519c103de6a9864f046e08cc36d86d7188a03dc3c785e7176e018c77290f3040e14546398c77052a34fa07bc2210466311460b87d70f2203dc2ef85e70ce2349a07bc221046608dc6a98c45182e1f6472d864f0db21b5c07b878f2286081c3ee8295064a20540d085ff0a161ad20d0d0790c9e14543ee83251532081c14b8295228614fc36c83990a6a0e8429686d70a76254c0d086b50bf2329c57590531736423c2b5840517ce0fc40c287ed06b2027417e90b315a9254e36d86d709fe10dc4a94a998db21b5c63985f90d6a13fc285843718cd2056192823718da354c327851520f2023c5bc8cf5053a32b48c8908e8fdb41e484784ff10291e3e1108c1c8ce3088420b80430db61b64296853b03be34d42d98c110bb207dc615803b0f1e2e0207bc0f701c219c43f649539a7e329a3f6c22101ee08cc36d83ab07421b5c3f6901305711fb660a806101be2d62390c09d111903de11080f7183a19c60338c9c81ef088411980f7053a0e841d582b901bd0a7611b841704761b6c36c81df0bf648742d940f781ee088411982371aa63114327829d22862de41948b5e853b199460c8465111a2f2207bc3a70742088411b833f0466354c622864f0db60eac36b8671056e03dc14e914305361a5c5bb429d8db61b5c5ac829d0d2e30a207bc20515322d642328c1901ee254a338c2211aa6193c33882051839) (ReplayFast.packedGroup 6 0x1f1459988030e4619f409084f90d1a235c4a1823110b107d60fb81f484ff0b5c33641f7834207dc3e4873d1f7e15042438b2c83ef08742ac8fac83eb08742ac81f50afe158c13f41f5834210543e481f503ee23e213fc417083615fc2b2856911f620b44814231882e1054309809d08e5087610e888e84470f6c1fa421d8946105420b861308e108562428e9c8427131441c41f78e7a3efc5a4867c83eb1cf47df867d09ce3f5a0d3c4150836156c0d384f503bb19fc0908b50834f105420d9154834b1b5c2b98ff28343105474d412396722cb2089cf330a0638e2077c113024634840778da0824704140798d04822736dc69780ed1d0103ee1e186250a961b8a046ceb11d52113c74f408b8df2191a044c6151dbe18aa043c03d084501961e28ffb1659018e230916880bf162c387405983aa15ea02bc6db0dae0ac43a3404d8c4620e2024cc931f3a121c5a5402f993a2c242288cb2805b103c083893e80172f6c854893e800f3274662844f0015000e0018223000e00bc650821d187a00b4580402f83be000c01d85d50c060874111802f1892313c36d86d70ca6191c629402f83be000c01d85d50c061b6c36b802f0cc2196c3238cec80771b6c36c8417158d001e02f80070006088c585821d15fa1b6c36b865b229e2c4a003c007005f000c1118cc4805b1b6c36b914e800f000c10e86db0db217942298007082a176c843802d0db643e4017865b0c5633b2017c6db0c56313a016c02d0006001c69a8601042a084c10e8c4508a617943ea9079167a13fc3ed8345005e00ec046817502de04542da403b820a2f82017cbb700ca3352016c003000e1b6c36c85db082a421c10f821d186a196c639400788a6016c001821f043a001c0168c3518c631d401781f503de1d1401987db068a022407d80ef165642fc5af402d800e114c2f2802d006601245768517030e00ea024c5bb006600bc18b905d0066114c2f2818715ca00ee3a287d70faa1e4483c804916da2cf42a784d309d211e42b58ee0805f176436c868f09c21d1480e8048805b001c64785d90006087461c86d90dae1984644865b191a2a9c461402b8db21b5c300833b0d69001e22985e50006087c10e8007187245e43ed8345005602340828bd4805700bc63140078006087c00384530bca016c10e803300922db4271913f0faa1f6c83c8345167a015c0448467005630d40828bd08057000c10e8189179e062407d8ae708f215ac2a787bb0f3e198424640078b72114c89d4003983a0d6400180070056193c3ea802d08a600ec00390d50b72334201dc6c519b100b6015864f0faa1d443c88007000608c401d804d005a34d201dc03b009b0134622877122fe116432d85c2809b1b6418785d90d1e13843628c95009316ec22c910a8077128c026803b188a1b14024404d8bce043c827402d805a19946bd402d988232642fd829c805701640038003046200ac22c84530059012603180e3195d00ee2dc8cc118be32a2016cc450a2a170a015c007000600ac01d86c5192a00cc016403b800e00ac024804d00b2000c1188007005600ec3ed834522821f5428a9143072e0a546468b63165e028c04390f3175a01c40458df118f5022e36d86d70d2d021e64686db0dae34fc649404d800608c4003802b007601243ed8345072e00cc1678bde80931dc48bf403b8bce016461c80330b7600b462b86090b761f5c3ed8791068a442c01d805709c22e1c0ba804d061a053c08a8ba902fa2f3a016c5bb0db20c3c2ec868f09c2108c80e917e8057000c1188c4500b2001c28a802b151e001c1cb8295217900ae02c85151a6a001c0018239005617e4666402b9a6a00b42fd802a805b34d462f8604805734d41cb82950dae164a003c00304723312001c00700063312003c60d03be173c003823500561b6c36c8d350b66327429a83a10dae0e9c29d8c81089a45d419f802d0c2623d446e86930a1a23ca016cc2f18b60eac1d0861302260ae467a829b117d00ae001805f03be2c2c11a85cf0c1a34d458180070db61b642d98afd15f21b6c36b802b010e0122015c41d0409001e36d86d9082e2a6a001c359005a017c303824b18da000c0aa802b0826179402d8453000e00cc2dd874520ba1f5c3ea87db03121e4432790792216108421b854f09a611e42b5808b0a4a1c7c28390951791022e0d281a715d2077438c400788a6179460881231926022c229805b0bca1b5c3ea87db0c9e41e41a282070fba10dc14a832509fe43dc646849b16c601c48608b2f17aa06240034123a12a4204091402b805a00ac64041238bce022e87c8293191100ae63680030b761164045802b0f221f5c304917f1a4e0384617402b88b216ec01583450fb645fc60e402b98da00ac22c8123034230ac01d8b80834301642da8056824716ec22c910b09c2000c636808b03be013408a8c1d00b2015c0ba8189029e07dc5ec86db0a7e0eb429a852d082e19e466a408b88b216ec2f186090faa193c84a8c1c805711642dd80330db61b642ec81230bc618243eb87d50fb61e44327834522164254270868f03ea07bc18b8633170230940c3802b01162c9402a90bf16b1048e2ec84590b761b6c29f86d9075a14d429681df193a105c2d986790bbe18243eb87db0f220d14885812309c20c5c3474123985e2e8402c818700ad00be0c48bd4805b)) (q (ReplayFast.packedGroup 6 0xe8c1ca83188b3b167470f8d1d02f2378a2cecdd91a1205dc6884593a1ae35a2292cec11716369228bc01121d9106e4e381cb13390a7e09d920a8463140c74f400584620a7c28b80048833131416b90ae800b10640024223898a1602109c2d71b55009e1d9835107e9008e2b986fc800b0014445401d876e088a002c8230046227400e85170b5616942ce85af0426001412b84cb0bca367a002c41b05ba001420d83c90a4a16ac2ce80270b5e0f9416e82530c56164c1d78f4b0cea0bc212dc2cf07c2478a00ec023113a096c20d8525003a18cc011889d0b6a084c450889311020b3c1f0863b0c46201a33cc35b20cd19c62b48af0868b0f842ca401d88360f24800841b0b4a00741a2463387ca0b74808462f8792400230ac383134d182616f857a8c0b0dcc16f90928837008c265841a8c033ad474f849b1b4117ee1b8926e8bdf0f2c6d9441b8b56167431785ef08363e1a2fcc26b04ca3ca22f9c627160917be01184b1113916e61d585b88bcb220406988228bb7154426981290f61120e7a78f4308963d1a240c483090235d22ecc62b18d517561ec83f68b9f0f248dd45c39d3235c475645b980060a2a2dbc383166516d62b488a08b27000c1d5839905ba0a2a292c5ab0b4a1494323457b87961012292c02304b622720c3c1871bb5084e25d8212898f0dac92f425b8462145c12d888b08330ee42b3876f1125096e41184c5046221141f38709057e22642b2825b10be153426384191109096e1be870904b5145e42281d5104513a61f384e88a2b12ec89a445388a634ea274c7092469139e6cb83f489cb33ec3e444c7839615ec81489de892b12a423c919e89231a34598448b8416121e1b58244890b12a490c446784ca06e2230cb330c4620043d1848a887f0ee490341b59ff206d2211c3e3067910762538e6c88330dcc916441787c21c5a20ac4c50afd104e74883011cbd0f063e4833b9f7e0ce214fc02311390a761f589c284630a74118888e834f17dc2bc40158a6e1632002c01d002a0012082c1a701f204146bf41a79a6203fc68041a581ce03b468041a19a0e03e46ae40238826184c011404d8ae21432011c29d111e0f042d5859d082e005420a802308e218ac02681a111ce188c663829f0dae06940d3855d018a1064437429f998e16ac2d2864711de18e47d48ced034d06862d5859d0c560134251829f03420ee416b863923b6224a0d0c903077206842aa862308f22ccc5ab81cd100222dc43c87a3249e3ec214fc6d703420a7c0d281a70aba1072026c835107201341dc81a11666331c3fc8fbd150e20fc0d2855d06751086254862323e90f0638684210aba0f04211841d803a008c06d8015004603140d0841d0c46224a211c70d0b1e10841e0855d06fa103416184a3082e007401180db1072207c02683c51f06366c24d8dd28843208c2d5859d0c56008c386858d003a0df406d85710b4a00542d781a10da6452c1e480c7083610766c680e71ba5106e3118625115d10660598d8c88270a74447411382263c92207c5710a1d0e5e0698db886b30dc48494345a242410219dc85f039a208a186c55d0b190a761cb8415061a45cc19d822f053a3c240338241081e08ec1a2841706b2456c20a86c30d7a3db47b78301011e0ca473a835286b31054186839722e60cec14e8241081e08fc1ac83f11d350a7620a839722e60c3419d8241081e08ec1a2822f082e112401e8f0f00ce456c0ed86c31f160a747c4440f9e8a11247a6429d853a023a1e0c5ab0b3a18aa1cbc30d0b56167420b83971e1a089c1178f251ef219843158f7a872f105c20a8f6107823bbc01e830d072e3dd422a8f79047e09047928f491d3e0fc47c081db0d863dfc7be83290602431c82f83528783105c20a8f61061a08ec7bc84551eea0e5e2238417193a326c7c081a709990d6679384491e410d1620b84151b290cee19d8f6508963e1219dc44f08923da2187c031218d0c361868447098e0c3a186c415082e0814186830f034e1caa187c417082a0c3c69e8d4308923512187c417082a0c3c22884571ec10c3e20b84151eca11347ba430d882e105467541a1834216ac2ce830f061a157431588730c4612a4756430d861e068418681a51d5216ac2d28647068a16ac2d28647082e3a9424a833b1b390d162488eb486770074414430f83420c342d585a5061e21cc2ae81a50676240c323863917cd0c3e0d0830d0b5616743158623061d0cee2d585a5034a191c20b801d0046069c7538ec70936036c6d6430f9d8a2f940d3430d8b56167400a8415004606a45e980c510e618ac58f8487198d069e20c841b0b0a161c2a141a1882a3a6c0d381a1061a112c758430d882e3a7a0d0c4171d3e068475d429d9fa6431a0d0c1a1089a076c36186c91a423adc75c8e910bd608ec1178e5f1ce200f40338329168a431a149c45916c9087617383cd241507de68183c083eb0b3473741a783ea07dc0d3890703420f142ac81af034616ac2ce8027003a005401187c50ac218ac23c8b330c461fe44018cc717ca1c8c7f9867d0ac613943dd41f7843a07dc75485871d7507de00a81af0046031410e81f70526224c0d0888f0166121c59688030e461e74118881a83ef069c0fb88f88527106420d87291b0616146c441f797e620ea0d3c1a7082a07d444783c50ab2009c00e80150046) (ReplayFast.packedGroup 6 0x35ac3e8809e8827104c4414799952e0b023a8c413053219fc1b581df21a6220a209c36b0532077c209430f85320dac3f681df03c2090c12481e5064a184c3e082e307d21e6419f91371d2239c474f81df220a1d448268e5f061e34823e0c1e10026079401083e3067e1af48e483cb10290a661b581e103be1f041f183e9103e0dac14c87c107c60fa40f0881b06861ae4411481b9052004c00d809f02ea0c943f6836b0f820e442d381e503be06440b183190886206c4158d6b1abe35bc6b382ff200520ae0098021018d206e0f081df1cd2395440d8dde90531f041f183e906d6184c411c2e310c5207e171824290370bfc44147c185321fb400980210f8220560618d728f8307943f6859f0026078c00d85b1004206a43e08469075e1a3c2af8815018e06fa40ac1bb1ae51f06010852d07322eca14cc36b0fda004c0f1801b03ca077c0108d7717d23a545f58e6301861f0423688151d120a641d781bb1bd60bfc45382d111990a660f08e7707d2036414c8da8902b0084009836b00361fb46bb80c308da2fac3e08e9505c6077c7318beb17d216b42cf81e303ca0fa41d7862d03763b0c6f582ff10131894453429990560a6445d47ef914e211c09288608f8306a43e047ed90f602d444847e990f621fc4ae889e8fbb0b0c5dc47db867a1f6662c833e8e6b027439a47d18692006c01281e50c261aa443182e302d61e62134c2691cc20994742426984d609a472b47c187c60f2c7ff47b181b60fa4160479d908202c442346b3895247a226bc6b30aea135c1a980828f2702d405989e48f231894311894a8f1f129c49c4771802e003406244918922413c609431d85ce0d7c18e4761a35a1a3a3abc5510ef112862b584af086a12823aac11507f51d4e162907c8e971c1c37f45f18aca17c2304c37d0c111d1e00f801908d91d161dc920307ed06d61bc8198803b0edc0da801c8e871cf47df8ea28e6f048439e867c8e5313dc5ca84f28e3f0f6c0e483b30ab23baa37fc55d242d1be62b9864c86570cac1938f028d3b38ec1948e328d2f2cd4448468781a220f204cc099012600a2342c5a106c20b9c2d18597040d19de3518792836704941a88bab036513ae33b84eb0d1d183635186fe8be3151c2be45e78ae24512101c57109aa080a098d0fd0f5d029630b80a508f9001600281308b67001480a447f800a2a8a236c005151511a60028c0a882300143424355800a1a1a1a9c0050ec10d060028d60817b001405e42fd800a17c2114c00508d10866002874a840f001410c4205800a1a720f4c00520750566002909881ef001484340bb800a16ca014c0050051021e82385a108f9019e2ba86a10df9017e1b0906680af134c2a887b0806b0114215402f85be1c3a003c087000e019c017805f000614fc29a852d0a762ffc63685bd00ae327486a87d7209a1fbc5c9815919a202ec86381e9006200d45848729044e3f9462282671991021e0038067005e017c640904300062ffc2de86d9193a2bd486a82f301761f5c3c8904d010e247404084e10d1e17443138cc880af410c033400780ce00bc07b802f00ce410c3038c9d05fa001c3298661199a015c62240f7a08603da033c02f0c0e017c0018067049107f61a58c7e81f346942874067805e017c66c80670bca03e400183a70732081418c8c6d183a2e4c3f782ff0e861d243278e5b03fa0ca435b8cd483fb307463683a1074e441464e9137067e0d541a9896303a62f8207cc5e50db631b460e8bb708221d4482687ef17260564640808104be07f43128cc880cf000c5ff805f005e019c07c42058082064483a40678c0e14b436b853b18da307405d85e70da244dc64e806715ea32040229075032213dc5c992090fde33243a1864f040e194c14a864d199903e602f802f01f201bc30391570da103e602f8c6d17c202ec60e8c9d176e05fc8c0402f998a0d0411f802e81771a5c636405b8c4a188c53e402f998a33641a0805f005e08a402d86c31629016e57c800315ee2bfc36d86d907320e841d3867f06020c6c02d86bd162d016e002869106520cfc465860c805f000c5ff8cc50682336402f8229005e016c35e8cd50d7a33441d383a1067e000c1cc831b18da30741808329155d016e66286c319b100be6628cd900be11b4102802f22a21b0c018853f0a6a14b429d8c6d19a232745f08729218e016c0c480f9017511b666286110db217d436d847e868333141a086d900be1b6c0028d550c190d06662805f19b2000c1cc83a706821b0c18d434199b2017c66283410d7a01ac37c846d188a2f841f88c6c88db0e841cc84050dae2af429a83a70a761d342868ab919aa1a4c556822f1da90d0666c805f0df20e841cc84050a6a1b5c1d3853b0d7a0d04288846d188a1c7c55e8aad15721a4c66a471f8e3e000c1d5839905a61c641458a808e3f14ec361852d09e6000c1d583990dae311438c828b05a629dc53d8a8314fe37cc53e47198db6172431546f98d86000c6368bff0d2f0c046684675800619d45fa8c0706062dfa33acb9f06020c145c4460d8c1a44ba02fc4c900bd17960018bfe80bf33642f28c450a6a14b436b840300bd17962f28cc50cca32ca2f2c6c919b116d631e8639155116be01e8791209a021c34081ec88ff11fc82345ab89663eb2147c005051e0a2c0518fd08b4b0f1405b8a568747))))) (q (q (q (ReplayFast.packedGroup 6 0x137e26f817d0306376a26fcd0b02ee3452211c37d186d0ffe062870d0116169c2d8855b143e488c1ff837d2042108c35a43ff8116009406291ad0a62156c2d685a70b3e004c2d883ff029216cc27a43ff8116004c00d809f01b20314446870d143e169c81b859f1a5244643954337831205f471e40d9818a022c06c83670845036606c80130042031419b83cb0186009404581490036077c0b484df07fe437c42588170f3a359c6af82ff1ad5137e2c880c4866f0314386808b0026006c01291c9066e05240b4837d21be1d4219bc0d9004215745d940d9818a1c3419b855d2356137c2b9801b0b4e40dc2d691b30ca203643004337818a0f242d6859f03c6077c567862b05210c3e09288748547006c012816a818b03144104273900220143ae872504e60e2c1f94281883e1182075c08b1085031606e87070116167c00990cf0df6031485a88890502439441a883908610316444808b01ba1c1c86786fb01d60a042b8808b0b5a004c00d80250042031406387f70aba0f441fd814f237a135436286b70a2240fc18783a123410a06416888284f323940e9885081d703743838a970036008406d81e103c609e40758fb11a260b8c1c882c081d709e400d802101b60374383808b0b4e004c012814921420a0419b80eb047e2da487382a2866f022c85080250026052406e87070036161c29284f924ee1b140b590df1096210442288508503022c85080250026052400d80dd0e0e027c29284f90d8a1b0c83642798b5a167c0ef82790c560a3213cc1e10036008406d80dd0e0e2a5c15d87e881bb07840f1801b0042037426f857301b62a5c13c8fb11a260e4416087e884f3163c06e84df0ae614d42ae91ab0352169c00985b103ca0084063885f07a209e4140915121621b5436583370d690a0637e80dd09be15cc0098021011615748d580c710be097c2c784c9088e16b42cf862b09c22a5c00d85a7206e036c012816b0e4e184c2238473047a0a0438f8fa08503364c6e98dd1050236fa393c1e103be3b443f38f0a8e3f126c7c046fd81ba1574010808b002600940a78fdb07f60f4406344df8aba46ac0d4808b002600942d887af029e3f6c26f83fb07320f44098c7390a85037604590a101ba04c437dc84b109e3c4442d413181ba022c85085250036156c01280130292287c0b5813121be1b1c54b85ad0b3e18ac5fd4525804a022c009814905470a8c29288e90e3e234a06ec0dd0b1d149640d8de48547022c40f885281bb022c850801b0042036c06e41a58b5a169c37e40dd8ae61ebc2cf85b10d1e1b5c2d685a703c2004c0f1801b03ca077c010862b018a10c426492230a5e30dc30986cb0d4240dc239823d051a0f4c1d783ed0df603747e485250546069237ec7010e4e1bf2437c88b11111d86599889081171d841c0882103be0ee404581cd110621e43c2886f10523fb243cc73d1f7e36f469c8e5881171d840458821077221742ae885f24460b0c16d887f11222d7444f48738696216242fc5ad0b3e1e661e885bf8c56420a045c761070220841dc808b10c6181c2df46978c76189479c45bf85ae1a5a2c9c1e103be0a647468e791cce395c36186bd1d1216fc74541a58b262302045c761034a0e0441081e103be0b8c045870710f2092404e888f064a20a416185ad0b3e18b41dc81df11260fdc3c1878510e63ef439e8fbf0f32217c1a58e931cb234e44404893911a21ec44f84c324b5223e0f081e30036008454b80db05820fa44434879834a0b8c04587070ec20e0411f86bd033e21e41c082e30f62067400d802502e64394251887b24b6227a3d8c1e103ca4572045c38103c2078c00d80250042022c11f819d033e21e491191ab02e62a5c3d8408b870216b42d3859f03c2078c00d85b100421b54369868f0ab6287c3d7922301161ec435a488b839a21723b0c1a51111037645d82cf0b5a169c00d802101ba192c0698b8c834b0e04410859f0b621c348a381fb05be069411f86d50ec215cc3f448858c4a21ea440c62510c106961c0870d03f620840f0801b004a0794836819d033e184c43c91ab02e60a641f1888d03b60cfa0d0c1a5034121f6312863b1f5121e600980250ab615740a848738f061e147de8fbf10e60ce442f487391be48e4484479983c2078c00d8021038240f41c882e301b61e62437c7071d75217e54388d88fb3156c911442383c2006c01281e507c61f6421147518ea2213242ccbf7190520fe7df873d077e20fa422c5ad0b3e004c0108623016603143158d811ac60c0c594483f9b7a34e4773483b83c2004c00d81df1dee218a211c1e103ca108a38fc8750e3e242241cc571003600948f691590bcd20d62d3801b20c120b644b882907660d441fa87831f7a05d40f0889f066215b462388871fc221fc34883e9068d20a61ed889e90470dac619472787da192a013c3390e4e009a40fc84b1df2210240dc127025221a2151c2cb054520566d78eee8fdb058c27e47db84ca1fba3a8c413110621744218751038e20823a8c843024a0094009841302921d446f147d18aea3f9a3e0c7c1069a0d2c42747c190960d3c46647518826220c1a688428827004c01281e503be0c6c18c868d02950c3e0f0801b004a07943ed429983c2004c00d81e503be00843f6836b053219fc1878751067e0cf4209831b08da0c7c1e380c30322) (q (ReplayFast.packedGroup 6 0x1a742ac911d10f5099642e801d0e0e15cc669801516221a742ac83ef018a104c1e68013004a077c32087af0296372418f4015803a1c1c2b9885d061e0fbc06280250036334c0b986d7002a0f34151864107de03141e6837903c206740cc83150daa08fc73c8e1d1cce0c9c13240159ffe14bc00a430f87de03141c8830f06f20a8c0ee430f87220fbc06287070ae6004c01281e503be104c18786bb06421ebc0a5430f8e0e15cc0d2410b83c2078c161810b152e0ae214dc559173232d433f87850e6e0c7a00ec01d113d098e2ac911d0536077200ec85d003a0d24151826284cf15640f281df1f7e1b84596867f06360f343128b331159098e1ed83ef018a07840f281df03ba0e441e682670cfe0c7c090867d0e761d047de8805165a0c3c19f82630f2a225a187c6910dda15b444b426787de03140ee83cd0ab22e647eb88030e46150416185ad0b3e077c316826910f507760f281df0636077418c401d90ba099c00e82a3839a208214dc3cd116900761f780c506f2077c00e889e84cf0fbc06285a703c2006c01285b103ca099c35a836108260e440b5833c803b0f6c1db85590039099e42e8b1107de0314133885d076e225c414889f07ea1e0c7de8795110d007637d8cf30039099e0f0836105460d0a131c625115100e6080859f03c2004c00d81e503be008401c81750702218c6aa86130c82098c1798c13085e099c23690d3063e064419e826505361af479a426580260084061886b04ca20c435688a884cf07840ef86c30d723c1476d8f1f1e823c8c19485c7007a40c2131c10100720e0443186410c26031413382630d863a3434381d91041099e35e81db1d1a1a1c0ec883684c7040406280390702218c3208d5503c2098c0c88343053620c447081d90b25098e08080c500720e0443186410c26098c387832f1d02099c187834b0ca10c3e46a81d9105d099e2d6859f0c5a077c78d8dfb1da63c64182880884cb20c40e6886a84c7119c36741538d8617a4746403982020784009801b004a077c01082651076030c1bb8149018a054c13382630d7e1b2401c8247013e111c1878deb1bce37746f68d5f0b8a2dc48a6430f8fde0b4440b882f024a2072133c025002605240ef8e651d1a37bc3ed8d788073040413280c504ce00e474442638d861b14431403984ca04040628267004a004c0a48de1061e13843f78bcd03be395c5e58bcf0d2e1714182803910d21d243f586831e5619cc1e98e8504d23ffc131854107aa1cfa133c5911082074442b42658202004c00d81df004209941bb886308da1b0c35c8f2b1e6a042c3d883891d2e3994762826706dd0e261f88f5484cb0784009801b004a077c132838910761c9c7468e671d12395c35f86c90b8a3a2c1238e83013e111c2e087d70faa16bc3278e7b21e6229470e874f1cf90e2608080c51086075c44d4027804e0e244cc471f85ca2662197c1e103ca0fac76a426582021cac43186c30d7209947468e9702161ec419742658b5a167c3168101018a09940eb871e8e571b1479a872782021902132c8470c4a099238fcf2b11662fc413246fd8a96318237dcc9f07e91a761eb88868d2f0ecc1da88a687ff094431d832c861f0c3c1ff8852861f206c18788d28ca322a42d6859f03be18b43128f3b1db20c0478c46418c820b5c16988248c8320cc16a88aa88cf04040ef86c103b6233c4718e170ff63b6a197c7c1065d0dbe4558847069e22a2197c8cb11b60d44426432b87861dba132c2d31e79042e08588a305a622ea085c2c9059a22aa080c1e503be04041c8826506e60c6c875810a85370a6c195869d1c6d0cae197832b1e010a6e78e832b1c7509961b782650a9604041f283e307ce0f540f081df10f6220c44f888710fe0f0c2b482e504a20a6c3fc86e30c821bbc40586f71812099c62e429b9f7a1ddc3778c5d053630c21b7c10107ca0f9c2d685a70b3e4294316887b113e21fc164869684cb022c44d410186fa04041cc840482170dbc431410186fa040420283b1078e0f2c08588a710c6103443081e103ca077c38687090d7a22cc45a833f11520f7c13281cf104909962b4855910f2202c3e482418dde19542bf410b8c4a040601b8fff078e0f2c08083b106fa004c010840d0186207459688030e461564412882f0b5a167c0f081e503be218c31686c30482042c18086bd1d9a3b547ce8329106109067718f1904ca3602085cf3b1dfe0bfc23341059c02384c1808df8820300dc7ff810102160f2c0098021018616b42cf81e103be090c316810482171bec1e580130042030c1e385ad04822c6c0ef8d751d26103473082690d86229c1808ec2820b0f2c1e38013004a077c1bd90971aea37a413487ee820300dc7ff83cb0026008406183c70116042c79581051afe040479486510df70df4431465188de133a085c0371ffe0f1c1e5808b0026008406185ad0b3e18b408580ff09963612300c1e303ca0f248419071075d16ce638889a87ff0ffc42545918b22075c0e5886c8b2321dc0e488ea87ff04ac420408b811603142cf85b107fe1a3c2d985911096214c340837d1aaa0b0c16f82e1102e21244238251117a21422d9c70d0026006c1be8c37013d164604580c501b2167c2d883ff0d1e004c012814f0e1a0df420686d5047e05c60b88d37030a342a0b8c171030637fa292c36702d1) (ReplayFast.packedGroup 6 0xfda061c3d103521c3c36b829b1ffd00be06c8821005e07340e9885d04ca433c92880ea805f006c00980d9104216b42cf8021117600bc31588e50c12188c2aa80ad145e23b43838264805f0364032402185b6004a00dc01301b2208400d8021002a21bc2d685a705b6164445d402186de3aea00dc82101b216b42cf862b0042034400d81d91d75006e4728623003500862cf85ad0c56022c92880210c4609e475d4021a19e3b12009c0d91042030c0098021005e22ac312859f0b5a18b476280dd0c66433a017c02f0c4a0374319884703a63aea017c59f0b5a18b476281d301ba18cc4214021802603642cf85ad0c5a208406880210772076414c8ec50c4a095a010c8ab0c4a006e1328ec48027030c06c82e30b3e16b431681d1005e222436b81a907da3ffc1d8832f1042095c312801307ae238426281d90ace40d2009c6250dae06a41f68fff03c6008400d801308d20b0c13283b103be39845f183f70e8a1e142a58fbf11aa1b7c152830504c237a40dd8d7484af22cc454854b03b20f5c2b3821283a3030c41082c30026006c01081d104ae022c383837708da18cc3e188b50cfe211c45883db03a61544651425783a2030c06c88210c4a0ee4009801b0042022c1bb83cf08da18cc689867f015a1b7c66b880507161c94867912283a3030c06c88210586004c00d802111561894383808b06ee0f3c2368d130cfe02b466b838b061d030e06c82e310420b0c00980210186095c0e88015115621b431280b11fd220043ae87f307161c1c18741d1805e0dbc19781d111562c9c43641d1877221742ac8b27116622a41eb856703a1095e16183270772005412b43278b3e16b431688ab10da18940588d8c84af167c2d6862d01a20dbc14c8ec51af2189444083271155036606c83c90796100441082df0b3e16b431680130042030c2d385b104ae22146e98d8d01ce3b1206cc5ad0b4e167c1fe82df0a5e03647ff864905c218b443f889f11fa21ea297c5ad0b3e14bc66382e10c5914be31282e110f50ff62cf85ad07ca0f9c29783fd05c218b444f887f10fa21ea320c63b1bad18ce41592408c13078c0ef83d1052118062a587448bf3060469040438496010c12245c7888e45fa2e0c6cf03b61b520b7c011001a05ba2dfc3c305a63d4437145b98aaa188c24a86e281ef403407b45958aea16522d9c5f91af90d561b083548b5f072c39645ab87ca18222d2c5570b490a4e22a829286630d34198459582c63f12197c6a3065d164e1e48bec8a3b00443a344e783922b32270c3e30cf111fe2ad91bc885f1c1c33b43bb873216e201dc1e100750a961dd82a484d709ac3bf43a585921472103c3e9040d0d561f48354868f0f3c23f42eb874a0baa194c3c51b4d0afe1e18b20852f3ddc3b1426387ce1c2415f41f789b213d20a4c4e70af90096012842f0586138416183c9079a217c04585b280cb098c1324025885e019401240d983c6079436b83e7075d019616183d2804b019421781e303be0b0c0fb9083051a3ed41d883d1004a0ca44194025910602b4161885d002a03641ec8025034602b40f081df0a821cec3a088051fae0bdc1808777052e395206cc01510ba077c4628595029222e2032c42f00ca0d1c0f181df058620cc0fb90831f6a0f444368bf70ab21f2406c85ab11d50d1e1a3842e87a70f24270434783c218cc1a386d7152d019621782c307a601941a4883a80cb164c16187dd07220f54841862100c9164e2d6859f05861e6442e43d38b2610ba097c3ed075d0096009801b004a008409783d30a9a1f122c9c1df0586164c42e83b7034a0d2442c82d706d220c20d2c1a510ba077c161801d1106165416b883d029220c22cac3b710e5164e161885e885f0b0c080842e8b23192c31e8ec68a5f16b42d383e7214513862d6859f0b7d119e1bb808a885f00e4455441390da233400980252036213a1e9c557025d0e2639e87c90b550c9e2a6832709660f5c2b38e1a86df38d40ec8f66867b0cf444d434787ca0b74300433d839e217212dc56904b50ca616b82cf11750c9e43580b111510c8616b8a74862b0f6c1ec88c883670edc0d9430f94ea23b2151c4c50b290a6e16183fd04ca0b6c444887f077239bc133c7851f7e1d82132c8891042076444d41b7876e0fdc3c2873d036e153444d4263802a22220fbc5ad0b3e18aa0e8c2c31c361314412410b876e1a741a483f507021e147df873d1a72006c01281df02d2042c73284d50e861afc76b414990ba220c009802503a205d41a8812502920dac6f141d183c207440fb87ed108507de1b6884283a307840f281d10d460fac1a3836d067d074644f888310ba20a4874801507de077c0e8878502160db4387883e83a32d34377854d076e0fd41fb8dbd0f9219742bf410b8f0a1e2439e87bf13be1cb442a40c590ba031444181d11df22252062c01510ba23544828ef9039a20f200ac85d002a09940d283ef018a104c1c883cd04ce07240fb83ef018a1c1c085882904c507de1f780c503be0afc0fb810b0535099e0d2884284cb0fbc1bb80c483ef24040fb88b484c7077c14d8262834b21741db83ef034a03141bc8829113e099c65241a5802a15c438386a10349077638382be803b0f340ee4015803a15cc42e83ef002600940f281df018a1c1c669830f0e02005458882650d761ebc0a58321079a))) (q (q (ReplayFast.packedGroup 6 0x1aca017c2fb005e0b0c11191470b250bee17d802f127a16cc16a8a9485f7164c49e8223005e16cc2da82c307ca0dec2bd82fb0a66284a2dac2cf05aa29ca2d9c2230b2618bc017893d059e28922c9c02f127a0b5c527427b878e4912017c59304f600bc11182df228d0cb631d8251065a1fe213dc593005e42e4251827b0b660f145368a252422297a2d9c22307ce15cc9269245235a0f2452f8a65146a46a4509427b805e088c2c9827b07ca1c3491a89d684f700bc1118593127a16cc49e80df04f6193438685b51bad16ce1f3829b13ce27e492283c90ced164e0178593149e0ee449e8a6d1c56297a2cfc3c50ab2188c5498b328b2724f4217874b149e16cc4eb81cd0b3d06ee0dd866a805f29ac30083ef0b2600bc111893d039e19cc33e8a010c5e278c31c810a8cfb18041f78593044619e61e590008ce718041f7802f127a073c11184e913ad18065358a4f127a0764300463f87a21bca2c9c02f149e164c53545bf9fd2169e86c87f28b27164c49e81cf13ad164e111893d144a297c2748a6d04b712f4311825a8b2319c420ad007067100be0178415149d0d6616e8358882b29ac111893d082a16fc8748590882b152c1bf83e507920b742c9857b0e1243a44eb8bef0f921052291c54b0afe1ee4910438f8a460e3a017ca4f044624f4017837f127a0f9c38480d1205a169a13dc0d3144909de13b827b075d125e09d8198805f00bc5354223935a19f431f8673127a088c24b8a13127a074c16886790d06160a24bca130772074c16886870f0e1f942b9870724a618dc24b468787ee10bc2d9467d844619cc31f867d127a0b5c1dc867903a60fdc341c7831f7a1a0a342c6d920d51a0e5438a6c8cfb24f40e98707180919e61ed8a6c8b3f0ee42cf83f68cef492c4f1463f8ce6088c1dc893d05ae18fc2b985b523b6297a31fc1d307720b5c33b863f0b3f1e147df859e8cef074c3838a5f05ae0ee42aa862323b61d1431b83d50e0519ce4d686730ced170e1e3922e81bb03742e1467793ae24f40e38bf314bd0bee16a89e284af1acc12b87ab07060bea1c2c63b0c4612fc1678d9b0cd60e141c18fc6857f0b1c12882be8ce7293c1118d29015a0a6c49e8a6d14be16de311855516aa1e7c3d18fbd100216dc4d3465d85c20d8a2ffc4710bfe2da2328d1771b1e4432324c559128518fe5ad8cb515510c5607d88030f7e0c521aac3b906a917ae31f86e90bd61272319c7c90fa636f466d449f893e1eb4065410b8786042a316c3bf0edd18562b38020844729ac111893d2152293c300c56707721dbc52f45b387ae290a0f0c2d109660782111ca6b127a18042d982230c2a275c31682dd168118b650982d50b7d18565938a130c131c248d942238c0243a411185908c0307544d645b3927a00bc51282cf0b66275c2df82e1168116fe38485a68b672c9c3b38a128b630f9c38491928b5b0b9c3de402f944a00bc53645a7898a152c2c88a130ac60f0c31289c10c6e3f0a111c2dd04461f247df859f077e3b3c51a459f9666297a2c8c021142514be312875a89cb1a0443844d786e615ea1b1c3e306c615ea240c70d236511a61da916e88cf18543b74413859a0f6470d44118c4a0f0c258903483a3074465a440189ca209a1fec2dd1d9d0f4e38691c886df0ee41668d9a86ab159c3b743538d4a1a6c00e434786a218942df4205869608121a0c099033d0cf61c0819e865f0f5c0a443278f7e088a18ac1d904450c3e1e58fdc860300e488f42a58e1e0342151c57323590a6e38586fe85331c34186428f800e150a13cc43d2092165c006842c84d30b5c4a442679666306c3fc4265859a0ee4254863d1b350986165907c84af18e425a8ade84830b5c114c5550c461d1210cc637183d08563118b2c840f1c2c2c6420587722d3c63040eb99fe16ca06ec0dd01d5080602389b7029507a616d86aa83cb0ed488d41e38ad229a20f0c3b5216d077e1e881c283a31e243df87831f7a0f6c2b4854b04821802011c707004506ee3f087e31f7a3efc64540138026135a04cc013013106de0098684834b004c1474005802600120a9c013068d048e00984108203004c1aa40c580260d4a061c013068102ee00982288117004c10340658026081201cc01303d100a60098218803b004c05d40158052004e009801510be007401c8888804b1574872401d8026217c0804015802606dc00a8065002600e412f80251d0100564368065002a004c2d6859f03be0074436801304be00940628412803b22ac316862504d2048a00ac153002a21b40a980650116119c00e80c282a7222400981e103be0e04122806503ca00e40d28e571cf2054c74489270602220a032c06506fa0194009840d0e1a0cf441041b787a60402085c6250962152c7e140158116494400a40eb890235b206ec5c30902085206cc6251f85030e00a886d11562c9c419402f87c2152c1514021898a080200dc54b23b20ce2009c0d90026006c017802101861c3c045801510da03161bb801c81870084017801301860cbc42e8559002a0ee416181e303be1a743a283f7036e18843c280ad05220f3444180c510f2042c44d40c381b22222010c0d911120364009801b01860f440d4802f058607940ef83b90042037418a808b07ee1f0c1bb878506363efc33f8b331946154447b40dd87721b5c7ff83d504ce) (ReplayFast.packedGroup 6 0x59c54f801d02ca04046658143002a0c6c12c830a903b0f5c51f481b88ce274c23380f3127214cc50748099012119c5254817869e2ac2404c8090b56104a404c80908ce1ec2404c80904c6119c531480981e6119c2b48a0f0043008449c47b98f7203ea3fbc9d3128628c23f7cb5712290e2e1eb824085a30b441c547eb86fa15ea233c4670fd6098c5ed47eb81e615dc3f584bd099618c43f6c6231d591fae25880f30aee132c3f544678826119c5ed879f8b56041a233c4bb01e6119c50b8941016a1e7a233c5490ad215fc3e38fbd08cd1fae31887911d591fa610582488fcf0fa48464601923602dc49644138826098c300410b8c7a042a3d8c9a90396274a300c6010fce1ec451047e78c02298a3f0c93903aa26a23d8c5690ce220443df854b2435180630087b1125e07544cf46018fc218044d847e18f6218043efc1d512811e962a487bf0f4a2832300c5690c011f761e28caa8fb7251c4a2867312991e7e2a4879e8f8b2d5c50b47c1816a407a3ded221142d1ec63d8841304c619343988eb48f63104c131864d0c7a3ad23d6cf071471187630e847c8f271e4c05980b513b91e4e65f891e8ec31e4c49580b712a1187630e83ae8e6318e451444b389661cc23a7c74f128102ae0ac80aa84d30734134402786a2009a0d9c1c903651cde16b87368e7f05c439f431387a21d82183c3bd060d0c2e189830a892f0dc424b47a7879a483214fc375053d1e761c08faa8823159c20845f982fe17e22ebc0f3005d16c61e385b083d3094c0f441b787d206da275c5d709d5084e0ec821284e70ed4139477987b20f6c51441498a960ee40a444e3869e1e72209c4b109c62f6c3bc8a210a96104a3bcc4e317b60d52271cbdb0a96159c525838788f215fc3e48fbf0f42188c59982150c5a2a348ff907b070e273c51680ad0ef227dc2718a4c8f3f148c91086290a3e467a209c5670772104a2c1c3d9058a160a3cec3b718fd049e0938ab68ea70ed43a9410b8592042a3ccc0cb078a2e4239bc2cf05aa29c2398c4a712f111ee3628e4888db136c345801c84bb11ec12e43a38d7e1442036c1ef161a0e8c122806d08da02fc39b43a380820e8c3984431808a10c21a2c5490689105e31d84168f0f2bc4497477fa09e1f7c14547778302391a3b1c5c91ba91d8685685b28ebf13543b0875f013d1d86022804109e91d7e035806f23d91d467dd862a8e9343bc3b8874883e707cc123474f81a628a23a4c9b702d11d1e0cf874583d611ca3a1c04520ed01ce039806904951cfe8708d208cef165c6ab453d8a7a19da28dc4cd0a35185e30b862a8e6f07bc61f8ff48d331af423944fd8a521ab48ea850c842f135434c4167842e059c27e46778a763d741d740ab802a16cc055425584aa19da183c2e5024a0c1a396c77d12dd0d1625d83448e572b14561841f15811c9e1dc876e81e703cc38fc577099612c4754470b8aee132c2588eae8e07135428680791fa91c061ed83d7148d0e261c4908a8bab0b2c2ea41618a2214340b091528dff01148af46b19f1e194c7c841ab83561ac215ac2b51252245c0928968825f1b5c129812e8df71a3c36846f78c461c42379c071207d14562bb84cf0a2a3aa2376c3d107f51ba6124916d08e519ae31182cf0cd51b7e3c487bf104d1b0e4bd833912c91ab62948ed68d4b094c16d828888a71b2c18886d28617000c18542939a8e0a4c2298f5e8c1f182c307801c810f021c2a1469d84a60b6c34e424386d6090a34ec3d114051a6e05f815c83f3094c16d8ff50d3a07e434d469d86ea0b6c0f7809124cd07f61d981fc82bb05840ae45b3817e16ca34dc0bf00291a661e8852909ba077c1fd80c1029d1a5e0378f308bef2b5c19c8ab4888b132c754436f8d022972079c57701e617a4131836f128215dc07985e9005a246c1bf8445125e19c44058fbf078a2ccc49c436f8aee03cc2f4802d039e098c4ed837f088a272412d89d281e703cc1b785ab17b503ce079811f126224e41e881c10bee24ea343ca87128103ce1b7862f01e51a0e00a8b530d7e1a0a079c1d9023e28b42628a4b07a20704526836f06720efc3fc87a90d0e294c60f86371b36159c07986b28d0f0f440e081d9149a047c51684c50b2119f625b8da28b2315a400d415d82ba00521b7c36f0b2224bc49c82631a3e2504300c5490c0116461b781d50b22047c4cf81d51352098c12d89b0823f319408f459183aa0dbc1318591133e26c424f89a88b230dbc43382630cfa28845318a310b22297233ec36f04c619f2341c0150132496233ec57701be132c3268dc7143228a41df86390b6e03fc8ed436f97b618fc08f836e8bef159c33e436f8d060f445ed81c10bee15d4343893b127224bc49882cd09760dbc153863715a224ca2fbcbdb0d060f440e08d1f127624e44a0892f097617dc3384687926a1a0e5ed863f0d06047e09d811f248202fc00a816103691a0e0ec8a2d17b6292c1e881c1149a287419c87f90f52088a33ec4bb003519de05f80ab0a56077a339c34d0e3d18069098670853f0f4414f45f78bee368a2dac019001a053a076c0ed1a6509b681383b307b2094413686f68b67030400a448d8d3203121c5c3b5098a152405a86270b66209c28f848d0f4e1c943af838a8b670ed43e487d3204e1c941c5cb210716448a2c9c3611db9088e2b380d30c7a)) (q (ReplayFast.packedGroup 6 0x176c497813b0e36288405684bd0cf603cc13b8a251436188c325467b925e28845ab8a048c971e543d288108b7328740ec892e8ac3173c2b0864b145219ec2b4854b078e175c2dc857f0f8e1f247de8795143609dc2c989c88cf7281451483c30ad2186a325c5b10ac3158450e83b901e628942b2861b8ede2882248c141092113062a580fb0982476213bcfdf0a5a04ec0d48371078e0f8c17385ef04ee36c22edc9c9039e24ba2e7c149133d16e6262892e8ac3104450241cb83962722178c67b05e10bae2b082ea8b5f0b242b4863b0c4e48fa2a9c3770da1141e25d91d90ded14166fe82ff06063b649348f3a89df1b3480b42f7833e23c436a42ed87d61a8c1b6815b82b60bb217ac3bf1fe109be128862504de0bd4135848484df471c17b8c9704dd13868838d4489a301e40b544b9a2521a5434744ab89721edc255416f82de437225cc56d09c112561b69112890b0b2491b43b589aa1ca21c2c3b507090be61ed82f8865f0fac38240b789722b82044c9af016e0222151c6231b1902de4d480b7121a167c4c840b7816e099e2b88298816f26a413382a3065e188c38680b723661212197c267092a0a8e15189b084cf00bc197856d0e1a134431180b72366099c48587dd1221134619784959a5202b42db890c865f0cbc4d889ab0b62188c48689910a9e268405986810dca402c2a940b78c62032405b8d8c890b26443cc899e8903155424a43878c520e1c910443398a248821c3cb37100102264d78089070e26a483f8fb1015a157448692230b6e26c21c5c3b90b710e161c29224870f26a41c387ef13650e1e2aa86f710021e8c4ce88c712190e1657d875281cf1554311838501ce28ba1a6c4850f462004596432f853626c2032c3e904160dac0328f56855f1d5c2834259872a09645d94267932232e44cf418f932e26fc09589b8811326bc0c780890c62099c3868b231369099e0c780890c621c345ba40b7816e02d40598992816f242c05b890e811326a4311855509020224694829b015a24344cf8a2f136102262408623055e099c197863b0e1a3b140448ec6865f24445f98994855f0b842e7426792322fcc4cd418f935e063c4d2826713510aae0d483d1025d099e217890d0716268a0eac70724c9008e3508022831f26c44d289a9031b0ee413340c3879a030a0b3c62513c105260b38059002602143258a5f0aca292c40e8a3f069e0522042c08502cb16c4185408580260aac017856502ce0164277864b010a2ac455a854b07720cba042c64b005e05940ab834d010a07f43c487bf0e210216325802f0aca15dc2a581d512f20efc1c3855f0f8e1f243e587b31f7e0abc370818f010a063433f807f15a6048430984f709a214142198c4282cb192c561897102ca1062277c013005e059c185805902da0c3c5188709147e0d341be8e3e865f0594197430f82ae28fa155c0590026152c3d886de83ab2b6455a85db15ad059e02c81670c96059c18785af03520c2c36b80590026297c525854b070e1f243e98fbf0e4a03ec0fa8a0f0efa28820b3c30b061e16bc1e781a90f020d6c38486a302ce13bc155861b03a91c462a58386861f01643f0830e8b5b429c154816a861f016418585af061e28c42d68a4a8b5f01643d8805913a6152c009805914be0e1c3e4873d1f7e1fdc59686250b5d1b7e52f83870f921cf43fb430b80b20c2c531464b83ae292a2d6c351083224e2185c30b00b21f82185c54b00b2192c2d683870f923efc1858a4b07b6074438886570e2d0c2e02c83870f8e3ef43388a210f923efc07d8a0f07a21e541858a3e8c97152c02c85ad13a60e1c3e387c91f7a1cf47df87950fee3fa451f85af941e0f342c945ad80b2004c52f459386c216b2283c7b50a0d15061e391c88a47055c51d44e182ae1a4c7f7439d8d1a1b521c3c5650af90d562b386de853b082c14e405980b2075c1aa41d5a0b6192c2fe84e080b30e7402c81b70aca12f40ea8549070d01660ea8059097a15dc3848b7c88d3129c2b28e6c8827132c2588f8c880f15f43e4873d20a90e7649a8059002616c449e85650a9224c425d91d91e0d059e384840680db09643f3405980b2004c017856500d9030e0f786a480db075c393405980b2030c52940598026030c017806d128215242b284bd00b21f247df87bc80db1f7c0098167005e15942a4857d0f921f347df87e512820e741b983fd097a152451482e10c460b3c36e866f0cfe181c036439d8a9215942be87c91f7e1eb20b3c0130826075425e81670ec20e7450089e50aca148a1cec1d5005e16bc3e4873d0a81059e20984bd03aa15242eb856500b21f1c3e487a90e7a059c1fe839d044627aa0b3c1d50a92059c4ed4413802624ac49e85af0f923efc10a438d82ae24ca061c4bb036e15a42a480c286170b748e841b7802600ba0b3c7c90e7a250c51c4145894e030e2bc87c71f7a1ea480289a70c7211e406141438d263942061c49d071a14043dd401388ce26a4233880903ae03cc1dc84b10026030c1a7911518fd030e4b883151509004e20980c31012206c2338012818703cc404846703ae059c531401383ae050c0098a5d004e28c2009c6a1183e15d426a855f0fa2030c27b850d0e0613cc0a29153224e109436883330025059e2348a0e82cb0d4440b41438d520fa40d483cf06c206dc17384db0b26) (ReplayFast.packedGroup 6 0x13f2075c56f0bd5008631e89ea800b0014010812b10ce03ac4e38a0f0c8a0852075c54d0a92278204bc0eb1de900162088021025607441bf809704c61c2401791e105be09dc44680051f56184c211860d24d213c42be4097804204ac43380fb0ff23ef41098097053a1e1c4a0409780420dfc16f80970d120084095886703c1025e01082df23c204ac1bf886703a2014404b813f11e207fc30886d103c202740fe409780a2067c04b84f8813302647e58014825704ac508812b125a131401081e303a2281c2748591142d078e09581d1140e151c01089c7125a105c2628ce30e7a1f242f8857f142615a41318a16825704ac01081e309d229a42a582bf0611078e18480210256275429c856503c6098c5324309825624ea168c98915e22562095c12b05a2008418484e90a8e131416a80d9080216ac010430989d2347c4a083390ff23ef457885ab125d0b4601084e90a8e07444988a39057f131416a82be853b073c4e4895d13b504ae0e880210256105414e426b8ace006a095c547123624c41e1868101f6068c77c812b0ffe200c02b876b0e4624f40dc826312821b7c49783e520020e4c432893307be0b948fc826b06110a764e585390ad2159451c8263146907864468213098100860108a0b004207845ab8934840b159452741fd892206720f0ca4b0043159c0108a0f0b26074450383b30edd00860f0802105a208141aa858303fa0a740b186a908d22e9c497429d974e24ca102c02103c20b4414e81d919fa18a44008803100a1e8c3df8725064e0e040cc819d027a027449d820511190c9e0b1841312650b460e8893103b20b42102c4b70a92107c33e851f0911078614e81d10042152c51885a712720c9c61381e10cfe16541028a3e864f0dbc193880283c324e40f08a62804300bc2b2841d0b4e159401045619276158400d469587ae44421b7d2210dfa0dbc51843c1878217c2344c613187519c61f686a3184510562b384b10035101e20a8a86880318f4398429d853a159c7ad840714161004525464590061efc3224407853a273a1c4ca390ce212f2197c637065d0a767ad829d1eb615341c48567080d0e2637b83888cf71a8c30a464b82ba41a2322c567243518561b6872f07d2056c00a45f3827a157c87184f50d1244622e7c761131115f604e8613049240bc239449181c21a6217cc3b305f111a61b4925e828b15940a242f986960be2209c34b07ae079215fc63901b107462a581d1002605244ce89ad08d226a213bc5650981074624881d105e615f42d38413054209dc2338565057e1f242b08578857f409c7df8cfd03b20afc50542a1a4820aa4853813b06f20c742c082a08b4f292c0ec89388b2707644964413892215dc38784128afb12447ad81d08ac31e3c0ec84b289230bcc248860500b11246248813b0e3602b42d8856104ee1c142d38a0e8ac316ac24840d987860362248c1d10b62084c20b80fb0ff23ef4302827715e2250429c89da882f271c0e7892c842715a42f98d1e83a3152c10982f303a2119c2b287b90af9084e17981d1042616c450583b90ac20f6423385650c9636aa109ca1703a2105c2b041d1836e12442c981b70426152c18e813b03a2185401785650c8a17c42e7857e8c8b1f243e98fbf0e4a448c1eb867a8c2b06dc109813b063a164c0e8854b0b0212c43d687850f123efc3df857f0ad21b320e8c1b7125a282426283d705ae074472e8a170b02284a2c9c6051416185449a431d82760f3c0d482e707d21c5c18e419b82ba02440cd421384261044496458186f2136c3508c1f0c8a190c062846d19ce1b42299c09d0339145638083f68427084c14ec695138d084e1098533078e13142c087c70f923ef42c98a090eae48e450b42138a660f142a58a0b053a285c2b483db04250a760db83790a960a7450483d70f6200bc26d86a1183e14545fe80c48f63159410946f78f82255c50741ad80e2337a036c1ad00d90ff692090a7055205ca1a2cadd0f2a2b0a0dbc1b70292152c25885670ded06de0db82f307fa0d1237bc57f0f923efc4d2832b8dee26a20dbc1b70aca05244d4832b13391eb638091228f3310444ce478185ce1f9c001831a8eaf1c242e1475388a23de2394cd4f1a2a140c6a14717953e0402388ce470a063dd20c5c18b0e22195c32d8f948e233e6c3308f9682cb3dbc2818e4080b3119c25e834502ca01642d889b1188e20443df85650a96483c4d446e58aca13140d38c4682cb01642b2854b134a141c4d4405982ca075c02c8a4a8b5f166c2cb86b4868b12f42d781490b6226c41a289a8830f061c68a467b81f628222d7c467097a05244d284a787b215942a582cd077236aa233c02f0cf612f437284a701e6119c13185ae8be7073c4ed45af897616bc0e78d1f125a17cc4a0446781e6119c92080ad04c61c122d7c9c713b60f842d744a78dca175c25347058e0a169c4964705a496096c50b44a78c6215dc25384cb0fd91b9633d84bd01e6098c49c8a0f12ba298a36fc0f30dbe073c085892c8dbf042c4e346958c2a246a2d3c2510592169c07d467b805e12f434a867a8d9b1ef453146958a9612c4166857701e60b8c26586310d2a3ca40ec87908d2b3ebc0fa467b8cf612f22e5c5cb0da119ee07989351b76282a325c2cd0592282a2e7c4c5127512f650c82778b9e15842dc85b11452)))) (q (q (q (ReplayFast.packedGroup 6 0x1dec65b878b0d0232f209fc2d705f102de05b813f24a228640c5813f24a202dc0a4849f1461062e09f874b24a202dc51c4149827e494405b8930827f001451380b7027e0014274810b003602840a280e714c105160028a6e827f001405b810b0036490405683cf027607040098a6714c200141dc84bf08c2107c3ce8a588257298424f8a6e8217001451b4107800a0f641df898712ea0b34079c5550589015e02b8a5c816f03cc1f782f3016e04f4083874b221a40f43bc80ad1b8a0b8c0858a29140a0be43128a1b06da067c1848631007e1414139410b827a4434056874b207a0efc085812b0e9640f41df8145188e204c392814904c104ae5ad8bcb1bc21e0c3c28fbd0256311c50b410b928224b42b6852e820f001409e83ef077e0ea4513893f059640f49318a1505c602b4128862519ae0e141818b8304dd02de07981070e9602dc5148407144502de07980b70596041c3a583ef077e042c5ad826103fa0d2409f82e301be18f432683968293051462380e710160e945074145942e492c531413f80523f3451f80e7148d042e3c187851f7a3efc19c8c4714d102de07981070e9602da083c00507de0efc17983a914ce289c49f86810aa20b2c152843f054e29140838a1505c609bc3128c5524da312a083c0050d460fac0858a6103be476c293832e81e703cc0838a1d0796219c14d8a2314520ce492287f907aa4332083c10701e604fc0a2829b07960efc14c870d2172491437c836509460f5406f863d0292034c3204149942e291c17282c6828b0b848a3413f81e60efc3a58a530ada32ac525410781e624d44978867053602de49d80b7128103ce0028a51144e219c2748a6714de02de6438338810b0014513401b800a24fa009ca51000b001438f801b03ae076448640058e3e006c1f785770bd21c7c00d81d9000a03cc49e903d002625041f785a720de051202cc6a91845006e042871f00b2006a042c005003606bc38f85770bd2021431785da810b006c38f8013039e250400280f3127a15941e28cab127101660d781068037006c02c813f1321016602c85ab0109016600d801302921c7c02c8013133e072c079836f0fc202dc0738cab077e244a042c2bf0037006c04280050c5e1c7c2ed80131236276c00280f3005e152c37240858036074400d8085098a0014079802f0a96004c0c58a630dca28820c5c005207a004c0c58a6904b6288a0c5c54b000a03cc01785650af21f1c7de801304d60e2492087cd0fca1f247df84bd0c4619ac167907b0c6e19bc33f86070bf609f4143818a810b1e3c00280f3005e15942a58013010a069c1684085800a40f40db84bd01e600bc2b2854b0af21f1c7de8af1010906de00280f3005e159400983bf04d62634655895a80371c7c2bb801b052e249200dc00501e600bc2b2854b002640f400d84c503c229341358579036e1f1c7de8d9883c3006c0f0871f1496039c2dc401b8e3e001481e84fb01e600bc2b2854b002625fc4bd89790976006c2bc89650f8e3f7c7de852d15e21e54396895483c3004c52941b784a60f440d481b7145a04ec1af8db100061f9a0e8c62f000906de16e85ee816f004c4d840858026250201bc3d10b663ff2009c0370026074404280f3005e02dc2b2829d0b4d02de2bb85e903a22f6c92080bf015a03cc0178565079a0bc42a5813b149a292c31184bb0af21e941bc87c910061e8436e80b70cfe223428e83408027004c0428a2d03b224c20afcb6112e100de0af81e1036e07440798253079a1b5c1f68bd70aee07bc0fc82db1fea31ac3858c13073e188405286f5006e0bac7f141e183c2004c1028931062a281a102c1e10026175c2b287271461078600980851459057e09f801302be12f41858005094e175a0afc13f02be159404280130a9624d4262857f0f8e1ea425e82231495057e009808503c2175c00289b8802704fc00980850aee17a40af85d7071d057e0af8565040a08442b280130c5a274a108c54b098a0b5c319857e840b15941084013840a0214009800517b6152c155838f06a21062155c90d068e24b2009c013040a0ecc179808501e60f443e7802f027e159417884b10a9615fc3e487d31f7e1c94370867f04220cac2ea83550c3602fc87182ab0cf60472178c1c117b5084631689388027004c0178565040a021410881d90ac108462b2820507660f041784205810a057c10280f3000a2f6a102c085005e15940af8bdb000a40f4259801b1499057e0098085040a18b4525415b85ae0b4c4a6410b86d2056c2d9815f0421004e00980f300090216042810b0e1246cc002879e810b02140858609071d042e04287670215072e002899d121a492c3f0410b8e120f9c1c7810b079648aa085c0050836042c0e5438f800a1e621b7c5650ad227121aac55f0d3d0b1e0698251058e0e3c29041cb8396267a0c7c3932201049e0c781270253049409489f2864f17cc93142bf802604fc4d489ad057e2692185c059134106e67df873d078a2cb40dc8621015a389a05dc61f01750c265b08a2085e31dbc52e40678d42058403342c58c460d2c90242bf8aca0a762aa850684ef137c6f2426d8aa247f2109c36b0ce107f61d9869480cb166c03241e38392138a042c17501090166179805883c30bcc233411d823a0bc20a4c175061504fe0ba814882570b1413640fb8a4e) (ReplayFast.packedGroup 6 0x276c0e68a5280e30014051836b020a022416d81e904164274038806900e6131c76586bd03b61b0444685f91c45028e0f482db041604e4142824301463ba209cc2db1e9607a4105825301461dc44f4909f1dd206940f88ea10b92091a096c25320463ff2095c55d1fbe02da084c6af17f1007636c86db003903b638380ed020f0fb48c340ed891a4952048d03307ce18bc04882e10c9a00145138005059e3a1c31d8a6e812318bc81983e722420b8404282cf028a18ec04880df020e04240768db8820f0014083862f010a40cc1f381450c760b3c1bd82e104963b2c303888d033e130c090866d13b21f8c2ac81b8821317f4820807723e5024631782e1013a024406f851a8123027444684c3012218bc04282cf05c2430408480d31b69042604e84cc820f00dc0288375053e04ec01782e9248218fc05f819b0b65041601b829f05d207e2079c55d1631036e0028a1481b30214002826514c102f60028a6b14de311c51340bb800a2762055c2311d71024e05d855d00a200bc87284a30e9600dc05b80930ae2132405580bd24b6041205ec49508ca440a05dc005016e261c00280b7006e253c028802f000a1554169925704ca12a406c898f0432257a05bc03703ae026601b8051005e02642ae90e509461d2c16b80b7141e108450b40b7a4b60522055c03700a200bc0d48c270382498c177842707321ce42754099806e062a041c0050549019627080651f0a115c7b4406588b6424202bc00514b100de028802f0032099c00c862f00a200bc131805680530f440ac85b305110066028802f0c7e00640028051005e00a435082a5003500a60028051005e00a403283d1038200dc041863f07a20fec0de869b0d59020e09082a5000a25ac4be8975069602aa01bc051005e00a403282530c7e0f442ba83ed183e14f40b0851116a6057401b825480cb18fc1e886a902c6185435680bf038500a6028802f00ca1aa4350863f010600662ae90e50052005c00c85710b1a1a0c2644083800a0a94041406581be0144017863f07a209540ae851304ea1ab41fd806500de0262055c00512d625d4136898a813318fc028802f04aa192a01bc25307a201440178c1f0e2a427432190ff0ea200da041c00512d6257c083897c80cb04e409680aa80af006c002812b144d014605b805100ae0d6418e84ff07fa125a02bc00500ae01449288065016e0a841524065800a015c02880b7063a49444a7897500ca263c219898680cb014405b82a100af00140288379016e494409d81a9189a015c9208fdf18ca149c295852d054a094c1f680bd17ae0bf404182830175015e002805124a224fa028c0b701e6491c028809900ca015c028806501e61d2c4b6896724ae2512032c0f31f6202b43a5805100ca28c42db8a3880cb3ec405689670c46019204cc0511459024e4b6925b128901964b3848116c1015e5038b571461014607980b7248e0e0407980510e9613fc0498065035a19440d380990766057c090815b027e0b5c06d888d0986282402b81091481056e3c8815a82bf057c886415b836e0d2c17c826d02b506de17a8972813318c404c87f91f7a1e541a2872b0c463daa0d6c13d24c6057e154815e834f03cc04981ca82bf44340cc90a702e5042620f80b508c1019602884ff00ca1e7404e8613025a06740b9807700f21ba2082c977131a25441a583d709c9024e07980290122024a06dc70107661454120878506762b2a04ccf070bed024e0798029033a01dc0388155207a024c2ae83d107f604847d880ad016e094c028874b05b6092c15b81ad0c0e0f5431b809901b6128c2c58563020a1bbc405880d1f7e1db43c6815f098628f2082c4a3020a0424257888c820b260c252898881b7036c2b686ef101620344078fbf0eda1f943c6827f02bd036e1d980db07660b5c6cd805681b7260c4c4828113190266079903d0e96294c2b686ef10163efc07786c2812703cc0148093033a02dc03b82db1d950146079805106da02dc8ee809906da082c04e87350c260bda028c0f300a2073c032c13d0f39014607980510ca2069c1b680b707d21d2c2ae84ff04163f3401490490c6209640db82c303c204145d780db05660e4c12e833f00ca022c35b86bd0bb90416264856d058218dc807900d0d1e04141d983db0dde202c4098fbf0e4a0fcc1fb888d03a2130c77a880705fe188c02b41d187661e440ec41058c62132427f81d1020a04840eb82f512f507861b68fcd041613241f48233046a067c8398139111a07fc80682c1213a077e06e8a54836f157412c820b07d21aac15c8c91175e42748068393221a07fc47f86ea80a303cc1b680b7013206dc689839300a1076619c86e30aaa26120dbc0f30aba02dc1b6809904b213fc154909d036d075e5258b57141507463118a4a820b067c082805d060a0bfc7ac409980523ec431f80bf003202620e7c4c9064e14c431a405186da0fa41058735013a1bac19f80510921069e07981a703971d2c0a441b786da0fa4105809d0c260b0406a86e8834f3f3c014414992821f1453140f3800a28dc05b867901e5034600280d081e70524009801b000a0efc5e38a4514c20b5c0794149800a0db405b801300360a9417686a30e5e132c0a4818b800a28545ab8a60829300141f481a907a2094c2d9868506aa298453384b50aaa188c2b5847909a6)) (q (ReplayFast.packedGroup 6 0x2c09681090036019c0b084b50996307c74786370189009e084801b004e0b5c03382630132165407f829703160fdc3c28fbf034d04b61c082630016006c25a8444804f04240338263025a002c0858163004e057a062c08905ae03141a8804314f2476c0a441618036037c0ac9008825b042400d806704c6026405d81ad02bd03160b0812c80cf0ddc06281dd00ce03620eec0670213098c00940c58aea042460f864308da136c06286a10c221b420e8c68b0b9503ee1418f4c80cf15d43508707085e0744229861303ba1624139806701f50776350870703a2114c30984c883a31a8438381dd07360e441bb81d1063208ec0c34295839a188c4e94293a17206d2104c3e704110a3672585031f3102ae0558e2084ff350c0c48f4884d718742a1416f822a1c34309816f03220df41358c69073a333a0b7c16f0e8a1c3408a80e100f21b4c1bf852482df1c3436a837f06ce0dcc0b7826b84ce075c0b6416f829a05bc2ad83b4846b15c411a40218c720082081c4a100310376318826f037235d2041c0dd0382020c06ec0a104d6040c050826b16ae0372135c37101b60414925826a80f7180c03d8571206d06f60de8a9084c34284130893484db18e431e8960840f193410390de832f4124686819d0931061e0cf873f0111046e2ce827f030d046608c811b032e09b2142ce4f02fa3532141c7771a890a06307824c80cb019423b801884ff05ec0c08d0a84ef09dc7428ead0cca3af213bc2770cbe198473f42779d06198c7554033806616ec22c929084eb10d400c4243838e04fe050810a824f05d4093412d825a0d2c09f40fd88ea03f400c415d80f2035209dd073003102b6056838a81070574920813b00a20bec00d8105015a004c1c380850b02020a0aec0db012209d409d805105f6006c12180c102b909d606d80910bd2096a111c0db078616ac04282510592006c05a80d104ee1fcc384815b0eb20ffc0a241c1838202140d083e509ad070606d81c102b60b243e1815f0786154411185b10289070606d82c906b609d400d81e7038109de1e5827704a206848e8427781a2189416a83c3016a0f2c3f9875d10021b8c28c91d10e1206843ad814484eb006c1e582e706363edc32e867f0342036c12880b519ad09ae0d09093010908a626984790ad60aba02bc9e91f81006602b91dd0e1a0062036c06d0cd100665248019045227443a58056845324dc4468bf314a9006652d921513a2006416b83db111a09aa00cc3db111a015c1f7898107722ccc114880520321fec392801900860fd4044834f147909ce294913884df1bdc300893884db05e4044426b8452295200cd251003109860e4891a84b7028400d425981b600b4048c09100350956384814482730214065814481ff03fc09c83b7011903fe1d983bd01fd040e08181cd138d0566069808481bb05640e680dc815302a41d740b5816a041210ac125016237847398d6884272fcc0ac40fd81fa084c10a8d4282cf189c0b34243a48202da0dec25f037a173a094c1771c09049e093812913d907860f086b10caa19647d24239973a38c211ac7970b1908c67228f490302350a0b0c34f06a20582111c625065a1b8a10ec64d1f4107e62aa81f884330d7410e4215889e3522109c45b0ea5084610384011d69081e20081379ea605fc727411783d6045c09b8ae2840b14a476441ff861e297a0bcc4df02f107f674885f91c4105e613b8d2102f238820fcc623069907c631c863d154907867d48fa70cbe3e4a0efc52b1c51076e35690e481170dac04541d98ae6081a0ebc3cb07a5053e26a84dd029d07461bb86d2839f18941e183d705a60d3c90241cb8e1a150208ec11d0a85070606d8271020906d6068801a82bb02fc0ae81b483430b7c04282df05c22814386862505c20b7c16180df03420a6c0e086311ba507063a7892f0c720f0c8ed8a208343189431880c91b1a1e4c51040e58342348c6ba80e51b49061e0c38e3c837b1d8405889fc8373188c3128a0e836f0e9c0018318835b06bc2f4801b01423be408541a7817608540824005800a2aaa044c005011106960028d2c81430014050419b800a31f20c5c005178d058e00289ae82c30014559415f800a299a0adc005148905660028ada8293001455f413f800a26ea09cc005157504b600289bc8207001454440ff800a27d206ec00513f5023600289ee80e715c48d6407180d22ed2021cf4b05b601c4021812d07260b6c0f4820b06d6184c039824b013a04fa021c2db00e203fc2648f4b011a300c0218763085a04b41c9820b07d23b5435e828d0476001406e81030b1e261a046c0711e960b6c0968393011a19dc1099044811b01c47a582db01fe13240f49185051a413c04681de820b001453040439e9601c416d81f1051a082c75085c906d6010a07fc0711e960b6c096839304160fa407f8c03051a08e419f86b90c261af42e0888c81ff0b6c105848701fe07a47a5807105b604b48b981390292223207fc0711e960b6c09683d107920e4c1298ff503d2082c12f8295064a04140f88159088e12b48c2904f052608dc865848302b605d479383f106ae1dcc3b48d8301fe0b620adc005011243740c28e071c1a112c7044159827247340a4c393041605241b5824a8293025411b813f8416432c1f48059209504e63909282820b0b6c24540a39282) (ReplayFast.packedGroup 6 0x12048c5e30bda3c4a046c08d088604ea046d03708e5021605582af056603d4152408380de01ac90f401b84ea3912002c005003500b600691708027003c006803f0601002e180803f0626031a002c01302c602dc04881e7016e034438480b706fe0aac0028405072a0244005802d019e05648d8900d202e02d2016c083017602dc048802d028a1c740964005800a02da041c2ab016e03440b0870906fe15ec002c3e501be056432680051b7100b659380da801704fc00580130112042c0488082802702dc009802d0142021406c808d01761924593873b1f7a02f437880da81b31c240da40858026062c01680a1036a00bc085815b06620952016c1c70176002c0c581c70176002c0da8013005e056c12a87650662057c3e1810a802705d404280bb005a090c05080d901b60b5410a80b103ce06cc00940d982ea021401680bb0486008c06c86490e763ef4378813881b3021405d8023002606940754085804606d438780850382066c06c4085836a008c38781450de20b1c042418b82d60d8a08bc1171a2905ae0b581d7031506863268401039604548788d4c8317062c0b5816101120a6c0b682df06fa1934108418b84ce05aa0c0c64d0c6206e42008cec82c305ac38681ba82931934082c4010291040619b8e910302388206cc10b03ce02d205bc01b001602dc05d80d90426062c075c269020902de00d82a70036002c05080b702c6004c085835107f21e147df8f070209039e2e9843081af1b6c1d583ad07320d8408087808197137420740af851a274a039c1ad160d01861e28b3310021f943d187f90f523ef43118557034611e425486390ade07e480280eb01961acc8ff87bb0cce127405781bd0a02018406b873304c5019e03989330036019c386858f09461f640d78939204a472416183b107921e4486880c90c6205846c3406780e624cc128801b0e1a039c033829f24da1e440d081af01923b140d88d8c8343039c1f1801b248a0e4c432893d0e1a0a7c1d880670cfe451c2178939041215b465581a081cf09440d7814d056a006c38691c907921e443188e1480e7006c38681fb23ba039c50f893d00e6096c11f808884b72504198893080e7006c8d685310ab60dcc039881883f7057c0fd825186e60f1c073801b0e1a46dc20483e505c21e4431881af01921934136826f1b1508262d2895083f7082400d870d03f608fe30982c483f7477c00d406786fe006c8a3870d0daa1b3c11f819f033a05bc033913703f61e4431882508413022449883bd12721a04183876b0ffe4802073c9390b62039c49891a90ece24b2073c15f0fb2006a049d2510125002e00d829701ce002a0ecc2610111002e00d80b7001505069288036823f09d47c041178bf234da039c073023e0f1c0a081d903d6434c08b908904f6006a0ecc31f0e86061a0a0c073003605040f5870d2259051e1508eb8828301cc346831e80e7006c8b6904f0ab607640a3860502821934136808900e605b40e5c1371d6901ce00d807322d9051e0e5801a815302a4135411f823e006c14d8940823f006c9288089003638bc0a3829b078e057c133870d23920dcc0178933081212ac1f2826c81cf006c0738051023e020a073c25b0036041416590a9038208247dc814507ca039c86242cb803642a40d081b501ce0952089cf170d7e044a0b5c2e103cd052e3b889e902d501b600f800f09aa053c0a583cf00d90b263118938851f3d946a281d51ee9088e2c3828e802f165c1118017208d06b665881ad198509c603c90c90e7d02a6054854284a3352c7b581d51ef5093e806900f181a1bea111c59908f9059e0b389c681b3004c06c80bb003617a4593804301b5079e06d82230342094405d40b581b60b5408280b50c4e35fc925808507ca068406d82d50c4a0efc0828631214e12fc3fe827123b62cd4794824f03ce18dc30384cf06fa0bf404d824c8337034438486210c6205143788085059e066c53a42c787c20b3c53a862302090236121808c84a302c412882c90b7d0b1604e8ba307021b4c0ce80e10e8d0afe26c84f6857315c488742b38e223e2a157cdcd1b22140c6e142ab854e024416a80da80a3014401742a785ae004a083c707020d0a96254893884e709cc20742a19ca205f46a7429382ae034c50d41bb8aba01448d5802e82bf0a9452681bb14d21d9c508893b02be0a6c4ea80b1034615cc75f8a4105420df4386840d0b62068451983dd05ca189424241bb82be0a94526870d05260a94526837d02be1c34251840d0586068417083e10c7628441e1862503750a9652e82a5127609045d383d707b22844520804314450a961f7893b02be07340e989d5025626aa150c3c50786271a14fc3c906c90a7649a89cf0b3e292a06ec0c901b90a6635f858c851b24e40e68a4a850b011421582838ab63cba07cc571040a03e40ed416582ca3d82131c447086d0066256801884b3115c00c423b88aa006211ac45100310776227801883ab113400c41bd889600620dbc449003106b622d8018834f0a347bc41618ec206f208bc115022d05261428eb480b30fa402c412d84b20a5a049c3ef012504261c0873481ff0e640db40c58aba44340208fda813345a46ac806480cf17348b340278a2e4372011c02703aa008c38380670d42287c8d59133046a1ab403c902b09721b2a013c263004e))) (q (q (ReplayFast.packedGroup 6 0x163411186db07561b6436b83a7013a11942358227011219a416084f3201a191c35b808b040605a4019403b800a14d4296858d075a14fc29d82230056000c1d392510636035c04486b702d202d458e8465006700bc63680ab02fe2eda00ec0050a6a14b42c683ad0a7e14ec11186d90db600ac30783fb00060e9c1408245013a11ac04a803317660104334831b0d1600ec00e40418db614b429d84f3024600ee1078d1b188900ce002853f075a14ec29a852d0b1a022403f802b07f6070c023822300060eac1d086d7051602fc189905102a6430c1cf8031963a0682015c031070200140188535075a14fc29d852d0b1a088c01986d90db6183c001852d0a760274084819d007613cc368842506a600aa01dc7470c06048a019c005006214d41d6853f0a7614b42c6822300061b6c36c83a1074e183c020819d033e045402b845d00f20384368803303a2007401d8439067e05ca019c6d90db6183c00183ab02a21e2c02382911922016c49c879100922c3c66e8c8916e6178c02a803280b706e40724057833e067408a80b70e8e013c18d81508083001429a83ad0a7e14ec296858d04460274018c0050a6a0eb429f853b0a5a16341118003074e015c018846500b603fc18d804100fa0334287802f0e1a1adc046407d80060e9c346831a80b70ddc02b40319612001429f83ad0a7614d4296858d0112015c5f080a517260bcc11185e502fa06240188bb718da0c4466885c50d9233140f6904d0fae171c0c98c1c80af0eb429d85350a5a022400183ab00fa016c0528b9300ae0534895829117c2071c0b38cc8814b2f840c18b0880b7001403e853f075a14ec29a852d0b1a0224111800307561b6423580a518f2016c05e878b01820a245f080050a6a14b42c681d3038e032c33a870d13d9032e00285350a5a163420181271725030636b905107560e844f4803f210a0bf42008ccc817b001429a83ad0a7e14ec296858d04461194044800307561b5c148828b13d208f416d8207185a0ae40a5405b8c62332402d8167038e04945bd40a58a6a14b400183ab075a14ec02b814d22560a4413781b9167d01f6002853b0a6a14b42c6808900fa029439f86c5172613dc15a40a580060eac1d685350a5a14ec02b814d22560a44048c791199101f600285350a5a1634386853f075a14ec111846508d601f45c9814d18d213cc08a80cb0d6e00bc046c1d9015501f60908c79056901d62d980a0807300142b8903f01d500a60028fb10072083c105802900ea01f404886b50b5216bc1e8808d04421762048c00507a215740d486d70ae60474097408d800a0504044820d0b66082c0b6820f07a2157405a821f045a1aec635808d009604d415f407d800a00e41058141005205b41e880a101120294635821f044202d2014c0750072083416d869d07a2094c0118029012201f405e8ffd1f76185a05ec0050d3a00e41068075004600a4048807d041605041e8855d014a31ac10f8d41000a050405a808881230b6c1dd8719000a000c2b8855d0532093203ec0050ae205041e8855d0352150c0d5814f0b660712014c0050ae2083c10682db0d3a0f44129855d035208843528c6b0052137482280a522120e7a03ac075014200142b88039041a082c0a083d10aba16cc26e8d410a2101d6002807d0072082c0a0816d041a0b6c1e882530182022408d809100ea184c05e40c180fa00e410683d1045e088436886a518d6174405f862b0b52002c3c540bda1b602f2048c77f03d630ca03ec039041a0f44115821f045a1a946358313009601d63f880b680a747dc002403980fa03640298039016a00141e8855d0386030403881410ae2163401c805301b205c4021807480fb001406c80710ae2014c01c804302820f442ae81c307f6163406081fd00eb40fc86187030d7a0342038c005008605040b680530072022403880050282022402186f1005e0e340ab85231456074c1a88e9080e3040468a4053800a0f442ae83fb000a1574029814100860b6c01c83d10386163c8728089017e1b2407e8065048e1fd4143807501dd014e00281410de2010c16d803907a21574264861303e6091c04480ed0006070c05f828700a645b43fa84ed08ba01c4379913d005e024404280ab0d7e3aea038c005028215740d4807d057605b43ba80f480a7001401c814100860b6c309824707a215740e18287000602240d4805300e20aec3ba80ef01eb15c42a140ef805e05b4077809080e301c484e4091871a38e472586611c99014e00281410c26091c1e8855d03860a1c04485310232085c2c685b3005e05b435f805300e2051c04880ef071a03d471c8e4b0066198472140f59a32343c3308d1681d7053c28840df83a6148a06cc0050282022201cc2db007102160e98a3b14a60cc451640698e96001201cc00507a2094c2ae81c31bee0adc1f6800501be0f442ae81c31bee0aec06a905118d608dc00283d10aba070c06080bf02820fec06f804301b201a404f80390c26093a034c069012a00bc38984c90109035603780d481bf001402180d9028215742b880db0082053c287869721c9036e00283d123ed0366002814107a215743aa8c2c81a30b6c12540bd8a2608c4017872903aa0592040c02f02da069c40a85bd021e1f5c826808102c902ee0d38665056502de239813a816b040408b40a19f62) (ReplayFast.packedGroup 6 0x3844118d0c8017002c03781211d510036040853102161cfc235800c80df002c00d4045810216b200dc0411d75002e044808103b2006c022804100de020c0b6800b06d6184c3a286d48017149c376800f0372002c70a408380de0114020808900e3394c0be8d5080df02240ec8045008201bc040802f00fa020c0508df71ca605fc06f8dcf1eaa3e041158361093601c410e4083837218c47cf406f8102149c28b88d121e2007e00f80c6808b02040178055008a1afc09082b306d605b2022c089008a06140c4817f024202047058d4511a2391a022c1211e99006e0038081005e006c13a8f488037001c0448081005e05fc022800d00350116040802f04ea09fa00cc02f013a0e340ff8701048100261c08089001204841be836b005e3aa406f8e468013048404080f11f19001e2648055011a001c26480fd070200240178093008a027c035823d06921afc05d81128013023400384c901fa0e040498045013e01ac041811c800f1324046800722d20234040838106ee0dac26480ed023208f4095823700de03bc5ce912501ee01540448b9d013e002400c823904ee025c3ed81c7138d0466264808d000d03b626480ec811b1b2404640958136025400a40318062046207cc08d08ca0152062ce53018a05ec0bf8dee818b04a474b403f809e0222008c011007e0312042c63703b2021407c8639022325040e389da81f318e44d840b182ae0e3450480b1139902762918a4e806b18c406481b904de3592016c09d0222128c07c8175006a00b2088c09d09923c9a07cc1211e4e11bc26440f181de0e8a012c09d01e200948b440f1899204440ba80f10d7a00d404940f181f203c40174111813a00948b4811f005d013e045804f0221049e264808a82230dfc0ce819f0116040426440038732000a07bc03b1cd5001e032800701f9023e0478f0881a7034c5104035806a0064754403580aa03bc0198089006a044437f8019027a045c7c340f180320aca06fc0df0719031e37680c7012102e649586931245026615890ca811b132402a403189aa426a016cf2d04763c8200bc02d002e00c2039c1851c1d00c67d4865b1e7900b67d28017802e194c3308f3e802f3e9c32b8f36801f1bb4318400d8a2e41d2004c4c9001a19dc220800d01de1bfc04986bd00620022006c677001a061c8ce84c900ca026435e843d21f603da006c6c9099203f4032808d01e100260178019024d001e003802d0e99001e0048279000e1354040807f00e6150c00b842d22ce00340074009801210a401a842b0b2e02e407e412b810201fc3af412784ea3dd204cc28f024e34f40db8d42811b023413c8098824f0a3c11a82591ec1049616b82cd125d02be033891a804b0094027c09d0991009604e8019004a013c04580af1d51045e16482950539021e01986d2809f013c3118f86801f01fc08b8073001e021a090c4a9096a24e2073c3db0641013e073808d009e048403281910cee065407780810a1e019429984408243015435e80f701de0204286807901de020402a86bd1de21432073c05501ce1adc19e8677010203bc286809d0881039e0738381063e07bc31840e7867a020402a80ef01ce1af4712850c81cf02345b3833d0702066407381210da244dc0494121867a0e040cc808d01ce11c428586d118022bba027c04f20ad024e0498f651ec207747b4409381263dd40de8f84812706dc11d8f78800b024c002411d84e6001208cc40f0009045e141800482230a14002410b82220012084c2b90009041e083800480f701ec002410182de0012062c0c5000903e607c8004804b009400240ffa04a001207bc1db000903d63ec800481e7075c00240ef840a0012076c1df000903ae079800481cb04ac00240e3861a001206cd1330009035e217800481a3179c00240cb8df20012060c47f000902fe7178004817b494400240a58f5e0012048d10d000902368738004811742e40024085891e0012040c571000901fe2ad800480fb15cc00240578e0e001202ac58f000901362c680048097162c00240498b0e0012020c585000900ee2ae800480671c340024031809a0012015cb27142d0076911800480173acc0c18d4a800714b400e802b07f6070c023800b175e0aa485380030dae0602001c005074214fc1d6853b0a6a14b42c682230c62000c36d83ab0db21b5c0188403044a042416086bf06ee0dac04480e3007205a401780ab010a0242018c2b701ee0af200ec00b005600741bb8028803b0014296802b07f6070c29f83ad0a7614d42c682230282002c00285350a5a163435f8089008e0ddc1b5801d047a00c4861903f0e0605b2018c6d70291007636b836b06ee1afc36c86db0c1e193412f804700060eac1d685350a5a14ec14586772256012c86185b5074640dc6628ccd0bc20202005c02b07421b5c005857b05c20b7c0b586310c9a09b43c88cec8017001436c86db0a6a14b42c6853f075a14ec111802b0c1e0fec0e1804700060074019814105b602fc044803b012a002c0188153218500c6002807f0a5a14d41d6853f0a76163411186d70062022201dc249016a045403b85b28067001400e85350a5a16341d6853f0a76088c36c86db0056183c1fd81c300062ecc5d7863105c60aa4853803b00661fa4020812b012101060448169016900ce00283a10a6a0eb429f853b0a5a)) (q (ReplayFast.packedGroup 6 0x117402680170242000c00a86c5004a008486485ad012100860028001002e06a401d80c10a1204c40104025800a005c1b590ee802b0004002863100f2038401d804b0992118c00b8089003a06a409080030e7e1b4408a90c9087214242a180a700560054011c04700b500560028017002a1ce412e81230041002e00286390ade11e40058256801b036402b823f0991001e00284b5001a008c003801c804700144ed859f14c50036004829d0a8a0012003cebb00923aa2002c009126a00340448007017a00dc002892c800f246c49c8b610ff23ef4343893916c21ffc3b58031000e24c41a582e5065203d40af4007927200340448379000e03d40aa815f004609944974023804624f40d18939020e1a44114400d92722d844028725001a06bc0e481e303ea009406e400d9236009c1dc893916c22014392815f00fe0fbc00e87c3126200341a881e507e624b40148124804f24e401384e70e8220145b040279272153c01983b916c21fe44028fbd0e4a009c49183d7069e19cc0e783f31242271c166891f015a030a013c0d7004d00ce0348941031a24e2018c0d7126500b63be8028804b0094497402b8c32191a013ca87125500960218932804300ec7f5401b8a7601b2007c03b001d004e1b580588023004c008400380062f7200bc04f01c9003649a83db1281002e31c84bf0c4616dc0748a750706366a004c37d000200cc05280331c5a0004004800b0066038c02780250e9202bc0698021001a18c4151400d801a021c004804f0016049c191864d043600cc07086e9185a006c36a82e10f4e2d9c00b402180020024012803301c602bc069800d010e013c191864d016600847d040258002003404380090066002c071804f06461d244ff864d1b9609b401081f10166356a004c03f0012006e0008033001a021c36a8127007e002c071804f029a126410083170b8642ec086824905c2026c6678ff70002040401980e3009e006c01780251ab602c47294025800200cc07180af052600d200dc0f90061003630981268017002c000803301c6418c064400b8066418c000803301c618c413781b91b0d002601980c480030004005803300123e82005c00b0002013c03e840107ca0214006802500010036000800b009e01f400684010b560212006c081000200fc006804f02da002c004837d026d0036000800b011600cc0048081007e013c1b380f30a82021409b802700e6003415a8e028013032c000800905be03fa004c08100fa1c4c00080cb006646cc0158009201a006c0338791202e02e47ce402b8002032c1f2807d201e14dc29a80bf079600cc07991930816462c15640098002032c1f28009004b05ac3f5400981960004027808100fa0094004803300561c4c8e4854106ce03fc1c98027013100ae0008033010200fc00581c70036013c015816d139a055c729402b800200cc0278081239215041b38027031d00960408001007e002c0bb807d0222071c00d804f004a05b43898143139900960008033007e002c0c283671ea90026000800b010200fc03e81c70196002402091b3138e00ac38986a7208a0092015c0090016000401f81c7019601048d989c700fa044400d8e190d2627341b384ef004b189470a401b810200ba005c0010036022a004c08b0003000403e808100a200244ed89cf12360b5c1dc8c0f096a0a548fa400980fa00244a0806112710026040800100a20a7416b81cd076e3ecc03e800100120db41db81cd05ae0204017800b0f0a1eac2ea8a29041600ac0f48f4b05b6033c31b802d1d96040a005c3b7039a01f439e849314c500261db81cd05ae01f4380851504d21e0c7de8a8714c5001e012819c80030204293853100160004022803d000e002403c84d102ba432481b81f709ee165c2d0845d0d8a18ac0f040098016000401e80550112002402080711d75015604085270a62018c27986c501f100f60228001001601ec04480810a4e14c402a916900c611942ff84f511a20d0c040802f00fa00f202ac0450002002c044808104e2015436a8041024203ea02ac11b09e201940208aa0808b000400580890102149c29885f51c4a356422f903709e601e436380b48003002c022800100aa0114000805d00160224040805f0e7e065c24c90372072182c368405f86ee011202ec00b01120204075813309a201541bb80b480ab02048b48e2500c611942ff855280030114005807b01120204017807d000203ac099831109a202d48b48e2500c611942ff8343007b048472380df00310006022800b00f6022404081d90002145c0b6807909a203846869117019a017c81b873f07221684305846513e208641198b8f04ed00060008179062207f2000c2f300f602048b48e2500c611942ff8b6900aa3ae42ef86c51d62437c7488317199e1c5402e85bd021e1f5c3ea904d0c9e07b4000803d011d01160058089010201bc02281d9029a020c0bc90df22d211943628054810701bc005808100f2020a022c0890a4e023437681bf012601140bc4093811a014c1ca83910a4e06fc376806f001601ec04091691c4a03542328df700aa0b04171847a811b01bc00580810b6a020e81b85a30b2e1a3a037c00b010201bc2da90c9206e40e4824860b0da21b2c020800880df002c044808100de05e48b48e2500c611942ff80090da101be005808102da) (ReplayFast.packedGroup 4 0xa000400380170012000c00680a2800700140048007002e1b9c0014007800a002404481d903a600ec00e80108007001408b80a301ce0042000c0050002001c01d801700961324044800f001611940fe8001000a005c044800f0076012c264846502f2000c026801d00121afc009843b0746137403a863106ee00e4648802280270064710400b8002001c007803b009a002c35f921f015600ba005c005000e000c00b808900760074004801100160d3c748400b948e002c51f401194a6002c5254003800200140078017011200ec026801d0242000c01080250c9a00443cd802f01561afc10840118002001401d801d0242000c02584c9002e02240078021004a19342328104801f0004002803b0096132400b8009002a11940358011001e04544688075012a04240dc86310036007a007c005002a004400b800901b6014c048800f072616b400981b9003f0b8c39b8e84802300140358017002200ec616903f003d005600a80218c6206e475940158002001400a80170076012c26481a907a2028406d811500ea01dc0108613049209f47654025835200b2010c001022a013409080030d921afc05b802101a20ddc8324021800205b488b8335066616d427680a8802b01e400a80db022a01d200ac005000201e401d804b0992))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28355 : (runProg 6 (evenMask 217) (s28355,get4 s28355 0) p28355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h62 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z5182,Z936,Z936⟩,⟨Z1647,Z6378,Z1647,Z1647⟩,⟨(R u113 Z2616 113),Z7243,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z146,(R (R Z4200 u15 15) u79 79),Z146,Z146⟩,⟨Z1135,Z5437,Z1135,Z1135⟩,⟨Z1936,(R (R Z6544 u44 44) u108 108),Z1936,Z1936⟩,⟨(R u62 Z2965 62),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z368,(R Z4618 u102 102),Z368,Z368⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨Z2203,Z6726,Z2203,Z2203⟩,⟨Z3260,Z7567,Z3260,Z3260⟩⟩,⟨⟨Z573,(R (R Z4859 u72 72) u102 102),Z573,Z573⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6184,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6987,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3613,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z5226 u15 15) u79 79) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1735,Z6428,Z1735,Z1735⟩,⟨Z2734,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4252 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z5546,Z1165,Z1165⟩,⟨(R u39 Z2002 39),Z6580,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3031 124),(R Z7455 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z459,(R Z4755 u72 72),Z459,Z459⟩,⟨Z1358,Z6046,Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3335,(R (R Z7645 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z618,(R (R Z4924 u15 15) u79 79),Z618,Z618⟩,⟨(R u93 Z1492 93),Z6228,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R (R Z5251 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1814 u103 103),Z6464,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u39 Z2807 39),(R (R Z7355 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z290,(R Z4386 u102 102),Z290,Z290⟩,⟨Z1200,Z5653,Z1200,Z1200⟩,⟨(R u56 Z2047 56),Z6620,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3087 124),(R Z7479 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z501,(R (R (R Z4783 u15 15) u72 72) u79 79),Z501,Z501⟩,⟨Z1409,Z6086,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6848,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,(R Z7687 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u80 80),Z5007,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z6284,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R Z7136 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,(R (R (R Z5280 u15 15) u79 79) u102 102),Z1101,Z1101⟩,⟨Z1848,Z6494,Z1848,Z1848⟩,⟨(R u56 Z2853 56),(R Z7406 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4494,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1238 84),Z5782,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7515 u44 44) u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4825 u72 72),Z547,Z547⟩,⟨(R u124 Z1443 124),Z6130,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6903,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3536,(R (R Z7734 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5093 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),(R Z7190 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z960 u20 20),(R (R Z5210 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1655 u80 80),(R Z6397 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7257,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4210 u15 15) u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1142,Z5459,Z1142,Z1142⟩,⟨Z1945,Z6552,Z1945,Z1945⟩,⟨(R u124 Z2986 124),(R Z7431 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z372,Z4670,Z372,Z372⟩,⟨Z1332,(R (R Z6004 u44 44) u108 108),Z1332,Z1332⟩,⟨Z2230,Z6753,Z2230,Z2230⟩,⟨(R u124 Z3297 124),(R (R Z7590 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z582,(R (R Z4875 u72 72) u102 102),Z582,Z582⟩,⟨(R u29 Z1473 29),Z6192,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2482 u108 108),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3618,(R (R Z7800 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3992 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),(R (R Z5234 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1759 u102 102),Z6436,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2754 62),Z7310,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4322,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1173,Z5576,Z1173,Z1173⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6592,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z3035 124),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z475,(R Z4761 u72 72),Z475,Z475⟩,⟨Z1369,Z6058,Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6809,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4928 u15 15) u79 79) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z6248,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),(R Z7079 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,(R Z7845 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),(R (R Z5258 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1819,Z6472,Z1819,Z1819⟩,⟨(R Z2835 u120 120),(R Z7376 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4418,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u56 Z1205 56),Z5671,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R Z6636 u44 44) u108 108),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3096 124),Z7492,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z506,(R Z4803 u72 72),Z506,Z506⟩,⟨Z1413,Z6094,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,(R (R Z7698 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z789,(R (R Z5059 u15 15) u79 79),Z789,Z789⟩,⟨(R u93 Z1528 93),(R Z6300 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z7151 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R Z5297 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1856,Z6502,Z1856,Z1856⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7412 u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z356,Z4526,Z356,Z356⟩,⟨(R u93 Z1286 93),Z5902,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z6668,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7522,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4831 u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1447 84),(R (R Z6142 u44 44) u108 108),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2385 45),(R Z6934 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3547,(R (R Z7748 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z905 u20 20),Z5110,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),(R Z6338 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),(R Z7197 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),(R (R Z5215 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6412,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z4218 u15 15) u79 79) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1146,(R Z5480 u102 102),Z1146,Z1146⟩,⟨(R u39 Z1983 39),Z6562,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2999,(R (R (R Z7437 u44 44) u80 80) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z406,(R Z4737 u72 72),Z406,Z406⟩,⟨Z1349,Z6014,Z1349,Z1349⟩,⟨(R Z2238 u108 108),Z6768,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3317,(R Z7611 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z593,(R (R Z4904 u15 15) u79 79),Z593,Z593⟩,⟨(R u93 Z1484 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7061 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3633,(R Z7811 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4002 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),(R (R (R Z5238 u15 15) u79 79) u102 102),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1763 u102 102),(R Z6445 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7318,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z261,Z4342,Z261,Z261⟩,⟨Z1181,(R Z5589 u102 102),Z1181,Z1181⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6602 u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3043,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z489,(R (R (R Z4771 u15 15) u72 72) u79 79),Z489,Z489⟩,⟨Z1383,Z6066,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6824,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R (R Z7669 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z682,(R (R Z4936 u15 15) u79 79),Z682,Z682⟩,⟨Z1500,Z6260,Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z5263 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6478,Z1825,Z1825⟩,⟨(R Z2839 u103 103),(R (R Z7381 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z306,Z4432,Z306,Z306⟩,⟨Z1215,Z5701,Z1215,Z1215⟩,⟨Z2083,(R (R Z6644 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7500 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z510,(R Z4812 u72 72),Z510,Z510⟩,⟨Z1425,Z6106,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3500,(R Z7711 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z793,(R (R Z5063 u15 15) u79 79),Z793,Z793⟩,⟨(R u93 Z1534 93),(R Z6308 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R Z7162 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1118,Z5420,Z1118,Z1118⟩,⟨(R Z1865 u108 108),Z6518,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z360,Z4564,Z360,Z360⟩,⟨Z1304,Z5958,Z1304,Z1304⟩,⟨Z2182,Z6692,Z2182,Z2182⟩,⟨(R Z3237 u61 61),Z7533,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4840 u72 72) u102 102),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1451,Z6150,Z1451,Z1451⟩,⟨(R u109 Z2409 109),(R Z6938 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3582,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3582,Z3582⟩⟩,⟨⟨(R u84 Z921 84),Z5133,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1623,Z6350,Z1623,Z1623⟩,⟨(R u113 Z2602 113),Z7202,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3975 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5222 u15 15) u79 79),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7292 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z182,(R (R Z4232 u15 15) u79 79),Z182,Z182⟩,⟨Z1154,Z5522,Z1154,Z1154⟩,⟨(R u39 Z1994 39),Z6572,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 Z3026 124),(R Z7445 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4750 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z6030,Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z6774,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,Z7638,Z3325,Z3325⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4916,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z6218,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R Z7070 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3644,(R (R Z7821 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4016 u72 72) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),(R (R Z5246 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1799,Z6456,Z1799,Z1799⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7336 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z268,Z4374,Z268,Z268⟩,⟨Z1196,Z5602,Z1196,Z1196⟩,⟨(R u56 Z2042 56),Z6614,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3080 124),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z496,(R (R (R (R Z4775 u15 15) u72 72) u79 79) u102 102),Z496,Z496⟩,⟨Z1394,Z6078,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z6838 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7678,Z3434,Z3434⟩⟩,⟨⟨Z696,Z4980,Z696,Z696⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6270,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2524 49),Z7114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6486,Z1834,Z1834⟩,⟨(R u56 Z2846 56),(R Z7400 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4466,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1222 u20 20),(R Z5719 u102 102),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2116 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7507,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,(R (R Z4817 u72 72) u102 102),Z536,Z536⟩,⟨(R (R Z1439 u20 20) u60 60),Z6120,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6889,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3527,Z7724,Z3527,Z3527⟩⟩,⟨⟨Z797,(R (R Z5068 u15 15) u79 79),Z797,Z797⟩,⟨(R u29 Z1555 29),(R Z6316 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z7177,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1124,Z5432,Z1124,Z1124⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6534,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2933 113),(R Z7423 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z364,(R Z4596 u102 102),Z364,Z364⟩,⟨Z1315,Z5980,Z1315,Z1315⟩,⟨(R Z2186 u108 108),Z6704,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3254,(R (R Z7550 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z567,(R (R Z4850 u72 72) u102 102),Z567,Z567⟩,⟨(R u124 Z1455 124),Z6164,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6945 u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3591,(R (R Z7776 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z926,(R Z5159 u102 102),Z926,Z926⟩,⟨(R Z1631 u64 64),Z6366,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2612 113),Z7210,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z957 u20 20),Z5186,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1650,Z6382,Z1650,Z1650⟩,⟨(R u113 Z2617 113),Z7244,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z148,(R (R Z4202 u15 15) u79 79),Z148,Z148⟩,⟨Z1137,Z5442,Z1137,Z1137⟩,⟨Z1937,Z6546,Z1937,Z1937⟩,⟨(R Z2970 u60 60),(R Z7428 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z369,(R Z4620 u102 102),Z369,Z369⟩,⟨Z1323,Z5992,Z1323,Z1323⟩,⟨Z2209,(R Z6733 u80 80),Z2209,Z2209⟩,⟨Z3261,Z7576,Z3261,Z3261⟩⟩,⟨⟨Z576,(R Z4867 u72 72),Z576,Z576⟩,⟨(R u29 Z1468 29),Z6185,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7009 u44 44) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3614,(R Z7790 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),(R (R Z5228 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1736,Z6430,Z1736,Z1736⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7306 u64 64) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R Z5554 u102 102),Z1167,Z1167⟩,⟨Z2030,Z6582,Z2030,Z2030⟩,⟨(R u124 Z3032 124),(R Z7456 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z460,(R Z4756 u72 72),Z460,Z460⟩,⟨Z1359,Z6050,Z1359,Z1359⟩,⟨(R u45 Z2310 45),(R Z6788 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3337,(R Z7651 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4925 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z6242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z7076 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4054 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1036 84),(R (R Z5252 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1815,(R (R Z6466 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2828,Z7357,Z2828,Z2828⟩⟩,⟨⟨(R Z294 u72 72),(R Z4388 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1201,(R Z5654 u102 102),Z1201,Z1201⟩,⟨(R u56 Z2049 56),(R (R Z6630 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3089 124),(R Z7480 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z502,(R Z4799 u72 72),Z502,Z502⟩,⟨Z1410,Z6088,Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,Z7689,Z3488,Z3488⟩⟩,⟨⟨(R Z721 u80 80),(R Z5024 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6288,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,(R (R (R Z5284 u15 15) u79 79) u102 102),Z1102,Z1102⟩,⟨Z1850,Z6496,Z1850,Z1850⟩,⟨(R u56 Z2856 56),(R Z7408 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4514,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5797 u102 102),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2144,Z6662,Z2144,Z2144⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7517,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,(R Z4826 u72 72),Z548,Z548⟩,⟨(R u84 Z1444 84),Z6132,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2382,Z6912,Z2382,Z2382⟩,⟨Z3538,(R Z7740 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5096,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R Z6329 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z7191 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z967 84),(R (R Z5211 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1656 u80 80),(R Z6398 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u124 Z2662 124),(R (R Z7265 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4212 u15 15) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1143,Z5468,Z1143,Z1143⟩,⟨Z1947,Z6554,Z1947,Z1947⟩,⟨(R u124 Z2987 124),(R Z7432 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z373,(R Z4733 u72 72),Z373,Z373⟩,⟨Z1341,Z6008,Z1341,Z1341⟩,⟨Z2235,(R (R Z6757 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3300,(R Z7596 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z587 u44 44),(R Z4884 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1474 29),Z6194,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7027,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3619,(R (R Z7801 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3994 u72 72),Z35,Z35⟩,⟨(R u84 Z1023 84),(R (R Z5235 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1760 u102 102),Z6440,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7311,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z244,Z4326,Z244,Z244⟩,⟨Z1175,Z5580,Z1175,Z1175⟩,⟨(R u39 Z2034 39),Z6594,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3037,(R Z7462 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z478,(R Z4767 u72 72),Z478,Z478⟩,⟨Z1370,Z6060,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R Z6817 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R Z7666 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4930 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z6254,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),(R Z7080 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1040 84),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1821,Z6473,Z1821,Z1821⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7377 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4422,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1209,(R Z5673 u102 102),Z1209,Z1209⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R Z6638 u44 44) u108 108),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7494 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z507,(R (R Z4804 u72 72) u102 102),Z507,Z507⟩,⟨Z1414,Z6096,Z1414,Z1414⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6864 u44 44) u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3495,(R Z7704 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z790,(R (R Z5060 u15 15) u79 79),Z790,Z790⟩,⟨(R u93 Z1529 93),(R Z6301 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z5298 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1857,(R (R Z6506 u44 44) u108 108),Z1857,Z1857⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7413 u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z357,Z4534,Z357,Z357⟩,⟨(R u93 Z1287 93),Z5938,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z6674,Z2170,Z2170⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7524 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4833 u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6144 u44 44) u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6935 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3566,(R (R Z7749 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z906 u20 20),Z5114,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R Z6340 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2589 49),(R Z7199 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z971 84),(R (R Z5216 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7284,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z176,(R (R (R Z4220 u15 15) u79 79) u102 102),Z176,Z176⟩,⟨Z1147,Z5489,Z1147,Z1147⟩,⟨(R u39 Z1984 39),Z6564,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3018,(R Z7439 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R Z4738 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z6016,Z1350,Z1350⟩,⟨(R Z2239 u108 108),Z6770,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R (R Z7612 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z594,Z4906,Z594,Z594⟩,⟨(R u93 Z1485 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R Z7067 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3635,(R Z7814 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),(R (R Z5240 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,(R Z6446 u64 64),Z1765,Z1765⟩,⟨(R (R Z2785 u102 102) u126 126),Z7320,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z262,Z4350,Z262,Z262⟩,⟨Z1184,Z5593,Z1184,Z1184⟩,⟨(R u39 Z2039 39),(R (R Z6604 u44 44) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3044,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z491,(R (R (R Z4772 u15 15) u72 72) u79 79),Z491,Z491⟩,⟨Z1389,Z6070,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z6825,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,(R (R Z7671 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z692,Z4955,Z692,Z692⟩,⟨(R u29 Z1501 29),Z6262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z7089,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,⟨(R u93 Z1070 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z6480,Z1828,Z1828⟩,⟨(R u56 Z2841 56),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u39 Z310 39),Z4442,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u56 Z1216 56),(R Z5708 u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2084 45),(R (R Z6646 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7501,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z511,(R Z4814 u72 72),Z511,Z511⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z6110 u80 80),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2336 45),(R Z6882 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3503,(R (R Z7714 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z794,(R (R (R Z5064 u15 15) u79 79) u102 102),Z794,Z794⟩,⟨(R Z1552 u126 126),(R Z6310 u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2554 113),(R Z7166 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1119,Z5425,Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z6520,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2902 49),(R Z7417 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z361,Z4568,Z361,Z361⟩,⟨Z1307,Z5968,Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z6694,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3242,Z7534,Z3242,Z3242⟩⟩,⟨⟨(R Z564 u79 79),(R Z4842 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1452 124),Z6152,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2411 109),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3583,(R Z7767 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R u84 Z922 84),Z5141,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1628 u64 64),Z6354,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2603 113),Z7206,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R Z5223 u15 15) u79 79),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6422 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7294 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4234 u15 15) u79 79),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1155,Z5527,Z1155,Z1155⟩,⟨(R u39 Z1996 39),(R (R Z6574 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3028 124),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z6034,Z1355,Z1355⟩,⟨(R u45 Z2299 45),(R Z6781 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7640,Z3328,Z3328⟩⟩,⟨⟨(R Z615 u108 108),Z4920,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1489 93),Z6220,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R Z7072 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3645,(R (R Z7823 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),(R (R Z5247 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1800,Z6458,Z1800,Z1800⟩,⟨(R u56 Z2796 56),Z7341,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z270,Z4378,Z270,Z270⟩,⟨Z1197,Z5603,Z1197,Z1197⟩,⟨(R u56 Z2044 56),Z6616,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3082 124),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z497,(R (R (R Z4777 u15 15) u72 72) u79 79),Z497,Z497⟩,⟨Z1406,Z6080,Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z7679,Z3451,Z3451⟩⟩,⟨⟨Z714,Z4986,Z714,Z714⟩,⟨(R u29 Z1505 29),Z6272,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z7117 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R Z5276 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6488,Z1837,Z1837⟩,⟨(R u56 Z2847 56),(R Z7402 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4470,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1228 84),(R Z5720 u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),Z6654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7511 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R Z4819 u72 72),Z541,Z541⟩,⟨Z1440,Z6122,Z1440,Z1440⟩,⟨(R u109 Z2356 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3528,(R Z7726 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5072 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R Z6318 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4194 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5433,Z1132,Z1132⟩,⟨(R u109 Z1917 109),Z6536,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2939 113),(R Z7424 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z365,(R Z4600 u102 102),Z365,Z365⟩,⟨Z1316,Z5982,Z1316,Z1316⟩,⟨Z2187,(R Z6716 u80 80),Z2187,Z2187⟩,⟨Z3255,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z568,(R Z4852 u72 72),Z568,Z568⟩,⟨(R u84 Z1456 84),(R Z6176 u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2457 u44 44),(R (R Z6952 u44 44) u108 108),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3594,(R (R Z7777 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z927,(R Z5160 u102 102),Z927,Z927⟩,⟨(R Z1632 u64 64),Z6368,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2613 113),Z7227,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R (R Z5208 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1653 u80 80),Z6386,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2626,(R Z7247 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z159,(R (R Z4204 u15 15) u79 79),Z159,Z159⟩,⟨Z1138,(R Z5445 u102 102),Z1138,Z1138⟩,⟨Z1940,Z6548,Z1940,Z1940⟩,⟨(R u124 Z2975 124),(R Z7429 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z370,Z4654,Z370,Z370⟩,⟨Z1327,Z5994,Z1327,Z1327⟩,⟨(R Z2211 u44 44),(R (R Z6741 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3263,(R Z7577 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z577,(R (R Z4869 u72 72) u102 102),Z577,Z577⟩,⟨(R u29 Z1470 29),Z6186,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2469,Z7011,Z2469,Z2469⟩,⟨Z3615,(R (R Z7797 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),(R (R Z5229 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1752,Z6432,Z1752,Z1752⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7307,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4316,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1170,(R Z5558 u102 102),Z1170,Z1170⟩,⟨(R u39 Z2031 39),Z6586,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3033 124),(R Z7457 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z471,(R Z4757 u72 72),Z471,Z471⟩,⟨Z1360,Z6052,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6792 u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,(R (R Z7653 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4926 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),Z6244,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R Z7077 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R Z7836 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4056 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1037 84),(R (R Z5253 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1817 u103 103),(R (R Z6468 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2831,(R (R Z7363 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4402,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1203,Z5656,Z1203,Z1203⟩,⟨(R u56 Z2050 56),(R (R Z6632 u44 44) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3091 124),(R (R Z7482 u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z503,(R Z4800 u72 72),Z503,Z503⟩,⟨Z1411,Z6090,Z1411,Z1411⟩,⟨Z2329,(R (R Z6856 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3489,(R (R Z7690 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z722,Z5046,Z722,Z722⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6292 u64 64),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,(R (R Z5292 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1851,Z6498,Z1851,Z1851⟩,⟨(R u56 Z2859 56),(R (R Z7410 u64 64) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z354,(R Z4518 u102 102),Z354,Z354⟩,⟨(R u29 Z1255 29),Z5886,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z6664,Z2145,Z2145⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7520,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z554,(R Z4827 u72 72),Z554,Z554⟩,⟨Z1445,Z6134,Z1445,Z1445⟩,⟨(R u45 Z2383 45),Z6927,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,(R (R Z7741 u44 44) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5101,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6332 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z968 84),(R (R Z5212 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1657 u80 80),Z6402,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7266,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4214 u15 15) u79 79),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1144,(R Z5474 u102 102),Z1144,Z1144⟩,⟨Z1948,Z6556,Z1948,Z1948⟩,⟨(R u124 Z2988 124),(R (R Z7433 u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z378,(R (R (R Z4734 u15 15) u72 72) u79 79),Z378,Z378⟩,⟨Z1347,Z6010,Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z6766,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3309 124),(R (R Z7598 u44 44) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4888 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1475 29),Z6198,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7030 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3620,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3996 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),(R (R Z5236 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1761 u102 102),Z6442,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7313 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z247,(R Z4334 u102 102),Z247,Z247⟩,⟨Z1178,Z5587,Z1178,Z1178⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6596,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3038,(R Z7463 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z486,(R (R (R Z4769 u15 15) u72 72) u79 79),Z486,Z486⟩,⟨Z1375,Z6062,Z1375,Z1375⟩,⟨(R u109 Z2316 109),Z6821,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7667 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4931 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z6256,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1041 84),(R (R Z5261 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1822,Z6474,Z1822,Z1822⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7378 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4426,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u56 Z1210 56),(R Z5675 u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6640 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3100 124),Z7496,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z508,(R Z4806 u72 72),Z508,Z508⟩,⟨Z1416,(R Z6098 u64 64),Z1416,Z1416⟩,⟨(R u45 Z2333 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3496,(R (R Z7705 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z791,(R (R Z5061 u15 15) u79 79),Z791,Z791⟩,⟨(R u93 Z1531 93),(R Z6302 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1116,(R (R Z5302 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1860,(R (R Z6508 u44 44) u108 108),Z1860,Z1860⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7414 u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z358,Z4550,Z358,Z358⟩,⟨(R u93 Z1292 93),Z5942,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,Z6676,Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7530 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4837 u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1449 124),Z6146,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2394 45),(R Z6936 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3575,(R (R Z7751 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z907 u20 20),Z5116,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R Z7200 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3973 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z972 84),(R (R Z5217 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7286 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4226 u15 15) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1148,Z5494,Z1148,Z1148⟩,⟨(R u39 Z1987 39),(R Z6568 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z3021 u60 60),(R Z7441 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4740 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z6020,Z1352,Z1352⟩,⟨(R Z2240 u108 108),(R (R Z6772 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z605,Z4907,Z605,Z605⟩,⟨(R u93 Z1486 93),Z6210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),(R Z7068 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3639,(R (R Z7818 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1028 84),(R (R Z5241 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u39 Z1770 39),Z6452,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7323,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z263,Z4366,Z263,Z263⟩,⟨Z1193,(R Z5599 u102 102),Z1193,Z1193⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6606,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z3051,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z492,(R (R (R Z4773 u15 15) u72 72) u79 79),Z492,Z492⟩,⟨Z1392,(R (R Z6074 u44 44) u108 108),Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R Z6828 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R (R (R Z7672 u44 44) u64 64) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z694,(R Z4957 u102 102),Z694,Z694⟩,⟨(R u29 Z1502 29),(R (R Z6266 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z7110,Z2522,Z2522⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4098,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5268 u15 15) u79 79) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z6481,Z1830,Z1830⟩,⟨(R u56 Z2843 56),(R Z7398 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u39 Z316 39),Z4450,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u56 Z1217 56),Z5716,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2110 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7503,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z512,(R Z4815 u72 72),Z512,Z512⟩,⟨(R (R Z1437 u20 20) u60 60),Z6114,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6886 u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3505,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z795,(R (R Z5066 u15 15) u79 79),Z795,Z795⟩,⟨Z1553,(R Z6312 u80 80),Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z7168,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1121,Z5426,Z1121,Z1121⟩,⟨(R Z1869 u108 108),Z6524,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7419 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z362,Z4588,Z362,Z362⟩,⟨Z1309,(R Z5970 u80 80),Z1309,Z1309⟩,⟨(R Z2184 u108 108),Z6696,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3245,(R (R Z7539 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z565,(R Z4844 u72 72),Z565,Z565⟩,⟨(R u84 Z1453 84),Z6154,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2420 109),(R Z6941 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3585,(R (R Z7769 u44 44) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u84 Z923 84),Z5143,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1629 u64 64),Z6360,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),(R (R Z5224 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,(R (R Z6424 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2726 113),(R Z7295 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4236 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1158,Z5531,Z1158,Z1158⟩,⟨(R u39 Z1998 39),(R (R Z6576 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3029 124),(R Z7448 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4753 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z6038,Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R Z6782 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,Z7641,Z3331,Z3331⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4922 u15 15) u79 79),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z6222,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R Z7073 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,(R (R Z7825 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1032 84),(R (R Z5248 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1812 u103 103),Z6460,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7346 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z272,Z4382,Z272,Z272⟩,⟨Z1198,Z5607,Z1198,Z1198⟩,⟨Z2045,Z6617,Z2045,Z2045⟩,⟨(R u124 Z3083 124),(R Z7474 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,(R (R (R Z4778 u15 15) u72 72) u79 79),Z498,Z498⟩,⟨Z1407,Z6082,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7681 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z718 u80 80),Z4997,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z6276,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z7124,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4122 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z5278 u15 15) u79 79) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,(R Z6489 u64 64),Z1845,Z1845⟩,⟨(R u56 Z2850 56),(R Z7403 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4476,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1229,(R Z5724 u102 102),Z1229,Z1229⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7512,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,(R Z4820 u72 72),Z542,Z542⟩,⟨(R u84 Z1441 84),Z6126,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2359 109),Z6896,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3531,(R Z7729 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5088,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z6320 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,(R Z7188 u80 80),Z2574,Z2574⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R (R Z4196 u15 15) u79 79),Z139,Z139⟩,⟨Z1133,(R Z5434 u102 102),Z1133,Z1133⟩,⟨(R (R Z1920 u102 102) u103 103),Z6538,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2942,(R Z7425 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z366,(R Z4602 u102 102),Z366,Z366⟩,⟨Z1319,Z5984,Z1319,Z1319⟩,⟨(R Z2188 u108 108),Z6719,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3258,Z7553,Z3258,Z3258⟩⟩,⟨⟨Z570,(R Z4854 u72 72),Z570,Z570⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6178,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6974,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3595,(R (R Z7779 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z929,(R Z5164 u102 102),Z929,Z929⟩,⟨Z1641,(R (R Z6374 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u113 Z2614 113),Z7233,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z959 u20 20),(R (R Z5209 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1654,Z6392,Z1654,Z1654⟩,⟨Z2628,Z7249,Z2628,Z2628⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4206 u15 15) u79 79),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1140,Z5449,Z1140,Z1140⟩,⟨Z1943,Z6550,Z1943,Z1943⟩,⟨(R u124 Z2976 124),(R Z7430 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z371,Z4656,Z371,Z371⟩,⟨Z1330,(R (R Z6002 u44 44) u108 108),Z1330,Z1330⟩,⟨(R Z2212 u44 44),Z6743,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3296 124),(R Z7587 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z579,(R (R Z4871 u72 72) u102 102),Z579,Z579⟩,⟨(R u29 Z1471 29),Z6188,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2475,(R (R Z7017 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3617,(R (R Z7798 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3991 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),(R (R Z5230 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1753,Z6434,Z1753,Z1753⟩,⟨(R u56 Z2750 56),Z7309,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,Z5567,Z1172,Z1172⟩,⟨(R u39 Z2032 39),Z6588,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3034 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z472,(R Z4758 u72 72),Z472,Z472⟩,⟨Z1368,Z6054,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R Z6805 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,(R (R Z7660 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4927 u15 15) u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1495 93),Z6246,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),(R Z7078 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3679,(R Z7839 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),(R (R Z5257 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7370 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4404,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1204,Z5658,Z1204,Z1204⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z6634 u44 44) u108 108),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3093 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z504,(R Z4801 u72 72),Z504,Z504⟩,⟨Z1412,Z6092,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6857,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩,⟨⟨Z788,(R (R Z5058 u15 15) u79 79),Z788,Z788⟩,⟨(R u93 Z1527 93),(R Z6294 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z7148,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,(R (R Z5293 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1854,Z6500,Z1854,Z1854⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7411 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z355,(R Z4520 u102 102),Z355,Z355⟩,⟨(R u93 Z1281 93),(R Z5894 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6666,Z2156,Z2156⟩,⟨Z3211,(R Z7521 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z558,(R (R Z4829 u72 72) u102 102),Z558,Z558⟩,⟨(R u124 Z1446 124),Z6138,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6932 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3543,Z7742,Z3543,Z3543⟩⟩,⟨⟨Z883,Z5109,Z883,Z883⟩,⟨(R u93 Z1583 93),(R Z6336 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),(R Z7196 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),(R (R (R Z5213 u15 15) u79 79) u102 102),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1658 u80 80),Z6410,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u124 Z2668 124),(R (R Z7274 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4216 u15 15) u79 79),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1145,(R Z5476 u102 102),Z1145,Z1145⟩,⟨Z1950,Z6560,Z1950,Z1950⟩,⟨(R Z2997 u126 126),(R Z7436 u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z379,(R Z4736 u72 72),Z379,Z379⟩,⟨Z1348,Z6012,Z1348,Z1348⟩,⟨(R Z2237 u108 108),Z6767,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7605 u44 44) u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4897 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6202,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7053 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3632,(R Z7807 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),(R (R Z5237 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1762,Z6444,Z1762,Z1762⟩,⟨(R (R Z2783 u102 102) u120 120),Z7314,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z256,(R Z4336 u102 102),Z256,Z256⟩,⟨Z1180,Z5588,Z1180,Z1180⟩,⟨(R u39 Z2037 39),(R Z6600 u64 64),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3042,(R (R Z7467 u64 64) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z488,(R (R (R Z4770 u15 15) u72 72) u79 79),Z488,Z488⟩,⟨Z1380,Z6064,Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R (R Z7668 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z671,(R (R Z4932 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1499 93),Z6258,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z7083,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z5262 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1824,Z6476,Z1824,Z1824⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7379 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4430,Z300,Z300⟩,⟨(R u56 Z1211 56),Z5688,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R Z6642 u44 44) u108 108),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7497,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z509,(R Z4808 u72 72),Z509,Z509⟩,⟨Z1419,Z6102,Z1419,Z1419⟩,⟨(R u45 Z2334 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,Z7706,Z3498,Z3498⟩⟩,⟨⟨Z792,(R (R Z5062 u15 15) u79 79),Z792,Z792⟩,⟨(R u93 Z1532 93),(R Z6304 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1117,(R (R Z5306 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1863,Z6512,Z1863,Z1863⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7415 u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z359,Z4552,Z359,Z359⟩,⟨(R u93 Z1293 93),Z5954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z6680,Z2179,Z2179⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7532 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z562,(R Z4838 u72 72),Z562,Z562⟩,⟨(R u84 Z1450 84),Z6148,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6937 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3581,(R (R Z7752 u44 44) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u84 Z920 84),Z5122,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1606,(R (R Z6348 u64 64) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3974 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5221 u15 15) u79 79),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7291 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4230 u15 15) u79 79),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1149,Z5516,Z1149,Z1149⟩,⟨(R u39 Z1989 39),Z6570,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3023 u60 60),(R (R Z7443 u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4744 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z6024,Z1353,Z1353⟩,⟨Z2241,Z6773,Z2241,Z2241⟩,⟨Z3324,(R (R Z7636 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4910,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z6212,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z7069 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3642,(R (R Z7819 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4010 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),(R (R Z5242 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,⟨Z2787,Z7332,Z2787,Z2787⟩⟩,⟨⟨Z267,Z4368,Z267,Z267⟩,⟨Z1195,Z5601,Z1195,Z1195⟩,⟨Z2041,Z6609,Z2041,Z2041⟩,⟨(R u124 Z3079 124),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z495,(R (R (R Z4774 u15 15) u72 72) u79 79),Z495,Z495⟩,⟨Z1393,(R (R Z6076 u44 44) u108 108),Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R Z7677 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z695,Z4974,Z695,Z695⟩,⟨(R u29 Z1503 29),(R (R Z6268 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R (R Z7111 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z5270 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6484,Z1831,Z1831⟩,⟨(R u56 Z2844 56),(R Z7399 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z321 u15 15),Z4452,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u56 Z1221 56),(R Z5718 u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2115 109),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7505 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z522,(R Z4816 u72 72),Z522,Z522⟩,⟨(R (R Z1438 u20 20) u60 60),Z6118,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2338 45),Z6887,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3506,(R Z7722 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z796,(R (R Z5067 u15 15) u79 79),Z796,Z796⟩,⟨(R u29 Z1554 29),(R Z6314 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R Z7169 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4170,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z5431,Z1122,Z1122⟩,⟨(R Z1870 u108 108),Z6528,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2927 113),(R Z7420 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z363,(R Z4594 u102 102),Z363,Z363⟩,⟨Z1311,Z5976,Z1311,Z1311⟩,⟨(R Z2185 u108 108),(R Z6700 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3246,(R (R Z7546 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z566,(R Z4848 u72 72),Z566,Z566⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6156,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2435,(R Z6943 u80 80),Z2435,Z2435⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z924 84),Z5152,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1630 u64 64),Z6362,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2605 113),Z7209,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z5225 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,Z6426,Z1723,Z1723⟩,⟨Z2731,(R Z7296 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4250 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1160,Z5537,Z1160,Z1160⟩,⟨(R u39 Z2001 39),Z6578,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3030 124),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z455,(R Z4754 u72 72),Z455,Z455⟩,⟨Z1357,(R Z6042 u80 80),Z1357,Z1357⟩,⟨(R u45 Z2303 45),(R Z6785 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R Z7642 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4923 u15 15) u79 79),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z6224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R Z7074 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4048 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1034 84),(R (R (R Z5249 u15 15) u79 79) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1813 u103 103),Z6462,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u39 Z2804 39),(R Z7352 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z281,Z4384,Z281,Z281⟩,⟨Z1199,(R Z5620 u102 102),Z1199,Z1199⟩,⟨(R u56 Z2046 56),Z6618,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3085 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z500,(R (R (R Z4779 u15 15) u72 72) u79 79),Z500,Z500⟩,⟨Z1408,Z6084,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z6847 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R Z7684 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u80 80),Z5005,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6280,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2528 49),(R Z7127 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4124 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R (R (R Z5279 u15 15) u79 79) u102 102),Z1095,Z1095⟩,⟨Z1847,(R Z6490 u64 64),Z1847,Z1847⟩,⟨(R u56 Z2852 56),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4486,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1232 84),Z5746,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2133,Z6658,Z2133,Z2133⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7513,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,(R Z4821 u72 72),Z546,Z546⟩,⟨Z1442,Z6128,Z1442,Z1442⟩,⟨(R u109 Z2362 109),(R Z6902 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3534,Z7733,Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R Z7189 u80 80),Z2575,Z2575⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4198 u15 15) u79 79),Z141,Z141⟩,⟨Z1134,Z5436,Z1134,Z1134⟩,⟨Z1931,(R (R Z6542 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2946,(R Z7426 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z367,(R Z4604 u102 102),Z367,Z367⟩,⟨Z1321,Z5988,Z1321,Z1321⟩,⟨Z2189,Z6723,Z2189,Z2189⟩,⟨Z3259,Z7558,Z3259,Z3259⟩⟩,⟨⟨Z571,(R Z4858 u72 72),Z571,Z571⟩,⟨(R u124 Z1458 124),Z6180,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2459 u64 64),Z6977,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3596,(R (R Z7780 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z934,Z5173,Z934,Z934⟩,⟨Z1643,(R (R Z6376 u44 44) u108 108),Z1643,Z1643⟩,⟨(R u113 Z2615 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28355 ok28355)
