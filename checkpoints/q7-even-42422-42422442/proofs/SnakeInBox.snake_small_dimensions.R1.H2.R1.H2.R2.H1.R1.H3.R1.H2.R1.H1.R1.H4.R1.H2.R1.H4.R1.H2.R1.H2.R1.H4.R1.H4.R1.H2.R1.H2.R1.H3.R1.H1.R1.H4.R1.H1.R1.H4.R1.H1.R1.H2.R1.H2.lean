import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s30204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 9150593952646429409308) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564270279) (lf 9371846814931498893376) (lf 14564270279) (lf 14564270279)) (node (lf 15973843176) (lf 1044953870201847820) (lf 15973843176) (lf 15973843176))) (node (node (lf 2885787659) (lf 963862690173468712) (lf 2885787659) (lf 2885787659)) (node (lf 91276186993368266130636814) (lf 9150503881753393463326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12618104422856248672326) (lf 698140415009931276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956300009) (lf 1153049057888632852) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312403) (lf 918839882200670272) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 7084369473998944649260) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348688) (lf 101166211096614) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 140748494864420) (lf 3178761) (lf 3178761))) (node (node (lf 1581215) (lf 9371702679952213475356) (lf 1581215) (lf 1581215)) (node (lf 1564735) (lf 9150593962542034059310) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 972854494452875272) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 1062958370958999622) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 810737553593761820) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 7379472335485979164702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 7896125307828606435400) (lf 1679437) (lf 1679437)) (node (lf 16443662517) (lf 8707601871202370748430) (lf 16443662517) (lf 16443662517))) (node (node (lf 11610988683) (lf 1008900880973979692) (lf 11610988683) (lf 11610988683)) (node (lf 35737416622121) (lf 774711500119310376) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076770979996205891734) (lf 85221681004558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 1107967979624464406) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 1144024267454660680) (lf 100615985488019) (lf 100615985488019)) (node (lf 136901614297269) (lf 9150485875051465343020) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 129752774836272) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 140748628820006) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 7527055294175667142684) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 8265042163909842763828) (lf 12819292319) (lf 12819292319)) (node (lf 15638012073) (lf 1153012773199069192) (lf 15638012073) (lf 15638012073)) (node (lf 3178833) (lf 1108015258624950352) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543577607) (lf 1144003926019784732) (lf 1543577607) (lf 1543577607)) (node (lf 26941055131661) (lf 9371729702649489375262) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197523471) (lf 9150593979034708475980) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 1044953870336065550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863667727) (lf 1008901984982138926) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 7896071247040891846696) (lf 1482805) (lf 1482805)) (node (lf 1007711) (lf 1044920335634071572) (lf 1007711) (lf 1007711)) (node (lf 1153061708850118846) (lf 7305658340891777351716) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 18790662152) (lf 136347495546947) (lf 18790662152) (lf 18790662152)) (node (lf 516147) (lf 7379508373079091216430) (lf 516147) (lf 516147)) (node (lf 7315693605) (lf 118760544624710) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 129754720993328) (lf 3211559) (lf 3211559))) (node (node (lf 6641602578041397330052) (lf 7379517370382741323804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559289) (lf 9371954894725486215220) (lf 17248559289) (lf 17248559289)) (node (lf 15906726061) (lf 140746615816200) (lf 15906726061) (lf 15906726061)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 918821190502998046) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 7379562407478526738462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1990867) (lf 698140414741495816) (lf 1990867) (lf 1990867)) (node (lf 140204310192311) (lf 1153012774004375572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1155209) (lf 1144013272338382900) (lf 1155209) (lf 1155209)) (node (lf 6936804533563976614036) (lf 9371954888128416448552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523620447) (lf 1107970730551590934) (lf 8523620447) (lf 8523620447)) (node (lf 2105569) (lf 118759605174308) (lf 2105569) (lf 2105569))) (node (node (lf 12684861581) (lf 6715326497336932417564) (lf 12684861581) (lf 12684861581)) (node (lf 855787295240175770) (lf 9371810776238875213870) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047274535) (lf 129756868862060) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 1108015258624950320) (lf 3375413) (lf 3375413))) (node (node (lf 127005875314855) (lf 7896107269240841109532) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 9150503894947532996662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538450182190) (lf 828744804203675660) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 10920940888539839889416) (lf 6420223629252828135454) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119310502125705) (lf 9150503900445091135552) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986913395) (lf 9076861010750892507148) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 1144006675268616232) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1116979577060179998) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 101165472776204) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 828752501456273430) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12147990677) (lf 963875879145463872) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556802128) (lf 1044926383417786406) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326217) (lf 1108004266595762212) (lf 3326217) (lf 3326217))) (node (node (lf 1843357) (lf 7084324429206577840156) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 7527091336166825705524) (lf 8523358271) (lf 8523358271)) (node (lf 13282196222757368004648) (lf 828744803935240200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522881) (lf 1071975471858434118) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 864776894858919964) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8264916051025648255006) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 8265105225299742343240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712114357) (lf 1153011674090078222) (lf 16712114357) (lf 16712114357))) (node (node (lf 13758472325) (lf 810743601377476654) (lf 13758472325) (lf 13758472325)) (node (lf 1369129474381414440) (lf 783718699374067752) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14564384969) (lf 1044920335231418382) (lf 14564384969) (lf 14564384969)) (node (lf 140753864851644) (lf 118759605059606) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 118208171532423) (lf 963882481382768716) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 8265060173910305767468) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925351) (lf 17181138992) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 972886382303821862) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 9150368772665060474908) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 7896125296833490157620) (lf 17114325151) (lf 17114325151)) (node (lf 7449960491) (lf 1044909887320358920) (lf 7449960491) (lf 7449960491)) (node (lf 3359063) (lf 1099005866923688040) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 774706001822973982) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 810734799580200990) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 1117010363385823310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775538359) (lf 1153049057485979662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9961593105864873598982) (lf 1144009971319988270) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363464594523139899412) (lf 7896107275837910876200) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 17249067257) (lf 8707610890496253411364) (lf 17249067257) (lf 17249067257))) (node (node (lf 253979) (lf 1117010366271782998) (lf 253979) (lf 253979)) (node (lf 417835) (lf 9371756733043346669614) (lf 417835) (lf 417835)) (node (lf 1908965) (lf 1098987171132375110) (lf 1908965) (lf 1908965)) (node (lf 3457321) (lf 17181376560) (lf 3457321) (lf 3457321))) (node (node (lf 8412526040113556504708) (lf 8264961085922410414108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 864791189248278582) (lf 680003) (lf 680003)) (node (lf 1941709) (lf 140751984984072) (lf 1941709) (lf 1941709)) (lf 3539297))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 8265006123018195828766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777875) (lf 101165472743432) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968232630) (lf 1098959680723877908) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3422724115) (lf 864791188510081078) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054815) (lf 101166076878884) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 891802891542118436) (lf 3162371) (lf 3162371))) (node (node (lf 10551960965571011592206) (lf 711654508266242076) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 9150485876150976970798) (lf 4094074925) (lf 4094074925)) (node (lf 7986798663) (lf 1062977065811017832) (lf 7986798663) (lf 7986798663)) (node (lf 3506485) (lf 1107994372333289542) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707362447522) (lf 918820091125661724) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 1116992771199713334) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114718439) (lf 7305649320498383061004) (lf 17114718439) (lf 17114718439)) (lf 3195253)))) (node (node (node (node (lf 1204359) (lf 136350381572163) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 756691604051656734) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012041) (lf 1116998268757852224) (lf 15638012041) (lf 15638012041)) (node (lf 2007157) (lf 828744804337893390) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888523) (lf 864785697394393132) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 9371909846634584522782) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 1044920335097200652) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956185305) (lf 8560027923010472411158) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2080563219) (lf 1116998271643877440) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 864785691690139692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668568) (lf 140748629696550) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211535) (lf 1153049058962374692) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 7895981168451274506268) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 7379562419573154644020) (lf 4228243487) (lf 4228243487)) (node (lf 13282196222757233557544) (lf 828752500516749320) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227975) (lf 9076861042636729712710) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 89620667285532) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 6715398556030482104350) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 9371954905720602493000) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443547829) (lf 118756785651726) (lf 16443547829) (lf 16443547829))) (node (node (lf 95118293049477) (lf 864786790463569966) (lf 95118293049477) (lf 95118293049477)) (node (lf 7717953587) (lf 8264952085320225423400) (lf 7717953587) (lf 7717953587)) (node (lf 15101272265) (lf 140747891392526) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 118757322784790) (lf 2089087) (lf 2089087))) (node (node (lf 963857191810515078) (lf 1117004865827602499) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1116998273120780468) (lf 1008900880974069804) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925283) (lf 129754721378412) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 1062968270456193062) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414891845003001860) (lf 7379508363183486566428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 963869282075787316) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040943819) (lf 118759604944904) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 140753998905462) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 810734798842003486) (lf 4765048839) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 9371756724247253647390) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 9150593984532266614870) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775440087) (lf 6125057704176870785044) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745222791) (lf 918833290969448500) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 8265060171711282511912) (lf 101716973740197) (lf 101716973740197)) (node (lf 1663131) (lf 101165472858134) (lf 1663131) (lf 1663131)) (node (lf 17249067257) (lf 891802890870849572) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269899) (lf 1117015860944044099) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 15906676901) (lf 14496784464) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 129749620490288) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 7527136358968959959068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679493) (lf 9371810780636921724982) (lf 1679493) (lf 1679493)) (node (lf 15906676909) (lf 9003074032256896827400) (lf 15906676909) (lf 15906676909)) (lf 3178857))) (node (node (node (lf 11342520455) (lf 1144003926154002462) (lf 11342520455) (lf 11342520455)) (node (lf 26941189316623) (lf 900806792127774750) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777813) (lf 1044920334828765192) (lf 1777813) (lf 1777813)) (node (lf 66528440393833) (lf 118759605043220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 963870381587324982) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 9371729710346070769708) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 9076689887159191650340) (lf 3227907) (lf 3227907))) (node (node (lf 10671546511) (lf 9371657643955939688476) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 9150503890549486485550) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 1071986464089030764) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 135252279214160) (lf 3506487) (lf 3506487))) (node (node (lf 1384489) (lf 9371864809538799108124) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789254) (lf 9371909859828724056118) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140203773452463) (lf 828753600296828940) (lf 140203773452463) (lf 140203773452463)) (lf 3342711)))) (node (node (node (node (lf 1335443) (lf 774708756574732316) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 6420241643651337650206) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 9371909865326282195008) (lf 5302231115) (lf 5302231115)) (node (lf 16712114419) (lf 7305649321597894688782) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887652997285959254020) (lf 94563235029036) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 6420241649148895789096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 1107970729880502284) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360920) (lf 828753600967917590) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838725143) (lf 918844280247222339) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 9371810775139363586092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843843) (lf 108862053597232) (lf 843843) (lf 843843)) (node (lf 3408153) (lf 118758396264486) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 6641611578635998052380) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 16712016101) (lf 828753600028393480) (lf 16712016101) (lf 16712016101)) (node (lf 3391821) (lf 130856380121168) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1220741) (lf 1008895937198424092) (lf 1220741) (lf 1220741)) (node (lf 15772016811) (lf 783713201815928862) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 1144026463994495052) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827109511223) (lf 1107986672933322766) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 25840603750411) (lf 95662746656814) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388627) (lf 819747496393097256) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 101165472841748) (lf 778333) (lf 778333)) (node (lf 14093884496544365527102) (lf 1153049058022850582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 117653516173379) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 9371909854331165917228) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 135252279255158) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 9076861025044543668262) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575609) (lf 8265105214304626065460) (lf 12953575609) (lf 12953575609)) (node (lf 1941739) (lf 972886380290555912) (lf 1941739) (lf 1941739)) (node (lf 3539291) (lf 1153056760375722092) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 864777994370547742) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 7896026205547059920926) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791060552) (lf 129752774959212) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204310421687) (lf 738671708118220820) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 783713206178758790) (lf 963869282075697204) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1144006672785195048) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241755165) (lf 118757658902550) (lf 6241755165) (lf 6241755165)) (node (lf 141304358772929) (lf 1107975676205858852) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10478164998020038606868) (lf 6198817663272125448220) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 864786791201767470) (lf 1564827) (lf 1564827)) (node (lf 1892455) (lf 130852286480464) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 130856380121136) (lf 3178801) (lf 3178801))) (node (node (lf 100617059377319) (lf 9150449837458353291292) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435608825863) (lf 9371846809433940754486) (lf 43435608825863) (lf 43435608825863)) (node (lf 69826438324271) (lf 1153056753664835592) (lf 69826438324271) (lf 69826438324271)) (lf 3342697))) (node (node (node (lf 13490266249) (lf 810740302842593320) (lf 13490266249) (lf 13490266249)) (node (lf 61026049810471) (lf 9371846796239801221150) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1107970729612066824) (lf 1761367) (lf 1761367)) (node (lf 206716307144808) (lf 118757188567060) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3556941843) (lf 1116992774085738550) (lf 3556941843) (lf 3556941843)) (node (lf 11437512784544503578646) (lf 7527082324569524437036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 1062939679261327396) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 7527028272577902870556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548469) (lf 1116988373153202222) (lf 1548469) (lf 1548469)) (node (lf 16040911047) (lf 1108016360619688046) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 140753059119208) (lf 3473723) (lf 3473723))) (node (node (lf 26940786663433) (lf 1144000075715428380) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 900825483825446976) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248936169) (lf 1062950676525318156) (lf 17248936169) (lf 17248936169)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 9371954881531346681884) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012103) (lf 918839882334961728) (lf 15638012103) (lf 15638012103)) (node (lf 17181819116) (lf 1062968268711362572) (lf 17181819116) (lf 17181819116))) (node (node (lf 9597722763) (lf 963862685005930536) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 9371864810638310735902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12617996332616565440534) (lf 738675560435449868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956299961) (lf 9076861015148939018260) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12147925139) (lf 105564055650368) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818524) (lf 891803996086911014) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211529) (lf 1044953871812460580) (lf 3211529) (lf 3211529))) (node (node (lf 1843359) (lf 6420241642551826022428) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 9371954891426951331886) (lf 4362592311) (lf 4362592311)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 140750776565830) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 810733699330375708) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 7527046288075924013086) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 9371864833728054919240) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758472331) (lf 1116987276527599660) (lf 13758472331) (lf 13758472331)) (node (lf 35737416605737) (lf 8264916056523206393896) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061472918) (lf 891797947900542990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985325) (lf 140747555078166) (lf 17248985325) (lf 17248985325))) (node (node (lf 118208171532435) (lf 1144024264971190339) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719529) (lf 9371846803936382615596) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925349) (lf 130852286480432) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 118759605190694) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 783712102304301084) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9150485879449511854132) (lf 17114325175) (lf 17114325175)) (node (lf 9150634525732254580904) (lf 101164196954120) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211601) (lf 140753326932048) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 1144000075715338268) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 6715425577628246376478) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 9371954907919625748556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 113038991888536552793096246) (lf 1062968268845580302) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9961448981879698046982) (lf 1008901980485607470) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 29140480991253) (lf 8265006128515753967656) (lf 29140480991253) (lf 29140480991253)) (node (lf 778267) (lf 1062934734143586324) (lf 778267) (lf 778267)) (node (lf 1153061708849987774) (lf 747687703466000420) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 18790645768) (lf 139648916504654) (lf 18790645768) (lf 18790645768)) (node (lf 516139) (lf 7527082325669036064814) (lf 516139) (lf 516139)) (node (lf 7852564517) (lf 1044943975603830854) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 130854232637488) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113757855906) (lf 7527091322972686172188) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 9372062981116543303732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941733) (lf 1044953869933412360) (lf 1941733) (lf 1941733)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 86866653634590) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 7527136360068471586846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728659) (lf 738675560167014408) (lf 1728659) (lf 1728659)) (node (lf 135805189939383) (lf 101165002260500) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9530605704) (lf 1144013269854871604) (lf 9530605704) (lf 9530605704)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338079) (lf 140747891458070) (lf 6510338079) (lf 6510338079)) (node (lf 2105537) (lf 1044936279626416164) (lf 2105537) (lf 2105537))) (node (node (lf 846763051944411276) (lf 7084261378811794538524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 7527172397661583638574) (lf 4362575925) (lf 4362575925)) (node (lf 7986864231) (lf 130856380489838) (lf 7986864231) (lf 7986864231)) (node (lf 3391797) (lf 140753461166128) (lf 3391797) (lf 3391797))) (node (node (lf 100617059360903) (lf 8265042150715703230492) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9371864823832450269238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503516619794991923246) (lf 6125057699778824273932) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 6641584558137745408030) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 9371864829330008408128) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 6051198666989325418510) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 783720904101576748) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 1144001175227056158) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 891797947766325260) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956283625) (lf 7305649325995941199894) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925125) (lf 1008911876090232867) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321433) (lf 1062940781927301158) (lf 15101321433) (lf 15101321433)) (node (lf 3195149) (lf 8781695104366632828964) (lf 3195149) (lf 3195149))) (node (node (lf 15101075613) (lf 7379472334386467536924) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 7896026217641687826484) (lf 4228309039) (lf 4228309039)) (node (lf 13282128667113555558440) (lf 8707538817509052563464) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 1108004268877463622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 900805692213452828) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 9150359766565317345310) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153036) (lf 9150548940839411433544) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007269) (lf 972868788506902542) (lf 2007269) (lf 2007269))) (node (node (lf 11611119757) (lf 819750800632234030) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 7895990182247599030312) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1062934733740933134) (lf 16711885015) (lf 16711885015)) (node (lf 17181868220) (lf 1107986673470193686) (lf 17181868220) (lf 17181868220))) (node (node (lf 118209782210711) (lf 963882476215304259) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184565) (lf 9150503889449974857772) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 108864000450630) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 118758396526630) (lf 3359007) (lf 3359007))) (node (node (lf 55528894275589) (lf 9371729701549977747484) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581121) (lf 8265060178308352278580) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 140746615554056) (lf 16040960235) (lf 16040960235)) (node (lf 3408215) (lf 140753059381352) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764852231) (lf 783715955963707422) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350157) (lf 7896017198347805163550) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523156041) (lf 1144031961552699470) (lf 44535523156041) (lf 44535523156041)) (node (lf 140204444672231) (lf 9076861011850404134926) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10671480971) (lf 819754099167117364) (lf 10671480971) (lf 10671480971)) (node (lf 11363716799950764785700) (lf 9371846801737359360040) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1826971) (lf 82466593529878) (lf 1826971) (lf 1826971)) (node (lf 2105599) (lf 9076545771971115532324) (lf 2105599) (lf 2105599))) (node (node (lf 1286299) (lf 1117010363385823299) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 7084369475098456277038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445)) (node (lf 3506473) (lf 118760543928368) (lf 3506473) (lf 3506473))) (node (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 1679561) (lf 7896071254737473241142) (lf 1679561) (lf 1679561)) (node (lf 1941677) (lf 8707908112678497615880) (lf 1941677) (lf 1941677)) (lf 3162467))) (node (node (node (lf 4899020807) (lf 1008893184392585246) (lf 4899020807) (lf 4899020807)) (node (lf 1433647) (lf 9150449838557864919070) (lf 1433647) (lf 1433647)) (node (lf 2007251) (lf 891797947497889800) (lf 2007251) (lf 2007251)) (node (lf 9150697582724241866934) (lf 140747420860436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 900819991971561526) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 783720898397323308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604047) (lf 891802896575283236) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 972886382169604132) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777399830) (lf 7895918118056491204636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 9371846805035894243374) (lf 4094074909) (lf 4094074909)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 140750777417798) (lf 3359031) (lf 3359031))) (node (node (lf 8486285992611741450374) (lf 7896125283639350624284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126458200129735) (lf 1144014369366589494) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911023) (lf 738667310071709708) (lf 16040911023) (lf 16040911023)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 734173611149213724) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 1144019866924728384) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528306044981) (lf 6125057700878335901710) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 42333143932939) (lf 900814494413422636) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 9150593953745941037086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211661586583) (lf 1062934733606715404) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 9076536757075279380502) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838659603) (lf 1116998268757762112) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 12348424219) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 9076861023945032040484) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 8264916049926136627228) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 7527136372163099492404) (lf 8523341871) (lf 8523341871)) (node (lf 16712016103) (lf 738665111048454152) (lf 16712016103) (lf 16712016103)) (node (lf 3293511) (lf 1153051260267364422) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 85767142006812) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 7084333437505344225310) (lf 11611234443) (lf 11611234443)) (node (lf 15906480269) (lf 963882476215320652) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 1062927584633159694) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 900815593925050414) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 9371756729744811786280) (lf 12282405043) (lf 12282405043)) (node (lf 16711950553) (lf 738675560972320788) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 140747555340310) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 963870386419851410) (lf 1144026466477916236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1116994424628740264) (lf 1144008871808450604) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1990819) (lf 130854233006190) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 1071975469710950438) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 7527082315773431414812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 1008905279020580916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1071986469458493610) (lf 1044936277747367944) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359067) (lf 9076861061328427384936) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 819744752982736926) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 7084369466302363254814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513254010252525640) (lf 9371954913417183887446) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775440055) (lf 738671705970737172) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745353871) (lf 918833285130903604) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 9371864816135868874792) (lf 99517816152213) (lf 99517816152213)) (node (lf 122059885199514) (lf 101165137092630) (lf 122059885199514) (lf 122059885199514)) (node (lf 141304358969569) (lf 90165322580004) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1286173) (lf 1144037461594194016) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 2007269) (lf 14496522320) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 17180524592) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 864776895597117468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125358017413252) (lf 900819986267308086) (lf 125358017413252) (lf 125358017413252)) (node (lf 15906480301) (lf 9076861008551869251592) (lf 15906480301) (lf 15906480301)) (lf 3211625))) (node (node (node (lf 13490004103) (lf 1144001175226966046) (lf 13490004103) (lf 13490004103)) (node (lf 61026184060967) (lf 7896107270340352737310) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449493) (lf 1062934733338279944) (lf 16443449493) (lf 16443449493)) (node (lf 206716307161204) (lf 1071957876316946452) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 1008906378532012067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 6715425585324827770924) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 1062939682415673380) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 1153030367264423972) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 6420223628153316507676) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 9371864819434403758126) (lf 1581245) (lf 1581245)) (node (lf 15638257863) (lf 1099008061853302892) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 127557845844072) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663461) (lf 963856087936253980) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200121478) (lf 9150593966940080570422) (lf 126458200121478) (lf 126458200121478)) (node (lf 1144045712696983726) (lf 101164465389580) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375481)))) (node (node (node (node (lf 729663413244969092) (lf 774704902311346204) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128104447385737) (lf 6641602572536254922782) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 9150593972437638709312) (lf 15772262603) (lf 15772262603)) (node (lf 16712114419) (lf 738668409583337486) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887797121270128132100) (lf 963864889196724268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 6641602578033813061672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 698140415144149006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 9076545764274534137878) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 109962102161480) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7527172396562072010796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843811) (lf 10402529328) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 1044926379994775590) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 6715398554930970476572) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 9150449850652492824628) (lf 12953575583) (lf 12953575583)) (node (lf 15638241449) (lf 747672310303211528) (lf 15638241449) (lf 15638241449)) (node (lf 3457357) (lf 134154915053648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1351813) (lf 1008892084880957468) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 7895990176750040891422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232238784527) (lf 8265105227498765598796) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528440148023) (lf 972886380693209102) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43432789794827) (lf 963865988708352046) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308953267) (lf 8264961092519480180776) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 101165002874900) (lf 761939) (lf 761939)) (node (lf 115457101795695841518534718) (lf 9076861016248450646038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1543675913) (lf 123156241842254) (lf 1543675913) (lf 1543675913)) (node (lf 499763) (lf 9150593961442522431532) (lf 499763) (lf 499763)) (node (lf 7852597349) (lf 17181376667) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 12348686384) (lf 3227941) (lf 3227941))) (node (node (lf 125905424130181) (lf 9150395794262824747036) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744825) (lf 9150548929844295155764) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906726093) (lf 1153030365385375752) (lf 15906726093) (lf 15906726093)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 900809546275553310) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 8264961087021922041886) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 698134917183275016) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 8560027921910960783380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9597722761) (lf 1008905283517022260) (lf 9597722761) (lf 9597722761)) (node (lf 134702591025317) (lf 8265105207707556298792) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 1044920335768289302) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 140748494602276) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020038606860) (lf 6346391615862070296604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 7896071250339426730030) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 134150821412944) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 135254426697776) (lf 3211569) (lf 3211569))) (node (node (lf 96218610196615) (lf 9371810766343270563868) (lf 96218610196615) (lf 96218610196615)) (node (lf 56630687948871) (lf 918834384776822838) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438291535) (lf 6051171644292049518604) (lf 69826438291535) (lf 69826438291535)) (lf 3195245))) (node (node (node (lf 900812293645844612) (lf 819747502097350696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049810447) (lf 918821190637289502) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003847) (lf 140747891343368) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956300021) (lf 140747421122580) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3557007381) (lf 1144014371850010678) (lf 3557007381) (lf 3557007381)) (node (lf 11437512780695877238806) (lf 7896017206044386557996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587295) (lf 140748495478820) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 1071946878650286116) (lf 3514795) (lf 3514795))) (node (node (lf 1302685) (lf 756690504540028956) (lf 1302685) (lf 1302685)) (node (lf 12684992669) (lf 1144009971320078382) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 1108019659154571380) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 1108015263054217324) (lf 3506491) (lf 3506491))) (node (node (lf 57727649128487) (lf 8265105201110486532124) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 7896107289032050409536) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248919785) (lf 972886380558991372) (lf 17248919785) (lf 17248919785)) (lf 3539321))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 9372062967922403770396) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512009) (lf 7896125303430559924288) (lf 13490512009) (lf 13490512009)) (node (lf 17181819112) (lf 140751985016844) (lf 17181819112) (lf 17181819112))) (node (node (lf 11476770955) (lf 1008898686447255592) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 963857187447881758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248672278) (lf 747682759690207244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456473) (lf 6125057705276382412822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 99516339626117) (lf 105558351306816) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 7527091331768779194412) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401457348688) (lf 91269867634726) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 1062968270321975332) (lf 3227913) (lf 3227913))) (node (node (lf 15101075615) (lf 6641602571436743295004) (lf 15101075615) (lf 15101075615)) (node (lf 4362592303) (lf 9372062977818008420398) (lf 4362592303) (lf 4362592303)) (node (lf 66527500509225) (lf 8707502788712033533960) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 1044953874094161990) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 774706002561171486) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285802504266) (lf 963880277192065096) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2040053) (lf 9002749776382260445198) (lf 2040053) (lf 2040053))) (node (node (lf 10537246853) (lf 1144008874291871788) (lf 10537246853) (lf 10537246853)) (node (lf 1369121227842879528) (lf 6715398561528040243240) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798001593970114710) (lf 85221681266702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985277) (lf 891813891356016662) (lf 17248985277) (lf 17248985277))) (node (node (lf 118209782145171) (lf 112155421147171) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 918828887218683948) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 134150821412912) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1044936279760633894) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 7895990175650529263644) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9371846808334429126708) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 74772159791112) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 1062977069904658536) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764803079) (lf 756694358199435294) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 7084360459103108497438) (lf 33538393350181) (lf 33538393350181)) (node (lf 100948774286038799349235726) (lf 9372062994310682837068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204444672243) (lf 1071975468100337678) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9961593097067773902854) (lf 1116988376039227438) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64324987412517) (lf 9150449844055423057960) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 140747891441684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153061708313116862) (lf 972868789983297572) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1269787) (lf 139646433083459) (lf 1269787) (lf 1269787)) (node (lf 516123) (lf 7896017207143898185774) (lf 516123) (lf 516123)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 134152767569968) (lf 3309863) (lf 3309863))) (node (node (lf 8412490009117514285188) (lf 819740899323330588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 7379562420672666271798) (lf 581699) (lf 581699)) (node (lf 15906676941) (lf 1062968268442927112) (lf 15906676941) (lf 15906676941)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 963859941058854942) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 864777995108745246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 9372063017957968363734) (lf 118757188304916) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1204243) (lf 864791188308672547) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054863) (lf 747687708499165220) (lf 6376054863) (lf 6376054863)) (node (lf 17248821441) (lf 1062950678135930916) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 900815588220796974) (lf 4362575917) (lf 4362575917)) (node (lf 7449927751) (lf 135254427000950) (lf 7449927751) (lf 7449927751)) (node (lf 3424565) (lf 140753998102576) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 9150485866255372320796) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 963870381587415094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718443) (lf 738667307924226060) (lf 17114718443) (lf 17114718443)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638143177) (lf 963875879145553984) (lf 15638143177) (lf 15638143177)) (node (lf 16577880243) (lf 1153002877996924942) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 810742501865848876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 8265105202209998159902) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415303) (lf 85221547048972) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 738672807629848598) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 810733704834072708) (lf 1008911880586788928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 9371765739143089799212) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248821471) (lf 1071947981182058534) (lf 17248821471) (lf 17248821471)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301))) (node (node (lf 1843393) (lf 7527046286976412385308) (lf 1843393) (lf 1843393)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 108807751456828358694338600) (lf 1153003977105915912) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 140751985492038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 918823944650850332) (lf 11074084997) (lf 11074084997)) (node (lf 3020251147) (lf 9371720695450234617886) (lf 3020251147) (lf 3020251147)) (node (lf 15906480331) (lf 9371909869724328706120) (lf 15906480331) (lf 15906480331)) (node (lf 16443547829) (lf 1153012773601722382) (lf 16443547829) (lf 16443547829))) (node (node (lf 13758603405) (lf 864786790262095907) (lf 13758603405) (lf 13758603405)) (node (lf 3691421747) (lf 8264925063722461151272) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 1071941932995690510) (lf 123709622509769) (lf 123709622509769)) (node (lf 17181802684) (lf 140749837615126) (lf 17181802684) (lf 17181802684))) (node (node (lf 118209782145159) (lf 1008918477656555596) (lf 118209782145159) (lf 118209782145159)) (node (lf 136901614280873) (lf 9371864818334892130348) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892515) (lf 14497022107) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 140748629082150) (lf 3408159) (lf 3408159))) (node (node (lf 88253503491431971867082756) (lf 6715425576528734748700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702576) (lf 9150503893848021368884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726091) (lf 891813890416492552) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 1071986468182671468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617434119) (lf 783713201077731358) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416781) (lf 8264952079822667284510) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 1117015860944044110) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204444672215) (lf 6051207677487115059220) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745222795) (lf 864790095440904244) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950764785684) (lf 918826688195428392) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728715) (lf 85222217875478) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 1153012775078117412) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302683) (lf 1144031961552699459) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 140750777180230) (lf 16443613413) (lf 16443613413)) (node (lf 3260715) (lf 140750776483888) (lf 3260715) (lf 3260715))) (node (node (lf 30239724216359) (lf 9371765730346996776988) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646725) (lf 8265006136212335362102) (lf 1646725) (lf 1646725)) (node (lf 15906480301) (lf 1153049057083326472) (lf 15906480301) (lf 15906480301)) (lf 3195235))) (node (node (node (lf 4899282953) (lf 1116982328389730334) (lf 4899282953) (lf 4899282953)) (node (lf 26941189349415) (lf 9371810767442782191646) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728661) (lf 85221278613512) (lf 1728661) (lf 1728661)) (node (lf 9372063017957162926262) (lf 891813891221798932) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10134659219) (lf 100060793167926) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 6375989279) (lf 90170356006948) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399822) (lf 8264852999531353325596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 918829986730311726) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 1099005862830047336) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 14497022032) (lf 3408183) (lf 3408183))) (node (node (lf 8486322021408760414342) (lf 8265060165114212745244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117661167575174) (lf 8265105215404137693238) (lf 117661167575174) (lf 117661167575174)) (node (lf 17114718383) (lf 972867688861040652) (lf 17114718383) (lf 17114718383)) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 711654507528044572) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 9150341752166807830558) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258696) (lf 8265105220901695832128) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1675405039932162148) (lf 738668407435853838) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 24740957888517) (lf 918828892922937388) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071952929991475342) (lf 9371954882630858309662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 1071941932861472780) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 1153011674626949142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080563207) (lf 1144019869408149568) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 12349300784) (lf 876645) (lf 876645)) (node (lf 3326223) (lf 101166210220070) (lf 3326223) (lf 3326223))) (node (node (lf 319523) (lf 9150359765465805717532) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 864790089736650804) (lf 8523341855) (lf 8523341855)) (node (lf 15638257865) (lf 1153011673687425032) (lf 15638257865) (lf 15638257865)) (node (lf 3342663) (lf 127557845188688) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155205) (lf 963859940924637212) (lf 1155205) (lf 1155205)) (node (lf 15772000427) (lf 7379481342685233922078) (lf 15772000427) (lf 15772000427)) (node (lf 129756131049612) (lf 1008918473160114252) (lf 129756131049612) (lf 129756131049612)) (node (lf 69827109511283) (lf 140747018207246) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7527046286980775231620) (lf 918829992434565166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 7379517376979811090472) (lf 12148170899) (lf 12148170899)) (node (lf 16711885001) (lf 85222083657748) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 140751985098774) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963870385950048390) (lf 1144026463994478659) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780456) (lf 8265105209906579554348) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1089999768121016482) (lf 134152767889524) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522847) (lf 140751985229862) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 810733700068573212) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028272) (lf 1116991671688085556) (lf 175926223028272) (lf 175926223028272)) (node (lf 1941613) (lf 1098979473275912200) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 9076870070726705397868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 819741998096760862) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 7379517371482252951582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791076940) (lf 9372062999808240975958) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 136905775308983) (lf 828752501322055700) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96217938911371) (lf 98961281540148) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 963862685006020648) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321741) (lf 891797948437413910) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 118758262046756) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478020865789331144716) (lf 1144037459110920259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 9371765740242601426990) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 127553751547984) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 127557845188656) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 7896071240443822080028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1153051256106614792) (lf 1957999) (lf 1957999)) (lf 3228009))) (node (node (node (lf 11342520453) (lf 774711505823563816) (lf 11342520453) (lf 11342520453)) (node (lf 61026184060943) (lf 8265042151815214858270) (lf 61026184060943) (lf 61026184060943)) (node (lf 2007189) (lf 1071941932593037320) (lf 2007189) (lf 2007189)) (node (lf 1693419988264583272) (lf 140749837598740) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 7084360466799689891884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 118758262308900) (lf 3326211) (lf 3326211))) (node (node (lf 14966579351) (lf 7084306414808068325404) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 15638257831) (lf 1108015261108060268) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 135254427238518) (lf 3391803) (lf 3391803))) (node (node (lf 22542605918217) (lf 1008892084881047580) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9371954895824997842998) (lf 1646665) (lf 1646665)) (node (lf 16040960233) (lf 76971183046668) (lf 16040960233) (lf 16040960233)) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 783715955829489692) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 6715389548831227346974) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 9371954901322555981888) (lf 13758980235) (lf 13758980235)) (node (lf 2007283) (lf 972867688995258382) (lf 2007283) (lf 2007283))) (node (node (lf 9887797121271134789636) (lf 963864884029186092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26941189365801) (lf 7084324435803647606824) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 738675560569667598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 101165136478230) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 47832446984211) (lf 963880277192015939) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 900814488709169196) (lf 106115288719541) (lf 106115288719541)) (node (lf 942147) (lf 14496784432) (lf 942147) (lf 942147)) (node (lf 3490073) (lf 1098969576328527910) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 7084333436405832597532) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 9371810779537410097204) (lf 17114341567) (lf 17114341567)) (node (lf 16712016073) (lf 972868788104249352) (lf 16712016073) (lf 16712016073)) (node (lf 3359055) (lf 17181638736) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 1116982328255512604) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8264925058224903012382) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 9150548943038434689100) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826975260727) (lf 118756785913870) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 43433863536651) (lf 963865983540813870) (lf 43433863536651) (lf 43433863536651)) (node (lf 16308920467) (lf 7379562412976084877352) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 891797948303196180) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 747687701318516772) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 18790662164) (lf 123151745400899) (lf 18790662164) (lf 18790662164)) (node (lf 499739) (lf 9371954890327439704108) (lf 499739) (lf 499739)) (node (lf 7047258149) (lf 17181376635) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 14497022000) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 9371756723147742019612) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 9371909858729212428340) (lf 17248559295) (lf 17248559295)) (node (lf 15906726061) (lf 118756383260680) (lf 15906726061) (lf 15906726061)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 900806791725080606) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 9150404802561591132190) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512451469747699730) (lf 698136016694919176) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310323415) (lf 1153011674492731412) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171597) (lf 1008905279020490804) (lf 1171597) (lf 1171597)) (node (lf 134702591025301) (lf 9371909852132142661672) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338135) (lf 1062934734277804054) (lf 6510338135) (lf 6510338135)) (node (lf 17249018081) (lf 891813892295540772) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663780156267462668) (lf 6420178592157042720796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 8265006131814288850990) (lf 1466523) (lf 1466523)) (node (lf 7986815079) (lf 17181139024) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 17181638704) (lf 3244337) (lf 3244337))) (node (node (lf 127005338443943) (lf 7527172387765978988572) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834057990151) (lf 7896125297933001785398) (lf 47834057990151) (lf 47834057990151)) (node (lf 69826438291503) (lf 666609713886167052) (lf 69826438291503) (lf 69826438291503)) (lf 3244397))) (node (node (node (lf 1138699) (lf 864783498371137576) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 7896125284738862252062) (lf 34637770711055) (lf 34637770711055)) (node (lf 47834326425623) (lf 698136016963354636) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 140751985082388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3556941829) (lf 1144014369366499382) (lf 3556941829) (lf 3556941829)) (node (lf 11437512784544503480342) (lf 8264952087519248678956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 91262686642203) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1098968476817162276) (lf 3547567) (lf 3547567))) (node (node (lf 12953313437) (lf 7895963154052764991516) (lf 12953313437) (lf 12953313437)) (node (lf 1548461) (lf 8265105211006091182126) (lf 1548461) (lf 1548461)) (node (lf 16577781959) (lf 140753864188020) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 140753998643318) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 9150548916650155622428) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462198504) (lf 118756651696140) (lf 140753462198504) (lf 140753462198504)) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 6346436652957855711262) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107668906183) (lf 8265060184905422045248) (lf 128107668906183) (lf 128107668906183)) (node (lf 17181802728) (lf 1153049057351761932) (lf 17181802728) (lf 17181802728))) (node (node (lf 13624254603) (lf 1116985077504344104) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 1008893184392675358) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 85221546786828) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 738672805482364950) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 963875884313002048) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 819749695416352812) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556818512) (lf 118758397141030) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293449) (lf 1071975469576732708) (lf 3293449) (lf 3293449))) (node (node (lf 1581213) (lf 6715389547731715719196) (lf 1581213) (lf 1581213)) (node (lf 4362592287) (lf 7084369478396991160372) (lf 4362592287) (lf 4362592287)) (node (lf 13282196222757368004680) (lf 828743704423596040) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506497) (lf 1062968272603676742) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 864780749122306076) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 7895981169550786134046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249052440094493458444) (lf 1144024264971239496) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712114357) (lf 9076536752677232869390) (lf 16712114357) (lf 16712114357))) (node (node (lf 11610988677) (lf 1144008871808360492) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381430824) (lf 7379481348182792060968) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101272279) (lf 118757658837006) (lf 15101272279) (lf 15101272279)) (node (lf 17181868268) (lf 101165136740374) (lf 17181868268) (lf 17181868268))) (node (node (lf 100615985488007) (lf 112155421147203) (lf 100615985488007) (lf 100615985488007)) (node (lf 136901614297257) (lf 7896125292435443646508) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 135250333057072) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 140749837746214) (lf 3473693) (lf 3473693))) (node (node (lf 29140078338053) (lf 8264925057125391384604) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 918833285265195060) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 118756382998536) (lf 7449976939) (lf 7449976939)) (node (lf 3342675) (lf 1071984269159415912) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543626759) (lf 774708756708950046) (lf 1543626759) (lf 1543626759)) (node (lf 26941055082509) (lf 7527082316872943042590) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1008923970718318670) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905775538391) (lf 140751985033230) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9961593105863866925062) (lf 1144009973803499566) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987297813) (lf 900812289685913640) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 1148553160883421374) (lf 8560036937906308562980) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 237595) (lf 1008923970718318659) (lf 237595) (lf 237595)) (node (lf 1007679) (lf 8264952088618760306734) (lf 1007679) (lf 1007679)) (node (lf 16443580645) (lf 1071965573368102982) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 135252279214128) (lf 3326247) (lf 3326247))) (node (node (lf 8412526037914533249156) (lf 7896026204447548293148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 15906676909) (lf 1071975467697684488) (lf 15906676909) (lf 15906676909)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 963857187447791646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 7896071241543333707806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 85221278351368) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957968363702) (lf 1062930883168043028) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1543675923) (lf 864791194952532022) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523604055) (lf 90170355744804) (lf 8523604055) (lf 8523604055)) (node (lf 17249018081) (lf 140749837729828) (lf 17249018081) (lf 17249018081))) (node (node (lf 10551816850382935736334) (lf 7526983236581629083676) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 7896107279136445759534) (lf 4362575901) (lf 4362575901)) (node (lf 7449927719) (lf 17181638779) (lf 7449927719) (lf 7449927719)) (node (lf 3473717) (lf 118760544862278) (lf 3473717) (lf 3473717))) (node (node (lf 6715398561535624495238) (lf 9371846795140289593372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 1008906378532208694) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943791) (lf 828752500785184780) (lf 16040943791) (lf 16040943791)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 7527028273677414498334) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270217) (lf 1008911876090347584) (lf 14564270217) (lf 14564270217)) (node (lf 1108019665060905138) (lf 6051207674188580175886) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1155085) (lf 819749701120606252) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 9150548917749667250206) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 118757658820620) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 972867689532129302) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237015) (lf 1008911876090257472) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7527136367765052981292) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821465) (lf 1107976778201088038) (lf 17248821465) (lf 17248821465)) (node (lf 3162383) (lf 9076843009546522525732) (lf 3162383) (lf 3162383))) (node (node (lf 123158188507292) (lf 774704903049543708) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 13282196222757367775272) (lf 738665108900970504) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211591) (lf 1153049061244076102) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122437) (lf 918820090991370268) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 6641611579735509680158) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980237) (lf 9150593976835685220424) (lf 13758980237) (lf 13758980237)) (node (lf 2007221) (lf 101164599607310) (lf 2007221) (lf 2007221))) (node (node (lf 13758734477) (lf 864786796906020910) (lf 13758734477) (lf 13758734477)) (node (lf 3557187603) (lf 9371729708147047514152) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930391) (lf 1107970730014720014) (lf 136904298930391) (lf 136904298930391)) (node (lf 16376496316) (lf 1153030366324899862) (lf 16376496316) (lf 16376496316))) (node (node (lf 819742003734659206) (lf 1008918473160097859) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864792845495992488) (lf 963864884029276204) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990891) (lf 127555698122856) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 1044953871946678310) (lf 3440927) (lf 3440927))) (node (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 9371864822732938641460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726059) (lf 101164197216264) (lf 15906726059) (lf 15906726059)) (node (lf 3490135) (lf 1108015265201700972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764917767) (lf 810737553727979550) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 9150395795362336374814) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 1144037459110920270) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672183) (lf 675621311187435540) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671480967) (lf 864790088998453300) (lf 10671480967) (lf 10671480967)) (node (lf 11363716799950764670996) (lf 7896125290236420390952) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728667) (lf 82471626866710) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 101166076002340) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 1117015863829921888) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 1941733) (lf 140750776918086) (lf 1941733) (lf 1941733)) (node (lf 3391789) (lf 14496170032) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 7379562406379015110684) (lf 56628540203047) (lf 56628540203047)) (node (lf 1876173) (lf 9150449851752004452406) (lf 1876173) (lf 1876173)) (node (lf 15906676941) (lf 8781713103371979554824) (lf 15906676941) (lf 15906676941)) (lf 3309923))) (node (node (node (lf 9740205152082650513412) (lf 1116979577060089886) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189349391) (lf 7527172388865490616350) (lf 26941189349391) (lf 26941189349391)) (node (lf 2007257) (lf 118757658787848) (lf 2007257) (lf 2007257)) (node (lf 2039929) (lf 101165002522644) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 963870386754863158) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8264925065921484406828) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523603999) (lf 118758262923300) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 9002902910864219226148) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572064459407374) (lf 9150296715071022415900) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 8265060175009817395246) (lf 12953559221) (lf 12953559221)) (node (lf 16040927463) (lf 1108013062084804712) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 134152767570000) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707295297670) (lf 9150503880653881835548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457260597382) (lf 9150548930943806783542) (lf 126457260597382) (lf 126457260597382)) (node (lf 140203773485231) (lf 8560027917512914272268) (lf 140203773485231) (lf 140203773485231)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 756694358065217564) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 9371702681051725103134) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 13724918087124272316468) (lf 828752500919402510) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42334217805837) (lf 94568939372588) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 9372062969021915398174) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804653068439) (lf 1098963530625744908) (lf 135804653068439) (lf 135804653068439)) (node (lf 136904835801273) (lf 747680004737122326) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3691241495) (lf 1144019866924638272) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 9150449846254446313516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 876647) (lf 12349038640) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 91264834207782) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 9371720694350722990108) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 7896071253637961613364) (lf 12953575607) (lf 12953575607)) (node (lf 15638257833) (lf 747672308155727880) (lf 15638257833) (lf 15638257833)) (node (lf 3457353) (lf 129756868477008) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 963856087936163868) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 7527055295275178770462) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 1117004865827618892) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827109511255) (lf 118759604994062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171471) (lf 95668451000366) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 7527091329569755938856) (lf 16308936883) (lf 16308936883)) (node (lf 1117015867454570696) (lf 81372115238932) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14093884496544902398014) (lf 8707908120375079010326) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963870386419851398) (lf 117658683621454) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1116998273120764072) (lf 9150548925446248644652) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1876069) (lf 135252279517302) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1153049059096592422) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552453) (lf 7896017197248293535772) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223011888) (lf 1144013269854961716) (lf 175926223011888) (lf 175926223011888)) (node (lf 13429720636300764741676) (lf 1107986672530669576) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3440987) (lf 9076897092324469669996) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 864780749256523806) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 7527091324072197799966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513262256791076936) (lf 9372063005305799114848) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204310421719) (lf 7305649324896429572116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96217938911367) (lf 963869287243235380) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 1008898681950814248) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510321693) (lf 85222218137622) (lf 6510321693) (lf 6510321693)) (node (lf 17249067201) (lf 1044925280483147812) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164980977407000588) (lf 1144050655733727352) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 1876133) (lf 129752774836304) (lf 1876133) (lf 1876133)) (node (lf 3506479) (lf 129756868476976) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 8265042165009354391606) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324303) (lf 1153055654153191432) (lf 69826438324303) (lf 69826438324303)) (lf 3309929))) (node (node (node (lf 13490004101) (lf 783718705078321192) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 9150485867354883948574) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154915823764) (lf 1098963530357309448) (lf 134154915823764) (lf 134154915823764)) (node (lf 206716307161192) (lf 1153030366190682132) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946329107) (lf 1008906378532118582) (lf 1946329107) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 7379508371979579588652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114587351) (lf 1098968479434702884) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 1044925280483409956) (lf 3449251) (lf 3449251))) (node (node (lf 12819095695) (lf 7379454319987958022172) (lf 12819095695) (lf 12819095695)) (node (lf 12685058205) (lf 1008901980485697582) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 140753327317100) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 17181638840) (lf 3440955) (lf 3440955))) (node (node (lf 57727112241189) (lf 1116978477548552220) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 7527172407557188288576) (lf 57729796874311) (lf 57729796874311)) (node (lf 17248936173) (lf 118756651433996) (lf 17248936173) (lf 17248936173)) (lf 3424633)))) (node (node (node (node (lf 872488965) (lf 783712101566103580) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 7084324430306089467934) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128656552321162) (lf 9372062987713613070400) (lf 128656552321162) (lf 128656552321162)) (node (lf 16443662517) (lf 8560027918612425900046) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537246859) (lf 1008900885470511148) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622125) (lf 7527046293573482151976) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 747682759824424974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 118757322522646) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47832447049751) (lf 1117002669690388552) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 7896107278036934131756) (lf 101717107974313) (lf 101717107974313)) (node (lf 106994141370981130044981282) (lf 127553751547952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 1107976775717486630) (lf 3522841) (lf 3522841))) (node (node (lf 1400995) (lf 7379481341585722294300) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 7527172400960118521908) (lf 12819292335) (lf 12819292335)) (node (lf 16712016041) (lf 8707610875103090622472) (lf 16712016041) (lf 16712016041)) (node (lf 3457359) (lf 140753058463824) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 1116978477548462108) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 9150368773764572102686) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104501263) (lf 9371909871923351961676) (lf 52232104501263) (lf 52232104501263)) (node (lf 65428660084791) (lf 140747018469390) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 25840603750407) (lf 1008901980485435427) (lf 25840603750407) (lf 25840603750407)) (node (lf 8929043885775664726162) (lf 864783492666884136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007709) (lf 85222083919892) (lf 1007709) (lf 1007709)) (node (lf 1153061708850118878) (lf 828753601907441700) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 153933104447496) (lf 136350381572174) (lf 153933104447496) (lf 153933104447496)) (node (lf 1007677) (lf 7084360467899201519662) (lf 1007677) (lf 1007677)) (node (lf 7852630117) (lf 108862053679174) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 127555697705008) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 7084369465202851627036) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 9150593965840568942644) (lf 12953559225) (lf 12953559225)) (node (lf 15906726093) (lf 1062924286098538504) (lf 15906726093) (lf 15906726093)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 918823944785068062) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 698139315229851656) (lf 1761491) (lf 1761491)) (node (lf 140204310323383) (lf 828753600833699860) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171593) (lf 1116991674574110772) (lf 1171593) (lf 1171593)) (node (lf 134702322458773) (lf 9150593959243499175976) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338127) (lf 1071941933532561430) (lf 6510338127) (lf 6510338127)) (node (lf 17249018049) (lf 101166076264484) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312397) (lf 6641539521041959993372) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 9150449847353957941294) (lf 1400987) (lf 1400987)) (node (lf 7047274567) (lf 127557845606504) (lf 7047274567) (lf 7047274567)) (node (lf 3309873) (lf 140753058463792) (lf 3309873) (lf 3309873))) (node (node (lf 100616656707719) (lf 900805692616146972) (lf 100616656707719) (lf 100616656707719)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438094895) (lf 6051207673089068548108) (lf 69826438094895) (lf 69826438094895)) (lf 3162479))) (node (node (node (lf 1006739467) (lf 92369916117032) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 8265060166213724373022) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554745) (lf 8707908119275567382548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339626131) (lf 900825489529700416) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 9371756731943835041836) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348688) (lf 91269867372582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 1107975676206120996) (lf 3383707) (lf 3383707))) (node (node (lf 15100797085) (lf 8264898035527627112476) (lf 15100797085) (lf 15100797085)) (node (lf 1548445) (lf 9371909855430677545006) (lf 1548445) (lf 1548445)) (node (lf 16577781927) (lf 828739306377019400) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 118760544010310) (lf 3375425) (lf 3375425))) (node (node (lf 26940786647049) (lf 9371909845535072895004) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477237857751474246) (lf 9150485886046581620800) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 140753462198504) (lf 1062926485121794060) (lf 140753462198504) (lf 140753462198504)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p30204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc13890a70dea1bcc376877d0f761ffc3ca87450e220f8c0eb811f018544160639103a1421e42880c4cd0992126a87fc0df1c3543f60e982a720cf419c39f50fb8aea0854873c41121cd43be01a90eea1f312441858132a1ef0c2c19a509f8ae6101c84f50f58a5a006a879c3c505e642ac3e690bda17a1e4a878c545006a100c877c43307a543b621784d28b4b142c25b453f9dee14fc2d250238c8a14d229fd0cd1df214fc77e846f1de9169677b90230b4943ae0ce81eca1d315cc20190e78a92168a811cedf20463b0c872c1f91da5408e2ba902321c73a348688ef4a1bf437c76f50e1861207b22d2cef70b4a43362fd8f008b4b3bdc2d290cd1de9437e3498f00a1bb1c8c39650db84720d8286cc1950ad60bcc0ea50cd8ae6101c1f745a59df23bdc77485a51de91f360ca856d03a917862ba90228947128c77d45a5808a18fc03787090efa1e541e285a51d86178477f90ab1d1a15d48118ede8bc3011431f806f0e121df43f285a51d861e5434285e106123b7a2f0c575033a07bc1358f010bc215942fc8efa8bc30f141f184790cd21ac435e8efb0b4e17822d2c0450c7e01bc38387bb0e8a1c243be8795078a06542b690cd1dfe42ac0ea8e8d05da169231fc021219d169677f856d032a0f1438187090e0e1ffc3be87bb0f9a1e543a283e303aa074c23c863f04d604cc28f85a50b4e3bec2b785f321af17e486ac3a909f61b0a866d0cd21a73a34868c13b219f11c472c50cd8ada065402283c509223b7c1858133026a03940768e59004201bc83487030e0e1ffc3dd86ed0e8a00140e980bd02e2386a865cefb0bf23c02864c27103a5431e13580d8a18b039409a50c38a1e12da856d0ad0e8d43063378491217342e425b50bf82360f8a85ec7bb0e8942ee34a8f00a173143c780452f8a5e17ca245c48b0912134a85bd05b0fa142d613981d289471af478044a18942131c251500180ca4002859c45f093d42c630585530a6942be1799098a15b1df43ec8588a15715a423f83e2a1531eec383435580aa01ea18cc57d00b20fc218bc31706aa0c62346c5470d1a168a853c04700fe001284cc195213142960ca827103a6030c851c74321431fbc389509f891e0fc284ec00b000e04ba84dc007026142662b0804d03a90bae02f83ee85cf0bac1a782e69fd701947f54137891a0faa099c137002204ca84bc64f203d42560cd80330381424e076810c8ea31f9c3a8458d8abe1632236c55703910c1623684d286030c141808360a1230e7c188508f8efa1f620d7c193004e093c0d7508d8c16420a336c10905c919a6334852b0cd9422e0ce90898afe07ba843c3991fe9421617c88090edf1fe43b750838aee1af4333508188c2183a83fc10d08ed41a60229068a0fb004c29a507b8ada0f861e283e08fd70f1402883e28fc71f8c3f5507985660d8283bc19d0af614d283ac7890e0141961fc9064a0e708442bd805703d51ce603787390ffe1c0a838c7d50ebb1fbc3ae506f8b16074c836c7890fa1419e3fe8758a0cb4194833806ea0d7416c3d05069878a0f84037878d20cf1ff43805065878a065439f878d03aa18ec1f1506386961dfc4028772a0c30e141d7505f870a0ec23fbc36707611bde37b87f6a0bb1cdc82dc7fd0f1941660c981aea0af1c3439d50558c5e1aaa829c41909aa109a828c4fb07521b12827c4f70cc21b0a826c6c106120a62825c149071a045c0b5504982920e44060816ca08f18ac30e8534a08b1a8431b86b2a08714141d990418f8a1f1c3c346d9873a13cc36c86c30aee0dcc81fc6ad0b5640ca81dc4f3207540f631286aea0771b6481cc39d0d8940de24290359fd21cba819c6ab0d5a182c2a68534a063066c016855505b6085c0e3502f800a1bbe37786ec8933018c24c502d8c8a1b0c815c4c70c1d40a628286b9204f200c3de471b8ff21c6a24cc4990afa0fca812c3a70d8d408e0ce8307042607b2810c53d035d407e1d186c088d711ac269501d85760d8280dc2b30625406624783f2a02f03b409a5015833600ec00d501388be134a808c4031ff11f7e3fe87de995b32b4269500fa0161f4a806c55700760f4a805c7ff0e71402616083309ff315cc1f7408d82a20232395cff90e55401e2ea8296888b1114802c6f90e61400e0f7857b0afe1b1a800c58107dd3ffe2bf81ec9ffb06740f74ffb81da04ba7fcc8050f793fde083810100353fd611882969fe716041f94ff1833a16040f74fef8462172c133470d8fde1c323cec8050f391f763f787dc9fdb0de43564feb8b0207b23d4c8050f511e7e39187be8df31be43cf474f90021d3a3d7c7c70f5d3fa637b87ac9fcf1ebc3e387709fcb1d943fc87249fc708c41494fe18aee199a14dc31b06b60a6a7efc19f03420d827eec23104cd3f6e20e84d29fb30df42e986ae9faf0e0c7e54fd58f021c8e40087229fa706d41ba82609fa31e043b1c8010ec53f3e1598fcd84620dd41b046ff8dfe1ea42424fcb855a0be23e5c7370f131ff439f46fd8dfa1e22375c6eb0f96147a3aac7e70ea91d4e40287529f93117c23b4fc78efe3f16402872a9f872034399c7c70e65200e40288029f830dd4131472987661bee40188050efd0ede37d8728876b0edc19c83b49f7f051c26b836702b114260a484e3070e05aa283c5090972141a7dec38307693eee2d9835f09a5) (ReplayFast.packedGroup 6 0x1222251d0df1dbe14bc0f6866f09123ba42af80c321a612441858ec30cd207ec83784a28a5f07b433784891dd2157c1e280c31d1a1c3c72c80e71dbe3bd4304858508de3bf43388eff1e02434c761819501be038470d8deb004a429c3798ed30f761d1429746099da63a3477a90df1dbe07b424480c30c123b0c8698eff0ddf19c484746099dd212240fd855f078a42ec3be87470f9a046c1f187930f761f5c86741ed9dea3b4c23881ed1cb1161e2a790ee83db030c2448ee90dde07b40fd846f1dfa3b7c86f81950abe0f1407080df1bd6386c012807f04e242940e981650e8243e43ff8eff0dda182400280f90b0d1bbe0f6848903f60654774855f078a030c74680e701be038470d8deb04e200940e990a70dde1d022c6c025214d07560ca855f078a16343e887fd0e7e1e3485f81d48c2f0e7c7e741ed81863b0c02b81ed07ea00bc03d82111dbd161e3f4861683db3b0c2448ee90abe3b7c0f687930f761f5c77a848921be161a0f6c0c321a63bfc1088057033a1224774855f078a0f8c85584791d1a0c1c0f681e70af642dc77d50df891214ec847452f89124264176852ea1a7015c10881eea19f12242af90cea1a31df43a346bd8d7a19a2867c1fb0b15432e20e8434a1070bfc1b0452f832a074c13582731df615dc35e852f2105430e06f80c2a17712242af87d90b1541be0ca827320dd42e6017840f06a942de135813302ca034c70d911308821e4485080c89fff13dc812430f833a0c3c7ff50b5a16e162a0f7c19d03dd422634a90c2826f15f409b4feb9faa0eb2061c0c31da53bde0ca827f03a5364e0ca81d499db01840ce830f21111c260ce870881873bd406190bb1dbd1ede0ca90b48187030c77a8d930e1e39643db848f21c91ede77a80c3080242e23d6c481098a1eb43fc87b68e1f11c477a4709860e3faa383c5612191030e77a8d930912081477483fb01863b7c344868f1dfe3bf467687d70f761c1c86740c39dbe3ba42448d9307f6030c1028ef71d1a11c472c80210e123bfc3878ced211f11bc77e4ced8a7619c42c6470f808a12241fd908e8e13441c87b41ef8afe4382061c4890b06089c85d84890b06088c77b8e8d00c2030c0b0c5812031030e2448583044e3bdc74682231b263ba486584a92196011424483fb060e01840ce8ced026a04cc00a800b01da03bc0b28e5921a21c24380817302e21df43fe8e1b0f2a1c3c8898efb0af607bc135828901860d8403f83bf1bd60cc40b08fcd079602d2865c04509120fec2af83c5060e432c23c83e30f1a1ff438090cfa19e4346022848907f60814010806ea19712dc0c18132a183430477f509f88020fba847c2050fae40a63dd870700dd3fce0328ff29def43446c947138e12423c2c5453fa11e1c22244cef7091215cc29f83f50e261f846c94ef98e0e0a943dd875e8fcb018c84f47139dea1224389806321a51f8602c83ee8e2b0fd41f74713891214fc1fa8ff91ded122e27090288913122486f8ef68913122401e8ee9078a3bdc2458d9300aa015c0298e8d1d86386c0ca856d0e2615bc2b88efb1dfe09fc220847f05e64452389ced30916364c76f8ef70a7e3ba410e83f50b46151477c848900a6386c02b8ec300aa3a3401e90cb04e215b40ca83c508821c4c3f087e50fde1df43c887430e2a0f940eb811f01911c4e22085a70bc5122e244803d000e3ba429f83f51dee33b477a854908e20f4c72c8469221215642ba856f1d863bec0ca8ed303f209cc09d81d31d1a1d0c02d87ef1c361c4c22080c700fe37ac217848aa2133ba429f8ef50912001c77b854907ea11a41e984711cb200f467685a303e23b7c1098ed31d8615b409d8e8d00b6386c13890c90e7e1ff43ac82a5091610bc21691091bd51f6e3ff87da89133bdc86f8488a22b075c85e83e4a21b00bc10a807a89133ba476f84891de918fe3fe870e891314fc1fa8ef7221a364c77b853f08e2396431f85751d863b4c0fc813b1d1a156402281950ade3bec13981d30e861fbc389854907ea445401a8deb091205940b88e1b00fe030a244c53f07ea3b4c6c98ef70a9218fc2ba8ec308e2396409d8e8d222a002c2948ced0262122400483d1083e122a88ac1f9222918fe7698d9321a63bdc29f83f50a92168c1098ec303e2011488a80351bd6038c0048ec31da605c484e82ed0f9a1cfc3fe87590c7e036288ac56d008a33b41e98469091610bc2168deb1df2093488a8e1b04e2432488ed067054944560b891150e7e1ff43ac808b0b4b036413582a48917122c2d284d2a22b15b487ec1950f9a074c176826b025e005406c50e582763a32871c19521f943362f187470efa1f923b9c8050ee60d2a31fc26b219a4424152453f8a7e18fc02c8d9300c6438a31fc53f1dd218fc77a80571d86014c70d8ed300aa3a340708deb21ca433a883c3c11e0143960738025220d18fe29f8ee9222a3b0c2b68d9321ca3b4c02d8e1b007a07e4864873f0ffa1c04037863f1de943260ca81f9219143966c98e8d1dea18fc88a8ee91d8600f4872911b80de15b41e287090e0e1df43dd87950e8a0f8c08d87cca233182c33251159b26445477a511788824414889511580c2434a889c56508820f82888c19d1fd5443e85180c68a7f14fc6c98ef71dbe44342098ef4a21b0874885c02f00f544261268ef8a20f15b40288195078a)) (q (ReplayFast.packedGroup 6 0x3b403f8271078a10e406390a10f221d0c1f281d7023a001401284710fcd394683d80c3042a11bc78480e50dda011c0708e8f1dea01fc13887fd03a610e43c48eed0fa214ec2c4866f1ca212da83dc5610ada3bb2786cec107ee3b1a784cf0d07ee3bba747cdef07ee37a23fec2710ffd085606182151d1e387210ac02f00ae1f3c03d82150ff93a3e06180e51dc240ec3fe8e8f0a92087402380e11daa37b403f90731dd610e47628f090ada09c423f80c722060f92839c5710d0e168a837c53707a53a4674280491d163a4474381fb1c3541965a6811f16cd414e2b8867d2231413e7718ebf03f63b3a826d0a1000941261e9855308ed16463e8858f8b22144c2c7504581ce009403f902ea07701641f6500380b21f3277dc4fb02f137ae20e808c985333ac26946ed9d220fdc745429b873e0a6a22bc35b063510ee379874481cb00bc072424b9c261bb43c8877b08a505d602587930f22428406280c900fe09c46f240ed9dda3b040fd8ed081cb015406183ed01ca01ec0f88215043a3b3c75f8e171dba15b40248271087237aa072c05500f601541f680c303e203b407080e50422385c7718edd0096157c21c8ddb07c219bc3c8877b1dc2115c27e84b681cb07c4087822101ca092c21c8e1d087605d42878e2882eb12dc61483270d121a545eb81331c4e19040b981750d8630c221dc4fd096e1a54714424b9dda38647608ed11bd2158421d804904e23fc403f90e30e861f1c1c3875d02d60a947e2824b1de31dfc1d840ed83e201541f680c30ffa3bf477f8ef50422038407684391dda3b046f48ff10ac201fc3c487c708de1f440b28eef21f214ec77d8ef09bd7074c3a190a1018e01fc0708de683db12dc77040e583e203946f5900303da13f433784b71c4137ae75e903b1d1a37ac176901683db07b46ed8e1e83db07b470d8ddb1d8d40ee0f683c51c2a3af46f281950dda3a3403f80250f2a0bb486286f4a043108422940ed9dfa3bd407283f703da3b1c0768deea007400c70c8e131dbf3b7c376500388ae1e843c4905b20063bb43768ec6a0073fc476081ed0abe0f827f8c04904e215840e94fcf8ef6115a780c57907e13bfe77183f71db93bf670f83f71c313bee33885889deb3b441fb8ed69dd3157c1f08edfa0d6115a769c04904e2074c85180c89d87063425b4e8d8dda396e85e873e9cb3143c34884b69caf394425b86911de539462878ef29c4710e4076c27100fe15b43ff40e59c3237a403f8ec11da209c402480e5018e03b485081350e860bb40e8469d8d3e182c34e4e2183da387476a8ec51c3715b413887f98ff21bb26edc55f0b1e1f443ea905b0ef60f84229804b0842376c2118e211c17153c1e94519873e0c4a072ced11c323b0472b8de9032a09c4024802500fe031c38890a10e8607440e982ed0a3204d4072902e813f027c00d4deb83da394c7058e51100b1e4c2b682710ff1200621c84371c451ffe06390a303a51ff677583f71e051fe63ca90d103a51fc62bd81ea8fdf443c0eb47e985da04ca3f3ce5b07ee395a3ecc5a721991f3e2c083f08f9b15cc1f8456b8ad641923e3c04921491f161d1904c8e1f158438747bb833a400a383c03f0e0d1ee602190c88f6b014487947b3878a42aa3d3c19320411b6636c903a8f4b139c822478b889a414a0acc14702b1059e0a4816682db05240b641b3832606ca0d6c193035906c60c981b082b7051c0ad415d828e05720aac14702a9055e0a3815682df05240b7416b829205aa0b4c14902d1075e0ca81d683a306540e843e3878a0f8a0e9c19503a51ad635086b48d771a8435d46b78d421ada359c6a10d650f7e1e283de87cb0f141f246b98d421ae239ac78b0e691c7e3c5871e8efb1f1c3e2471d8f8e1c7237ac77d0de91bce3dd86f28f371f9c3cd47978fce1e5a3a4c7e70e911d963fc87648eef20043bb46f190021bc23ccc8010f311de640287788ed720143b5477b8fde1e92385c7ff0e151ba63fe86e88a3f1f3c28f44c58f7213123bcc7b309891dde3da84c488bb1e9c22e434b8ef60d2a3bac77706951d363bc834a8de31dd41a5422f8e9a08ba002c6f100091ba637480048de71bcc00246f58dea00123c9c56d00a210e41f0478d8af20faa3a3c04b22251cfe02887cc88db066c23646ef833a41ca0d7c541035d1bb6028907a8bc313b482440f3829e03ca11dc19f047507ae0ce81ea83d306740f441638296058a0e4c19b0391071e0cd81c68387066c0e141c5833607120f3c19d03cd0afe0d082be8383066c0e04179829a05e2187c061061d163603085e089130e8c827426980ca3fc20f6c04b00a2384a061c0c31dd207b402582688813117c24d40c3818612242048ef48913030c244805507da123c77a4269a186386a132c26506a209a2244c0c30912015c77a86ed0b1a07b2376c0c31dea122402b8e8d009e3ba42c6c58108120fba28ec40507dd12267468ec31dea030c87f80c3091201340f684a31dfe15841798ed303f642643a3877d0fb21fc439f86ef0ce23bf428e87410ffe1bb42c684731cb11bbe86f858909111636061819501ce03842c68dea8a3b122428e86ef0c851cfe061840900b211e41f6470f83f641ba304c0590a5f15e41f744a38812123418c41ed891207b429784a307ea3bd42378efd0ce24302251cef51da6128c77f81ed0dde) (ReplayFast.packedGroup 6 0x11c47d74ec18fde374c00e802300423c4c7418e958432152c748c2d9038d3a3670e87469d17159c3dc4e8780c63fe2710c565003e3882742c2b3062939663f78dd307ea0fe47c88faf21d2019472c417182e23aea72cc4ab0f99395e2b984030d1938a6037907503a5389e2b28e21886e41a2709ce131c423ecc3f78dd31ec207e40ff8f391ef63c4c2c680371bd337a475d44078ae61a5c20385a29c4b1fbc6e9813b1d761f947d74e238fde374c09d8f7b05b23a0a710c7ef1ba608147b04e1f88060f4a709c7ef1ba6384c78981ff1ec138763f78dd31c330fe47d04e138fde374c7bd8e131e7207e47b04e1383e21fbc6e98f61040a3ecc2a5858d038e3aec16c8de982763a0a12ec2d504b91fbe07087ef00f21fbc0f88f7b04223ce47b08e131d76013410e8fb30ac2085c7898e09004e091c3d387370f120854725805303a609cc7da900b0fa637a42978f911f42385e1fb858a8fdf3e847048faf0fde385c017840f00f5385e7b0803d00b2015c0298f911e72388c72547ef9ec238247d78f7b005e103c03d803d00b2015c0298f911e72392c21c81f303f601fc7898fb30fde152c34b82ed0b460cd42b783c10c05384e7048faf21723dec7d78f6103e2085c10e82111e263ecc79c853d048e15846f7873b20161d743e98fa10b160a941fa83f704e63e447da848f0f19383e85a83e08ffb01243fe4def804e091c82c4de99f5e379629d846f1f6d378e2aa81c69bbf0a94838858e9bb70dd47ee480580ae01ea3fcc54b03891fc680587d30b151fa621c8ee88f8f3ce42c68f7a84bb09740e047958aea152c87581eb038e185c0e247918aae071a3a5c55703891c462b081fd03a51bb62b6805104e610dc3fc46bd8abe0fdc1f0879120b61dec3e88e8a84b70a3c089c57b1ff903b614787f0819305940c740058226032420880048193032400283f5018603b421c804b0d7a434c070825b1e1e37bc2b4807f07c21e4485080c704d61bbc78582751dad096e07680050d7a032420780c30872012c1fa855f07c21e4485080e11daa37b403f83e5018e3c1c13586ee810b096c2d780848d7b00142078ee08b230e5c1e1451b8a061ddc3df43e580961d1c13a910486330aec840424b847214d20ebc2750bc50216042823a81930324089c005081e3872064c0050192103c76240c9800a104400283f501da030c3c9879521a21e44850856d009610e41ea824b04e203240eb8113022e0f92125c005081e3b52089c113019103b60768004841305940bac4fd031d044e0b287e903ad03b620784051dd503960248804818b1a0c35e40258b5642c2002c02500ae001488582111c2d00160128057221a009402b910b018603940028025018a011c02b87cf03e2084476e843900ea03847708ee30abe376c1f0866f1cb1031602b910b04223a22012c0c301da400c0128e19018a20042b786ed1c2e387434b90e6818b009407690031c320014061824b08423942012c0ed0b060014072806901860c642c883c50872012c0ba8e85158e03846f1807f04121d2c38e87c7018a1c44850879107c20f7c28d8113205e00940a147c7809610e408c83df0f221dec8108e5082eb1644061843901ca001407683190f261e5486887c701c205d46ef8c250ada012c23f811f03ae09c476c854920e5377e06180e5000a164421c87c701c205d43c9879521a215b4025811703ae09c476747c78f261e44850804b08723a1c13880c700fe03846ef459181da400c72b8eea863307c410e831908723afc0258e1b1d9d0c6610e90031db903b600280e501da383c7098e1f009a158470a81fb0f8e2b2418c811b0306364c70e84b70f1219bc2c847c781da088470e90891c511e3e08d83e281db001407280c3207638841f280e10f1e10e47768ec11da237a4076856100fe2b2408c87c68f1f0f940238ac701da1e3c7638de31d7a157c03f83e10f2242843bd80c5018e114c08c829d0842108c58f802f1d92171c1e9478f878a011c0ca907b0f2605d43c78795022e044486881d704e202e46f2902f004a394c2388ed49c4340ec00280e5018607c471084391dda3b0476885611fe21e243e8858b0a763bbc2378eea9c430f94023822103e201d40708e251c420f7c3c8905b0ef61f447138ec70abe3a2e229858b084241ba713ce8d022e05d2710c04708fe38847138ec71d96157c34483e11cb312dc3c884fd1f9d389e746811f02e938967768ec11da237a42b087fd80fe1ff21f2ce8b08723a4218ccac90232283210ac27103a500160618005042a384c02b87cf221a3bf210ac0e5000a383c10a80c3009a0c648018e190ada152472884211c4a396434b9073096e439c71384fd0ade11fc40083e520d6115272cc0051c2d389607280051c1e030c10a83190ddb087470b43199dfa387c02c83190ac200bc2378e2700f63894179867103e214ec8569098800b001402b910d000a015c3e7802f00f6084477f80c2800b085407280050dda396434b84b7031a0cdc74a83348fdf15b413887ee9d2b0acc237854908e241cc1748e8f869a0c6a72ccebf042a40ec00280e51cb2038474a8e57018610e41e28e5908e23b6c0ca804704e2379c72a807f01ce009482680c69ca300bc3f3c54907a51bb6002821d042a39647734005a076085407280c30dda011c786819520f639440708e8f1dea))) (q (q (ReplayFast.packedGroup 6 0x14da03ec07d017a1d340eb8f9101d605c47bd82131e7215b47b0827d0a2a1edc21f8e130fde374c1d5859f00de1c0c380900b0f121cfc0e982ed053e40240d6451582e2145407547b782e23b047bd474d82e210347d747398ada074a29bc5371c111c2639c8dee8a2b3c4c10c8f7a887f05c43f787b71ba505c63f78dd3087e3c4c0b880410086011475d8f391f221c247bd417182e23e4403e80bd0f8e075a0b8c7ef1ba605c40108ec882e31fbc6e98fb307f6157c28a87010f12416c0b883e28e2b017412d417188f210fc78980eb0e2a1d3475d8de91c2602f479c873f05da04cc80b81708e9b03ac709811b1ef61cfc1058f388e2b384c05e805d00b63ce475d811b0e7d097629e80230e061c0480587890f4e06c43888369045609720b8c1711d051af601187391d1910fe3f78dd30d7a3e44022843f1f651af605e86bd01ba382235ecfb300fa15e405e805f0e2a1fbc6e98023034603ac7098f611d1a089c111873d04b642a4183806f00823aea12ec56100861c4412e8d9281d703ac7b0425d855a0e2c14187550e9903ae13e87ef1ba601f405e80e91e72010c70980eb1e26008c0378703201609740eb85371c123a342018fb284bb09747c8453781ba02f212ec07d0a6e09722abc4f30d8514de0758f1300fa02f40748f390fde374c021843f9c26096213ec0bd00fa0fd40eb8e1d1f21075e02f852e81d701f43f78dd301d6075c1fa852f1c323e420ebc0eb00fa075c7c885790a5e0fcc2548fae83af3dec03e80bd01d23ce42b680eb0fde374c0218e1301da388c16c8ebb1d0605c487e87ef1ba6008403e80bd01d23ce40218e1303ab40a43a240ed8aae00ec0e340eb8fde374c03e80bd01d23ce40218e13000e017c02d8f911d7603ac7d983fb1ef6388c0e3853703aa19bc19b83c11f7103ae05e805b1d76001c2a58e23038d03a602e80ec817b3b1c05e8f7a81cf00cc0e240bd9d063ebc3f78dd30276392c7128fb30fde374c010803f03ae3ce40fe86bd00de1c043c48711032a15846c9827d017a3e4403e85791d76018c80c40bd804200fc037870120b61c0c1e2906907c610fc05e902f01ce03ac07482f91fce1212712c7ef1ba600840eb8f391c9600fc74a8f1303ea38947c8856d1ec208543a290a91c3201ba74acf610432152c03e856f0fde374c01081d71e72392c01f81f91c4a3e447d7856d0d2e1ee42d1874507ea40a26f2c0371d291f56030830721d50b4601b855505be071a0ebc7ef1ba6392c01f81d703e20b443ea8f9104b237923eac07d0af601943ea4e8d8a7a37ba6f2cde91e250b4612e807c83af392c7b0807d03ae09767d985f91f71075e3f78dd3040a01f42bd803f1aea3dec0eb81e9222243ac14682891f22004400382591e2637941b082d1057e14940e341d79ef61fbc6e9820500fa15ec01f8d7506060bfc0eb826b0512078c1b0825d1d1a00ec7894e8d803a1fbc6e982050a7a09647c883ef07ea3a3212ecf7b0fde374c102803f1bca3e441f783f504ba3c4c011853d1d1b01bc38187052152402c3ae87d703620a9c2c782c1075619bc19b42d58f020ec212ec7ef1ba6097416a8e0903823a2c11e8ef89c1f1d741524de58fde374c01f82591e2609746f28e0884b3157c1fd825883af0bfc181807d0af61fbc6e9803f03d6003c00380651f220fec2af81d71e260966011853d0e25075e6ba81d71bca382412e82589bcb157c3f78dd307f6007c83484391f41075e0e081c505aa148c11d836080fb3ed4709807d1f66075c7048e0f1bca3c4c7b087f18a7a156c3f88dee9d17007c01f806e9bcb379438087891f6a384c3f78dd31d163ce402180c71ec13a2e6f290a90fae383c7da807d1f66156c709858b0a6e14ec01d8fb71ef60b6c10581c68e13082c3844de59bca3aec3f78dd31d1600f402180451e723e440b08fae9d17383c3f78dd303ae382400f8e1300dd379670787ef1ba6075c704801f1c2601040378faf21521f5c7078fb500fa3ecc2ad8e131bca162a72cc01f0ab61c4e389806e9c1f01f47d986bd8fde1af46e941d780fa3ecc3f78dd303ae1af61fe8fa08a2b384c3f7806f1ba5075e35e8e130fde374c06e8e4b007e01bc06e8e4b1f6a01f47d9855b1c261c0485487df0fae3d842c585151da2075a0b8c7ef1ba604ec0b84de984163dea12cc25906c11f5684f8fae8d7b3ed47d086bd087a037472546bd80fa3ecc3f78dd300463c4c0108e8308ea3edc29d86bd1f223ed42ad8e130b161f543bd8453084240343e3c4011f5d1e5616c810c8d7b3ed403e8fb30ab6384c3f78dd307aa01143e39069003a00847418fa10f2a1af429d841508e63eda3cac55b086e383a03ec7ef1ba61e547c88e191f6a1e547c88f611c2601f479c86ed1f4101f67da87951f2215943f78dd300fa384c6ba805d0c7e3c4c0118de88c7f00ec31f4de9a0d21f1e21b8fa08f6f010402187c71d751e5603e805f202118fe1078794818f159c3db407d9ec2384c7da87ef1ba6392c01f82751ef63b04765878920b618fc7458f390aea084c76880c700fa01fc7048e8d1f22019488881eb06060a5c1188de902be00c405a84211f42396403784530ef61c126f4ce4b1ef61fbc6e98fb51ec23b2c3c48e8b1e7216346f44ed1887a3e82765cf7b1d821fbc6e9803f1c261c040378e1d1f223894764ce831d8f) (ReplayFast.packedGroup 6 0x44561fa83fd03ae350a745c4d1086a356c12685c506a60d7c1338e8b222a0fe4893c3cd16354456022814f02a235541028259202a030a745c0450846355401d820504b2030a6adc24d0a72171400e835306be099c268814b06ba44540d181930a8207fc6f78737224e10d474583c5008a1c241fc8d5b00720ba465f82c7130a2be404980f70dd13a2e034801d1d160fd407181d70bf23532745c1ff0a8237bc39e90a90e761c3412687091d16000c04d8423194a34fc20181d6a24f07fc2a08def0e761c34126801d224e026c001870907ea01a407181d70bf235741fc8d4ca25335041fc8d50a24f108c2378d50a24703ec65c51158a7243bc2fc8cfaa0cf05440a6828f01b1395e03480e28a7317141af83590a720a4c88a8e5703fe00ec8334e57a22a07c41af83590a720a4c14b84cb09a2133c7dd85c5001a0d4c133835d2246449c62d824d224208046388c690aea15242c681ef0a6a318463c860f0d1a395c2068c6b093a31b423f8437165d449e1af83590a72037c14b512381be31d288ac53904d6171488a9123224b00bc62d5123849a0a943ad900b035e448601d802f18c544561af83590a720a4c13585c5003a43bc86690670a824164887ce0f0e75442e183909ca0cf00e465987dd829e053409d8ce9198e0c1c09745398b8a0d4c1af826721de4334885910f0fba318c883853920ce339229cd0ef221e1f748838c6306a60d7c13385c52216433400e91150a723ff4890821319d1423e271908ea243318c1138307198e04ec88fc039196514e62ac85810aea33ac67880450a720fec389511582a2053454c827501b23272883cc6303e243dc10281eb0aea33c23eed10f21de1f740f890f703fe08040f5857518e11f76883835306be099c2e290ef2216169c8668541035e1cec3ee85b708461d748868151029a03646525107a21e0d4c1af82670b8a43bc88590cd003a320c62d854103fe416439b8789220e44546428043018d44566418541003a07fc82c900b0fa644546488213191144562ad858b07f6322c647803902c2444e63f813b1901441e1a9835f04ce05440a691071531443e01785c4a21b09d4152510ba19a33d4885802f18e9442e64a801d03fe06bc39d870d192a134421a8d590846134426584cf02a205345748a23013602e406c8caca21315d40f5506784e6159c02182a520ce074a883c27501b231f2866d107219a324a883c247049a33ca881d10304ea09c4686510389a2132c2678c9f04e632b287fc151029a03622e2c35306be099c26885c51a42321c877843519ce093c44a84231a3543be0a78151202943960a7815121dd1716872814f02a21714124824d21fb40546414e2982a2053406c826b1c5143be0cd801aa1bf0e1c1d84895829e054444a801a8b8b0d4c1af826721be053c0a89015003643bc87c887500f221d4298852d0a66053c0a885c4a1f343cc20890f7a1ee07cc0ff8c64a1ef33940fc8c62a1e743cc10081fb19c943ce67881f31a1143be0a8814f0036149c26890eea1cb0d4c1af826721be13440a781511926342c00d819b0a4e33cc12381f310ea4394877c43507a54396298852d0a66053c0a880790b89438e1f790e1880a100c11150df829e05440ce801aa1a3082c69850cf829e0544445801aa19b092464150c9823205a282ac37920a9431604b815a8b8b1684111819b003606ec29a45bb8b76171429a50c38db63d82860c6db06fe41343568619214d42fe3b78782a17b16c426950bb833e067414850b989ae387285bc1230252006a85ac4e10d42051c26b8776a15b117c25250ab846e0a5a214c4d50851429e2e185b90a69429630f862d0a69428e27087c7204e140a850c4dd09c230623e3c38f0f8d427e3cf8502a13311d40b1508f82da42263958502a0f713842718a6ca0e31b74312904ca0df076414a506b8b5a107a826c37f0d5540a61b2829f205115562aa81c88533193427b86c2852b0a641ab8294a05308ac12a50218daa40662f69008a02f1bf42625009874e1b12803c6fb0d6d401623380f2a0070dcc3564fb589de0e543208fb49fcf0e5427786b89f9f0da40d282ce9f7315440e24fb7847e0b227dac11f02df1aec7e1816e9f6702dc80347578eae0a0a0f3c06103cd070e2a881c29f5f193c3614fa18de21db417a47578e661d5a7c8c34905953dee2aa85510d5d1f1e27087c69ec30dfc3564f39869208fc1654f1b86820b2a214c41908513c4e36e8f0f8c4e1aaa786c63306353c2e2ea86b89e1316d435745bd8b7a14d2764c4e71d913c1e1c486b6890b1ebc2424ecb86fa3b2a77fc0a70142006a77ec1b5043d3bd615982e49ddf132421a4eed8c66160c33a4ee989de1fba771c41908493b863b7872e9dbb200c35c4ed983ea3c6a768c6fd0ff53b2e3708eba9d9318dc35b4ec788be1272223c419088d3b0602e801a9d77172c3564e958b9a02bc1334e83a00a111a725cfc302d938962be83ea9c47177c35c4e1d81f6056270cc0c1088d384e1ad82629c131bdc404448787ae121a6f4c6410d6d374e08d82f88fdf0e3c3e3c6390d6d1ede06982968f5f1ebc406474d8aaa070a29bc41f09a5145601c8e0a838300dc0e0443f821e18cc18a427d83b20a420b8c06307d903ae2a580bd805a071203ecf610a2a01f470987ef1ba609f421f87b700de1c143ae82a9048e)) (q (ReplayFast.packedGroup 6 0x2c741e6801a813b128c12c81610b4a32bc29c4041829e0544020809d202a318a04ec4a30082316c0b08c6b04b2169429c835f06a6132c26781a3048e098404e81f121ee31a42c681ef18c2129463c847f0bea2cbc21b8c74813b01041a9835f0346098462d84a3048e058463582590b4a0d640a8814d013a31d421b8aa105524494071409d894614e412c81610bea1692020c539094609640b085a509a2053c26584cf02a201041fc9129191611c480a8cbd185207fc123809d051e22562fa8d46851f05440a6910d054a431c651409d803e1d6c385900b013a03ec0d64041894609640b085a5029e05440208c8b051e07fc87e47dd886e3252147c14f02a243f40228539004601bc382877b051e326a020c0410fba0d4c1af81a304c2352489388949a930d4c1af81a304c2053c0a883d100360f2c4494d2b8a8635223eec4a304b205842d2853909a2053c26584cf02a243bc6148d2b21ee06743ee911f003534ae710870899f30864695428f886e114a020c01f094609640b085a5048e0104380905b21de134426584cf185233a4022828f042616340f78cc70f6633e2147c04521ee33943c9856d1c523272020c4a304b205842d2828f008a010c0208d0319aa1634695428f8946091c00f825902c2169403781f9051e340c6758d2b0b1a37943f8ccd5027632f2147c4a3048e09640b085a50a72053c0a8828f08a61e8482d83e10aca4054384c5f519e90a3e25181f9048e053c0a88437087240546728cf5220e0a3c64e45a5992231c46aa8d43008a0fe400f814f02a2053480a8cf103fe091c03787090e0a144c3ae906908721694654416184b21fc48088c7102a2053c0ce801b0072330409d8cdb02c2357a83ac13b19b5419e30c860ea0af132c746c5111a1f052c0a6818e995f17ec63d4c9b8bea3252647c06f20ea031a3f8d01107aa0964251814f02a232446388d551a12007c0fc80430fe235ac80a8cf101c6445438485131c511fc602181f9029e054413980c70e861d741528247202a33c22adcc851a1a340c8988c9e8137415c04d42a9842631a212dc023003e320a12cc2a904b20fd42ad8c6d07ee096c635455b84b20aa41fa83fd07f6096c69f42a9829e054480a82590946052c0a6855b18b6318c12382011d1a1cec637875d05520eac0c7850f18f5156e0a78151040a0ff41fd8d51191a35640618d3f048e3a3439d875d054a09cc682819d02c2006c66b8039027632fa12dc1d701c509662518d0f040a05440a6855b003e323c877825b0abe011412c9069018610dc21c8cf5193a38a406c828f19c9096e102858309a2132c2678c290d7a1fc4021803f0082351c6818ca319aa03a412d8307044d323e68784a30ab6053c0a88c8f193640546774c9b840a1af43f88043007e358c6839067194d323e29c84a31a1e156c2c1814b029a323c64d860521de143c0c783c119d1326e647814f02a217dc80a8cfa991f08141238e8d0d7a1cec01f80410eba0a94135912f21fe326a2adc205191e44cc89b8c830a7a008c89a90a90fae162c2ad855d08023254657848d1e0144d60378041226944de1029133029e05440cd801b006e31fc09d9135a25e3202899c14f02a240546418c8b04b3011412c470f80a21c3a898c07f08820f92890c2011d19343e62d84a30a72053c0a8901518c608043f88c750bee31ea657c205193233e435e87f1008600fc6bc8d0f20ce32ba885d10b0af615dc687510b9af215fc6864d5b8b5641da692c1f719cd128e8908d1f094634946ad802f18cd356e10181fd19ce345467f8037196a05348858d5a9a4b448468f84a31a4a00bc63383fd1a3544be0a7814d091e04c2692c4a3005e448468f84a32262007468e8c67225e349403751318a7a00ec6734d258e06402c00e803b1a4a339a897c14f029a011402180411a3233fc666848f02720c1c68a44a3894634723e9c1f1040634547488ce68947448468f8c87029e054468d801b033606746738cff004e14f42b081f70946162c3e9900b1a4b06c4238846f196a0b1c69244a38336339c87a835306ba0fd41fe83f718ce3464238846f09460fc465a82e91a4a349c25582c70ce2237a896c50f0782063a87ac14f02a243d2892c29301b1448629c90cd8bf634a22e2c40d0d2e168a29cc5c50a72347401d8039190e3484673824f196a0d4c1af826709a20d7421a8d1b084611bc69282e9058e2be26adc13b199914e62e285391ab535ce10c8d309ab7007401d802f007243346798c73198607fc6ad8d61027633746b98d690f4e1cdc3c4814f029a42740988d3105da123c1838d450e7e342a6b9c01d027633743f28d45008a01bc1fc8d569ab707fc381900b20b2150c6b9846f1ac114e62e2802f0a72356c637500f80fe026a29cc35306be099c2e285391ab6449412684d1005e10d4636842301c644848078b1b03ae31ac1fb8c71225717e463d500f8a8210342008c7118d608042af8e17201e06ba6adc14f02a240546ad80690b8a00748668c830a8207fc89590cd20b2320a745c04502a2053406c828f190a07e42b68e289ab7356c12680690b8a3a2c2118d55007608140618e8d22571cec3ae82a504d643fc0714e8b9d16134421a8d5b00d214e42e2801d06a60d7c1338151029a038c8958d551a7e08140eb83f501b20a3c68280430ac238a2895c24d224e) (ReplayFast.packedGroup 6 0xf8c10c811f023a283c4ac8093205d10363ca8c73003e010c037870120b61e2412e8c791956053c0a885611b26405402f805b1a8a1e3c66e425d8f2a31cc00f8c7918b20514679840d1ad20ff4101853d18f6342c0218e5900de1af412e4c7b98f232ac047805d0a7131de685805d000531863ca8c73011e31da206c54909a2023c21a840d18c20f4a206c40d1ac11e5663c8cab011e1e5263cc08f18f231cc63d84391a8a016429c4c7b98f6342c05b84d1011e10d41af835302960d641338d21052209c44d18b6d012e2baa63dcc7918e6023c02b853898f302dc0478e5698ef134421a83f907fa35146b485491c3e318600385388fcb0fe41fe8d451ad21f946b047ff84fe159c21e87fe984b13bc0b6479580a614e23afc05f21fd1c3602e80d88e171c2c3ca800300a60aa402d805d00be052c1ac835d029a1c341fa91290ebe063a386c7950e16000c02e805f00a60aa402d80b70e1a30946304c759a3635640638d0498c3052c265814d031e316e2588510984b052c0a685fb082a143c0c74acb8bf62af2564cd1b086e346255ecd2903f23442506c11f15951c36265835f06b20a4c1ae84cf029a2af42a285fb20e61b1418d84a5141a1c3455a8ac9146a2d345b39065159719046704ac9829a177c5fc8a71184a2f4c150811f19992ad669181f91a1928365538a0d158e2b2c55a8ac90bbe3ed255ec35f06b20a4c0a5814d0e762a9c5068977157a2b1c1c28367163b178458dcfc707612a7e5638aa70182283254ccca907ee328a48dc7d1116f10f421c8d468fbb1a3c25b47d189a2132c2678ca5195a10dc651479580061e5402b80e28f2b038c001805900aa0d7c3858359052e132c267814d0f2a127468784fd0a2217ec37387dd066e440c3e88a091556046466c47d1899e43cc81882d908ed1e5600180550e160d641ae8d0f00e61d7e28786050a8a1a5c839831b06691c2e00180070e161f440718d0f00aa015c3ca875e900310e4554479588e21e523f4c3f70fd11f7668f8ca11a3633fc68c843907ee3b7a3e8c5f720ad1c2e2fb84cb1d1a000c2fb85ab0e151e562a7835306ba12c423783d305d217340e2475f86b20d7419783370d120c6a39dc73b19fe0814684473b83f207f468f470d96d630041508cff039a2f62385c05b00ba004c1a9835906ba1aac3478337066a42942bb831a879b13bc7748fc320950aa6001800718ce0a3c62e805d05520d4c1af870b04ce00f46398c5b049a44ac6328c6706be0d6463a829304e60f340f884a28e1732bc15444a384e6447406342a980060a3c62e805f18d60174632856d00b6318462d8c67007a004c63881fb055209cc63a8c6d07ee1ed463c8577094616ac8588c770a76385c3e8878920b61cfc1f18c6905da11e40628c7a8947000c1478c5d00be31ac6388c6d07ee319c02e8c6503f6316c268835f06a6052c0a6826718e610d41268423153e2c6c1128415225a181a154cc5d00ba31946338c7103f6017c635856d00b600f400981d30e861e243ae87d1055231cc06884a30e1631b40fd856d1c2e1bb429d8c7518ee16ac2bb90b08e1731ac1fb8c6c894731846328c6b09960d641ae84cf18f20c6c252847f05e62d421e6c7f921ee2a62154c24d05490a3e05b80e282c3053c0a5802104b61e5463f40998a4e006a001c00302c202620d6c02d21c905860ce828e8133058404c409d89a2132c2678c8b048e30a204cc09d06a60d7c87782610006128c29c81ad0552440c2fa90f3079a009c12385a522421cec386854f005e026403c83d30842403c651802f21ea14722d2cca904e234221e6cce504e23272154c4a3035a0d641af8291013a0d4c877826100060aa4296888b048e147467542a980060a3e0a78151005e006a0d6c35906be0a4404e90ef0006128c6458c8518fa320c0f982710359096636486aa835b053c0a8802f21ea006c1f7807910ed0276877809d0006128c1af814f06b205440b08291035a321463e8c8303e610e41388aa9116e01d400d41ad86be05841a990ef04c2027400184a30a720d641af8291035a053c0a8802f0036096488185f521e60aa403c8893051e246a154c87510fe0a3e123843919390966459807921f221da0d6c14f02a200bc00d81ad0bea440c44588b7048e20020d6c35306ba0fdc6788d5f08de11c41238d6d19820ba4163888c82c3037c001409d8006053c0a8809d033600b400d409d9a0a323400184a306be0d4c1ac82610186091c0f980df052232941388a9900ea433a04cc14f02a221d400d4003894609640b085a5000614e42fd8d5c808332fc09d8cd68007010404e83cd0552112c251825902c2169429c84d106be053c2658359099e05440a690150bea1f7458e8c291a8e07fc123828f087a1d6c3af8ca30e16402c85480d9035a01bc1498003033a026400d80fb007232f258ec4d10996133c0a8814d008a10dc21c8cf5195a07fc12380d900de09ac77c47dd8fba322a1e6c14f02a2405412d42a9813a05841548c8b07f2128c12c85a5079a159464a8e8b01c50f3683481f903fe32146418c891bca163488942a9813a128c12c81610b4a14e41af814f06a6054480a82610bea05440a7901509a2132c26783cd1852351c0ff8247051e0aa43ad9129201637bc2378d2a879b17ec0a8814f202a0fe4154824719f50aa60a8814f112e)))) (q (q (q (ReplayFast.packedGroup 6 0x327a1f1c06702a2052c05a825f061203ac6738ce5008601bc38087890e0e0f8c38843e987be0584033814b02a2007401184330b0e02d4200825f19dd0f8e0ea826b0ebd0f7e0b0806900ce0f7c00e8023004210cc0a58151016a097c659858708e210521efc3df006a019c69f843301d6011403787032016019c0a58151016a08f412f87a701850f7e01a80eb07be1c0c0378045007e037465143dfa01601a4075806709a2052c26584cf02a210cc2c380b5082a11bc11e825f0f4e30a467b80450abe14ec037853f1c2d0b663d3905d07c107560a58151193a06b6219825f01690586075800305b2395c02e816107be06b46428d031a1a388468241ad81d6000c72b805d02c20b641ef81d5035a007c0108c871916325463f870f0a7611d464b41ad8ac2000c01e80eb00de1c043c48711035a09cc68c8ac920d106b6001803d01d6158403787010f12364c176905b06b2016c2658d4719be358c3da83e31af211e469986890cd206b436241d5800600f468f8c911a1235ac00f8c8e82c3019c2d580031cae016c02e82d9007a07541f480d102c10fa6001801300ce153c29a41d581d615dc1f48d431916340c66a8d3f1a96007c1fe81d5215d0fa60758459003e156c1f48d0919b61ed46b7455b8ab20fec03787012152416c3eb858f0b1614ec2ad8cc919ae15ac670455b8f6635942378d7a88b332446408c8519320fec3da41618006001c22c801f02c2322222cc0eb000600f416c8e5700ba016c03385f71a9a11641f48d092236336a29cc78f0e7d116629580670bee16ac001803d01d6132c1ac83fb0abe01bc85487d70be6162c361853b0c1635f2206c5f7196100960128d6c87bf0f7c1fd83e987f235521efcd4307fa34fa16cc00300d207a602f80e281d7019c0f881e901d60fa42a881450006001c15381c705b21cec03083df040a41d466043df83d203ac39d81f107d20514001806107bd0fa61f48d1f0406339a1f4c20503fe33c2075c1e901d607c41548c6718e205141008c6287bf07a40f88ccd1a3e080c6738551028a000c00387d3027632d2153cd2f040a34520f4c1f1054e051400180eb055207a41ef805d01c507a60f48571081a07c42a282a7028a000c00381c709960d6426785f50d0e41cc2fd870b0d8a0c7433483e90b8a12720f4c1e9081b03ac0f882a7028a0aa4001806100c6016c2fa806d156a000c01e840d03f2321c650827f00fe445c68c440d8ab633fa201c321026507a60f882a7028a03ac15481e90aea0f7c20181ad1579100e0f48575054e07c42a281450006001c0e380eb05520f7c16d8de5099e11da1efcd0103f234520f4c2a703e2051400180070ff215140e380eb05520d641ae83df062a2b2c1af835900ba07a42fa829687bf066c2a2835d099e0b6c30785bc828b00cc0a242a781d632bc15385fb19f50a9e0ff90cc8363198418d41458aa2097c0e240eb81d6015412e40eb81d611c40a2411d80e60972075c11d0a8a03ac0f8835309960d74267802b028a104c03d805300ae016423782e5038e06c425584a50ae2439a0d8c0051a2a07cc680414581d634b208ec11d01d634ba08ec0eb023a34540fd8d00823b015c12e40db81b6000a075c1f1028a097402b8055199233340fd81f319b6331c08e80ea828b0514015c0070056000a04cc14f02a202620a2c145021e07c4265835906ba133c12e805300ae01640d88545054e0f7c209869720e60c6c2528ec306690f7e08784cb099e127468381f300090a9e2fa854500b2015c02981d100e641ca12ec0e100050746265810f099e12941ac835f0522346c6508d1919fe348c69388b704fe11fc5ba41b1a1e6347c6928cfe828b07c42a881c504be000c03985cd1c15047620885cd1ca1019e0338d56818b1f2c82c406780ce04740708c9280cf31cc29c8d3102a20474649803502960d7c033835304c602d42108cf31a4207fc12e8cab007e008c62c814506b201bc38187010e0a402c3c4875d0ef603146a284590612342c1488ff1042a09c46b4851303a20a9c152840303620ab41b28383047e267c3b984d70e42056a184c14f02a20674032801a818b019c67980231a4207fc12e8cab007e01bc380905b0872386c834874707be342c2b48d7108f235d46bb8309018906b60a5814d2259019e0a78151202a019c66e87951a41019e35e8d45081a06b4685810f04ba32ac0338d208f2b1af46a2840d035a342c02d8055195631cc0fc80e480cf0d7c1ac80b7087209c4033829100e62d9235ec05f19560164639803d081a06b4685835f06b21af4690829104e207e455384011ac11af6655840d035a342c08e8c93006607c46b98d691a62348413887070e861d143ae90a9054a01bc11e802108da0b64661440d881a31cc29cc7e51ac233742388538881b43bc1fa811d192600cc02c8d4507ee35a410d87f9015e39420d6c40d18e6015c0d6440d881a053c0a883f91a8a019480a440da1de017402b806500c232ac66e90d11a4210346398d311bca14e609d8cc2881b31cc6b482051a8a35a42af8c7308722b1c8348415004211c4661425d823a0374649411d811e31e46558c6118ee1e54639811d03f2348208ec25d0f2a31cc63c8cab011e10346b48539003e010c037870120b61e24381819509a2023c21a814b029a017c02d8d4519ba34c41e2856d0e7e) (ReplayFast.packedGroup 6 0xd2413c82f6856b053c15a8fcc916f40a444ac7510e4d041603081ea81ff03fc082801a90030e1c58d820e8cdb0ddc33647ff9f8e05b23fcc37506b60b4c13047bb99da1eec02e80c68fe31c543dd806102f11f9608d813c8faf046c75647d386b60d441af824a8c1f2fb408c8a5a856f0adc30741c585c60b9401b81c48fa31c743c347cf8c9a3ffa3e5c2b500351d5e2f083910ead1ee614082ef02cd05160a282e88f6b1c6c0a047098cbe1c223d9c007005e0fcc20a424b9fbe092c1b047a7870e0e0c52d477b870a1dea3cacfd507691e4e38f87fa8f1f3b84020477b87062d4a3afc2b706c11d761b08fdf046a14d23a5c0610f751d1e58d904a8e873f1c1d64741802a04d239dc71f0f611ce608782f88113022411d47118baa1c3e27d83a90d8d1c2e08481628e13196429a47078dfa0ec2382c38702d91c0e1d083608e03078411046ed823e13a40b546bd8dfa0ed234bc23703a51a261188fc08ca7192432985348d0b0dd40df85c58462098a2dec5e70bd614d2245c6a1091516ee02487fe8b4b0da479c4429889a10a22c7c4e9219111761b58e1c842b012410a422f879211720cbc197045d14e61b68538885b13bc21643e5871e0f920cac3790329162e02887388ad707ec7f8456980761d2a2b0c4111ca1157e03287ce88db00ec236455b872a3f1440184ef085a05ac319810f093d14fe7c882508a731364862451389b23fac86244d189b20ec47ea90c488b3135c1b585030f3e42e2219c10702c510b61ca86b6881b076484843e589ce37a21f1c4e7071218dc80383b487bf13cc1d186c287ab138428142fd8dae40e217dc1170a110b6626e84d70a050aa681b816a84fb200c35c86b509860bc43b9425b86ae0d34131420f89d204640b541e98a06075681386b683a70e7c13e41d1897612e41c48637090a1ada0d6d0410a09065631386a881070a4c14b80831d8105861ba8e1305c504762e986ac81cb0e9c2f686c081b7192c81140c787523bea04ec42d09a501be2a68d5a80830bf41a082fa807b15c434285a28057053c0a881d28053001c1f740258c4a1aaa000c001004a31bc014805301b500a61ac835f004a097402b829100e201640758d411a3a329c683827110023542012c029004a016412e4029805210040124029800200aa012c025000200a4015c0670b0e0aa2012c25d0056009401480eb00ce0d4c1ae805700a601bc01e8d0319463fc413887430eba0a942a7846f0b0e08f404e8471038a072410b82e4807b03ac014802500de015c02984cb09a2019c267803d194a327c1fb86ed081a32b201ec0eb00520094037835900ae0d7c029829100aa00f40a68041078a03ac03383f71a0a335c2c381951fe211c46468741208a32fa037c35900ae0d7c0298291029a346468d8ca107ee01060388a9e804b00946a1800118e2347c075835f06b2355412e805700a6010454c82910b4a10e40388aa880530474014404180ae014c68480e5195100a61fa8025000203ac1548c6718d631b40148c6501ca037462e402998e231ac2af819d07ea03ac033814f0296054463680350866006c05a803d00ba11c411e825f18ba317c631843900520b62012c00100ce00942098cae804b0004075806706be132c1ac835d099e17ec2fa86c5008215d42b885970526009400182a900a60154252831b00de440c0e88ccc80df05345048aaf15562834552404180ce01042c380028083019c2c3806700020aa4009800706ba133c2378e0b0b76183c342807121cd0006000806f2252019c000806f07ea01a42c384710006038c02d804107f21fc2037c06900de07a4001406f80020fd4012c58700cd0006000851302c2009403381ad03aa031c1078ceb00460f8c6a3819d01d6019c0a7814b02a210cc00d80b5007a017411e806f19461c1413a8e0e818f00040ea81ad00ce00940638cf90289031e0ea80011a06010c2898067004a03ac675802300de1c043c480c683ab06b401290f100cd06b6034800303d203ac2898001000600f4033802500d2322c00f806f0e021e24071805d1a06031e0638894800300941ea801f0042000412d8c7f1bca3222000c067004a05841ea80230002144c0d680c301ba075421c83e50e1106b60338161029605440d643d587c614e402283d50a26058401280eb00ce0f7c10780dd00de1c0482d84590fa2246c3a38d5888b30114075806f00ce052c0a88459047a10cc05a420f841e05121efc0dd0a7e0f5483487d112360f7c682453f8aca15b46864539808a03ac03787010f12000c012806900ce17d4071805d00b631d4713905b0f1201146868cdf0ada14e2289c067219a009222cc7030e02402c82d83e10a26159482c8cf487d3037400143e3804a17d403343df8086072c03787010f12416c0638c750f26351a0b0c007006a000a01fc213080d00960338161004a0fd42c3402582c200fc0128d1e83a7066c019801a804b03ac033814f0296054401a84330b0e02d411e825f19e2008c0e98d09033a0c2400d8d43007a0174030806f1952336c38187012016416c82c87470f66150c6b58d6f221600920e9c02300d2010c03787030e02402c3c490590a26150c3dc81d31ada32a4135846f0ebe105201fc161006a0584033843307be0c241f4816101d6052c0a880b5047a0f8c3d3873d215201bc021803f01ba)) (q (ReplayFast.packedGroup 6 0x2f62a880bc9df300bc1e94ee98c620ba23aec3750eb92c5e6048b170a72276210fc19d043d3b8639185389dbf3dfc7ca83fb1b791cae395816a990b138c844816a8fff0e1c3ff405b80b601746424ed99f8a412a76bc37702961f2e7ef87cb06c13b0e0af80e29d831df42824e8d84ea09c47994e8b84fe3d6273dcdf7049e3b5272cc4e3070e3946282872b02d90bde1c182f69c973a7c6d3813b1cc938ce3be85069c53160c3004e27853e3cf2711c4dd09011d060078740941b200c7e28231073e283267cc391029233e2710c5391faa32f270fc389070e2a526a3c6ed17710afe0a682bf02f103ae6a380ea9c3b411c3554e1b823232d41074d258c221aaa67ccfc50ed61dcc0b3827705e9183e22f855a85ff0d8417f82908a4b33e4307430d8aa2072215fc0ef06c104d61d48c71053204d2077c30d01dd071e1c18d248023071c0088525057d385e27b86c49c13068400c801302620c6a311c5d10c461aa2077c0ef0c1a0afa08fc38d023d10ce704867681630dec0588432824f0e3c0934e1589f242ca553c39f154d1d363a681c30d51384e32a8130864b0dcc1cb83249ad70dcc0124c5984fe3c823f7c3630599103615c840c8d6b200c3508c590d69130e4018d6b09861fba707c26d05e937a631986729bcb319c31c872f0ede31aa6f1c38d072a2fd26e9c22b06d21bc2635c2ad18d536ae0348140881b0c9c2064ca3872a328c7644da997822efc1e68b8c9b2f1d3c37882c504a504761be811c8f2b1e5422e4d8f86fa0d82640c59b190117061d4814d1fbe17043564d6d8c9a35b22e0c5c1191535f62c18069044535ee25f845c8b1703ec1b581471a420b2425f858a9a430dac07d8d2108b9225631c88949af303d41644cff872a33fa675c38919d531a61c781270c82046c8424c5198a231a26bbcdc11cf604ec75942bd857a0d826bacfc5100628326b9c3631ac9049e27381269ad70ab46b54d71855211726b7c19b033a0882192c6df064a0f0a0dbc1b701660992696c11b1a5935b625590b29ad71a8431c86b49ad3349c3bf4d6587120ec26b0c5c90d4d35763bf88031d9101461e280509ab30e0c1c48bf49aaf046409e4d558e4605526a5c5a10c0d155611085550449352630586669a8f16d48014d458b9e350e31186a686470e5c19183c29a7f18943534c9d874232722c5c7650ee90b0e16182508877076414d405180a210ec2c54d2f9a5e074a699c611194134c62f08b309a5f0d6c2064cb399661c922aac02d0aa934b61c78641210a0f9211fc23f069534ae0f182909a530ae41b0461b8c364202693cfc518492a9e7e28803154e0d6c506454b8a960992692cfd7217e0eb2506c39514191bb61c686ec9a471c8c0ac4d218e4a1d9416442f982362df208fc11f09d20be4770816a9a3f08a43b94d1d87320f0a68dc26704c634660198de29a2b00cc01882e09a231b2c54c4c5798a2315c31d8c5298a318e43208c509a1f319c86e8538912b22543bf4d0d86ca094a685c8031e0d323e3908803191e1ada684c379214a0b9401b82e29a0b13bc1ca816a9a070de431786ae984b0e5461247d18fa2050267fc3b11f8e319a67dc3e7082933de0478cf699f3046c08b8a8c99ef03d40b14cf58baa02dc14a4cf38e361cba678d0090d8213dc2bf866a99df15fc1124ceb901e1ae2673c19f033a0a4a672cf411d9e093c6f94ce19dc20bd266fcfe7072a13bc7254cdd96162cf41e68b3a99b3077414a41278c821aea090c1270242006a66bc297052233562bd90ea84b30de431382589993189c364904c998f18ec6e94cc388be11dc254858699831ebc2404cbf88ce134a65ec365076519b6317866c996b1cbc659c71b027932c6496801a954f13bc1ca8fc510062a9a657c3a31f5d1c0e1598702838b0b8c2a881c4995b203435d4cab8442089c02b8ffc995338cc1278e14994b17243574ca3901a1ccc1074895900610b212ac89504a9326e1c98c9a8d6b0e2c401876b0d6a1dca650c4ab1f91327e27c8178993b13e4095817899372aac5984c99876e203264bc39d192b1b5c1e14c93912a09420f5c1eb062932462a685470bf9323e2758c0e990f0f9c25042a99faa0ec2101c4e9055107f60fe8ed71db236a20fecc8703fa080c75e405380a6015c1484c8d86ea099416f8162991743548288577206532266d58f2103ea3b6a643cd8f03ee365a316c3750c5a174435447b58f6a1cba554c39509de2aa47f34c6997e618dc5f642a7854e31a2642c2b30621320e6d58e6b02763a8a640c5970a6907ae2bf805d03d531fe399880d085931f6274839507ca047c5544c7b87263b2263cc76b0e4131de31986ba98eb015c8754c73844e088402b908a8227015c0894c718c9e4352342c3a51f99171e2e3868498db3c2c14a4c6b822e0be2633c4ef209531961c183b08f7713ec1d487ba98c7189c630c6db2099317e35b8c5d89d62a1a62cc4c30d6d30a61bc85cb0d5e0b6c1314acb8d6e13ac5984ac986ce0d944c94ac79e12000248dc5cb0db6065235ac91b0d692af60da82648be317c481247f18b9a09923ddc7bb0fe21c3a55ac5c90d592abe2ea86330e1d2aae2758e22901f1c1c4074aa99f8605aa553c42d087e05aa552c59f0bfd2a7e0d087ca953317b48284a0d9fce3ecc6124a09846a0d823dcc1491f8a1d4c3dc87729237) (ReplayFast.packedGroup 6 0x20a54fcea71cde04ec6d7425f8c2e0e64118836f0ebe0b4c12f82e70a9a03743fcc2971ab60a4230bc61707323f34118836f1fa609840de87f9153e033466b47f986de08c41cc875f0ff2034484d47f9a10e01747f142d384620dbc1cc82d30ff2339c1b0406580be019414842d3873208c463a8fc106de0b4c1b082df158d31d6118839906de00c415a80830bee0f0a102c2051b212c6e58d816a841b083463a4f8b87ae3e2a8d4c385234f0a7c71040c5818a1c828d2cfc70bc1468e14f9060a34340fc361519f88ce048c24f519d8cba195c29a519b87123b2437d904ea13708c484d519984623fd484dc2911fba426c1304fd586ce3f5482746bf89ee1afa6c9c3790d5503167e285e0808713cc361903f0d89008e01181f5008603146c951978c5e330c681503f8aee40fa8cac05f07d9464e2d585790a6940b6012908d069e0d3481686c10bd2429a8bcc6e722f116b628184df1515021e2d68087083d14a61f78529083d39168c98e4508723e228c9c437087a38ea28ec0590a3946464018aaa9903087c640518f803204ba849d063075d3bee6e987809a573fec18f9092900b08444024791908a212c14e884680b70e7c11882b30c2e0ad40a88ce71a2a006c02d8d2a8ad30d6c1a882e0807700ec2b48ddb0f2102960518efa813f029404f509b8aa2356a005c00b2135463615183b49f872aac7e185e0a1530d8c854518b889e42a28c4c36718c9461e31b8f06a30b135c1ea9041a082413a8c1c0d3074a3fd28c0d0df22ff4104281512b9f8a200c284912b1e0d1c1e3838502a2fb0d9486f47b7874a1eda827c3671ac93d8e1d186c49c6b0e5c8274c95873a325262cce3518b23d8a7f1c3991fc545ee0558260a2f3167c3025177822e1caa760cec10f8d413e18e8e849e7f0e541074f25a09e3cfc10081f31e493d462ce86049b4b093c1238f509b37030c6cd8da4a2eb3afc76781f91b213cfe78a81f71e7d45ce1c49024a2e3034c64e4e339c6620323a1c743202116461b78590a2df3b6c788cf1103f63b328b6c4e10d6544c6898905a99bf02dc66f516b8156058a787c3791e1d32561b98c94a2d30d8c632516789ae45528b2cfc721bd45461bd9150a2c704646425143874e450a8b0c2a31979457e1c38706a2bb1134282429987520a628adc6d720a945663659054a2af1ef428351558a021e7c82d4e9f863a3a7a8a9c0fb027945460558fdca187172c86146a986fa172c354514f86fa3aea8a6c1a505463b3a8a5c1430e361e0c1d84cb5a022046465a4757845603043ab5149815a118a8a3c6e32005451637185cb2005450e2f68296a283172c2e2513f8dc6415289ec0ad02c544ee1b188009abb0e246ae513986fe058a2c8c31d0b2144de0558462a2670dbc899513586f20b926f4c6111bd135761b18d5d1ac9047e156863b023d3f567ea8158a2670acc18e82e4a0bf0d9c82f51318f3e141a848d09107a905a605b8168a25f0844875512d871207a2895c10f0c661282894c4f10935449e36a84f30a213cbe10081f31e5d16de2db8f4aa24b13c424e511f86ae0982885c541221544762788510a1073b541278f569eb7091c7014e9f86de325a395c4e3071a1caa2dbcf5b08fe3a7a28bc0e11bfa030c1238f4e86070c0c8414215842a145c2db44a3849a128a6f7c543048e443c6f7511b927621a406088c0a22f101481d4e9182a6063a64ccc991555396e02181f909451fae23b80371d21123e72d87ea80c7018c247840107d9445603f85baa227123c0b8510d8aee17ca372c3730dc9442e12490589bdb09246f651078aa63f22881c56f0af6088a87fc38706c60ab41d68cf90efd32b627783930bc2177c3998caca1fb17343014f1386f23c4a68cc117196a412a16dc2db1a311fae2b687ea9edf030c7b782c71cdd43e64078f06a1ef13847608f06a1eb069476750f389e23b1a878c4c70a21075627081d4a1df0dcc35450e7822e0e3464246e58dca1aaa7e4c4a71f91439622e90dd041d34b61568d2c9ad335a41da4f7d844215c47be50d18712433e28287078e0e1f22866c5c9211943262e486cb0d4d35ae6b583b0a18f0dcc3718ab49ad738cc3c346df8dbe35aa862c3a70d8142e60d280c2a15f15cc1f550a98a0e42468208d64a11b1b6c69f508b872a3b22844c363076141d626e8502a0d301748845065872607a23f4c04b0fd1188e1be8622a0bb19ec8464aab87262aaa82dc36b2171339e1af80010b6a0d4c133408399ce020a13ec38f04f914fe1b4853ea0af0ddc07f8a9f05d141161c78b4aa04b0d9c81242bd829e0af276ec4e11dba140a746c389070a0e0c5aa4e2b9d1638ac72282731c613a2e7468e8b1e3140e6231818ea06f0db40ad502986ca203a813c34d06292c0629c8b00a04b0aa40ad4da59b4a07d478b502389c2138c26e8a90a0230e1c107472b8e561412807c03507a5402e187849aa00f133423b4ec19d8220320eac1d50a093b7676e87bc9fff13847834ff189c20e248214fb58a0e3ece82083b49b3707cc0ff8d9a9eb3066c7ac470b8712122a231c3770e1504e623181388e07053438144d186da13427d7c5cb1a053e461b3815a9eb3067c1314f398b6a00026ffc249048e37fa799cfc71979144e1b682a30a253c2e1bc90a50d5d07a627081e8843f066c10f4f098dda241a77dc0a90035))) (q (q (ReplayFast.packedGroup 6 0xe9414842f191f623d48c2882485c72304463918510390b860ce8317033e066c47c840b053e05bc462811705220e9443641cd843e037c0708d6f0b0606740cf81a10c6607340e983110c2e19841c083a105c20b8c4ab886d118a32b449f42e386ca020604083b085c318cc48a8857115e09166568902839b18cc29685330336199c06381cd11ce091442b41cd8336073443688f9048b045c0b741cd86ca04fa0b7ce9d1d12091c6f0413f8cee1fec37e8c6521be214a040ced10ced000e00183970a6204fc1a6832b0772061c040413f877214c40018399072e0e741cd8381069a14b400980190a66199c0b788a510e2231c09f812f033a102c19481cd111104fe4388149045606740d0819b053a2224194821f05c201a41de80f5022e3a647448eab19a604fc17882450e361dd20b7c53300060e741cb852d0cce0ee4298839907360e040ce801300320b8c194812f08261e4427785a510ee221c31c81171d3609c4139816e8b4b06740cd85a50c72045c74981f31d351696451829d1189104e0ce84130b4a18e443688c5039b073408b8e968b4b067478f8ea1039a045c4254413908a221c31c81171d41102e7a38e9d05e63c521dec013231d0b8e298819b00060d340d082e2877314c40018397069a06840cd888f077221ec19482e38c5e0b8a1dcc397073222ac1a6819d0342066c14e83b906560b8c792868b1e910ee61cb839911560a741a681a10336102c1de83b905c5102e0cd8edb07763b3a1dec39711f214cc1ce852d0cce0e64455829d03e223ec1cd819d002600640cd85a503ee0ef46448f491eca3d7c31b868d025e23bc2058413094116960ce8f2107763c52298c0030772000c1cd85a50732212c42388e1109e0e5c4298ad5108a0064009839d10e204bc33e852d0a6635bc298859f030e199c4368acf0c7238e233ec39b072e214c1ce819d07723c542968d6f1d3a3d141798f470cfa35222d2c5a515712b560ce819b053a07340d28ebc9573000c1ce8399118e229455c829d11122b541dc85318a6214cc6b780df19012b561ce8399118e0e5c47d81170032004c1cd812f0772061c5678e1095730e741cb88fb022e0064009839b025e2b522d2c8e100060e6455c888b072e0e6445588a90d4205241cd8013003204bc08b85a50e5a34122d2c397073222ac156836907021d8c37885a515ab0ee474e4ab989de000c1cb8ab90dbe2b54465818d030e23d422c882495ab00641cb8013073604bc299839d0a5a199c1c08ad511be18e408b83b91d552b563508149055a374c6f288a29573067400184ef100e0e043968ab902d92b3e00c800d021a06740cd801704e2397c26790c7016a3afc1238df0957302dc1c086b9077a283e2ea8c5904ea09cc71648e1800618441a686e30d55000e363800d002e004c0cf81a106e60d8400190c7016920866ca81f91d991ffe069829083f73b140fd8f028fdf06740cd916e8fc73b947a082471bf107d66d181f51e291b760cf81a106e23d6479c83608da70df47ac463d87360dcc7ef4629853e2aac37d90608a3306740d085188c2b19047e545a9870e0e24438435d87062ada177c801106909f63c090de82ef12cc0bb42778a22172477741979e12239a0bbc6dd001a006428884c70c4a41c483f408186ba3f7c30a80810c5216a44668821075223841d288a906ce051c0b981770d42067413b811b11ae12ac1c18f231c6e0bbc0cb42778d420e0c0ce8e991c2209c413b827f075a09f43bf46158c5202042d48019002604bc4278117031e12cc75445a98c52020400c835d033e004c0d08361073604bc4278117077a3ab2040c081004909b62cf8d6e832f09dc138909281030ab400c800d0c5204341ae866f033a067c0d0819b06c20e0436987ff028e03ec1b58cbb1caa397c507826d156e413c25c877f0f02200c3b987230ec61adc35c81550fde18f413c85a9048602042a186150fc6065a136ca0f1a5a067407d8e5f19760dac0a382ad077a241c13687611a660b32136c3bd07023f143b98c6710ae0e940bb826d115d283e1c08a0f156e0ef448a4ab786d635c2507c4d70dba254a3ffc6d30ffe2102369c39d0da51ffe69688350c4a3282136c27704da38ba369c3a90da6063a33dc4f71ad90d760068013003205340a58629021a0d7409787ff0cf6213c08b8cd08cf70064009814d06ba04bc0ce819b1a0233a46688cb905e60b1c69b8d350cf634ea3ffc01906ba00340a58629021a209489188ca86bb0d640a6819d002600640d0835c8c5306840cd862905c51b1e0a5837f1fbd185e296819d0a6606841888317074619922d9d17f0769133e44680fb10311326279901887d3138c27784ed189d0dbe3ff83b486bb0c44709831285cb192c32290a721190b4e2dc82d30d8a132435683510b650b4e1a686ac854f1c2480f425f8cba1afa032c5ed0d8d016e0ec901a80a7053c0a8801b07d242ea015c39906de0f0c135823d04620ad4169825f029a133c1ae84cb0296339c68a82e105ca020c0cd81b50056016c2fc805300ca41741538d37031a02bc06e829100c2129430b8a9f141e2b4455d852515ae112c31d8ccd1bbe336a507ca0f09aa113450890e71571283e5078ab712f22b1e08b838d09ae321230bcacf15aa2b6c2268a9e84bf0e641b78fdf0462097c7e081bf0ebe185c15a80330b7a) (ReplayFast.packedGroup 6 0xe6e1dc83a10d8e0b840d8826d09ae1354864882c84db41d413642e18f7e1f2439186fd07620e1417088a883630e840ce81a1025606c2136c83511ae226c45d829f0f2908b60b98135004206840cd88a306ca060c0bd8051129e20f4462829f070a0eb43c087231f7e416c07a826d11bd05ce09a8173108e0d94010886d027e000c1cd818910d21b1c1bf8381045a0ec4198878707461df443883d5194a135442f439b831e204c370839b0f061bdc296801300320bbc0988865233621c427985110962216c1f8832d1ea63a8c7a683f708fe19da196c29f06590e6e1b283b1070a16a4196c4c910950bbe253911c82e704d40ce819b02e60bbc1dc904d06fe1abc19680f521be0d2e3c185fb0e36088c0348142865b06740cd904d06fe1abc0b180e10bf6088a177c17306ee08b20b9c003031e05cc13ec6e120a905ce09a83b9003200340868003031e3f240cb817305dd065e2678cb5113505ce7e4819701f605ca0cbc80111ad05ce65a81730e4609f20b9cfc90a7224a43708d60826b008409f8003001a004c00c819b112204d442b8173121a0624413836d032e0c7c466810d01f63f2448381310232393c726813d048e355438c419790ae004c00c8331025e14b40ce801303360cb407a819709e2129c8718ec6832f239c483819719e61f92196c1a1033609b61bc82e882e7215c27e818f06fe1b1c116833107460e7c0b9422d8342066c08482e8826b24440ce81a10336060c0bd890d104e03e418f83a1119a416c07d87250e361bdc0a1813d00d2043c111831b0b0618cc33b40f989ae24440a688e70662428c48a8379039d008609f8003065a0c9c0bb826d11222334473890d06d20ab4010885702f6209c0a3905b076e0144457822b07160d2c3508135122901460ce819f074a1ffa010c8e7055a2434009801902ca0e342718117025e412c396872f0e661c6c3b78fe918d60bd431984e302920da40f881910736241c8b184bf0976050409e834b1ba6120c01080f9045a01421cdc52d033a004c0cd84ab21c61282136c13f065a0ee4193817704da0e6c00c8013025e14b40ce819b0816214c40084e321be23bc3bf84ab0cf623ec871912a881704fc19683b9064e05dc1cd8019002604bc0ce838318ca1dfc3c08fc510060bec4278847055a104c425840b02362194219867b10e110ce14f82ad07061a847ff8dd305e633f2209c19d077a21c420984e118d9104e0ce819b01be167c111440b853e08ac6678ccb0ee50ef60ce819f074e17b414943b986c60d94446439b91b623d43d3886906c6045c58d84ed127509b609f832d02ee0c9c0bd826d111e223440c889f0706135c55b426d827e04d41b2817b065a05dc193819d0336167c36d822301be181c30285c90baa0e6c1dc83b104da1dfc420880309c21ae21dcc19d033e0e041488e8c84db0d941d884d10f021c8c136439b801a004c00c8017107235642688cb0826b0674009801903361b2409a90d5018e1a1c06f822285c3416c40e426d905a416c4684245911e2064452838306ce18e41d88fd50efe087e25c8d0a839f0ea47ef41cd90ae05ce48a88af1f86240a0b7ce531bba093c733413f843e000c09f816f00f223fa0b7c17304da04fc0b7821f1ade07c40ce819f00f2038406f891f039a0a7c45982950a320a442f688eb074a24841e6885a839b06740cd8f151e7637cc6728e2f00fe17d42dd8f4282e709b409f816f043e35bc0ce819b00f2038406f817311660a7c78a8ce51c5e09fc2fa8f4282e706740cf8533052a074c2f68fe082df087c03c8892827f09b410f80691ade160c001819d033e037c09f8891114605bc3198173108e05ec40c836701020e041c28291111505ce319858302e6045c08c888f113619844528433085905ce1c381cc82df05bc423838702e607360a087171f8a05ac276889682e706740878117062e223a0b7c18302f6227c40c918502de229209fc21f01be03840348d6f033a067c0d0813f021e07341b281cf030605cc14882450626050438d8783076a0a7c63288aa848b043c1fa8583033a066c3198245053e0b8476a8df71c62093c74585f51ead0b8624884b6848b231433b87930281073e1b2810f043e004c06f80e100d235bc0ce819f00320684098812f03a6073c18984910cc216a41708e2704890b86713884a839f066c1d181cf10960a7c67285fb1e91073e1c08365039e0a7c122c8c709de2c6a0e7c38106ca1f441d641cd827e043c10f801301be01a46b781f1033a067c00c81a1039a04c4097885703a622bc0e78313074624543da8d04839f18cc33082451229073648883f501be06740cf819b02ca060c0bd8173121a209c14884d7115e07340e7812b096e145c2278902839f037c296819d0a66066c33588e709223cf428b8f231c6e113c0e78ed2839b06740d0831311ce428c48a816fa1ae1c3a09fc21f01be03840348d6f033a066c0e68317027e2444473816f022e215c0c180c702f6243448a882709ae428a09fc19d062e0fd42c1819b06ca0b840b7839b027e0ee42058117053e212c2f682948773066c0b7819d062e14b40098853023223bc27b83ef215904fe0cd85a9027e0ec48a5878301ea1bdc1dc86790312184441282e701f6232a1dcd139031d04fe08b88710c7204fa1cdc19d062e067c0c180c702f60bc4205829f05c6)) (q (ReplayFast.packedGroup 6 0x92c40b46dd875621140e783bd10ea21dc1b2829f10023d24440848906690cb61d1832c8da70d9467f46c7a0963f1c7de432d8912193c638832c89970d6426586c48d6b025c45b8538804f01fc01345c59ef23c9c0fb8ee68b57117c253849e85630e946c741f5833a066c8ba82b103e906e60dc85c4881b444480542258c0a16ac30340d78dce447206ac0d701aa006c090840c805b167c112802d04411a9615c90048d1b14841e9468ba216092488746878c4a1b6c84685c30b721aac34c834f0b26420429a46858c4a318233ec37f0d5d151e2a385450d4d085e81882170fd519ee559898115c22b7409fc13f20b519d63bf904e8ccf08c48a1466581da099232ac39f04620a440f1837d0caa3bfc0a78d288cab0df41cf823119ce40748cc42e58d920b94312902c8c8739c409d8db08c7b0e7c1ad82bb0ff1185e6d28df48c1f006464545c18dce3d4213bc6e104ed16a627091868b4b053434242d38d960b4a2b1c4f9233d01961d3806488630d5c3e940878862021a299c3691b2d14c61c587b885ff0e7c17f4519874e33c20e3c363038d133e1c68de4899300346844491871a31aa219c37d0b81104e27b919d0d85102e27b83b986e60e7436791a105f90e6e553877e86971b2c55a432d833a3822021c6cd00850c2e1be8e94839f0df40e742e3815e1fc20cbc1970da6172c0cb424b86f645ea0cbc0031122005c43a82a1111601440cb40218042437a0d0c19d033e06820cbc00311220ef42d488a5108e06740cf81971146092c1cf81a185260a442ea8cde832f0c2c44d84ef033a06841718cff1636223c0878655032d0b8e1718c6307710c2e4008ca305c60ee463188a285e3309413a8fe6813718e435a4027804e026c82c42e386ca0d9c40c42e1833a1fbc1628f2103ee3d7a162c1f304023cda158c19d033645d40f981ff1b3108b636e8002839f172c7ac41cd86fa45020d8cf0d0d6d065e1cf831a82ef3c4c0bb4191829a18f20b9c36709b2056209fc7230f7e0b6209ac2d71f91016e18f805a8103129c893404789e64082010c77f1f8a200c13640178102189400b818902f604fc001802106621b1c1d1839f039a011c4348953045a446c6b440478042000c00b817b010204fc1bf83310d8e0e041d1839f039a0ee430883b10f0e1df4023886d10e205cc27080f501f244f442f40478006005c0bd8021027e0cc4363838107460e7c0e683b907621dfc4018fc50f020bb40ce819103360524271850902da011c09a88a31022237c4ab88c5100204443508f070d720a7c6e980b90ac609fc15886431d7a1fb40d3902e826b000c00b817b0042020409f837f06621b1c1c083a3073e07341dc83b10efe3f14271816d016e1e1c3be87830dee200c30880f9026a44f407a817387621e0c37b819d0336452c6be8678826b18440ce88b50362175450786790d4638a207cc4d50a05014e271904a804318bc04040178102000c00b8021114618bc4888365107a237c07c886d031e014c1c3850d0d9a143c40083b112ae2524098c60f0efd03e61b2818300a2253c462905b070a0a7c7f54053907a237c07d891110da063c1778cb5129100660a681ce802f020409f8003001a006407c805302e604d418f818f021a005c4238813109e219407d8d5d10e21b34196846f1cc9005e029813f026a0c7c1dc817301f2000c0c780810c22065c37083870032004c098818f002e0e8c1cf82c5053e0eb43bf8fc52022178449b42c5918e328c45d40178cde14b40ce85330342066c18d86330cca13cc3628017053e0b1480881190e5e1c6c37b81411afa19d2162c5ed1175005e1c380130336005c1d6877f0f023f143919011106a235c71080fb0bda24a40aa88bb01b224dc2e480c1195104d6040813f0cde000c09a417381f2000c0c7817305dd09b66128cf51fcd092e4478847079a22920d8c85f1fce24ca0b9c0f900061b840c7405381f2020409f8003031e215c337852d0a4e0674006819f002614cc0d0819b0c5e0cc40b988af03a60e7c02980df0496088c35282ef1c1213248294173904e233407d8611072205cc33c819d0336160c111806902861c5c7e2820f0dc20bbc48341738fe63f142f0890281f319bc0408611027e000c0ce81a10336060c0b98827121a03e418f83a1119a416c07d87250e361bdc09e8143021e01a418d8eed044505ce0c1814d0cde020409f8003033a003400c819b02e6073c1d484fb05ae1a943618331021a0c2c0d8817901be088c2d087dd048b372475a813b1cf908b644f829f118105ce001813f0102060c0b98051029a00340cf801903420bc418f83a1021a0d84352822d113e20e446088db053e03ec735422d8772102c170850307aa137c4a141738cde0bb409ac62f0661020609a8173010205ec11683b9001a00640cd818300a2227c46d8839021a230407d8147070a0a7c1158e53196e39a41d682c520c508b60b9808102f604d409f831f0306014444f883911821dec14f8e21125a0de4652408182e605ec0b9814d01020de47ef83810342066c17480f5039e04fc18f822d026a067412290551a060d941a583b08103008409f8003066204d41dc822d02e606740d0819b07421b1c02882e10736102c136812b193a0c6c06f86330446160c27e82e3070a0202205c4d710322074420829f076a1dfc4018aab1061) (ReplayFast.packedGroup 6 0x449c491413181020aa4253891d0fa61ffa040c1830102109c430813110e6449c23790c88263209c337843b1025020604088270cde06243e9893909e2129c098912712890206040843b03122042040c7af06ce0ffc2c280470daa1f4c04084ed070e05941e283c7117a178406087311f8a1be43bf8449075a175414f90fd0f3516163e9894d08771b8417743ff89da0e1c41383c50f563f0c33a8fc5100605b40b58fe7085a02dc08785d5087a18cc82787850f2e0ffc2c285ab0c6622f421d88168b5713c42d547af884e0e1c413882d224e24d43d5892b09e2117c37090550ab61ebc469482d884e129c4164827907a209c0c1850f10de0bbc418483d904e060c4378831107313c440e48358c5e3f62418c7d3129520b63e9892a904f109c0c190cd10c21f4c06b892a904b40d424148218c0618640f9481d8dc214423eec3eb07da148400383d2884f1f7427986d5084e14423eec7dd0dc2060c17788730fa6253228ac6e10a22131c312908d0a2a11da3eec4270dc23b2c0c1838903121f7442484d110291ed626c8ab6884f129c3da8427129a1f4c0c1887290231f4c41b4427903a3b2c279850f2032129c15481830f362084213881110b920861c2838710991e6e44e87d31091109e82a84d9078e025c29c87270f36109c225893911aa4394431481d8312129c41b87d30306205240cc4ef0ef11ed63da84b3094e060c40948178ff618e4478481390de1fec43347b58966129c1d587b4887710ec441481185521f4c253891c8fff060c42e47ed86ce3fac22e4445818211123d7c77f1ae5010e1ac835300850aa615484f30daa316a154c7af030621cc3f687af1d9621241b283890dc2062440a84b10a2213c4433919b10de3c4c42880fb09a20aa4430808f04ed071e08d81c68ff70e243d547f18676331a3d5c3c9078a139c31b8cc11d911a1e34387ab09051fb60c687ec88571e6c21547ed8f5e1fae0c18858830b06140c588148f5f1fb43f584b1224e1eba3f6c4b1224e1fb2222c3c5078e13b4222816c8fdb1fac3f689448fdf16d433e47ed870e1fac276818910860d9c3f6816d0bc2412c05b88c911fa0ec43c087230826229c29c83cb12691fb63f5818910860d9c8b247eb8dc21faa098c9411066466c827813112711fae258818d0a2213c43f583cb12561f4c48047eb89621b843eec51109e206340c487b51e1e1f7441b88292276208a3eec4ef072a1a840a483c9078e13643bc87dd0e42046422e88d88f6b1ed427786a102920f241e38909031220dc82784d9202d1ed627783950d421ed408c87dd0312136441f47dd82920f241e384c50e6a05aa3e9c4e920221f463978fe90f211ed61e287950f691ee6682816b070e245a3dac14907920f1c27487770f561e423d7c18d122d1e5632a87af21151e4e0c588368f230f241e28119090510fe09e843f0ce514762be851c83f73cbc0fd41459a0618bc0a240e785663bd4174831f01cd1dd61c486a104560d9484940d7895e035a178cfc510060bc23abc2b322691c2611881f3154a346a376c5cb0dbb1b2c7b046d988ba31e47e54687878e0f243bb4655897612e431b84808ca70d8c07d82a98552055230bcdff0c2d193605685bd86fe426465245358bbe122a296c0d3052903560c18a788007000c06a452780061a1a172c00305c9104e00186548773000c1dc440b8006102a1dec00308250a9e00182a68777000c8c943b380064672170c003207d010e0018042813f000c04f40a580060292125c00320ad08b60018f0a83fb000c70e40ff800603fa090c003024107d6001870881b7000c06d41f3800616f20e7c0030ca5068600190b6833f000c860419d8006429a0cdc0032149065e0018ff682ef000c77f4051800642c2026c003208d008600186d88037000c8194019800614d200bc0030035003602690d88007008400680030d26005c0f885fb0032340c19b4021801a1b8400b81f1033600840ce81fd000600640bb833701c240e400b800303e2006419b8197033e0de43814021832e000c00c83b300420e7c1de8051122a068442b4197802e07c40018019066a05de36d800c8007003400b819d03363c942fc81970006067400b819b1e4a00340bb86911e79065e0ce8017052a037c0fa4003832e008411e800282ef005c0f881f5033a066c792852d0a4e10442d140218766092a00cc00d077608b2009c5df0ead003600681cf00061934448801700320a740bb80210db900360f9801703e20034009807b0b3a0b820f9c017033a066c6448017033a1bb40f981ff1b411bb600b819d0336208236ec017033a066c77381f31e4d193600c83b3802e0a8c0cb424b802e22bc14e819682ef005c0cb82a3053a0ef44574021922a22bc0288857002e07c419a839f0341006600b81f1033a0034009819b05c23224208807a802f00640e78016803305dc43e802100a2092c0c1817b10ee221440b838509ae2adc43c837900322224196c4e10e0d064607d8e6282ef0644010c02110fa073c0014021908a0674125817711120cb40cb829f004221da196c84502ee22241258387033a0ecc3bf8fc5100609b443b8fc310fd05de1258845070e06743ba83b30efe3f1436e81770d920cb44428f2110f6142417986ed1eca193444046dd8d961b723bac197053e0ef443b424b833e066c1b2836710ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2554350814707920f1c27f84830efd13fe040811d12aa02b4240904f121d131604084811d2202b2240c081023a255435080ad028e0f241e3893d09d6431c49784d9090213143908735030221ac2f08c6708ba14e446188f711ba2284274c31d0055120e3d687788903020408e895509d213fa08ec11d010218440b9890f0e2221ac056836709021ec437e83b1070a3444461448181021c44435811d0c2205cc48787af128e1204063810f07920f1433a8482890302b41b380810f5e251c069893d118612041c28ef08e2302043d78947023a18440b987d3121d05ce1b986cf0d55047604087af128e02b41e483c5127a139408e890f07721b3c27d905510d6237408c80fb09061cec09e411d810224f48ac88dd015a0d9c04087af128e1f4c07d886b09f6120439087610efe05cc166892f06821b2c80c811d075a230c14f88a0890313941e483c5078e1e743d48483021e031c24080b70c661c4422447af8d961ebc27b86c306b20d3435f845f0d561ab4269862b0c3a0eec23791008f5f195c32e86cb033a1a9c02687918bca0b4a0c2c70f08be13ec0638185093d1a56330806489ff060443544e982920f241e386a11031123607a9138884b0dec8b543ff89f206840bc417d83e61802098c4df10c502b605687af09c205f409883ff06fe1e444338395084a24ac0c3913d1212042446c8363211233ac3bf87871f8a1df46128507087a24e2212c6a109aa109a1ffc17d030e02b43d7817d07fe13a4326838909c20f1c246869509aa13fc3df8799084a16d423a867c8d2b141c3e4871f0dfa4224469448d871203d4270848d0e3e234c1b1908919d61dfc3c18fc510061c6c7ff813d0c66043c493843d089e309448c886109523852246c4d5091913a605687af0d4205f434a84e912011a561ff817d06fe1a521ffc17d015a1ebc27086850ffe0ffc38f87930c22204426a893111a60d8c6b98ceb0f06175437b86790b061faa408c0ad091a1eba3ffc37f0d4213a489e890089d3135421384e88f5f02b40be813101021ebc4a347d18dc616423d7c081030e243c342895102f621ac3d787830dee1c6c3bf8fc5184a02dc3e886110cf2160c2778803072a1ae42ea87eb8c021a8c30247d18f261ee607a814300d23b0a3d7c08121be35cc1b288dd1f5e22823d6c4eb127902b60be8131010202b44a387ab12a91e4e89c8cc30cf91c7e0849197227102b60be871f0f26135405689350f571b2c7b0904d0b7201343cdc5e904bd02b60be837f069602b23cbd15f0a0d061625284a903ad02b60be818502fa1e4c0c3891706fe12e41c380ad227a118c07a88e306c642248a5877f00d23f14147816c8f2705f40c3871f02fa1e4c48b817b10b2439c47487958d9612223c9c2a909be138c431879182f605f238fc13102fa253438f890906fe05ec43384e3055213541a5892a8e3f061c0be46c589be2412343c4df127116f626f8944884f0f241e3814909c6146a0bec081107605f426a882f084e16f4414879110660f2c8c5882a8b7b020441d817d09aa1a1a0bec0811076109c27086a107920f1c2de817d030220a22dec0811076109c246c4e1055105f60be8814888b353c2468d66884f210c2138815026220dc27b86cb2032207c4198081107616f422244279066109c040883b0b7b1134227882f079620aa213c131106e020441d850710661ef43ce83a909ee020441d83c5078e137c22185d50d961b120bfc0cf0196005a0bec1490a3504c60bf81190b7a109c0bf81190b7a2054087817d09ba11e41e483c5078e20cc38f883f0262031c05b80d3103e0e1415484d5105e1e441d8877f0f3a1ea42248aaf1c451e461b18365104620d440d42a987920f1c28182a90f7a0cfc19e87788e3f433436d882f20aa135438f88228b7b05ec2de471f86c60aa22dec17d02fe061c08c84dd08f221642de80ad015621843cd84d506ca0aa22dec4dd08c621441b182a909aa16f4430469588ea3292347c4751fb10aa61e483c70e0e0d141a3851a82ff05f41e283c909ba120c7f487c10a061354154817f0f621c7c09e80f507fe05ec43043ff86fe44f2154c17f078a0f2426e84831fd21f0423c83ff10520aa4421813107aa20fc26a90cd105d0aa626e83c50792120c1ff8829102a1ec437e83b50d963444219881f053e206a0bfc3c50792137424187b10e6a05243e9816b068e0aa426a817f10521a1e863882e82ff05fc0c387b882ff061c480837f069505f6040883b010205f40bf467589ca24f20bec0810fa605f22c2c68f0d2a1aaa274c17b10b106160bd887282ff05ec435417d830e243a040c081031a1fac21d8081031a2424274817d122e1e443d88735041e0e442c2417d8cea10ec04083c9078a05f4484882909ce05fc42c839502322094107417d8cea06141ca86870cea05f408c87d102d51a1e33a843b0f2505f621d84e709de20dc0be88668ceb063433a808112261fac0a3843b0102242427383c707921a84866890109b21ddc3968f3e8ceb051c0408687031a19d43f583c50f291a1e21d8081031a242233ac43b0102242435083c9078a0f1c27386370f59161602388b0888b0e44222455b9fce10f4612442790520ffe0c0881485530f241e286868263210c3fd883681030aa404081310306062442e882b070e1f4c1b383b1123a1dfc278845f0ab6) (ReplayFast.packedGroup 6 0x1ef44018aab1f5e2eba0d6c3bd095606b426a833d080e137c8ae87bf0f921c8c37e84a5130626ac2a2c3651ac9129629c904f15e10cf626a84a5067a263c4fc850186ca0a7c7f8433d89aa46a419e8b32894b0e1426a84df030a45743e486fd20be265c14f8cbc835b13541de84ab035a207c22d89f909c214143e486fd21123ebc4da445b956e116c270849f9f5e2eda22dc367219d101e4d18b7b067b13848208504835b13541de84ab09be10648ae87bd0f7e1f2439186fd0a02120c2e584f90f5e26a44d581ad10761a841c4870b21ee0ec44cc899b0baa18cc19e83a1025632743bc8e8501ba116c300831f094a127c2a284068f5f0df427c814d1f22023c316c267046608d420f90128a03172c26a84df22ba1f2437e8185070a42243fb89bd1f6a0a844c08abd036a029c050825b0a0114de1b28c648a0303741ff44ab82f612ac5ab89d11806137c26b850122aa1ef45c9880322b22aac60544ab8906135427c814d09562d644ce84df083214048aa87bd0f7e2cfc401872306f214e4573862d16c242d43d7845b193a1c0c06582350a6d18b65ac84df09aa14043df87230a722b9c8aa862d167d14d641e89da89570ef426a853513a612ac4ed453589aa20fc1d0812b193a02dc0678535182613841c981d50a02455424588418c661efc5ca85d51d0a1f4c391831f221214e430085cb162114d626a84df0a0245543de87bf0f3a1c8c22385390bbe14d241fc4d50a96137c28091550f7a1efc40187230a722aac29acb9d1f5e2c621dec3a90d961e4486a83bd0cba170c24c44ab872614d2241c4ab090642323d8c365234509e613c82f48f5f13843d787b0907b26fc4ec883b89c23b022a5cc111826428c5e441c981fe44e201bc1c9006e00cc89c40118022335a28fc51f1d59111e26f84468a8b15142a548379506439c5f1408b811641aa41ac2670c0208d4886483380aa0164763449d99da1272352c1250d4907ee11191031ff907de0fd8ed51e3207dc7aa48319e423d7c0fb8eda905f3a1c24d45f38c0a08942f9455184ce1544130482d8f220ecc00c85e90d7d20ae15680fb059920a60608812904f13dc80c482587120e0c52f4823a09e2dca40fc389070a2dea316c4f907521b2c36190510c5a17941d941ad89c206b46b9469589ee1a5240dc5df13a50ac611882b090330d8c4d941b78b964232059c0b3036e199240bc02f1c1520560a78cbe9027138c728412d825a049400b4811836a3f023ffc4e314f5115e13282670416115a074c0e90fa51fee15083b48fd71dfc675843d1a4d1f4e159831a8f9f198c32d907c8f631ae439d85df16be1f1c5a547af872641123d6c465093d1ea629484d2894b1294319912c8e8b005423385368e7730443e38bc88e6b172c33e47298bda1f3a384c639210a1f1a322d05b17750a4e181901d03e60a4a311c1f501c9147e09d8e7485a71b6c1be85cb0d52188c30c8708858711143a240db8bda0b4c072864b0c8a036c0ce8d4281b7036c86241a98e9e0d8c1c2822b0586374a0d3c1a70352147a15cc2b9002d1c4626b84d513d5198633089a487930e241e446f58dae4062375c4e30dd5147e222851e8de72cdc31c8b088dd7137c54246e9816e05e2362c59f0d351a1e1c4838317e119d61c4838715210f1e1c383c68cc327fc55589f28103020437a45bd81021ba228fc0810a3d14fe04086ea888b02043794427810240ba1f9c387070a28ea1e4c38516fd0f1e1c18a58878b3c6c35b433f8e5a1cbc378876f1c1d0aa6270844d0832178406085df1d05081e1c4836515560a7c3944185889a177c3854153853e1b1a098c387053e3ccc2f0411d834a081c3388fcf19ee14fa056c633021e38d2040c15302620474154808109be0612040c33f010202b449386cb1a221aa445c91a911310aa609890c9067d054e0a9811d0d8a061619f8081015a047426b814707920f141e3851b0d96414486a8d4f0aee11141f9413182a602b408e8131030a18bc22c88ce830b02b408e84d7055204c60a9811d09be241408e84df084e06140984427815a047426b83830c5e2adc46a418591da0cfc04086610256061219fc33f015a054c33a8917023a135c154433f8cea16f408e41318262047214cc6d1053104c626e86868103020419f813110cd0cfe056808102a6216408e84d709ba0aa2098c081015a047426b833f0262140a19fc0ad0102054c42c867510e61f2437e91890f2a21520a9c0ad023a135c0a383c9078e054c38883b909b6146a0a9c0810cea06044394081823a138c33a80ad09ae109c281833f0f7a1efc7e2872302b203d4040845d2096238c47e82a90c5e44cc48b408182ca1cd4056840b02a602040c7473582ca19d4056811d09ae054c0408427068e32140c7871102322532388c6cf02e611bc6b34675823a138405684d707920f1c35081470a3519461b981fc8c9f170c8774499809a1a9a1f9c3f30932017c06344c58c9e32bc26382bb212e17a42f2819d1a86006215dc2bb20cd10ae21587268907149c2e185b90ca2191c00c4481846e048208ec0810902243c056811d12aa413c33a84b90102120c49784c50902243c08e89550efe200c78390cd12a224f43fd86391556251c47b9171118519d60408483125e120448780ad023a25541c48ab711ba13fe2e48d02890702b426c8081023a)) (q (ReplayFast.packedGroup 6 0xd9438384d70f56259a181c48309aa0214226816103aa097c40f830314722dec27191850e0e268c1b2848d15d50c0e0ea8085089a058412f881f09aa0cb4246870b0e620d941818a248e631384395c4d50e0d1c2e5458b3309c61b1e1b28706891b02ac39a847522710cb640f84d5091a1b1c1b3832c8d8f25a4181cedd211e0f5413a8fb284bf1354042844d03aa13f412f8a3909c60e1c41e83030e0d097e042844d03aa13f40ba825f107a1e4436585e9091241347b082dd0a9a17d419880371e9232ac150829f154114ae26f870682c305ec0b081d5097a27a48c283bd187112f60bd81d5077a12ae255838507122dca255c4df095626844f885df040e26346758faf103112ae26f849f89ae0d9c3834161890602140ea817b077a113440f84d5091a12a427c83d5225a1f2431986fd21664224095816117d246244fb416187aa1f2437e918521460ed44d189b5138a0a8414f812b12f605844c7448d903e13545bd89f923522adc24f8b32891728cc8328a6c88af03740b14279872205246338117055a1cb43978aa90de21dbc13c443f872208be060908e83ab08bc0ea843f1806302c5318fc316ad10fe042844d08a20754117907b182629945ac8bf902ea10fc7b085b906fe0e5426a8c8503d2043c31984a9190e07f221fcc13072a135436d854b1dba423c642850303d209d413f80b70f7e1f0c3a787630e921b6c6088633021e0dfc254871f172a099c588811d157e01e47618e4a845f07541178c0b16ae0e4c601817b0bbe274416fc4d71db90b761bc819b0d5508be04281d508a2113426a8bf902f6274c117848316b2304c1c984e10a960e840958c9d08b2419476e80cf172a18cc2ea86050fa61684884422f96b2304c1c984e109aa1b6c2a583a10256327422c850320ca3b74067884083ab0ef427e81ad8f56063a0a1c5391631021624181ad03aa021416e814309aa1c7c8548b42828706b40ea822f070e138c04285051cb21f043e480b70e361bf484482df1ad60d9457180ab227203d472b814286070d9457542df8e3e06b216ec1ad06fe07541178387010a12ac5c28b731ad6135428390e706ca0d8c3e08b5515e22d2438d86f705b906b60d68174845f075404284ab035a28dc52084d50712138428287c90dfa4224517822f0e3e257216ec2b301561cd489c861101ea0b7416f911f087d08be8278a4083ab120c04281ad146612ac5b0839520f62d5c26a85050f7a3f140b58111022a1f0438d87bf03aa204c456847916be18d41818b3f16b202063cc814909aa1a8420c80bb0eee08bc04080fd0286007c3c54303810a06b42558b5706061c7c4ce4303a0f6135428287bf0e4613f429c913115ce1b1c59f408589060212168c7bd10061232042c4ab035a02141c282d10606115c26a84d712ce1c7c8548a4688af3ed417891568607135426b89f11ad61c7c1b18bae85a302141c282d109c214143e486fd0ff61ec43de870b0bbe0c0c0d684e10a0a1f2437e908914922894508904f0b9612f44b4430385e20ed2168c085095606b4168838515163ed46b582a1053e439c642836315b22ccc5f5810f02c22eda168c38509be14143de87c91f8a1bf42f087b10ff642245168a51142e35ac2e58367157a02ac4b84085895606b404284d514c6302c7e18c02810b14ac1c881ad095641ec28287bd1f8a17848258813016e304c0ea8633091609fc2ea82f102d6043c3e187490f7e1d8c3a7872309fa20a4608872b172a44c44e9814b06fe099c588811d157e3c5c79d821104260c0c07180850c01099e1bf85cb0e6a02ac89c826704ca11cc1ab82d108ae3cf2395cc030d8e2c4429c871f13a51b1e2e5818f0e6a02ac64646bf83fa01342fb867c8a5706b4255907b0a0a1ef44018a6d091b2aac5324125821e049409e809f09190c56352809e82c3172c1598811036a0c7c1ab823502c20c54331819a897b02ac55e44ab8f2a12ac29586bf070e06b427e8d6b06ca20f457444ab8f2a1afc29581ad0d96122427e883d070e097c2ea84bd09562c1225ec4e30d8e412c08b829f0e621cac59286f9097a38623cac52b0d7e0e1c27181ad09fa135428287bd1f8a0bec3ca86cb107a12242558ae48f2b1afc27184d50a0a1ef47e2852b05f61f2437e8e59035a13f406087b10d9620f42448b068d7f14ac0d686bf09fa141c365883d0f92122450c86fd0a6e28c235fc52b035a210c3c886cb04be17a41c28fb51ad60a7c1b183671436256c0cd904c84bf1e4436586bf04be385a295c1ad0a562d5c51984e309aa14143de8fc520961e545a5425f84be0d3400d452b90861e540d6852b14c62f1c08b872b09ae1eac4e8452b835a1e44365882309aa14143de87bf1f8a1c8c414904b143e14e44b18f61209a170c416852b0099210e0d684fd107920fe4b1845d148920f6376818e9053294c2f08bc89047137c2718a648f5f0e4441445019c7e3cb41388f5289570d946b544a589ae141c3de87bf10061c8c58b833d1816116e8518bc6867b14e419e87c71631101e29c845d15e90cf658089be835b05ec1de84ab035a0cf45b689a109be135c28287c90dfa208a19ec33d080e26344f4820713e1101e26b840718721404592440786ce135c1c284df0a0a410c3de829f10062aac596433d867a27a44f88e3315550cf61c284d7156e116c26b84df0a0a) (ReplayFast.packedGroup 6 0x454480e85510ff102060428811010a138c40f82db09aa020407c87c121ce1c6c5e8882586fe1ee406680d101ba065c0b147b98f72027a3c9c39f052a42ac0f18196813f44e43c986a50c3a18ac412809e81030214271881f05b620ac3de87bf0f823f14401871b20963094682842d022a044418a8bcf0c6a020239dc0ab0659020647284e308f21c7c5c380810e7520ae27180f8862b0e7c7e288031aea09b41a8823703c6065c18a8162904f065c315861d01a220960f181f30529207e16d817490330d944c2481392b244c450548118d96209a0a9ca5f12e229b41c181528287050c4ed42db830e0b6a3cac7bd0f7e3f14391904b08ba14e457947778e461fba16dc6df05b516b63de87bf1f8a1c8c82584a8887f0dcc68e82310d5207342e58c291a36086430342db810a1bd426a82db087e25c44b790a306e61b8c4b085910f460c8c4af895b12b21d340d28777018510fe16d80850dea13542d683730dc612f42c887a3064626f44cb89810e9a069421f80c28b5b138c26a8503010a0e643de8fc5100635d41368351047216b43718d1d227e0ccc0ee81fc8b5b02141cc87950f790b6e04286f509aa0b6c408914507ce1c8c3df85ac90231354270802b01f21efc39185390fde28ac37190a30b2228723f7c45d0a72286a015c4e109aa08c407c87bd0f7e200c391845d0f4600ac3e1ca430f8e293a16dc0850dea135427182db0f8603e43de87bf1f8a1c8c82584a90fd71f443cf47c3810a1bd416d84e30fd63f143e1904b09aa140c26a87bf0e46117429c913f15e51fae27184d50f7a140a3e1c08507321e567e288031aea09b411c81e50dc6194216dc4e30732135411880f90f7a35d411887a30f2a00ae0e6832d0dc6172c354881105b600aa3d1c41301ba0cb23cfc45d0a722bfa3cac7bd0f7e3f14391904b0f0b11745c74777889a25a2384c64f01f11bd627b86f4887f11344fc42558a72025c12a42fd811e10a454542e1887e2a0c27188370dc616440c38baf08b227c2117c45912cd02161708085045e2db426f870916e613dc0c382fd0bd22684385845916851c260c08a370dc6137c38486df16e11c261e68b4f0b22061c5a18459134108be04282e10eee10fc0c0822e887f102c26b8708845f021417087770f0a137c11784f7030e0bf42f4843f12ce1c2c22c8a468f0b102c61c4777810a1b7c170808503020e4c37187311f86177c76e84d7030e259a398c4e1186e29ec1e68bdb0b22061c3984749968611744d0422f95060e44117473193d211645d34709830e27c235ec9951076261a351c79f0919193e26f84e115151856524905b12d115ee2cd8606897b439c4e644518a0e1efc3918450820b15ec0824451a26214e457142e1810a1b7c04286e305c212f426a861508a2193c0c381810dc6135435189e714f2439c2718bd908b216445d246a383021b8c26a84e10726140c76e87bf0baa1c8c30186050b9616e43288575141e02dc8478a210a722592327cb6b16d213848518b4d0b22061c5a08459133d185604281870c2a021425e85070f7e1c8c3de8fc50dc613540c091450d460f9c2f0864e8d47141c3df87230f7a200c55586a305e23d4a351ca250a7225a230ac085030e021428387bf0f321c8c371837309aa451435686490b6a3b8a254c9cd0a722c3224ec49d093512862ca860487cf28b429c897085c302140c3808509aa12f430a844d03021b8c32784e106e6415425486ad0b7219441f385950c0a175417084a1021e2aa44b4845914910ade0cd82b68c9f2a2c27190e70a062fac3df85910e46061c5db845d13f1185630a84a91f3919264d1853915d5185637180848a7f137c24642759f323d3c13a8e3c898b2d548738a40897b102c04244ab871e1c220c2c4d5030905161bc8144891b13548ae4447889a111a229c36b105507561c781d4884f0e1c412432d86fa3fba169c91b05a5036e36480da8577192415d43038d96131213dc6e30c9d099e11881d280b70e7c02d409b8716026a12fc3871635075608d8614835b0df42e586ae8357259c8c28a8282c30e141c483871481054e26a9185156e13445288faf1459047606e81c8810b120c0d5808503aa2db41c284fd186e058453d814909c6054c61c86a1230a0f344f48bdb06fe1c7c5d38363211233ac58d877f0f021e143c185d5021e3f1440182f10e9e1d8c3a486f702da3ffc13f827b0c661bc413382ab164a047456681ad0b0619e430887ef0a6506b630286010b6a1a8c29990811e3a07840ce415394f61b2c41e8489164a054c5ed4161835602140ea83bd02f630e48c289e8810b06ac0b08085089e2d8c27e84bd14de06b47e18c228357120c042845102c211340ea8b6509aa06ac538825f09c6309c1b78502835702142288161089a07541de817b184e46144ef416189060c0c0b0832d14f6138c0ea8b6d070a24941fa808509fa30dc0d68c39230a27a438f8ba706c6422458d8ceb0efe1e042298115022217742ec8fc510061d8c3d187a102da3ffc05c8635084e14fc07e81ab0c260b3a1b7c7bd0f920bc435e432d89be0214181816103aa13f41968387035a12ac246871f06de3f0c5748b4306ca1fac844436f96e62cb4060829f06dd08be1178b728e171b2c3c882dc865b137c181816103aa28dc1c2832d150612ac103848d14450cb627e883d1446))) (q (q (ReplayFast.packedGroup 6 0x122e29c84d508ba06042458c7b15ce3ebc59f448b83022d6c5558c0c82a7135404081250302428428187bd10062d7c60f8aab1821049626a90230916049422c85030f7a1efc3918645098a1bd40508153228a0f9a322c80321461af45e5913f1715049681181250d2a2fbc5478c1720961cb4391913f0c89122e81184d50a061efc391853909161cc43dc8b61014229b23dcc4d5228a1faa398cc19228a2ce2245d0230e62140c3de880308b21ee4651863718f6122c3e88a2e8f731ee457d913f16251ee627e9145031d1cc681181250e620b643de87bf1f8a1c8c79f845d14d61f445274731982e1b8c2c8909f0c891ca625e89708e1326a44fe80a112dd1bd65f890e7152104960928a968d7b328c63d8a308d2b0b643de8fc510060f9479f8a5c85330a644ce467983022c4a331c18113b5196e0c089d88caf137429ac4df18950e464ff89ab014225c214cc63720c904965c28c5501430e448b1408589be1ffa040c483014205ec0408299024a166c05080850e7614d44088b2d15060d9427187470f562f8a29ac08105320c542cd8657144614d452b465789c2020414c83cd160a0d946758d651ad61dfc7e28c25087a2f6a18acb2b06ca0c522cdc383070e295a18aca8117c2138c1c38746824b021405080b10532020434a8125165a2a0c1b2831521bd04960428299014204941b28d65062b1e0c38d8824824b021405080b10532020451183150e2e1dfc0928d7315f10a660428299056e028214cc0a102f60a640408a630532020460480a10b362f1c1e687ab1815166e04282990102028434a8c0b062a1c5c4124465819a034406e84648b270d9c26b854b89c6460222dc45d1725028624180a085c30d941b3898c8377116c60440a1810a020414c80a105c20e9406981bb193a327c60589f117c6043c26b8383231240943c1808f0e3636ac07141ab93e22a0c5638be281430214040829901420b840698c9d0356135c4e889ef1386263429ac3650a0b1f1c37d8d648357138428187c90dfa06ac8518bc7209e270a0d5c7c90dfa1efc3918b17209e27ba053c1ab14c50286042832d014e028417083a501a60ffa170c1750533061c36f818101020a6404286f505c10a660c085050dc60a6404087310a6a135c4f78967079a270a29ac5350949141604286e30b22138414c80810e62113c11783730a0a135c80186ab13ba16e4083804c8a0b0e5428282988a6b0e54282cedd087a423a252ca812146295a14cc483053110c64b3845d148d0a6604080850dea06043718399030e0b8427083731a3a0a6426b900313de259c2da85b90b860f34000850713860a4c3de835b1f8a05a214cc6e3010a02040c083990dea0b841b98d1d09c214143de8fc510060a6425284308533020404286f503021b8c1cc818705c2138428287bd10063f141b98d1d0b220a64252cd7504da08e416d4431950220ec52b429992ce44c4523422f845e291a040c4a5010202140ddc4f900ca197432b85ed0d2a1bd414c83a501a60a543db80c721560c3c1ad8351086206842cd81bb00ea089c198810b1dd112ae26f84e1182512962418081010a0e940698c9f0252048c0bd8c9d09aa198c2528535089a12ac2a58beb070613444fc454b86ca135484844ab874a034c64f810f02f6327432d8b3306760d9c4c384ab132914d626a853506ca164c1b284d509c2434229ac535132e2c341b3854a8a6b461435e4509a09e2652252c08501020e940698c9f024604a4331817b0302327426a8509094a14d2331c1770659196e8488b328b2735ac28383830f7e1c8c254454b870635aa284c44d0a95065e0cb882701a2413433e85f70f2512862f58cd888cb065c89c4429873e41e20b4c6e30732194416d85eb0cc60c6c14a810f02d10b6e371913f0ca207940ee8332820f17ac2504081810a020408388110e1108b663283651435041e16d81070102207c04284290e521f2437e84272112430c1168c6306ca3594528442990221ef440187c90dfa109c844871f0f86294216dc2db0d0a207a16dc08505b60204083842909aa208c281442994a629ac3de88030f8e20445364107820e020404284d50d2a141c22683d515150ade0cf86db0bd6164c302422d945a318c1164107820e1f2437e87c10e361efc3cc87630102207c04282b706ca135434a871f076a0ec41a082b91aca29445458429011e091c6bc913885730d941d88341076a16d433e861105721384528824905950ae61b287071aca0d0452882cb04920ed215bc0b10d2a0494516822d9ae6286a083c081103e0b6c0428685020e2992092c37f073e052c15980e721b60494116819d08ca196c15b4125873e17ac33182950fa6034409241078f7e29ac3e0871b0f3205f4214808f22721ee4080c10702020334068801682fb1f0437b85b50cfa184433c85830cfa1874315817c8393135477140b1873e052c11884131b1e02c406680d10571020640f8685103e021404088110e76138c26a81c90a060e1c27187bd0f923f1437e904b21121c7c8be8af28393138c26a80f9073e1cec1bf838709c6052c3de87c91f8a0c5437e850902da043c05b882b0566436c0738295063617ac32d819d0459039e0a5837f073e0acc1b0823721b607940f1822d0336072407f85c301cd20ae1c3908909c61b1c57f4551873e052c1bd82310156) (ReplayFast.packedGroup 6 0x15a411980ff00e2077c77e4141879219d4069855081a305ec81140bda1121e1c3be848d1895000e02d802b09aa02040688003017a27fc4e6899709ba0e0c36340bd86ce02f416c87bf0f921c8c37e8c65095102f634384d11671000e040802b00b6034426a814b09ba140c3de87bf0f923f1439186fd20220f9c05e89970f6226ac0698003076a0de43818237056605341d090db0546260407ec31f094234bc264812080071354068814b09ba140c3e486fd132e1ec44d587bd1f8a40443df872307ce1f0437b871b0f3a13f44de9089231a0d141a3867b03b214b400189f90baa081420c844d0886146c23d83dd07ae0f6c23e86730cee050409e861301fa1c4a05ec05b00560204068814b09aa137428187bd1f8a40443df872307ce0d9c3cf8fbf02b60acc07a808f06f218bc6818ef505d21c0c18f8fb90b5e02f400480e301a608ea0a5c9ff167214d429c87230f7e03e2068c18509aa3ebc06884dd0a061efc391814b07061e144e640d18d0e03420c2cfaf09aa06140f184dd0a061ef43df8fc50e46404413682a901a6104a154c97108ba2942136cb4920b626aa102ca0508ba2f0a0f1c4d5177a27fc22e87230f7e14fc625418589aa0e1406884dd0297140c3e486fd21121fdc4de40d1977a2adc4ff405b805613541ea87c90dfa1514102802b04da016c06884d5225a18dc32d8c6302f628aa068c4d507aa1f2437e854503c613541ea87c90dfa44b431b850880b709b4102802b0102016c06884d5059613542a28c630de644b2068c4d50596151458491891321016e102802b01021354165805b030a0ddc0a5838909aa3b742ea80d115da0d94848418580b613543d8817b144e0dbc1ea405b89aa0614165838909aa44b41ea86330f7e1c8c0e1805b209e26448b0897c830b13540c282a905971e1c3be83d485531ec4597426d9f5e0816015808104da0aa426a912d0c6e196c10281b7059642441b2817b14350b2e26a83d50f921bf41c4904f10320ec2102c205230a26ea154c26d09aa461484883d5136e0d943de87c915f61bf40bd873b076a292c1788b4484db13841c484d506c61c1a102c17b149d00b61b182a3034a34341a482c880070c9c0ec802d0006074c2408d2e83df108c6c041e58c8212120e1caed0a7226920beca6722ee2f2a08ecb4522ce2692073c96b08ba292a015c02b01ce0adc08e4125889a303208ec02b0102061c0bd90a109aa13140f2865b0a060b4451940e7805605ec040802b024a061c85081c301ce29b426a85030f7e04643e0871b0f3204f407a9139011e1e2c60940e789aa196c0be8a6a81a310a40738237052a034408e417d89aa196c28187bf0f3205f453284d5089a3b8a0e1c4d52142140c3de88031f8a306460b8a67063a428c136823d1796076455380e7066d0496015817b09aa020409290a10a061ef440184c5038607965338b5b055230320e1c65b146631ec5354125830e00ae26a8081024a00ac0e186df2142276c4ea86610a061ef44e9879d10061a8426a8419089a07bc2ea81e483df1b6c3db83510049079635c916d08860d1423d87788387135436f90a105a6070c16c87bf0e46101c0f1c6db1e1d070e26a8b13213e14e20a1c7bf0f2a1dda015c12509aa020401581432142276c4ea89d90cc2140c31b90a3074a034c3de87c1137e200c37b87a50baa3fd43db852d20de0d6c1a881e503c619dc33985830c2218040ce81c3038a0c1c0f7902b02f1070e4ba8989135e0cdc0e181a521ea001410241438302135427e814313fe25c48b19075097a0ce41a087bf0ec60cf44cb83730dc6164419189bd0cf6069469282ca867b1e8c25e4143a04613540a1865b0a0625bc3de87c10c6e200c37b86b30baa1b8c33b85830c09050e1cc84d512d627f41e68395138e3b7484783730dc6175405b8295052e079411c81fc8057049426a8081005605341d280d3087e428428187bf0e46117419e8143173a08c42748ff4867b135485085030f7e1c8c29c845d0f821bdc3de880301a60e940a6848b0b5a2c5c203833d0c6e3b243d282b3067217540ac815b0f6e41bc07a808f06a219dc33985830c220ba430085c7817a038a2d6c2311fea17543d28b9b09d3171c1ba875f03e5122e60b8b971626428c2e3837504623fd45e5901d03e510fe0c0802b824a13f4015818e863b305c5338b13214628345e5402b8102408c26a831d05b21efc391853900561b8c21f8a2d0fd616b2015c2d90f7e1c8c29c87bd1006135432d83e5005628743e887ee863b020481184d5063a116428186f5177a1efc27487230fd50c76040902309aa0dcc371843f1a3a427c26a845d0a722cdc57d90a3063a2c22092c4d50102049424586450302276c4ce839310363b72322c4d52046198432283250a061ef440187290cb60f944b0466193b627544b1865b872a458a322c96b13fe269415489f289170494040848b03021b6c26a864505b21efc39181b720aa101a322c48b0302428426a81b70a061efc39185390cf113165368b6101423062245c4fd07231b7c0c74299a11a054e29385c30b72073a092c4d5010204940a983910302276c14c89d48723054c1c890230a061ef4401848b194631ec4ae448ba046140c3de88030cc1054e32d8708824b135404081250302428428187bd0f7e200c391845d02a6122c0a18faf1739)) (q (ReplayFast.packedGroup 6 0x408c00180ff014e1b8c2c881ab0cb61292053cc0b0cb6029a081c9f10cb6259a07fd0750f7e1c8c3de8fc5045e3cfc4f8845d175d02b60409023000630fc38889eb180a02040018a7d015a1b7c61e40ad872a428c22c81e9190a2f740568ba881cf0d8c1d640b181f632ca044d0510bca2a6486a83a9029a182c30686a906c208ec04480b081b71e442f686230b86151c2ff40bd86e602f2063c22b053a094a037c59f064e181430382250b86073c34d861900de1552032c3790c4e065419082b30b8616e40e281cf0d89014e69f84b502a500ae05b84a080070204001802b00a60194081817b09aa031c3bf87871f8a1df429f9075150a0bec18180db01cd031e26a80c720ea1ef47e290110da2067c66483030c9617a43608381211208b452140c781b60fcc8448cc915f61ec45a2406580a605ec029837f0056000c26a808100ca137428187bd0f821f247e2876b0dee1bf48088103018e03fc0a08a1d0f621b2c51886ab1bd203920a0c00300a604961bf810b8f221b2c35685c3054e17a40fe40c786fe28ac1b287b118ca28fc05e8a5c80cb0dfc26a86eb0dda01941b2870707e60f1c05ec7910d96188c2e186ac80cb135437585030f7e1e64597844d039216d436e405380a6040c015800309aa020403284dd0a061f2437e80c706ca1ec463280bd0f221b2c688905121aa266c084c5e90cb2067424c40c789aa137428187bd1f8a40444ad80c71a22260a063c4dd0a061f2437e838521121b2c82a898480cb13544c889f306ca137c38380c7070a0e0c4d28065138d014e01581030102000c02982d90f7e1c8c3e486fd20be135422e8539017a1b2c688905515c5014e2c980530212042c29c87230f7e14fc6888b74821704246888aec82130d9c26a8385235214ac597405380a62a1437586a2818f152c4b5406589f6034c2f68065018e0a54837830e820703e400140ff87061fc463240f98d96453a074c385211102f61d5817481631d04063402b80064564015405b85660424231866d063e0512029c96b0a72289a015c02b02f6014c02d802b030e000c26a808106fe1b2c35685c3006e0b94365837f0d56184435685c30f22137428187c10dee02c42f680e50c4618cc305801b0ae20cc428c8f7d0ce6171456240b18f221b2c26e85030f7a3f1402685e9054e04cc19887d701fd014e0158187000602041bf86cb0f224134356854d181a299c27184d5089a12340be87bd0c463f142f08b5a8057016c00184d5010200ac0c080bd09ba140c3df8723080e135426e85030f7a1e7468886cb133a435482889d30baa113422380b7018e33b4280402b89fa063c02d80030102135436b802b09ba140c3df872300a604cc0a180e9089a03e4058811b1d6503e608c8eb281d3185487389c480a732541b984d509ba140c3df87230f7a3f1436b83230e9a03a422681030b1e014c07c410389aa1fbc4ad88132172257a07cc4d5014211444c18999217225ca074c4d509ba140c3df87230f7a3f1430a80a10b1e1924029c0b70bda1f12015c6eb005603e426a87bd02863f144b58053138d00ae37586d709aa1e4407c87bf00561c8c0e185ed0c46324413d402b8f7a1efc7e287230055016e02d913700b644fc00181750d961aa43c890d520a215dc0cd40e789aa2d445f28a59089a1eba02dc05b000602048a280e701d205ec39d84d50156137428187c10e361ef47e2837b02c603d43f280ff90522d2a074c0e702f61354092817c81cf135405e80e909ba140c3df872301ce439c41f85ed230503a605e84d5023a03fa073cb8720b626fa058c96108ba290a015c02b0bc2039a02dc05b226e02c402d800302ea040c0da80e882070dd4381823307460acc0a68a0902060ba431086310eba07d42f4870e8207042c081812102fe031a074c3750e0608cc1d182b3029a28240df81bd03ea048438780e9018d02c602d8e9f0005016e02d80b100b6000c0408141017a135426e85030f7e1c8c3de8fc50cce02dc069858f107d050602d800304620dc42f686d7192e4314265830080b7000c37680030102016c08ec37d0f221b2c30740bd93aa2e5c092913080b7135402d80bd01ff137428187c10e361efc391883f0142355c59f80fb133902f61b886d71d75016e02d86eb01f1016e3de87bf1f8a1c8c02d8a4b20b625aa02dc4d500b61134015405b89c6135408e85e1005727cc22e8bb08007000c02d802b09aa020407f80bd0282137428187bd0f923f1437e901102f628b429b8a5e82832ce41b2868717e20ec43bf8fc505f605ec54840d186ca0d8c57f40bda26e02f40bd8426817b135405e84dd22c61c1c1b1814a817b2ef406880bc81ff000c02d802b09aa020407f81610282137428187bd0f923f1437e901102f628b415983b50546285c18f866c82c30204015805b000603fc26a816109ba140c3de87bf0f923f143b187990dfa40440c2419783b20dfc0e98295094208e435f418582f6061426a8a2d231a285c15c810105fa44e2080c1010d2e065a0c2c17b145a1ec4520416181fe050659c814102f619d20a0c0d106ca1caa07fc4d50282137428187bd0f923f1437e901102c203fc0bd80b114821fec50b41618162050426a84dd0a061ef47e290110f921bf40a5908902f605820a5c17b14a1050605580d1028202f42318bbc81ff02ac18f81b51fa6) (ReplayFast.packedGroup 6 0xc565c18b3d183a0a7c1c280d117820c5454a87b102f6344c3c08a031c4206a4621808f0b9211b467241f58d961e4409280a1031e435432c81f5033a15ea18ac165031e04945c18b3d060330740988c4e85fb19a45fa8c4f18a630c462b8f8a85f703ec3f2863b09ca02f605880bd0e2d0bc626c8b2885bb2d4c5a384cf17010b4e568853912fd016e02d818e8483051c1c486a106ca413c329877f04821dca168c36518ca0b2e3c1871b22a50b261c18365075a090c3c041e583ca2cc2121c14704850ae64f6814705710af650189fb07c62802121c0fb055a090a15cc9ed17562f7c07d80e7055a0ae2102c3ab066208145dc42b984861e02154c38917050a9e21a83d1083a005a0d4c723206e055425f81a884871d8c391815902aa0b2416684bf049e090c299428d817602e45bb427b9a8e2e32136c5bf0b9e07d20d5c14706ca03ec0d542539ab208fe54a8bf507d21d1a11dcd59152a2fd45e08b830292039c0b0822f8efe130476c41c7937227ec0e389c8844f0cc401b8226845b314c67f8bec844b0e1c1b183b10efe3f140a4816503ca2f9c82584c102c108165be8bed166a04cc2928cd302c100de1bf8f7b006d080e365843301fe29320f4cbc11f862eca0f2d1a50329078e51e84c30efe06520efcc5d1e0d076e36580e5003615c467741d197ea344452d41c99782344452641c58baa1eda00dc791003603920e1ca031a2225b20dfc39b076106f65558be68377004c4fa41b98e423f1469841858f221b2c24c804d0b8606140ce40c5818a2eca0dac6cb0f361c2a0d5c4d9012e40dc3928765076e0ab4164823f1c41066e58a809713ad065686f83b1070a28f20c2c1f5063105f615083ae82ef187c0ce414182820faa0b9cd1702c1058e04b8c930a7105861c282ad1df61ec20a9c8951ae5036e36580da82973f4416740c5818a14e20a2c23103b60a3415e817682870df42e881b8828346542bc90010529042e00380d8820704640584089a1aa022433540b18162117205ec4bb0dfd02b6040915900a50216040915b00a50206042805300060204081817b015a1b240c090d50c6602f426e8141027e270c4e8811b22d242fc7eb40bd97ba1c444f58ba906ba3012056c053020605ec27d80850006020405680bd09ba042c0a0cb8913662e4c1c1849e821713740a282ad02160e0c8b4849f0efe052c4f7410b88b2274205ec0bd13d5040e042805300060204099810b06fe061c08186c90282042475a85851d59040e00180850102050408481431712291c5d681030976439a0a1c1430b3644ec8448a5715021dfc156814b8ed6331a0a1ca63178e047c604414197ba29f45d48c05022e138c1b1825e82170214040800309fa0e4408584dd045e050c0a08d19028b11644e1414397122b1c4d9414181f6270c08f89ee821727ac53e8ba909c61162084c11b0232295a07fc6cb0f220b74050c52101410216042837f0216014a042c053010a1b2c3c890510212435205ecba908b2137c61940ad8772014a042c4fd010a063c74f8052810b014c0018081010a27ac4b389b322762744367879102e6194431580a18bd20a9a042c0030102135c04280a120ea1ef43df8fc50e46117405640a1980a164c53e408589ae014c0018081017a021411780ff20ea02843df87230e9103fe22c8ba8815b2e4c8088430814f13841c78641015a12ec0f4406589ae196a029c05302f6000c0328053014e1a146228081187e12ec5418119020603fc5f14103871a18ec10140ff987e016c5d7913b030e302a032c05302f6014c3428053014e02040018065030e03fc0a0805b1f5e0c5408181d10236295a0a0c141150235745234141994644ec5d6410398fa328c5f040ff94c6328c6044065897230f453e83cd072a2f7402d8ba900ca35cc1b190a90efe33ac7e2816d087a30ca056c3e502360792053c0810006029c61f805320ea1ef47e280ad181640440bd8a82815b061c02940a780a6000c05380ad18c603fc32d912d0c6e05ec54040ff80a602b40538003010242441b28faf164d02b6053800301021a140569075225a1f2431b86fd1ae62eb2056cba906c64242053c0030102019432d817b030e298a032c1871809014e0018081014e019426b871113e20e2402990551f5e1b6c17089ef101e16a2029c9b31ae634b46ae8787138627bc3be86db0a0e014c4ee844f13d101960538003010202b44f589f120ea0e2489687c90c6e190437e89ef1386422436d89b312360192056c0810006029c1b38593015a41d43df87c90e461d3c37e8fbf08ba319407a918515062ebc5f183791a063ebc31782b30e0616d4596875705d208a418f81a304a60a8c56940ada30a30fa053c0030102029c25c84d70e2227444f883730dbe44fc8a286e30d5627bc4d9898d0c2218dc6968369138619cc19187f30fea25e44018763034a0f12053c103015a029c00190750f7e1c8c36d905501fd040e00180a7015a040c1bc90750f7a1efc40187230302302c4e88c0903763b2463d82b306722d5c2d2815902b603d40478d030c5e0ba477a80d3063e171a081d0750f7e1c8c07fc18108b62742056c0a7000602040c08c04814f02b400180a701fe135c36f89d081ff1b6c83a81030f7a1efc7e2872308ba41542188f3f175d029e0568003014e135c4f889ef1946259a053c0ad0102)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1bf8037005a02e405bc36902f602f405b817b06d202f405d8a5b14d20e0c63286390efe200c62f40bb86d2133c6f184ef179a23cc675825f07620454088877f17ce3f1440185d70bb6309421680bb087a02fa05ec253183902e619886cb0036076c06f84a0816f306c04fca9319fe2fca016c013066205ec0168b99171a2d1c526836504561ec414f877f1a2e14c40608bb2805b004c198802d209a3d84315861d0b7200642cb82270aaa044c302402d86d2004c365809f0d4200b45c08a9304f22fca04fcc1d17060a7c11d402d86d2004c0168a5b03c629a2016c013099e0b741128bcc8027004c19281810dc60dcc8638397030e0c8c3a683c3005a036c04f8afd154628a45948993167a03ac26c839509de11748728721166a3f1405b8c24813f036c3718373072e0f0c0c081870646431c192809f156226e45268bab178203ac29c839509de1c847e2820f184a2ee405bc0b705fe0d6c11c8168813f1b8c1b9839707860c8c0c390c7064a0da404f80eb034a400c355854d0b72184430e82930ca20b6c0f9835b052a037c6cd81070c0a41cc18d810f017203ec16787690e3a04f205cc9ed13ea112c4f1409f81b61b8c1b9839707860c8c0c390c703020c94509897f05a62b8407d8721072a13bc70d8fc502da2b6c05b90030d5615342dc863d02d100b60098181218e061c0168afd15de28a4594899309b206e422e402d830e431c0c0802d168e26e452680c5175502467e285e1176500b63718373030e431c1b4802d034a028480186ab0b6a184404880fb059e1d9c3b48751076e14e40638b6e812306044d38a0312da0a740dd402d8dc60dcc1918187218e06045568a1305a61c847e285e115ad004e0168b151732024456181a506d2004c04f89d70172039c6038539033613643938d210ea20d2412b85b5211902e6016809f13ae2c545cc80911586069400980db183a0e7c19b8c1b031e034c64e8c1509ce18dc05e810f02f202e460385c91dde0f2c84a81ec8173275c58a81a50a7213643908d2110060d04764409f805a2c545cc80911586069400980db056e05ec01b8337183629a487a80b908ca0dfc04f815f0f26379c2f385eb049a07f42fb87e2817330746518c14805b004c06d802d167a024405c82b70202063a073c6db0b92351441086a681730e2457e8363066e02e40df9171145100b600980e7005a040606986db073e423401285b90b8618f41a881cf0c361fe2016c02d031d039e016801301b6039c5e089b9177e063c8cd80d3193a2ee2073c091066e00b400980db031e034c64e80e70546453415e81c10321039e56f8ae112fe466c56d402d86ca004c06d8091056e05ec01b83371c3e069c016914d037e2f02016c1bf15c1004e0168b990026275c58a8091158606945ae829d04560da40b18c07219a00b400989d7162a2e640488ac3034a2d7411583371836063c1d080a1183a0e4c0cf858b0256327415581eb0621004e0168b1501222d740928c1d15860a740bd8a690026303a016c09102020c0c0c2802d15de2cf41c98198805b06140808091032a0c0c0d490cd005a039a0d4cbc113720e2471090cd1755039e07387b1055100b63c087630e9e1c8c0ca82d3034a42342da802d1a1a03ec11589a683332bf45778aa313260a843f690cd05e10656151829f15590616342810082bb2d1c8a68aac820304040cc8091066e0c54050c6cb0f2202840c2410181220cdc01b812502f604040ae8afd15de28a41b181e482bb069c1b2819502ba1dfa0d3ca13229a29320aecfc5184a05748a6819783d22d1a0aecaad01822b5a080cb83167a0c0454a40918122076408080d30a5a12840e985e706a207f402685f70d5d04060c7809106fe040422b819681a3275c0cd84d902b902e657e8b3b1aba2cd204ac5b903f9024603780b9031e053406886a103e20bb40cc890b162a2e645ae89d718360e4c07d819f08f2327427c80b7181e13ac2ef845f09a6105c555814704560da4403880b0e461bc43aa86f902aa0abc142844901220254247873f07b20b0a0cfcb9913ae0e4c60a84e70c6e303c2ef86bb100e20243918fe90a72117432a8c0707ae0f2c5fe40bd81f602f409e4199831e0e84564838903322e045df8b3b140208ac14f87b1028e38843bf878118821d4c0d485c9011e3bbc21a8c4d083a0f442ef81210dd20a0a0ccc38915920ec43bf88030332326c577419987120ec43bf88031d921e04391818f03322d1c4d38b7d0a7211743298c9d16de12e404780cf0b921adc15386330d4a11c42b1419987120ec43bf88031d921d4c1d086a1040e08ac14f8c470256327405b8bb313ea0a040a387ed03961dcc25c82ab036102e60bd803701720c9c2cf8701033d02e606880b916ba29a40b7cfc3181d02e606880b9147a28a41038a868173034401b84ef01722bbc45f8b4717020d946b9877f19d6097c7e28803022a04445bb8c25085a175c21e85db051a02fe31a81a7018502e60b780371f862cc427781490d6208ac14f83650f621dd46b48ceb04be1dfc3c08199017e02e42ee85d90222200c3a7842d0c6a07a40d38d0d04a216d4047867d227211cc76a416f96760a7c0098c4c80df1b6c03740d183ea30745c18b3d178203441c2829f0f621e041808a9502f6280c0a380fb1c4206a4621808f0b9211b40b784712105) (ReplayFast.packedGroup 6 0x2f02060c0131706047451e4025816e02ec05f8025188502fe07c80128177004c2e5817b015644e43768735149a099407a8e1f017902de0b280bb16ba063c00986ed016d02ee0b280bf031e1ac41c380130b9602ac89c873504ca03d430881a30176065a05fc3870192004c2e580ab22721bb439a826501ea2f0405ec611034602ee1b1814b0761027e5b789a70f6a2d1a012c7b51405004e00984ff0049016e863818e804b004c89f801306f2016c36d802480b7027c58a801322b2016c66e8a29167a2cec5858639071205ec4c9904f0efe200c565405b813e2c5459d801322b22cf459483790566016c0bd899309b2466c7ea8b3501ea327431786a505d2032c0679014813f027c36d8f0f0025027e009913f0176004c04f8089183a301c60d80bd179a0e3c31c817b13ae323c29c40bd8176004c04f8089183a301c0bd89d7017a32740698c0f0a7232645ae40bd8176027c0bd89d700260de43818229180e066c0448c1d182a306c31b836d0a721c84393872510061d4437b87a518f617545ae80d320de2b0c33b85830c0216d412a820104ad022636580ff011102ee00980bb20a902261bc9051036a17a404440bb813e05ec05e8389017e036c1b280bd07120ec43bf880302f602ec31c8f0709d6030205fc09f017a0e240bd80c5017e034c64e80d101b731042688a0081a30e241b283b10efe1e0440187231d9230ec29c89fa818b081c1c480c193ea134461a40bd82f61b2c0a6801306f2030405e83811ab20e1439182b30e062e0c3c090db046e034c1da82a301fa2b8204fc09f00b62f3460d8a69018a031e1e68c1c818b456400940b782de307204fc01300b602dc06287a701760d941d8809f079a1e044b68ee114fd03163d3905501831b2c62184d1140502de02d80c10f4e0d941d8809f0efe200c05b88031d921ac41b280130e3e08b2060c01320aa1e9c1b286cb047d02fe5b784d1134d016e02d8012816f296c31c81de813717243658791069612641a685e90d8215c42fe402b8d4e180c315861d03e5006e40a80a48027006c36f801b030200ac514801316162bf459d809b099e2cf2015c01b0dbe00aa016d0dd1a0900ae015801b218e0dcc37181810026061c3558611013600b44dc8a4d1756343c5e0402d816e00b422987610ed23f141db8c670a7229fa05bca03017a3f94229409b8dc6400c2dc83730d56013464a85e90666165c302402d92da133c500402b8036004c5c68369218e2f7c0c08a5b06e61b8c0c389c901f614e439087251f8a1d9480186ab0b72184402682cd1f9e0d0455d8e1b17da102c5f383e90bc205b40158b528037004c00d802d162a2bf45858993070602dc24182e5219a2cd459e8b290c82046c04d40b7962a264c585838315fa2cec0c780b7167a35cc31c877f043e2ada05bc3bd16622cd401bc11b05f500b600d8013005a2e645c689b9006e1b6c24182e5219a00948468bb917822eac1a885b50a721ad43908b471f8a200c13d8127038a293201bcb9913722e345df818f006e413c31c877f10063c1c2758bb2806f05944dc8b8d07060d945e081c9018a2d1c2da85c9053e1ad415c402d803600b44eb8013179a00dc24182e5219a305460e8c070c82046c1c7809b89b21b6201bc02d0036275c07d814700262f3415680c106d20cc460d80371a22034c1d28c1d0d420e3c31c809b193e043c7e5876d017e090a04dcbcd1836307431c838f0d420ab43348c151e8e075405f876c806f275c07d8147179a0ab41b48b5d04560e2c2c581a3034a2b0c01b8c1d0d421dcc39080d102aa301c04782470b92339201bc6cb21aa414406285f518e500b6060801b002600dc36d848305ca4334012908d0c4a35641a7834d06a2170c01682ad0136051c07d82c9053e02dc06982910ff2072c840863305ee1db43918d7b017d02de0a38d5917061a8405b409b93f6280c3208c69038e175414f87b7134d00b66ac89c917da2fd45ef84e70a7200b439080d30f6e200c3fc85d518ee420201bc369066200dc1c182ad0136034c063814701f60b2406d86a1017e0b5206dc0370136034c06382c901f6051c1d28d1107060da406d8c9f021e0b2c1d840db855a19a462b8c531a721f9405f8718818f0e9468882ad0706059450081c3018e357431c877f13f61dac39c8c9e81370ab41b4809b05920a7c1208b8305a20ef417c409b870628044d387b10efe1dac66389fb077a026c501403782ca2fcc4e480fb006e034c1d281d11aba35cc5f68783193e1c6c087813c806f0da43bd8b53053e38845ef85c9018a00dc5fa40c79ae6280a062c6cb0f22435482885770931030600d818e817f0da43b18fb70de102f65018539188502ee4e484d117bd02de01681ab02c22dba016cb53234e2f7a00dc68506fe00b405b817b1676004c5858afd162a28a40a9801b167902de016801302f62cec5858afd162a28a40a48153023e2cf43d5820481230bf46288f74806f2d4c3148be6805b004c198803706fe00b40bd80910176006c05b8da881732efc1e68bc0816f0dfc05b801b8d9617b400d80e50ae21812048c02d00260cc401b80910176052405c8b5d15860a7487a40bb834e29a205cd14d032a05740b98aba812300b40098b9915622d1c526877b06ca05f4048877e805b004c1bf817b005a02e405d8bc117322e343698a4c8177)) (q (ReplayFast.packedGroup 6 0x431c042405b80b6138422c80ad218e0312064c04d0631031601280ad0006019402d809f010245c44c889d513e60da41c48d6b089e0f2c4f04085813e0822040c09f02e9016e02d836b09ae000c060905b01f61c8c07287bf0a06137c04091711515020606080da80b7030404f80ad00b6431c4ed405b8182027c00180ad00ca265c1b4802513fe27e48b889710f2e014e060844f0796279a001c085018a016c00180c9010235cc3c0872320b6027c06089a307120d8c02983cb1ad6113c4cf40818192138404f80c50101032604f80c500b6000c06089ab16f6135c82d84df213d031602d81810182014c064839309c2016c001809f018a0d8c6b98ceb0efe1e042ea85df10061c8c35b905b0c6600944f984f9219a17241e589f70a0a271464e812b019e42b4068cff90c01031606880c100a61384281850709ae0312068c7bd0f7e1f2440187230dfa2aac82d8d7313a5032602d81810182014c02d8003013e03241c2836301d21e04391905b13f20f2c4f3844f1ad50326060805b0006276c255845880b7027c05684fd00b502060408459133902de2ba831681670a8c28981a50686051a057c34f204d023e08d80b080cb02bc2e9837d1fb90096060809f010a009404780bb016629145ce8065135d02ce012808f015a433405d80b30b2629448cd8a4e8167257c4de8ca31375023e06080ad004a000c0738181016602b40128003016e02ec069817b173a26bc57a8b9b0b920b6426b836d0f7a1efc40187230f4a056c2ea808f024a14b2059c025017605ec05989bb230a2f0a059c0ad004a000c05b80bb01a605ec26e847901660b6426b8367230a1efc2d98aff0e46056c047824701c611b400240b3817626f44c285a9071240a2012c0c1004a43340564025813e021401280ad027e02cc1e589f908f213f425b80c913cd02ce09f80ad01660f2c4e9847909fa12dc4e780c982820322059c13f015a35cc6ae81110f0e1df41e5810b0a0d00960428025013f19340564025827e02b427e8025013e03441b480b313b620044b840b38166328c89d89d88167258c6ae896e804b02b401289db140a040484487870efa0f2c0a54025858211e405680a701660454068802501fe26fa08ac11513b2081c0884115815a357463d880d0efa141c062c3cb0189034608a8988816704744ce40258742172405780b306163bbc21a835b04661334090868f004902de06983a5230608c405782e3016e099c2f580d10521052e33781110a0e357422789e6816f173417180b7015e376a0a4c4e5090d051e1b68162828743340a140b7816e11b20a2c14f0e89050e2598514827b185c0614129825239ec1268dec82533c147ad8f5681cb138c0728502824f3f14401855a824b180487d80e28247043c12f411d823a0202088c11113f1032622780c8823b26946ae89a8822b26546ae899682270e2454540ff9aba03fc4e541119aba27da085c44f13c904061c28389135503fe1f286fb22d103f62da8001013903e6368901881eb11a404e40cd89c6193a051c237019a1074051808c81db20c478882c5106103ae2fc8f9c81cb348c3df40db89c2195a068c20d01c502fe1fc8f84814b034c1d28c9f0252048c1ff80a5017d032e11c8296818f391c7c684391f3902fe11b8dea817b0ddc89e408984d21272040c0890102431c0448003145e2cfc2c989990c9a0202044c089010b431c0424089800602b48a481748007060405e8003017e022459f40bd8302000c05f80bd167d000e0c080bf018e032c0018b928197026c0c080c7017e2e745ca83930bbe05ec16f89ae81930f5c7bf40c7811202f2062c9d3089e273a05fc0bf017603140bd8998818b02fc05d80ad230a026c5a440bf817e030605d809b010102fe05d80c100a602fc0bd89bd155620343be8507089e0f2c4d840c186ce135c1c2852b017646145db40bf82f626d205ec4ff00a5022612c8088817713fc05640b98292045c19f816704e209bc7d040b7815e173433240ab870e1d0a048c6d10bda181203bc34f1d1d01ce01c83d280670024085401380ee01cc00b40118022431c00880130ba6340c00980110ba60df481e801300220c2c119823506ae0d6c05785d304ca02fc055837d1fba3f647778435016603b426683cb009a1a3c23785970066009441a812102e20cc404840ab8026004404fc68f084a063a019c14d1b1e009411981a0804b03cc0bf81788023004c7d78013228a004c012873b031e0cb40e680330f4608c41be814d0f6e034c1d282b10bce0a440088145028641da012c025013e2d746038bcd0156275c26c8b99179a02ac4eb80130b960ab41c5837d017e307435080fb06d6051c690815903461c8468f82628157004c861817b0dda306c0638a68813f0094009809f171a172c055908d175626e426c80130b962e341be8bbf017e2f041e6919b22e629345dc808f029a13e431640ab8026430c37680b90175027e00981b7002606b4308914f0d9600943bd80ab013e0d8c844877f0f02200c3b180b708a628042618a02816f06f45fa40ab8b9602ac89c867d04ca03d405e4025802602dc0128b5d1732301c534817b023a275c60e8c0f09b2326422e4025816e02ec0128389013e03044dc904f0efe46445d940c18712027c1c490890efe200c55589f50f6a30d2012c0b7002603041c280250406) (ReplayFast.packedGroup 6 0x1b9c1728080815701bc04c80650006023476580ab00c20284591829f16d502ae00186e10306026403280a7053e2dac51a915905de2d0408f8b66814f000c3708ecb030601945108b2322b20bbc57b811f163d02660018047010f0194043800281030bbc040408788760202032c00300ca0d9c04f809909de01bc04680030dc23b2c1c48ca3010e33ac26885d518421724301409f8876000a04cc06f011a000c3708ecb030628841b2808505de29ca048cca317f5023604686e105de0234370809114ee02645ff8c2b20aa44ec5d14099831a0232048c1830119021e58f8ca31641020661680810042021c600809f02160352043c18d013d02060c4809e80df000c03785c1028501be00186250db612cc04080df00de449c35586990d3e0d341a8857721a60a442f94081828602042e1806f0db612cc28884c701ae3b2c78984151fe60eec23686190d3a0aec87086e5065d020636d860700df16740a140658312008202dcaf7234e2e7a010c08112ca029c02d89e500de279c2798021139e019476580e501f20a7c4cf406f80ca02444e7808700c202044b280a700b627947898ecb01ca0a8c0378976810f029c02d89e51e2626c404889cf06c6020467f896480cb029c043808112ca029c02d89e51e2626c41b180ab01ae278202dc0a700ca02644f0805b1946279a04cc43b014d016e0538065014e00844e786cd0cde0e1c04c89b106c6422489d877f13c21dac244806106620ab408b84911a7a18cc67c805b133d026605386cd20a902460c680a6810f06344e7408589ce03fa040c183014d01960c1896480c301945e280cf030629540308ecb008e2c0c5a6813117a501860328bc5019e06244e08367030629545ec84ef00c101960c680ce80c3018440080e902022f52030ca5509de048a012c3070b1a0244012841501020474249849500c20214875820b1ffa000c088909d1ff604bc00a8189031a0194198808701c60a2c14381350f95021e87680b5010e1a22032c0150416026407190ed016a021c12d80651029021e043846b1f91026638a91788103053484e830880cb107c2d880ca804b02442c680990049010688383d2804b4004001818301b60c1c0308065023a072c08780810c66125c060804114aa00945ec404180821dc43b787330f06039c1c68d0502d613b461340e78a220f048c48a6081b70c1c030808521d6082c032811d0396043c06d909d025e020400a8633092e0304077896513ce039c4e040ef8316144434183311a92092a060c0c1013e033c073c4ef0f1e412a06dc18301cd02160488065023a16341838061039633ec2c0857f017e020427c84088103043c09780f10936136c27880c1013e033c06d904b0e5e1dbc02082f5024a0ab4042832b010202ea048c11d060e0844048840d017b13c4001409188be0472032c11d060e018427b80bd00ca44bc04840bd89ee01843dd808901e204ba048c1110121026680080be812302441838061023a0e9c04c909d1ff604bc00a814f01e202f414387cb1dae0b5c7e4818e817b0e9c15a814f002a13dc077818f017a3b5c11c814481df13dc071818921da02d204cc4f7060e0e74194874b00ca1f52048c11d012213dc183839d0e9601841e083bf20121b0c38a82890bde03bc15f83b306c2427404c4091860e0cc42c6830700c21b44095820b0c0a02440fd412b80c2335418790c503cd047618381330223060c00140bf9dbe02fc08e8db8821304440848bdc80a7014c672403980720f4a093c5671ded00e601c8fc8824b023404f8639019d048675c8dcd02763a0208ec3f71b8502fe1fe80be822b002c1aa41118212045c53e40c981920062085c367100103fe31b80e9871243e205cc0b901fd039e0bd80a6815303944ad81830151039605480e5031a2622072c0e7132a03a44cb8ca3132202a425380e481d302a436a80a901ca039c2538995131e03a44c841018c6616aa07fc117076a08bc87f40e9870e02a408c90110e5e1ccc7f4880d1d92265c258898b029218cc31d83df130d039e07284b30151039607289890152039c4ca80d713220464808872f0ede3c4c2938299130a18cc7eb898681cf03944c480a90dc241544c2912705de265c6ae899081cb063405440118a92153c30340038006004206dc0031bc5034e00187e8819f000c5eb40cd80062a32062c00313f503060018a748177000c5fe40ad80062ca2054c0031325029e00189e2814b000c22a409f800630c2046c003185d02160018ba0810313bc1c3811719fe412c19d8ce080cb19742f84013811a004a02dc3a70aad014e3f18249049a379a012cc7f1a09000e05d80ad218e000c056808101a6009402d8053018202140328025230a2e5a042c0d3177a019605280a9005e038a02dc053013e03044de80ad000601944c2802501ce431c4db89bb135e0e241b289b51aca35ac282877f024e26b48b8895e80a7014c270845900a6021402d80ad218e02b400180c5014e033406783d10149033e00180ad00ca027c4ad896306d21414073896e819b02b4001809f13aa0d8c28280e713f90316056809f137e35cc3c389c50efa141c22783cb1381014e042805b0182014c26b905b0e461e043df850309be2fac8b480c503020332062c0c10955014e04f80c1139a25c44fc8663015a027c8b487870efa014c2834085815a))) (q (q (ReplayFast.packedGroup 6 0x8a00bc0bd001e005c06a883308be0974269809d0836180404380d70295005e00b80bd0292003c017845f1066044403d801b201a08846958179001e00bc05e845f1066044400d83d304ba040200dc0bd106600bc0a88173025a3fea00bc45f001e00bc02b807b0036076408880171ff607743f08178802f003c017805700f6006c0ec81dd022202f406a80a3002e119c40a841b0fc2052c0bc805101c9006e007802f00ae01ec05e845f011212740f087e0801f003c00f80e30b0e006c02d878d0c01006e00790af02c23e746e480cf1f19003e00f80e30b0e00d405e845f02de003c2a487e7015605342fc90ed085e15c41ac814f06be00047dd801b0b46020c3e781f10112329c6a88d630092341a007c05b024e43b400740238ae2014200fc033017a008c02d801f18de0374088845f02de053426985fb0bf2008420e80ef014900ce011805b006602ec088854907a6002c01b801f1b9100de08280208067008c02d801f01ba0444019805b006e17ec6e440378842432c05240338bf217d477781568047017c1f6805f03ae007c00780bd18de3fe4300845f0139007e00f809f2329007e02d8033019e3d3c00f8d5103fe07e40618f2b00ba18fa00fc033019e03746fe805b01b20444040801f0046084c7b64023819e3d3c7cb80451e56128c0758f98803f033c7cb8dfd1e9e011400f900d00763bbc83481571e5617e42518f98803f033c7a78dfd1f2e093400f8d53008a152413280c3140e2a742a0868b04d641a4795856d0946008c7cc8117006e17e42b78eb115363db40b784030b4503662fd8f9c8067016c7bf8033024617ec7c6403380b63d2c2da80dd1bf6007c08880d90bf2055c777900d02423bac019806104d61a2a06ccf4b01ba37ec12685b5003e35042a481111f12180c72d815b1e52008402e85752196036431f85a304d604bc0f8868a814b36f46d38dc51b8e36e42d38565086e02943d087df0262178c6ce826b0e19046e08d811712d5048600883d280d301a46bb80cb024103fe0b783ec81e31a3407f40479bf603347004021828e02040a480f100b640343f380bb0bf6007401a812904ca011c077802100c204fc6fe80c31cf23e5c0d781250e6d04fe09180cf084637ea078c081028e038409f8561201a00bc705812904ca011c07880cd1bf6108c7c3413f81be03840a38dfd0ac238f47a78f95201a00bc06183d3224208042a987371f361e246f7856b04d609d479586ef1ed901ce722817e801f003c09f8ff8801f1f7422f80bd024e134c00783d300e6001c0bd417f811a3dfa08ac111022905ee824812700121ea20a8c1511fb505ce0bd851d02e505f67d38f99019a3e22001c81d000503fe07f8002825f04bc00140d581aa000a0bdd0f3000505e68928002815b02b400140e581ca000a032c06500050246048800282ef43c400140418082000a0bac839000500e601c800282e716ac001417198b6000a0b7c2ef000505b613b800282d7129c00141698966000a0b3c4b100050596257800282c712b400141618dc2000a0afc6d500050576279800282b71b9c001415989ea000a0abc511000505562868002823f047c00141538a16000a0a6c00309e20bbc34080aa829744a400141498312000a0a3c50f000504163488693013102be1a780af020a0c4a0a2c0cd1ea9050e0088ef882831f3409fc0070fcd04e66ea8fa3019e3e4a05bc5a3007a02da09acf73019a3d9a093c12718dd04c62d382730ace178a097cef30a1e3baa023c047161d04ae0398101860a003e2908101001e0fba093cd510196357a092c193049e02a404980f70b79048e6e280cf1f0d047e0c4896e823b38943c681710535011e0238b2a821b3dc46db80cf1ed1040629183cf083d03fe200847100820fc207cc36706ca02a2078ce011f4a108c7ca40ef9b7a07bc6e240e98022403a073ce3d1c76033472040e59f9204e423b40db82ee364a024c43d0ace012413f87d8815b13c48094047815a062405482e1015a0394596804701b62ba2072c0ad233610ec59340db81b6060c51140db870a2c7459240d788ee15dc02840d5805e0102035c3f507c10086035802081a30fec01040cf87f20082066c3f70041032e1fe80208093012409340c584fa000a060c383035502fe05f80c5030625aa05fc17b0312033205dc54900e502e61868222815742cc22f882e814f191c3d64053847a11b402940a18492150413882a50eb61d643ed8789042902462b7850f0a1617d40484015802a043204dcecb000502663218ea8811f13642158156811b0f5c01040878a5e0342036cdad1d4a04ec73640658dc22ad2030c06d0041016e20a80bf0041010e04e8e0a806f0ab41c3836301710086032802100b6020401b8bf709b202ec0438c010d9a41545c88043094e2fec04780a100c1010e02d80810176021c60086cd09e6026201bc05b010202ec0438c01224e016c0408bf90176021c60080430d9a13cc032802120aa129c2598b9117f6023401b806107be3d8c136865f012311a485e8498810f01bc046808100b6021c530809f0121026602d80810a2202ea043c05b0102060c05d4081831a000a032c18900b6061c05d405b80ca000c040808d010e0304055800303120084366905501323b2c04d80a100c2029c164805b168103061c2809900060e1c0c18a348103) (ReplayFast.packedGroup 6 0x54c0218606801b004c10e8f6a800f001c0068583001e05bc1f5400d800e160c0028017004e160c007857d0b0236846ec846f1bae14ec338801b0019001e003802d003236ea016c007006a3732003c005000e11c46bb401982de002a003c02d019e005c0028471000e10842a481690a3e018409d8cc51cee43a401f81530432398464180311cba075c2fa8e0d01420062003c7e7000e05bc09d87cd1ced00b6002802788e201a200bceb3002e059c75a4017805a009c75c80cb019a363475780171d69009e0168ce30ac2009c6c680cf1d5d00b61e5802d006e3abc0678d8d002608747564037805a0f2c01ac16f215d00c607a8602805b0f2c75c80cb019a363475786090c09007653581190039002e002802102a611a42da800109a603f400580230057022c0714021800a11bc0a386a680170014005815300ea01c4234846f08e209740108561043a086c87682e705c6010c0a48009011a00ac21b802d006202a407d80911ce500c61738052805b014c57d402b85ce04f47b78afa80430014005807104ba11a403a8153008600840024029800a02040148149005a05d400f80c5005625c405f8d5d12bd00ae0028081029200b41e581750136007c0158675144e134453e402b805200140408149005a0f2c062809b02c2007c037919b145a29445418f7701f6025c0158336805b026c0b08a1f12c603141e58a4514c603ec04b8e7d002a3812015c0090832352c2da808e805301bc08f806f000a007c54b86a1010229ac0b0806f018a293c0b7809b145600141e58a81016603048d48a1514ba28fc03c85a11a96076408387b30171007658b8c1f005a29aa009c4110025006e0f8800a8027002c00240118b7216540644009802605840b781670036007400580110b2e002404a8602803b18143c68143001d00261a9801b02a6059c00580910b2e180c0ce846109a641ac0048120803701942e483530c0602443034013829205840b7802b000a007c0b080c5002627e461c8c4b176e1364081817102b22a2a009c02901360204009801b003a274a00dc0130102000c0ac8005003e00a48cd801a802702040018159013600ac002801f181a27cc6198b2f00261342015c3cb000900a6037802901023042014c029029205840b78c4920221cbc38d811913ee454c0628bb480530444544401b9826328c5324013870e044a008c0290ade17d42fc81110d4e1ab41a7834d06a20d4c00880310056013404887910b62006c0bb91190b4202bc0998475013203cc00940318bf205ba008c5f50bf21ab41a9856f0022451c01483370b42024400240158062005405a40339f8a200c1078fe7183100a60b4859d0035004e07080df0025008e0b38586803f057c0ae8170803b03e4042401181b63fb2006c55d0b1241b4006400f803a003c00880cf1b9900767cf8f8301a23702008c0cd001d002e00e8147010205a40059055066d002e0b38471028e04440b58121000e002c0178a9f00220504014401d806a054c0a383cf08d205a40b385a30ade03f4301401188e211bc0b4816b02ce40340888149028e03a40088121003a002c017806d019a033c6d98d891b0e36d46c88d7f016e00cc027847f0a860b1c011801f021100d60a381530c0e16d400080f480671524874803d021900a678086048043051c3034019806600840678f97003200a2019c0191f02048c014c1470271008600c8dbf0246051c6ea401f832603dc04b8093088a1cf40d94019803e008400c800522263adc238813b1cfd0066800802900ce15cc8578e8705d605ac056842f003205bc87485f903e23cc47218fad1f2e4454701401982ca02f4053841b0b320062014c067004f1f7405e812b0082002400383ef0a52148423580388043007c6e585490ae6008401483d2804315cc03390af20020bac05e8d9f1b0a05ac056842f1b7e055c0a68d830bf243a403f8dcf03e216ea00fc01f000a05ac2af8d9f1b7e05a42378dd1232a361488981370f1a362c03e8dcf05e619c413f843d17d204745bc401f800a032c0a38fa2802f016401780f0801f3e3c0658dba800b003c00d8005102e181c0078005002e40ec0ad8020800b0444210800f002e00bc0708003098e0574777854f0066085c402801f004e01140024027803e003c01780e100063bbc2a784c70066085c40284210cfe001600780df002e001400d903b01ce03840fb8035006e009c1238517028a3d2a01bc53d0a863ea200fc003003e006c0aa86250d31007e007802f01be005c07080031dde153c2638033042e0014402815502ba136c0a480812076006c0288115066a007c03b803706ae1754130804701da012401d8ac0808f003c00b903b003616dc797804680a3003c01780df01c2000c019880502aa07c4023c01b1f62011c2ae8faa8093031c6254037801e00bc0198805006d011e00d800f002e40ec0738f5d018e38143fe8f34806f044401b4045a23215dc01b403b81f233aa01bc00f01be020400b903b052a00ec03980371c562d6201dc00f002e40ec00d817d01ce00ec14a8e2b16e900ee21e84411efd00de00780df052a052400b903b00e638ac4d1810b147100d60238dfc8067003c00b903b003604d47b640238236271a00fc3370fa60cd200dc00f0ac203840b64017801e02f400b8561022220cc22f825d015a006c05590070836)) (q (ReplayFast.packedGroup 3 0x1bc00f8007010205244ed89d9194627540b18174800f04440008167005100161e58001800e000400281470012003a003c00500c6001a000c00508d2054c01085b5004617ec07e8001001200ac2694007828e001a004c00b000a10440058f9d0032002c06f80e1000a01e400480171ebe381c03f80131f1e012c21c8f79004a003479b806b04e2441200bc00b000a006420280168033002c06f8e46801b15642b687d51e6d002e2078007001a05bc005400d80aa03fa004c00d003239247c7843900110066723800d002f034c7c6400d880a001e0b780070026002e005800c802705bc88b400d9a9a0034002802f08d2) (q (ReplayFast.packedGroup 2 0x43c7e282450e0a0054147400b8016000400f8007000a020404f800d1816306426c8119016203145ce400d801a027c0058001003e001c0028081072a0f346518bcb180a026c0b08b130a721c844018033085a175431986030c0a170c008400d813e0004037801f000a02040a48111182e026c00e400b8002) (ReplayFast.packedGroup 0 0x40a48005000e002c0b3809b02c2415400180f90012136c86f825f0efe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30204 : (runProg 6 (evenMask 217) (s30204,get4 s30204 0) p30204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h62 h64 h72 h76 h80 h88 h98 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1002,Z5184,Z1002,Z1002⟩,⟨(R u98 Z1846 98),Z5716,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7016 u44 44),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4290,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1169,Z5282,Z1169,Z1169⟩,⟨(R Z2210 u44 44),Z6038,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3083,(R Z7282 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u106 Z492 106),Z4519,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6406 u28 28),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3351,(R (R Z7545 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5087,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨(R u113 Z2617 113),(R Z6724 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R Z7771 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),Z5212,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,⟨(R u106 Z2982 106),Z7090,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z276 72),Z4351,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1206,(R Z5319 u103 103),Z1206,Z1206⟩,⟨Z2239,(R Z6122 u88 88),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7341 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z550,Z4586,Z550,Z550⟩,⟨Z1443,Z5470,Z1443,Z1443⟩,⟨(R u113 Z2506 113),(R Z6474 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R (R Z7577 u64 64) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5106,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5612,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2673 120),(R Z6817 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3689,(R Z7810 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1098,Z5234,Z1098,Z1098⟩,⟨Z1996,Z5808,Z1996,Z1996⟩,⟨Z3018,(R Z7152 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z320,Z4402,Z320,Z320⟩,⟨Z1307,Z5367,Z1307,Z1307⟩,⟨(R u45 Z2304 45),Z6210,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3259 u125 125),Z7492,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4639 u103 103),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1473 29),Z5511,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2529 49),(R Z6574 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,(R (R Z7638 u28 28) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z930,Z5128,Z930,Z930⟩,⟨(R u80 Z1651 80),Z5646,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2769 126),(R (R Z6862 u64 64) u104 104),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4219,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5258,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5966,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3044,(R Z7226 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4466,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1354,Z5411,Z1354,Z1354⟩,⟨(R u45 Z2385 45),Z6286,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7515 u28 28) u44 44),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 Z711 80),Z5061,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5541,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2579 49),(R Z6634 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3563,(R Z7680 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z971,Z5151,Z971,Z971⟩,⟨Z1788,Z5677,Z1788,Z1788⟩,⟨(R Z2809 u56 56),(R Z6921 u28 28),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1013 u28 28),Z5194,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1853,Z5722,Z1853,Z1853⟩,⟨(R u49 Z2895 49),Z7029,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4310,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R Z5289 u103 103),Z1187,Z1187⟩,⟨Z2219,(R Z6058 u28 28),Z2219,Z2219⟩,⟨Z3088,(R Z7309 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u106 Z504 106),Z4531,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6426,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3359,(R Z7550 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5091,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1557 29),Z5589,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2650 u56 56),(R Z6768 u28 28),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3619,(R Z7778 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5217,Z1042,Z1042⟩,⟨Z1948,Z5774,Z1948,Z1948⟩,⟨(R u106 Z2988 106),(R Z7094 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z286 72),Z4370,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5332 u103 103),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2270 106),Z6146,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7346 u28 28) u44 44),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z556,Z4598,Z556,Z556⟩,⟨Z1450,Z5476,Z1450,Z1450⟩,⟨(R u113 Z2511 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7598 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z901,Z5112,Z901,Z901⟩,⟨(R u93 Z1595 93),Z5619,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2694 49),(R Z6823 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3716,(R Z7820 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4195,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R Z5239 u103 103),Z1108,Z1108⟩,⟨Z2003,(R Z5825 u103 103),Z2003,Z2003⟩,⟨Z3029,(R Z7162 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R Z325 u8 8),Z4419,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1328 u28 28),Z5376,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3291 126),Z7496,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4682,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6590,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3512,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z934,Z5133,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5655 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z6868 u44 44) u64 64),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨(R Z1147 u88 88),Z5263,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z5986 u28 28),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3048,(R Z7235 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u1 Z414 1),Z4471,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R u45 Z2395 45),(R Z6358 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R Z7531 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z746 u16 16),(R Z5065 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5548,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2589 49),Z6654,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3569,(R Z7703 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z984,(R Z5157 u103 103),Z984,Z984⟩,⟨Z1800,(R Z5684 u103 103),Z1800,Z1800⟩,⟨(R u120 Z2818 120),Z6950,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5200 u103 103),Z1023,Z1023⟩,⟨(R u98 Z1860 98),(R Z5729 u103 103),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2946,(R Z7057 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z255,Z4326,Z255,Z255⟩,⟨(R Z1195 u88 88),Z5302,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨Z3095,Z7314,Z3095,Z3095⟩⟩,⟨⟨(R u12 Z513 12),Z4542,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1407,(R Z5456 u103 103),Z1407,Z1407⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z6446 u64 64),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3384,(R Z7556 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z830,Z5096,Z830,Z830⟩,⟨(R u29 Z1567 29),Z5598,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2654 u56 56),(R Z6795 u28 28),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3645,Z7789,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4158 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5223,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z5782,Z1960,Z1960⟩,⟨(R u106 Z2992 106),(R (R Z7111 u44 44) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z290,Z4379,Z290,Z290⟩,⟨(R u29 Z1261 29),Z5347,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2279 106),(R Z6166 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3211,(R (R Z7370 u44 44) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z560 u76 76),Z4611,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1462 u76 76),(R Z5483 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2517 113),(R Z6514 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R Z7613 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z907,Z5117,Z907,Z907⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5626 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2719 113),(R (R Z6832 u28 28) u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3724,(R (R Z7832 u44 44) u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4203,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1116,Z5246,Z1116,Z1116⟩,⟨Z2041,Z5854,Z2041,Z2041⟩,⟨Z3033,Z7202,Z3033,Z3033⟩⟩,⟨⟨(R u72 Z332 72),Z4434,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1335,Z5385,Z1335,Z1335⟩,⟨(R u109 Z2326 109),(R Z6250 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3295 120),(R Z7503 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4699,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2555 113),(R (R Z6602 u44 44) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R (R Z7662 u88 88) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z957,Z5139,Z957,Z957⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5662,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u126 Z2778 126),Z6875,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3793⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4250,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1154,(R Z5269 u103 103),Z1154,Z1154⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6006,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3054,(R (R Z7241 u28 28) u44 44),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z447 65),Z4491,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5430,Z1375,Z1375⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3321,Z7537,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z755 80),Z5072,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5556,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3578,(R (R Z7710 u28 28) u104 104),Z3578,Z3578⟩⟩,⟨⟨Z989,Z5164,Z989,Z989⟩,⟨(R Z1815 u97 97),Z5697,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2831,(R Z6960 u28 28),Z2831,Z2831⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z5208,Z1030,Z1030⟩,⟨(R u45 Z1873 45),Z5742,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 Z2973 126),Z7086,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4339 u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1199 u88 88),Z5313,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨Z3099,(R Z7321 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R u12 Z519 12),Z4555,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,Z5463,Z1411,Z1411⟩,⟨(R u49 Z2497 49),(R Z6458 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3433,(R (R Z7571 u44 44) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5102,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 Z2665 120),(R Z6807 u28 28),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3672,(R (R Z7799 u44 44) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4170,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1083 93),(R Z5227 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,(R Z5795 u103 103),Z1984,Z1984⟩,⟨Z3006,(R Z7126 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z314,(R Z4391 u103 103),Z314,Z314⟩,⟨(R u93 Z1292 93),(R Z5355 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),(R Z6190 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3235 u64 64),(R Z7387 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z564,(R Z4627 u103 103),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5498,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),(R Z6527 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,Z7625,Z3489,Z3489⟩⟩,⟨⟨Z922,Z5122,Z922,Z922⟩,⟨(R u80 Z1638 80),Z5638,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6849 u44 44),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,⟨Z3741,(R Z7848 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4211,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z5252,Z1127,Z1127⟩,⟨(R (R Z2056 u8 8) u56 56),Z5935,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3038,(R Z7207 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z352 u103 103),Z4447,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z5396 u103 103),Z1347,Z1347⟩,⟨(R u45 Z2338 45),(R Z6266 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3300,(R Z7510 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R Z694 u16 16),Z5057,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5534 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2575,(R Z6614 u104 104),Z2575,Z2575⟩,⟨Z3545,(R (R Z7669 u44 44) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z967,Z5145,Z967,Z967⟩,⟨Z1772,Z5671,Z1772,Z1772⟩,⟨Z2802,(R Z6883 u64 64),Z2802,Z2802⟩,Z3800⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4262,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1161,Z5276,Z1161,Z1161⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7265 u44 44) u104 104),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z462 12),Z4502,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1383 u28 28),Z5434,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,(R Z7541 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z776,Z5079,Z776,Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5563 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2613 113),Z6694,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3594,(R (R Z7722 u28 28) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z995,(R Z5171 u103 103),Z995,Z995⟩,⟨Z1825,(R Z5709 u103 103),Z1825,Z1825⟩,⟨(R u120 Z2871 120),(R Z6987 u28 28),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z5186,Z1005,Z1005⟩,⟨(R u98 Z1847 98),(R Z5717 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7017 u44 44),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4291,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,Z5284,Z1172,Z1172⟩,⟨(R Z2211 u44 44),Z6046,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3085,Z7285,Z3085,Z3085⟩⟩,⟨⟨(R u106 Z495 106),(R Z4522 u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6414,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3352,(R Z7546 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5088,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),Z5580,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2628,Z6726,Z2628,Z2628⟩,⟨Z3616,(R (R Z7775 u64 64) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z5213,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z5760,Z1940,Z1940⟩,⟨(R u126 Z2983 126),Z7091,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u72 Z277 72),Z4358,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1212,Z5322,Z1212,Z1212⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨(R u126 Z3195 126),(R (R Z7342 u64 64) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z551,Z4587,Z551,Z551⟩,⟨Z1444,Z5472,Z1444,Z1444⟩,⟨(R u113 Z2507 113),(R Z6478 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R (R Z7581 u28 28) u44 44),Z3452,Z3452⟩⟩,⟨⟨Z883,(R Z5107 u103 103),Z883,Z883⟩,⟨(R u93 Z1592 93),Z5614,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2678,(R (R Z6818 u28 28) u88 88),Z2678,Z2678⟩,⟨Z3690,(R (R Z7811 u64 64) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4187,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5235,Z1101,Z1101⟩,⟨Z1998,Z5810,Z1998,Z1998⟩,⟨Z3023,(R Z7153 u44 44),Z3023,Z3023⟩⟩,⟨⟨(R Z321 u8 8),Z4403,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1315,Z5368,Z1315,Z1315⟩,⟨(R u45 Z2305 45),Z6214,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3260 u125 125),(R Z7493 u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4646 u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1474 29),Z5512,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2531 49),Z6578,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,(R (R Z7639 u28 28) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z931,Z5129,Z931,Z931⟩,⟨(R Z1654 u88 88),Z5651,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6863 u44 44),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4223 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z5259,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5974,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3045,(R (R Z7227 u28 28) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4467,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨(R u45 Z2386 45),(R Z6290 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7516 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z722 u110 110),Z5062,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1501 29),Z5542,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2586 49),(R Z6638 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3564,(R (R Z7684 u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z979,Z5152,Z979,Z979⟩,⟨Z1789,Z5679,Z1789,Z1789⟩,⟨(R Z2810 u56 56),Z6946,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,Z5195,Z1017,Z1017⟩,⟨Z1854,Z5724,Z1854,Z1854⟩,⟨(R u113 Z2921 113),Z7039,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R Z5291 u103 103),Z1191,Z1191⟩,⟨Z2222,Z6066,Z2222,Z2222⟩,⟨Z3089,Z7311,Z3089,Z3089⟩⟩,⟨⟨(R u106 Z505 106),Z4533,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,Z5449,Z1396,Z1396⟩,⟨(R u80 Z2468 80),Z6430,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3373,Z7553,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z819 80),Z5092,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),Z5592,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2651 u56 56),Z6774,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3620,(R Z7780 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4151,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5219,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1949 u34 34),Z5776,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u126 (R u106 Z2989 106) 126),(R Z7100 u44 44),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩,⟨⟨(R u72 Z287 72),Z4374,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1254,Z5334,Z1254,Z1254⟩,⟨(R u106 Z2271 106),Z6150,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R Z7351 u28 28),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z557,Z4599,Z557,Z557⟩,⟨Z1452,Z5478,Z1452,Z1452⟩,⟨(R u113 Z2512 113),(R Z6498 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R (R Z7605 u44 44) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z903,Z5114,Z903,Z903⟩,⟨Z1606,Z5620,Z1606,Z1606⟩,⟨(R u113 Z2708 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3718,(R (R Z7822 u44 44) u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4198,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1109,Z5241,Z1109,Z1109⟩,⟨Z2031,(R Z5827 u103 103),Z2031,Z2031⟩,⟨Z3030,Z7165,Z3030,Z3030⟩⟩,⟨⟨(R u72 Z328 72),Z4422,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1329 u28 28),Z5381,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2321 109),(R Z6245 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7499,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4683,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5521,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3514,(R (R Z7653 u44 44) u88 88),Z3514,Z3514⟩⟩,⟨⟨Z936,Z5135,Z936,Z936⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5657,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6869,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,Z3765⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4235,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1148,Z5265,Z1148,Z1148⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5994,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3049,(R (R Z7237 u64 64) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u1 Z415 1),Z4474,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,(R Z5423 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2396 45),Z6366,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3318,(R Z7532 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z747 u16 16),Z5067,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),Z5550,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3572,(R (R Z7704 u28 28) u64 64),Z3572,Z3572⟩⟩,⟨⟨Z985,Z5159,Z985,Z985⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5686 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u120 Z2820 120),(R Z6951 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨Z1864,(R Z5731 u103 103),Z1864,Z1864⟩,⟨Z2961,Z7082,Z2961,Z2961⟩⟩,⟨⟨Z256,Z4330,Z256,Z256⟩,⟨(R Z1196 u88 88),Z5304,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨Z3096,Z7318,Z3096,Z3096⟩⟩,⟨⟨(R u12 Z516 12),Z4543,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨(R u49 Z2490 49),(R (R Z6449 u28 28) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5097,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5599,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u120 Z2659 120),(R Z6798 u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3649,(R Z7790 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4159 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5224,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1969 98),(R Z5790 u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2999,(R Z7113 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z292,Z4382,Z292,Z292⟩,⟨(R u93 Z1281 93),Z5351,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2280 106),Z6178,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3232 u64 64),(R (R Z7376 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4618,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1463 u76 76),(R Z5487 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2519 113),(R Z6518 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7614 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z908,Z5118,Z908,Z908⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5627 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2731 u125 125),(R Z6833 u28 28),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3733,Z7835,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,Z5247,Z1117,Z1117⟩,⟨(R (R Z2053 u8 8) u56 56),Z5856,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3034,(R Z7203 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z334 72),Z4435,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1341,Z5389,Z1341,Z1341⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z6251 u28 28),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3296,(R (R Z7504 u88 88) u104 104),Z3296,Z3296⟩⟩,⟨⟨Z671,Z4706,Z671,Z671⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6603 u44 44) u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3536,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z959,(R Z5140 u103 103),Z959,Z959⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5664 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u126 Z2780 126),Z6876,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4251,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1155,Z5271,Z1155,Z1155⟩,⟨(R u106 Z2178 106),Z6010,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7244 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z455,Z4493,Z455,Z455⟩,⟨Z1380,Z5431,Z1380,Z1380⟩,⟨(R u109 Z2411 109),Z6382,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,(R Z7538 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z756 80),Z5074,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5558,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2604 113),Z6678,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R (R Z7712 u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨Z990,(R Z5166 u103 103),Z990,Z990⟩,⟨(R (R Z1817 u97 97) u103 103),Z5699,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2839 u103 103),(R (R Z6971 u28 28) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4131,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1031,Z5209,Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z5744,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2975 106),(R Z7087 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z270 u8 8),Z4346,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1200,Z5314,Z1200,Z1200⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨Z3100,Z7330,Z3100,Z3100⟩⟩,⟨⟨(R u12 Z522 12),(R Z4558 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,Z5464,Z1412,Z1412⟩,⟨(R u49 Z2498 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3434,(R Z7572 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5103,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5605,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u120 Z2667 120),(R Z6810 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3675,(R (R Z7800 u44 44) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4171,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1091,Z5229,Z1091,Z1091⟩,⟨Z1986,Z5802,Z1986,Z1986⟩,⟨Z3009,(R Z7138 u44 44),Z3009,Z3009⟩⟩,⟨⟨Z315,Z4398,Z315,Z315⟩,⟨(R u93 Z1293 93),Z5358,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),(R Z6191 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3237,Z7390,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z567 12),(R Z4630 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),Z5500,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2524 49),(R (R Z6530 u28 28) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z925,Z5124,Z925,Z925⟩,⟨Z1639,Z5640,Z1639,Z1639⟩,⟨(R u120 Z2763 120),(R Z6855 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4214,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,Z5253,Z1131,Z1131⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3041,Z7209,Z3041,Z3041⟩⟩,⟨⟨(R u72 Z380 72),Z4450,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1348,Z5403,Z1348,Z1348⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7511 u64 64) u88 88),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z695 u16 16),Z5058,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5536,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R Z6618 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3546,(R (R Z7671 u44 44) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z968,Z5147,Z968,Z968⟩,⟨Z1782,(R Z5672 u103 103),Z1782,Z1782⟩,⟨Z2804,Z6887,Z2804,Z2804⟩,Z3811⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4266,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1164,(R Z5277 u103 103),Z1164,Z1164⟩,⟨Z2203,(R Z6026 u64 64),Z2203,Z2203⟩,⟨Z3079,(R (R Z7271 u64 64) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z471 12),Z4510,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1384 u28 28),Z5437,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2424 109),(R Z6398 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,(R Z7542 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5080 u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1534 93),(R Z5565 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2614 113),Z6702,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3595,(R Z7725 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z996,Z5178,Z996,Z996⟩,⟨Z1828,Z5711,Z1828,Z1828⟩,⟨(R u120 Z2877 120),(R Z7002 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,Z5191,Z1008,Z1008⟩,⟨(R u98 Z1848 98),Z5719,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z7021 u44 44) u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4294,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R Z5286 u103 103),Z1174,Z1174⟩,⟨(R Z2212 u44 44),Z6050,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,Z7307,Z3086,Z3086⟩⟩,⟨⟨Z502,(R Z4523 u103 103),Z502,Z502⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6418 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3353,(R Z7547 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z813 80),Z5089,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),Z5585,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2648,Z6743,Z2648,Z2648⟩,⟨Z3617,(R Z7776 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),(R Z5214 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1945 u34 34),(R Z5762 u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u126 (R u106 Z2984 106) 126),Z7092,(R u126 (R u106 Z2984 106) 126),(R u126 (R u106 Z2984 106) 126)⟩⟩,⟨⟨(R u72 Z284 72),Z4366,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5328,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2241,(R Z6138 u104 104),Z2241,Z2241⟩,⟨(R u126 Z3197 126),(R Z7344 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z554,(R Z4589 u103 103),Z554,Z554⟩,⟨Z1446,(R Z5473 u103 103),Z1446,Z1446⟩,⟨(R u113 Z2508 113),(R Z6482 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7582 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z894,Z5109,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5616,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2681,(R (R Z6821 u88 88) u104 104),Z2681,Z2681⟩,⟨Z3691,(R Z7818 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4190,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1106,Z5236,Z1106,Z1106⟩,⟨Z1999,Z5815,Z1999,Z1999⟩,⟨Z3026,(R Z7154 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R Z322 u8 8),Z4410,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1316,Z5370,Z1316,Z1316⟩,⟨(R u45 Z2312 45),(R Z6230 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u125 125),(R Z7494 u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z618,(R Z4647 u103 103),Z618,Z618⟩,⟨(R u29 Z1475 29),Z5515,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R (R Z7640 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z932,(R Z5130 u103 103),Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5653,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2772 120),(R Z6864 u44 44),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4230,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R Z5260 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3046,(R (R Z7231 u44 44) u88 88),Z3046,Z3046⟩⟩,⟨⟨Z406,Z4469,Z406,Z406⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨(R u45 Z2393 45),Z6350,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u126 Z3306 126),(R Z7517 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u29 Z1502 29),(R Z5543 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2587 49),(R Z6646 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3566,(R (R Z7687 u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z980,Z5154,Z980,Z980⟩,⟨Z1791,(R Z5681 u103 103),Z1791,Z1791⟩,⟨(R u120 Z2815 120),(R Z6947 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨(R u98 Z1858 98),(R Z5726 u103 103),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2934 113),(R Z7052 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z244,Z4318,Z244,Z244⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨Z2223,(R Z6070 u104 104),Z2223,Z2223⟩,⟨Z3093,(R Z7312 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R Z506 u76 76),Z4534,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,Z5453,Z1402,Z1402⟩,⟨(R u80 Z2471 80),Z6434,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3375,Z7554,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5093,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2652,(R Z6778 u64 64),Z2652,Z2652⟩,⟨Z3642,(R (R Z7781 u44 44) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4154,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1050 29),Z5221,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u98 Z1956 98),Z5778,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u126 Z2990 126),(R Z7106 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u72 Z288 72),Z4377,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1255 29),Z5335,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2273,Z6154,Z2273,Z2273⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7352 u28 28) u64 64),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z558,Z4602,Z558,Z558⟩,⟨Z1454,Z5480,Z1454,Z1454⟩,⟨(R u113 Z2514 113),(R (R Z6506 u28 28) u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R (R Z7611 u64 64) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z904,Z5115,Z904,Z904⟩,⟨(R (R Z1627 u16 16) u28 28),Z5622,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2713 113),(R Z6830 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3719,(R Z7823 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4199,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z5242,Z1111,Z1111⟩,⟨Z2032,(R Z5829 u103 103),Z2032,Z2032⟩,⟨Z3031,Z7174,Z3031,Z3031⟩⟩,⟨⟨(R u72 Z329 72),Z4426,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1330 u28 28),(R Z5382 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2322 109),(R Z6246 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3293 126),(R Z7500 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4691,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2553 113),(R Z6598 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3522,(R (R Z7659 u64 64) u88 88),Z3522,Z3522⟩⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5658,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u120 Z2776 120),(R Z6873 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4242,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1149,Z5267,Z1149,Z1149⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5998 u104 104),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3050,(R Z7239 u28 28),Z3050,Z3050⟩⟩,⟨⟨(R u65 Z434 65),(R Z4483 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u45 Z2397 45),(R Z6370 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨(R Z748 u16 16),Z5068,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5551 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2591 49),Z6662,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3574,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z986,Z5160,Z986,Z986⟩,⟨(R (R Z1813 u97 97) u103 103),Z5693,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u120 Z2822 120),(R Z6952 u44 44),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5205,Z1025,Z1025⟩,⟨(R Z1869 u104 104),Z5738,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2967 u42 42) u62 62),(R Z7083 u88 88),(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩⟩,⟨⟨Z264,Z4334,Z264,Z264⟩,⟨(R Z1197 u88 88),Z5306,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2233,Z6086,Z2233,Z2233⟩,⟨Z3097,(R Z7319 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u12 Z517 12),Z4550,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R u49 Z2491 49),(R (R Z6450 u28 28) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3390,(R (R Z7567 u28 28) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5099,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5600 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u120 Z2660 120),(R Z6805 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3651,(R (R Z7797 u44 44) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4166,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1077 93),Z5225,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5791 u103 103),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3000,(R (R Z7117 u64 64) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z298,Z4386,Z298,Z298⟩,⟨(R u93 Z1286 93),Z5353,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2282 106),(R Z6186 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),(R (R Z7382 u44 44) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4619,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1464 u76 76),Z5494,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6522 u28 28),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3467,(R (R Z7617 u44 44) u64 64),Z3467,Z3467⟩⟩,⟨⟨Z920,(R Z5119 u103 103),Z920,Z920⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5629 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2734,(R Z6836 u28 28),Z2734,Z2734⟩,⟨Z3735,Z7844,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4207,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,Z5248,Z1119,Z1119⟩,⟨(R (R Z2054 u8 8) u56 56),Z5861,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3035,(R Z7204 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z340,(R Z4439 u103 103),Z340,Z340⟩,⟨Z1344,(R Z5391 u103 103),Z1344,Z1344⟩,⟨(R u45 Z2331 45),Z6258,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u120 Z3298 120),(R (R Z7505 u44 44) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4707,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),Z5531,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),(R Z6606 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,(R (R Z7667 u44 44) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z960,Z5142,Z960,Z960⟩,⟨Z1765,Z5666,Z1765,Z1765⟩,⟨Z2787,(R Z6877 u64 64),Z2787,Z2787⟩,Z3795⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4254,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1158,Z5272,Z1158,Z1158⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6014,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z7247 u28 28) u64 64),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R Z1381 u28 28),Z5432,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,(R (R Z7539 u44 44) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z757 80),Z5077,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),(R Z5560 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2605 113),Z6682,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R (R Z7716 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨Z992,(R Z5167 u103 103),Z992,Z992⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u120 Z2867 120),(R (R Z6974 u88 88) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,⟨Z1035,Z5210,Z1035,Z1035⟩,⟨(R u109 Z1906 109),Z5746,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 (R u106 Z2978 106) 126),(R Z7088 u44 44),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩,⟨⟨(R Z273 u8 8),Z4347,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1202,Z5316,Z1202,Z1202⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3103,(R (R Z7332 u28 28) u88 88),Z3103,Z3103⟩⟩,⟨⟨Z528,Z4567,Z528,Z528⟩,⟨Z1440,(R Z5465 u103 103),Z1440,Z1440⟩,⟨(R u49 Z2502 49),(R (R Z6466 u44 44) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3437,(R Z7575 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5104,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5607,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u120 Z2671 120),(R Z6811 u44 44),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3680,(R (R (R Z7802 u44 44) u64 64) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨Z1095,Z5230,Z1095,Z1095⟩,⟨Z1987,Z5804,Z1987,Z1987⟩,⟨Z3012,(R (R Z7145 u44 44) u104 104),Z3012,Z3012⟩⟩,⟨⟨Z316,Z4399,Z316,Z316⟩,⟨(R u93 Z1299 93),Z5363,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),Z6198,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,(R Z7489 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4631 u103 103),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1471 29),Z5502,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2526 49),(R (R Z6531 u28 28) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z926,Z5126,Z926,Z926⟩,⟨(R u80 Z1642 80),Z5642,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u120 Z2764 120),(R (R Z6856 u44 44) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4215,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5255,Z1138,Z1138⟩,⟨(R Z2107 u42 42),Z5958,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3042,(R Z7214 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4451,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1349,Z5407,Z1349,Z1349⟩,⟨(R u45 Z2383 45),Z6274,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u126 Z3302 126),(R Z7513 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z696,Z5059,Z696,Z696⟩,⟨(R u93 Z1494 93),Z5537,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2577 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z969,Z5148,Z969,Z969⟩,⟨Z1783,Z5674,Z1783,Z1783⟩,⟨Z2805,(R Z6905 u88 88),Z2805,Z2805⟩,Z3813⟩⟩,⟨⟨⟨Z194,Z4270,Z194,Z194⟩,⟨Z1165,Z5279,Z1165,Z1165⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨Z3080,(R (R Z7277 u44 44) u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u12 Z473 12),Z4511,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R Z1385 u28 28),Z5438,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2435,(R Z6401 u88 88),Z2435,Z2435⟩,⟨Z3339,(R Z7543 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z806 80),Z5082,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5572,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2615 113),(R Z6706 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,(R (R Z7732 u28 28) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z999,Z5180,Z999,Z999⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z7009 u44 44) u104 104),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u28 28),Z5193,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1852,Z5720,Z1852,Z1852⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7026 u64 64),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4302,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R Z5287 u103 103),Z1186,Z1186⟩,⟨(R Z2214 u44 44),(R Z6054 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3087,(R Z7308 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z503 106),Z4530,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,(R Z5446 u103 103),Z1394,Z1394⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6422 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3357,(R Z7548 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5090,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),Z5587,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2649 u56 56),(R Z6753 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3618,(R Z7777 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),Z5216,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1946 u34 34),(R Z5767 u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u126 Z2985 126),Z7093,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u72 Z285 72),Z4367,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5330,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2269 106),(R Z6142 u44 44),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7345 u28 28) u104 104),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z555,(R Z4591 u103 103),Z555,Z555⟩,⟨Z1448,Z5475,Z1448,Z1448⟩,⟨(R u113 Z2510 113),(R Z6486 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R (R Z7587 u28 28) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z900,Z5110,Z900,Z900⟩,⟨(R u93 Z1594 93),(R Z5617 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2682 49),(R (R Z6822 u44 44) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3706,(R Z7819 u44 44),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4194,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1107,Z5238,Z1107,Z1107⟩,⟨Z2001,(R Z5823 u103 103),Z2001,Z2001⟩,⟨Z3028,(R (R Z7157 u44 44) u64 64),Z3028,Z3028⟩⟩,⟨⟨(R Z323 u8 8),Z4418,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1327,(R Z5374 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3263 u125 125),Z7495,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4675,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),Z5516,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2550 113),Z6586,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R (R Z7641 u28 28) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z933,Z5132,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2773 120),(R Z6865 u44 44),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4231,Z139,Z139⟩,⟨(R Z1145 u88 88),Z5262,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5982 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3047,(R Z7233 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z408 1),Z4470,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R u45 Z2394 45),(R Z6354 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3307 120),(R (R Z7521 u28 28) u64 64),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z745 u16 16),Z5064,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5545,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2588 49),(R (R Z6651 u44 44) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3568,(R (R Z7698 u28 28) u44 44),Z3568,Z3568⟩⟩,⟨⟨Z983,Z5156,Z983,Z983⟩,⟨Z1799,(R Z5682 u103 103),Z1799,Z1799⟩,⟨(R u120 Z2817 120),(R Z6948 u28 28),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨(R u98 Z1859 98),(R Z5727 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2942 u125 125),Z7054,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1193,Z5300,Z1193,Z1193⟩,⟨Z2224,(R Z6074 u44 44),Z2224,Z2224⟩,⟨Z3094,(R Z7313 u44 44),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4535,Z512,Z512⟩,⟨Z1406,Z5455,Z1406,Z1406⟩,⟨(R u80 Z2480 80),Z6442,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3382,Z7555,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5094 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5597,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2653 u56 56),(R Z6794 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3644,(R Z7786 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4155,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1065,Z5222,Z1065,Z1065⟩,⟨(R u98 Z1957 98),Z5780,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 (R u106 Z2991 106) 126),(R (R Z7107 u28 28) u88 88),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩,⟨⟨(R u72 Z289 72),Z4378,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1260 29),Z5339,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2274,Z6162,Z2274,Z2274⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7369 u64 64),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z559 u76 76),Z4603,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1460 u76 76),(R Z5482 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2515 113),(R Z6510 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R Z7612 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z906,Z5116,Z906,Z906⟩,⟨(R (R Z1628 u28 28) u64 64),Z5624,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2714 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3722,(R Z7825 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4202,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z5244,Z1114,Z1114⟩,⟨Z2035,(R Z5831 u103 103),Z2035,Z2035⟩,⟨Z3032,(R Z7176 u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z331 72),Z4427,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1333 u28 28),Z5384,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2324 109),(R Z6247 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3294 126),(R (R Z7501 u28 28) u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4698,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6599 u64 64),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3528,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z954,Z5138,Z954,Z954⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5660,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u126 Z2777 126),Z6874,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4243,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1151,Z5268,Z1151,Z1151⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z6002 u44 44),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3052,(R (R Z7240 u28 28) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),Z4490,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z5426,Z1374,Z1374⟩,⟨(R u45 Z2398 45),(R Z6374 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,Z7536,Z3320,Z3320⟩⟩,⟨⟨Z750,Z5070,Z750,Z750⟩,⟨(R u93 Z1527 93),Z5554,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2602 113),Z6666,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,(R (R Z7709 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z988,Z5162,Z988,Z988⟩,⟨(R (R Z1814 u97 97) u103 103),Z5695,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2828,Z6953,Z2828,Z2828⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,Z5207,Z1029,Z1029⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R Z2970 u42 42),(R Z7084 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z267,(R Z4338 u103 103),Z267,Z267⟩,⟨(R Z1198 u88 88),Z5311,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2234,Z6090,Z2234,Z2234⟩,⟨Z3098,(R Z7320 u88 88),Z3098,Z3098⟩⟩,⟨⟨(R u12 Z518 12),Z4551,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,Z5461,Z1410,Z1410⟩,⟨(R u49 Z2495 49),(R (R Z6451 u28 28) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3432,(R (R Z7570 u88 88) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5101,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u120 Z2661 120),(R Z6806 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3656,(R (R Z7798 u44 44) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4167,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5226,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R Z5793 u103 103),Z1983,Z1983⟩,⟨Z3005,(R (R Z7121 u28 28) u44 44),Z3005,Z3005⟩⟩,⟨⟨Z300,(R Z4390 u103 103),Z300,Z300⟩,⟨(R u93 Z1287 93),Z5354,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2293 u76 76),(R Z6187 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3234 u64 64),Z7383,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4626 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1465 u76 76),Z5496,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2522,(R Z6526 u28 28),Z2522,Z2522⟩,⟨Z3488,(R Z7622 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z921,Z5121,Z921,Z921⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5631 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2757 u56 56),(R Z6837 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3737,Z7846,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1120,Z5249,Z1120,Z1120⟩,⟨(R (R Z2055 u8 8) u56 56),Z5867,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3037,Z7206,Z3037,Z3037⟩⟩,⟨⟨Z343,Z4446,Z343,Z343⟩,⟨Z1346,(R Z5392 u103 103),Z1346,Z1346⟩,⟨(R u45 Z2333 45),(R Z6262 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3299 120),(R Z7506 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4726,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6610 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3542,(R (R Z7668 u44 44) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z962,Z5143,Z962,Z962⟩,⟨Z1770,Z5667,Z1770,Z1770⟩,⟨Z2801,(R Z6882 u64 64),Z2801,Z2801⟩,Z3799⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4258,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1160,Z5274,Z1160,Z1160⟩,⟨(R (R u106 Z2185 106) u110 110),Z6018,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7264 u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4495,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1382 u28 28),Z5433,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2420 109),Z6390,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z7540 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z758 80),Z5078,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1532 93),(R Z5561 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2612 113),(R Z6686 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3593,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3593,Z3593⟩⟩,⟨⟨Z993,(R Z5169 u103 103),Z993,Z993⟩,⟨Z1824,Z5708,Z1824,Z1824⟩,⟨(R u120 Z2868 120),(R (R Z6975 u44 44) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4135,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z5211,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5751,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u126 Z2979 126),Z7089,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u72 Z275 72),Z4350,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1203,Z5318,Z1203,Z1203⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨Z3104,(R (R Z7336 u44 44) u88 88),Z3104,Z3104⟩⟩,⟨⟨Z531,Z4578,Z531,Z531⟩,⟨Z1441,Z5467,Z1441,Z1441⟩,⟨(R u49 Z2505 49),(R Z6470 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,(R Z7576 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5105,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5608,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2672 120),Z6813,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3684,(R (R Z7807 u64 64) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4179,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5232,Z1096,Z1096⟩,⟨Z1995,Z5806,Z1995,Z1995⟩,⟨Z3015,(R (R Z7151 u64 64) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z317,Z4401,Z317,Z317⟩,⟨Z1304,(R Z5365 u103 103),Z1304,Z1304⟩,⟨(R u45 Z2300 45),(R Z6202 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u125 125),(R Z7490 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4638 u103 103),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u29 Z1472 29),Z5510,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2527 49),(R Z6570 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R (R Z7637 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R u80 Z1644 80),Z5644,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2768 126),(R Z6858 u104 104),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5257,Z1140,Z1140⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5962,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3043,(R Z7216 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4458,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1353,Z5409,Z1353,Z1353⟩,⟨(R u45 Z2384 45),Z6278,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u126 Z3303 126),(R (R Z7514 u28 28) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z708 80),Z5060,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),Z5539,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2578 49),(R Z6630 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3550,(R (R Z7677 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z970,(R Z5149 u103 103),Z970,Z970⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨Z2807,Z6918,Z2807,Z2807⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4282 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨Z3082,Z7278,Z3082,Z3082⟩⟩,⟨⟨Z491,Z4514,Z491,Z491⟩,⟨Z1388,Z5442,Z1388,Z1388⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6402 u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3341,(R Z7544 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z807 80),Z5083,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5576,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2616 113),(R Z6720 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R (R Z7769 u44 44) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z1001,Z5182,Z1001,Z1001⟩,⟨(R (R Z1839 u34 34) u44 44),Z5714,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7011 u104 104),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30204 ok30204)
