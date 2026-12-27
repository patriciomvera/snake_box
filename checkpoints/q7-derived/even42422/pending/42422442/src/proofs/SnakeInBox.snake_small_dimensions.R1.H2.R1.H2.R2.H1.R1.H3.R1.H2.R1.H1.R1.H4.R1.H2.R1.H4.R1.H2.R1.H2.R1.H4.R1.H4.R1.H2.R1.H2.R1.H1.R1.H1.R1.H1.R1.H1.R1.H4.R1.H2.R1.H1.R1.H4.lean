import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 135255768875116) (lf 57349)) (node (lf 855771350710796430) (lf 8265006115321614434320) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 8264961099116549947444) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1044953871208480856) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760533807327459983364) (lf 83568118751256) (lf 1153055657374416952) (lf 79791760533807327459983364)) (node (lf 15771984011) (lf 864774696573861912) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769540) (lf 16912449612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135037413930598572) (lf 9002758780282980319240) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 11678277678) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 10469605404) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967054535) (lf 1130534358420930582) (lf 14967054535) (lf 14967054535)) (node (lf 1711436585126035516) (lf 82473304375316) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 100615985504407) (lf 1135023662652096579) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455200006170) (lf 810742496161595436) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820749) (lf 108862053597232) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 134151425392676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3539313) (lf 1153022670817132582) (lf 1597579)) (node (lf 10773348923200854310916) (lf 138548129792016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 8265096207105371308084) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 107212853313564) (lf 1153055658179723332) (lf 10268844169)) (node (lf 25841409253391) (lf 9298167903037351002136) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339946054) (lf 137997836484616) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040902830) (lf 8560172030501967134728) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9297933719155262193694) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568620961942) (lf 1704091) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 141304157438144) (lf 8707601874500905631764) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945346069) (lf 684626313297985552) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 891813891691561016) (lf 778319) (lf 778319)) (node (lf 3506487) (lf 14496235568) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1351813) (lf 3506557) (lf 1044942872669356080) (lf 1351813)) (node (lf 11745419399) (lf 711652309108768792) (lf 11745419399) (lf 11745419399)) (node (lf 15503777927) (lf 954863182198456374) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 1153002877594271752) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537279621) (lf 864780749256523806) (lf 1099005866386817128) (lf 10537279621)) (node (lf 3288719405) (lf 7822194192156302082076) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 738675560569667598) (lf 1990867) (lf 1990867)) (node (lf 16577880275) (lf 8781623031379431981064) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 864777994974527518) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 2097403) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 1153055654958497812) (lf 3326217) (lf 3326217))) (node (node (lf 119307280490633) (lf 6420178585559972954128) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 810743595539005486) (lf 12685058205) (lf 12685058205)) (node (lf 123709890961617) (lf 972885282054144068) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162439) (lf 118760409858116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 1044953867785797680) (lf 9597689991)) (node (lf 15637717129) (lf 783709903281045528) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 118756383326216) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 810742501865848876) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 7379517370382741323804) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 137998641790996) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513980628) (lf 118756785979406) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230218758660702340) (lf 622659) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 8265096195010743402526) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1130511269750145062) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 972859988790083606) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 7379481334988652527632) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 109962840309806) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349)) (node (lf 3342675) (lf 15839395948) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 135256305746036) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 8265042144118633463824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922744) (lf 8265006135112823734324) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1130538760896692312) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143287027277828) (lf 13087473688) (lf 972891881875374148) (lf 9740205143287027277828)) (node (lf 11068532865974057410602) (lf 9298023787849274884120) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8560262142083443769480) (lf 1135030259721961550) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554371768492) (lf 972852292208689160) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9731956873) (lf 1135014320159031342) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025301) (lf 10469621788) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577667223) (lf 16845668388) (lf 16577667223) (lf 16577667223)) (node (lf 9445872513900345131228) (lf 7969669061156398088212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 1548443) (lf 9297969755648862617644) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 118757658394672) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 101166210285606) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3162487) (lf 1062963872409681958) (lf 1089541)) (node (lf 11611185285) (lf 6715317487938654404632) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 138550545711156) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 9002650693891923230728) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 954870333855924252) (lf 1071971073811923014) (lf 7379382255801213173892)) (node (lf 96218744414351) (lf 6715326497336932417564) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085524113) (lf 138002669043720) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449944113) (lf 7969885227341442498568) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 95668115193886) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332377) (lf 16846094424) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 140747420860436) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 9297843639466133225488) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 11543347244) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 1130533261190987832) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 16375513136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 140750642249776) (lf 13221798021)) (node (lf 15503515783) (lf 9297870665461944008728) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 116560447045686) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 6789077433839769534472) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479498884) (lf 107212987531294) (lf 1099008065410072684) (lf 774704907479498884)) (node (lf 35737416605713) (lf 6715398554930970476572) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972369477) (lf 882790748645785614) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329415253) (lf 8781713103371979554824) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516339658901) (lf 109964249645128) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 9298023791147809767454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627771322520) (lf 828752501791981604) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3490065) (lf 118757322850326) (lf 3490065) (lf 3490065))) (node (node (lf 972861642219094152) (lf 86871082516496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 819750794793762862) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005191888) (lf 1071964473856475204) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342663) (lf 134153572876356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 711652308504789016) (lf 1153029269094957112) (lf 10134610055)) (node (lf 127554490237064) (lf 7084360455804573614104) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107668906183) (lf 138551351017536) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 134149546344456) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 11544059948) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 1071941933398343700) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 17181032462) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 17044108140563) (lf 138551552344140) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639129) (lf 138549069316126) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 138002669289510) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 7969822184643240591382) (lf 3473695) (lf 3473695))) (node (node (lf 1279072875734867994) (lf 9297942718657935556624) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12819292319) (lf 11677564974) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (node (lf 3211609) (lf 2097360) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 9002902910864219226148) (lf 1335429)) (node (lf 1351843) (lf 9664299024) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 109963242962996) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130538761970434152) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 774708756574732316) (lf 1098992671441977412) (lf 110511187370119)) (node (lf 15906218149) (lf 83568118824984) (lf 15906218149) (lf 15906218149)) (node (lf 128656485138570) (lf 138553498501216) (lf 128656485138570) (lf 128656485138570)) (node (lf 7449731119) (lf 1107960283043069960) (lf 7449731119) (lf 7449731119))) (node (node (lf 114358941237384) (lf 98961147322420) (lf 114358941237384) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 138548935098396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577716423) (lf 2056240) (lf 16577716423) (lf 16577716423)) (node (lf 9335178535360133824700) (lf 101165002326036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615985488007) (lf 16913031292) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 8264961094718503436332) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 138004547862576) (lf 15101304989) (lf 15101304989)) (node (lf 3522863) (lf 129753513033766) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 1153051258119880742) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 702645109988229144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 8265006136212335362102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535))) (node (node (lf 1400971) (lf 10469531676) (lf 1153051260267364422) (lf 1400971)) (node (lf 855780147877691534) (lf 8264852999531353325596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034097808) (lf 1130534357481406472) (lf 15034097808) (lf 15034097808)) (node (lf 202317388120112) (lf 972891877848842248) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 46732801155093) (lf 107215269232704) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 8264952079822667284510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549287205720621080) (lf 16846258284) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3416479) (lf 936857584076898324) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560988180) (lf 6641530507245635469328) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094009373) (lf 11543363628) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 140754334187576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 13960151096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 140750776483888) (lf 2617319431)) (node (lf 12416508069) (lf 774702703892070424) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1153003977105915912) (lf 15503777959) (lf 15503777959))) (node (node (lf 94568470102148) (lf 954849988058832926) (lf 140753864622196) (lf 94568470102148)) (node (lf 1466419) (lf 7822203199355556839452) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1071941932995690510) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798484) (lf 1153052355618258952) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136316053) (lf 10939383884) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 9298059819944828796958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 972867689868099620) (lf 778315) (lf 778315)) (node (lf 3211543) (lf 135249997512726) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850651272) (lf 774698305845559312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 100067235512366) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909264) (lf 1130538759554515012) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457357) (lf 118760544075846) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 878297595049787416) (lf 1044949475108126776) (lf 13355901063)) (node (lf 1400875) (lf 9297969744653746339864) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 116561655005256) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 7305649318299359805448) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938927759) (lf 878300895061114926) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 7822284264148849655836) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 137998776008726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 140747018207246) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256524826167014998022) (lf 1597518) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526425) (lf 783720898263105580) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1130533259983028262) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 1098992668354969622) (lf 3195173) (lf 3195173))) (node (node (lf 14832607389) (lf 7822230214356251344912) (lf 14832607389) (lf 14832607389)) (node (lf 11806208975238779568176) (lf 11677581358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 138004280246376) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 135254426697816) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 114360349753382) (lf 1335431)) (node (lf 1351717) (lf 1134986279256702992) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1135006070465986612) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1130537662861443182) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 864780749122306076) (lf 8707836088069808390212) (lf 110510650499205)) (node (lf 26941189349415) (lf 10201186328) (lf 26941189349415) (lf 26941189349415)) (node (lf 1495254455082893380) (lf 1130493675550572552) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040935654) (lf 1153022668803866632) (lf 16040935654) (lf 16040935654))) (node (node (lf 5570224147) (lf 12080930868) (lf 5570224147) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 7084324430306089467934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621060294) (lf 16845930564) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 141304224555201) (lf 129752305074196) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6715326495144419672198) (lf 6420151563962208682000) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1400987) (lf 7822284272944942678060) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 138005084799024) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 12348489776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 140749836845104) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 6346391613663047041048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 109963377180726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 936830095480487944) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 783715955963707422) (lf 1071975472529522776) (lf 13624500363)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512450370236071954) (lf 698139315632504846) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 7986896979) (lf 1098992667415445512) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840614172431630340) (lf 1008911880586788928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 819741998834958366) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368537) (lf 16510050422) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 1107999867475509268) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 702640711941718032) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802136) (lf 114362363183131) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178821) (lf 135252279214136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 107212048007184) (lf 130855843250224) (lf 4764852231)) (node (lf 15637880999) (lf 9297933715856727310360) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745161) (lf 12885524544) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 101164197019656) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 1134996726899245086) (lf 1153052362329145452) (lf 25840603766799)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 16845537300) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 91268994875406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 116561319460940) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 1134993975838081054) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 140754334023716) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 936839992024809494) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 9297933711458680799248) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 7822284274044454305838) (lf 516151) (lf 516151)) (node (lf 843843) (lf 972886381565771846) (lf 843843) (lf 843843)) (node (lf 3457359) (lf 135253218738246) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 864780748853870616) (lf 1107999869891428408) (lf 13745036271623)) (node (lf 11611234443) (lf 100065759117336) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 639052) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792233005) (lf 747672308155727880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 711647915559436422) (lf 95668451000366) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 7822320292945868685340) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130512368188047382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 1062963870799069198) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 1008922871206674499) (lf 87421443301523) (lf 87421443301523)) (node (lf 499739) (lf 95669054717996) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 140754334040102) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 107763145932836) (lf 3162407) (lf 3162407))) (node (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 123156980039726) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 138005085552756) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 135255500439656) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 17181802604) (lf 548869)) (node (lf 999886538786652302) (lf 105562780467216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 100067638165556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130533263338471512) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205138888510980100) (lf 954852741401444376) (lf 936857587298123844) (lf 9740205138888510980100)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 14227767374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307833233580) (lf 882780298319101960) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1134992876326453276) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967054487) (lf 1130538756467507222) (lf 14967054487) (lf 14967054487)) (node (lf 14020088509751603462204) (lf 675621311187435540) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10671562903) (lf 1135023667417153620) (lf 10671562903) (lf 10671562903)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 138001997414448) (lf 8389369941) (lf 8389369941)) (node (lf 3375405) (lf 135250937036836) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3178869) (lf 936856485773213734) (lf 1335443)) (node (lf 10773348927598900822020) (lf 5829873772398985314328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 116560312827956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 6124958618387998687240) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 89620667285532) (lf 972891882009591878) (lf 110511187435657)) (node (lf 34637770711055) (lf 138548666662936) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423038629232654) (lf 1130511267736879112) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 131407344877742) (lf 8707745983091911983112) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 783713201681711134) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568218308758) (lf 2056400) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248813248) (lf 936839991890591764) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759301641) (lf 684626313432203280) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 94563235102764) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 114361558589496) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 15570108464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3539325) (lf 1062957271447273520) (lf 1613957)) (node (lf 15503581351) (lf 711652309242986520) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 1008906378532208694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 82472499068936) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611021445) (lf 864777994370547742) (lf 1108013065641574504) (lf 11611021445)) (node (lf 35737416622097) (lf 94568469331996) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728659) (lf 747682759824424974) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 1153040260990173192) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 1135012670153392192) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 864777995108745246) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493337) (lf 747687708499165220) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 10066722838) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007061) (lf 6641539514444890226704) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 810743595673223214) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 1130522266879852612) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211591) (lf 127556503011396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 1134986279256612880) (lf 140753326932016) (lf 10134560903)) (node (lf 15637880969) (lf 7822203197156533583896) (lf 15637880969) (lf 15637880969)) (node (lf 119311039013063) (lf 9298113881832055013440) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726091) (lf 127552476479496) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 864785697394393132) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864371) (lf 819740899189112860) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510599237781) (lf 882790749048438804) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 129751902421006) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957683957892) (lf 1597516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 116558836432926) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 891803996086911014) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 1107967979624464406) (lf 3359007) (lf 3359007))) (node (node (lf 1279055281468424212) (lf 783705505100316688) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575599) (lf 95662746730542) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1071965573368102982) (lf 1990885) (lf 1990885)) (node (lf 3391829) (lf 15973613678) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 17181868148) (lf 1106053)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 105565196386356) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432583) (lf 1134996726496591896) (lf 1044949475913433156) (lf 84122371432583)) (node (lf 11611234469) (lf 7822320290746845429784) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 16912449614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 1044909887320358920) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 819754099167117364) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 116558702215196) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577618119) (lf 11141341222) (lf 16577618119) (lf 16577618119)) (node (lf 9445872513900345131196) (lf 8707538824106122330132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985488019) (lf 1135030264486920288) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 138003205521456) (lf 8389369885) (lf 8389369885)) (node (lf 3359023) (lf 107763280150566) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3211639) (lf 1071971071664439334) (lf 1409359877)) (node (lf 15369347237) (lf 7084252369413516525592) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 864791189114060854) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 5534689829625983565832) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 1008895937198424092) (lf 1098992671576195142) (lf 1138699)) (node (lf 105015105872015) (lf 7084261378811794538524) (lf 105015105872015) (lf 105015105872015)) (node (lf 15034097864) (lf 1130522262853320712) (lf 15034097864) (lf 15034097864)) (node (lf 7315726385) (lf 8560181037701221892104) (lf 7315726385) (lf 7315726385))) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 9297942726354516951070) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 15570526312) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 7969822183543728963604) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 5829873768000938803216) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 1135001672419475500) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 1071957876786708536) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 16509747248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3441023) (lf 114362497417264) (lf 1105927)) (node (lf 100617059360903) (lf 6420241640352802766872) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 7305586267904576503816) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771571773572) (lf 89620801503262) (lf 140753327751276) (lf 85771571773572)) (node (lf 4362477613) (lf 7084333436405832597532) (lf 4362477613) (lf 4362477613)) (node (lf 64327135158293) (lf 891797947900542990) (lf 64327135158293) (lf 64327135158293)) (node (lf 64329148440629) (lf 9003074032256896827400) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117108525703317) (lf 13422362691) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 7822320294045380313118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 3195157) (lf 129752439291926) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850667668) (lf 6420241635954756255760) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 819750794927980590) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1130534361507938372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375437) (lf 135253084520516) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 936857586492817464) (lf 11208351879)) (node (lf 1044936279761125512) (lf 7379508360984463310872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119310502125705) (lf 13422395464) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 135249057988616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 9297978754052024352796) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 10066550806) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 639011) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 6641611587432091074604) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 1153022669743390742) (lf 3490079) (lf 3490079))) (node (node (lf 10478164998020038606868) (lf 6715425569931664982032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 1135002771931103278) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1130538759688732742) (lf 1990887) (lf 1990887)) (node (lf 3277145) (lf 127557845188696) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 8707836070477622345764) (lf 1597573)) (node (lf 1368227) (lf 1134986279256686608) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9298059832039456702516) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 140754334580840) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004103) (lf 783715955829489692) (lf 1107999870696734788) (lf 13490004103)) (node (lf 15906349229) (lf 1008889885857775640) (lf 15906349229) (lf 15906349229)) (node (lf 59929625468997) (lf 1130484879457419272) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 140746615554056) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 954862087988478004) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 6420241643651337650206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966907031) (lf 16845832248) (lf 14966907031) (lf 14966907031)) (node (lf 210014640652382) (lf 107762072190996) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671546503) (lf 5756068777307456864272) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 100067101294636) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 130852286480432) (lf 16980353237) (lf 16980353237)) (node (lf 3195187) (lf 130853024677926) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1153052357631524902) (lf 4630683653)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 666607514862911496) (lf 7986864231) (lf 7986864231))) (node (node (lf 1663115) (lf 13087506460) (lf 1153052359779008582) (lf 1663115)) (node (lf 1071961176664260774) (lf 86871887822876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329702032) (lf 1130537656016338952) (lf 123159329702032) (lf 123159329702032)) (node (lf 1990771) (lf 1044949471886901256) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 105564055650368) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 98966650126366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346862616) (lf 15973179502) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3482023) (lf 972891878654148628) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028832560988168) (lf 6715317483540607893520) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107757) (lf 1135001672419491884) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 891820483057057819) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506497) (lf 118759604551736) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 118761215164464) (lf 4764803079)) (node (lf 11208532105) (lf 774702704026288152) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745221) (lf 105558351380544) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 90169080578056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 94568470151300) (lf 10940039198) (lf 8707908156658962727000) (lf 94568470151300)) (node (lf 3691421747) (lf 8264925057125391384604) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 82472901722126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 5235114051) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 86866653708318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1044925283906158628) (lf 680011) (lf 680011)) (node (lf 3277079) (lf 17181098006) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 774698305979777040) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 1153045214430691536) (lf 140754334285892) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3490125) (lf 127556637229126) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 810737553325326360) (lf 1062963873617641528) (lf 13356032135)) (node (lf 3154485291) (lf 7379517368183718068248) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 123158724870216) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389500973) (lf 8707601867903835865096) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938911371) (lf 819750800632234030) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 8265006121918684200988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 1130504671606538262) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 936849887092736014) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856673923090) (lf 138546787237955) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 864792845495992472) (lf 783720898397323308) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 1071947981182058534) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 8707836062781040951318) (lf 3260709) (lf 3260709))) (node (node (lf 990895282651873428) (lf 98965710602256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 1135002771931119662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 138004548681836) (lf 1925315) (lf 1925315)) (node (lf 3440987) (lf 17181638744) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1107976775717486630) (lf 1597575)) (node (lf 29140078338053) (lf 116557896908816) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 1008905279020580916) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130538762373087342) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 864776894858919964) (lf 8707908145663846449220) (lf 10268778629)) (node (lf 26941189316623) (lf 1134990677303214104) (lf 26941189316623) (lf 26941189316623)) (node (lf 1495254456089550922) (lf 1130494775062216712) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 131407344877742) (lf 7305793433487435923464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 774706002426953758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878626533526) (lf 13288128539) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17249042656) (lf 134150351650836) (lf 17249042656) (lf 17249042656))) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 6510338127) (lf 138005219033136) (lf 6510338127) (lf 6510338127)) (node (lf 3359031) (lf 13153894448) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 891820483057057840) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 6420178589958019465240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 100060793241654) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 7969660047360073564168) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537279627) (lf 878297595452440606) (lf 1098997070293794904) (lf 10537279627)) (node (lf 8781505959233624260750) (lf 7084324429206577840156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1745107) (lf 698140415144149006) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 1107999866670202888) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 1008913531800387648) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505339063) (lf 8264961087021922041886) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 16846340214) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 140751448211476) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 7822122127965194256400) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 9298167914032467279916) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 114362363895876) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195205) (lf 17181376568) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 107212048023568) (lf 134154378182704) (lf 2617434119)) (node (lf 15637733513) (lf 7084333434206809341976) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 954868679756595264) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 107761266884616) (lf 15638241481) (lf 15638241481))) (node (node (lf 43432789811215) (lf 1134993975838007326) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308936883) (lf 98966515908636) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 738675560972320788) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 9529851918) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6641530511650192507012) (lf 123156241842252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 954849988058923038) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 91269867372582) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 828744798566744086) (lf 3440925) (lf 3440925))) (node (node (lf 1302683) (lf 6641611572038928285712) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 1130522267014070342) (lf 942147) (lf 942147)) (node (lf 3539279) (lf 17181491270) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852209159) (lf 864774695835664408) (lf 1153040264211398712) (lf 40133852209159)) (node (lf 15772000427) (lf 9297978751853001097240) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 14227767372) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127639725) (lf 7305658325498614562824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783705509597364358) (lf 107214061289518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 109961632350236) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 138002669158422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056427) (lf 1071971070053826574) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 14228414548) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 9297942734051098345516) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 138001057775664) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 108862657576996) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613777399822) (lf 864770298393133072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187618913452080) (lf 9298167915131978907694) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 138005219770486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375457) (lf 17181769832) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 135255903092846) (lf 90119)) (node (lf 999903581552459926) (lf 900799095412162576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 864790089736650804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1130534362850115672) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143286557491204) (lf 10939990040) (lf 7969885260326791331908) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 8265006119719660945432) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 1135023662652096590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 138554371817644) (lf 891787497708060680) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 26939175854089) (lf 1135002774548742190) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 954848888547295260) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667271) (lf 11006148635) (lf 16577667271) (lf 16577667271)) (node (lf 141304224719085) (lf 6789077440436839301140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615582834823) (lf 15033720928) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 13959913520) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 17181212708) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3195253) (lf 936857585284857894) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 6346382606463792283672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 9298113875234985246772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 639585917098639368) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 85767142006812) (lf 1044949476047650886) (lf 13490069641)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920480632667160590) (lf 1130512367248523272) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449976937) (lf 8781532959386884407304) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161436819) (lf 954863182198366262) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 783713201815928862) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 14496235547) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 882786895388868628) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945346057) (lf 7822104113566684741648) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 954857684640301100) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 138002669436984) (lf 778271) (lf 778271)) (node (lf 3391803) (lf 15838576688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 1098986069003108400) (lf 11074183301)) (node (lf 12282290311) (lf 8264852997332330070040) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 12214452278) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 6124994647185017716744) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611119761) (lf 89620801486878) (lf 140753059315816) (lf 11611119761)) (node (lf 4362477615) (lf 9297933718055750565916) (lf 4362477615) (lf 4362477615)) (node (lf 16309182611) (lf 85221681004558) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283283) (lf 1135012667535679552) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 8265006123018195828766) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307448473) (lf 90170355744804) (lf 119311307448473) (lf 119311307448473)) (node (lf 3408145) (lf 101165136543766) (lf 3408145) (lf 3408145))) (node (node (lf 119309428007049) (lf 7084261372214724771856) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 98967723868206) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 1044942876092203076) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260743) (lf 129755526299716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 140753461166128) (lf 11208302727)) (node (lf 101166211170440) (lf 95667712540696) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107132035271) (lf 123158187999296) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 129751499767816) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723245044590043146) (lf 107213927055404) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 29140480991253) (lf 819740899323330588) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 891797948303196180) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 130851414065166) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7822230220957885309060) (lf 138549404860492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 123155906297886) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 140747555078166) (lf 3408159) (lf 3408159))) (node (node (lf 1279072873654468628) (lf 783705505234534416) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575583) (lf 954858784151928878) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163)) (node (lf 3424597) (lf 16376266868) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 17181884534) (lf 1138821)) (node (lf 319523) (lf 954842291477512208) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7822320306140008218676) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1071984265065775208) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907719) (lf 1134990677303123992) (lf 1062963874422947908) (lf 9731907719)) (node (lf 15906218155) (lf 8265042148516679974936) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 123159530176596) (lf 5302231115) (lf 5302231115)) (node (lf 909391) (lf 1062924286098276360) (lf 909391) (lf 909391))) (node (node (lf 114908697059465) (lf 864790095440904244) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460757) (lf 9298113862040845713436) (lf 134702859460757) (lf 134702859460757)) (node (lf 14161600663) (lf 16845684774) (lf 14161600663) (lf 14161600663)) (node (lf 9445872513900345000124) (lf 1153003977911222292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546515) (lf 16912769148) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 819749695416352812) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 127553751547952) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 108862791794726) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3277175) (lf 1098992669428711462) (lf 2483101701)) (node (lf 12148056197) (lf 7379400274593406222360) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276696404162) (lf 864791189248278582) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986815079) (lf 81372987424776) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 1008913529384468508) (lf 1107999870830952518) (lf 2885804043)) (node (lf 131403384938639) (lf 7379409283991684235292) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329702032) (lf 1130531058946473992) (lf 123159329702032) (lf 123159329702032)) (node (lf 202317522370664) (lf 8707754990291166740488) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 810734799445983262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 16846225512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326211) (lf 1153022669609173012) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846101) (lf 6346382602065745772560) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 954857684640317484) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 2097200) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 972886377069330480) (lf 1006706695)) (node (lf 127005875364007) (lf 6715389545532692463640) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 138550679928886) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 7969669054559328321544) (lf 16577781959) (lf 16577781959))) (node (node (lf 94567664795780) (lf 86866653634590) (lf 1108016364176457838) (lf 94567664795780)) (node (lf 3288702993) (lf 783712102170083356) (lf 3288702993) (lf 3288702993)) (node (lf 64327403610181) (lf 114359612325902) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 1153051256106614792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 8265042151815214858270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 891802896575283236) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 130851950936086) (lf 3277077) (lf 3277077))) (node (node (lf 7969822186296669536392) (lf 6641602564839673528336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 7822239238048180518958) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 1098986071620747332) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391821) (lf 17181474884) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 783709901133471768) (lf 1153030368606601272) (lf 13355835527)) (node (lf 127555698213000) (lf 810731501045317656) (lf 127555698213000) (lf 127555698213000)) (node (lf 119311039013061) (lf 1008916274136858696) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 17180983304) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 1135014320024813612) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 864776895462899740) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 10403102742) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 1153012773601722382) (lf 7986896951) (lf 7986896951))) (node (node (lf 30238650327059) (lf 1335374) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 6715398563727063498796) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 1044926383417786406) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 936856484699471894) (lf 3522847) (lf 3522847))) (node (node (lf 12684861589) (lf 810727102864588816) (lf 12684861589) (lf 12684861589)) (node (lf 864796144030826654) (lf 954858784151945262) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892547) (lf 140754334302278) (lf 1892547) (lf 1892547)) (node (lf 3293529) (lf 129756868477016) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 828753594659766310) (lf 1138823)) (node (lf 1400995) (lf 1008885487811280912) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 98961281613876) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1130534364192292972) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 878297595318222876) (lf 140751448604740) (lf 84122371432581)) (node (lf 1062952877763674276) (lf 10201169944) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 10402988040) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449927759) (lf 936849886690082824) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 954862082686738484) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 6641602572536254922782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577716375) (lf 13153894427) (lf 16577716375) (lf 16577716375)) (node (lf 210014640521278) (lf 13959856148) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12282224791) (lf 5829855753602429288464) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 864785691555921964) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 138004682096688) (lf 14832803997) (lf 14832803997)) (node (lf 3326259) (lf 135251071254566) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 114361557778480) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 85772107743256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 9298023804341949300790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 6789068426640514777096) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 1134992876326379548) (lf 1044953874765250648) (lf 11476787339)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159329702032) (lf 1130538755527983112) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913395) (lf 1062963870396416008) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801122309) (lf 105558351306816) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 9297969747952281223198) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 16846274670) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 1044949472692207636) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 7084252365015470014480) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 116559775957036) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818524) (lf 891820488761327684) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522881) (lf 127555697705016) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543626759) (lf 783715955024183312) (lf 127557308317744) (lf 1543626759)) (node (lf 15637733541) (lf 8264916047727113371672) (lf 15637733541) (lf 15637733541)) (node (lf 48933166948361) (lf 954868679756578880) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 10603749406) (lf 9003074076237361938520) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 95667980976156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 9932333076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 936831195394785294) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 13086867532) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1008893184392658974) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 1071946881670430756) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 747680004737122326) (lf 3424537) (lf 3424537))) (node (node (lf 237595) (lf 8264916043329066860560) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 864786791067549742) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 114362498113606) (lf 827459) (lf 827459)) (node (lf 3359055) (lf 129755660517446) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 1071971072872398904) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 819738700300075032) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 138551887888456) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 8781388844198808289288) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911367) (lf 864786796906020910) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 105563585773596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1130511268676403222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259766) (lf 936856484162600974) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10256632912558071889926) (lf 138551552344142) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 516157) (lf 7822203208151649861676) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1130537658029604902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 819734302253563920) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 8265096203806836424750) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 130855843618926) (lf 1925283) (lf 1925283)) (node (lf 3473755) (lf 129757942218856) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 140748628820006) (lf 1204363)) (node (lf 55528894341157) (lf 9298113855443775946768) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 12080234548) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 140754334629998) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 89620667269148) (lf 1153051260133146692) (lf 110511187370117)) (node (lf 61026184060967) (lf 116558433779736) (lf 61026184060967) (lf 61026184060967)) (node (lf 1495254456089550916) (lf 74770012135432) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 131407344877742) (lf 936856483759947784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 774706002561171486) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 13288824902) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17249042624) (lf 135249863294996) (lf 17249042624) (lf 17249042624))) (node (node (lf 13745439023113) (lf 6715299469142098378768) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056347) (lf 105564659515436) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 17181925424) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 13288128560) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 114362363183152) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7084261376612771282968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 1008906378532192310) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663))) (node (node (lf 11611021451) (lf 810734798842003486) (lf 1108004269548552280) (lf 11611021451)) (node (lf 35737416622125) (lf 774704902915325980) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309199059) (lf 1130485979371716622) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 8560262102494514708488) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 2097179) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 8707836061681529323540) (lf 3260681) (lf 3260681))) (node (node (lf 119307280507017) (lf 85771570872336) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980123837) (lf 138550008840236) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490649) (lf 138002669535300) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293509) (lf 108864805060676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 135253889826864) (lf 4764917767)) (node (lf 12416491657) (lf 7379481339386699038744) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125765) (lf 1008911876090347584) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 108860778528776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43433863553039) (lf 1135014319085289502) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282388627) (lf 9297969746852769595420) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 1130494775867523092) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 107761669537806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822122132367603810436) (lf 123151745384515) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 1008893184392675358) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 137999849750566) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 882787994900496406) (lf 3473693) (lf 3473693))) (node (node (lf 1269907) (lf 6715398548333900709904) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 105564793733166) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162451) (lf 14497218648) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40133852274697) (lf 89620398833688) (lf 1153049060304551992) (lf 40133852274697)) (node (lf 11745452171) (lf 7379562404179991855128) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 15033172044) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 936839991085285384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206245908618) (lf 1008901984982138926) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025331) (lf 85767142080540) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564352199) (lf 1130533258909286422) (lf 14564352199) (lf 14564352199)) (node (lf 2072701) (lf 9076870019049658892302) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 107762541953072) (lf 8389402717) (lf 8389402717)) (node (lf 3260711) (lf 13959987236) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572064459407374) (lf 864770298527350800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 138550143057966) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 17181573275) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 130857722298476) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 17181818990) (lf 155655)) (node (lf 999903581552459918) (lf 900799095546380304) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 7822284277342989189172) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 1098997066737025112) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205143287027277830) (lf 10201096216) (lf 8560181070686570725444) (lf 9740205143287027277830)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 15033172046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930598572) (lf 114358336487432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 149536802742286) (lf 1135002771931029550) (lf 149536802742286) (lf 149536802742286)) (node (lf 134702591025317) (lf 1008892084881047580) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564253847) (lf 11007123492) (lf 14564253847) (lf 14564253847)) (node (lf 141304224653533) (lf 936831195797438484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893319) (lf 15033172035) (lf 10268893319) (lf 10268893319)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 16846028848) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 11140464678) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 972891879862108198) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 6420169582758764707864) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 123157382692916) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 8707502788712033533960) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490135177) (lf 954852741669879836) (lf 1062963874557165638) (lf 13490135177)) (node (lf 91277957943850287122169870) (lf 6420178592157042720796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339945998) (lf 114359612276744) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449976881) (lf 936857583271591944) (lf 7449976881) (lf 7449976881))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 8264925058224903012382) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 14496784472) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 972858889278455828) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846103) (lf 83572547584016) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 1008900880974053420) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1130531062167699512) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 15972810800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 1107993268392067120) (lf 13221666949)) (node (lf 15503646887) (lf 86871619387416) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 1135007169977630774) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 675614714117668872) (lf 16577847527) (lf 16577847527))) (node (node (lf 11611119749) (lf 86866519416862) (lf 1071986467645800556) (lf 11611119749)) (node (lf 3288719377) (lf 6641611578635998052380) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 828747553117241358) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8781695088973470040072) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 1135014321366990912) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 105563719991326) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 137999715532836) (lf 123709622395033) (lf 123709622395033)) (node (lf 3457297) (lf 13959872534) (lf 3457297) (lf 3457297))) (node (node (lf 828746454143238280) (lf 7379409277394614468624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 7084369475098456277038) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441489) (lf 1130533261996294212) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293511) (lf 130855037943876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 734172511369134104) (lf 936856486981173304) (lf 13355786375)) (node (lf 127555698213028) (lf 9297942723055982067736) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912455614601) (lf 9298167925027583557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044590043142) (lf 1008900885470511148) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 64324987412501) (lf 8264961085922410414108) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 114359612375060) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 135249460641806) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 138546787221571) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 9298167906335885885470) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 114360350629926) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 936849887629606934) (lf 3440927) (lf 3440927))) (node (node (lf 10478164998020038606868) (lf 95667175669776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 1008901980485681198) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1098987171132375110) (lf 1876131) (lf 1876131)) (node (lf 3178841) (lf 16510484598) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 8781532974780047196196) (lf 1204357)) (node (lf 417827) (lf 1008885487811264528) (lf 417827) (lf 417827)) (node (lf 581699) (lf 8265042163909842763828) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778631) (lf 734173611149213724) (lf 1071971073677705284) (lf 10268778631)) (node (lf 12684992677) (lf 109961363914776) (lf 12684992677) (lf 12684992677)) (node (lf 15772246155) (lf 138552693194836) (lf 15772246155) (lf 15772246155)) (node (lf 909359) (lf 1098953083654111240) (lf 909359) (lf 909359))) (node (node (lf 14026940553) (lf 98966985867316) (lf 14026940553) (lf 14026940553)) (node (lf 134702322458773) (lf 123155772080156) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577618071) (lf 1269808) (lf 16577618071) (lf 16577618071)) (node (lf 9445872513899808129212) (lf 9932505108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 7822239236948668891180) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 138004279394352) (lf 16980386013) (lf 16980386013)) (node (lf 3506479) (lf 13960003622) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3342711) (lf 1107999868683468838) (lf 4630585349)) (node (lf 15369412773) (lf 702645109854011416) (lf 15369412773) (lf 15369412773)) (node (lf 954873085387358340) (lf 7822284278442500816950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274567) (lf 6051198663690790535176) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171595) (lf 10940022812) (lf 8560262136579375169606) (lf 1171595)) (node (lf 131404458745999) (lf 711654508266242076) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027391120) (lf 1130533257969762312) (lf 14027391120) (lf 14027391120)) (node (lf 202317522370608) (lf 9002902895471056437256) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 46731190542357) (lf 105558217089088) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 810734799580200990) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549291054346960920) (lf 15838961772) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3350935) (lf 936856484565254164) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 6420169578360718196752) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107765) (lf 1008900880974069804) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 1130538758749208632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408193) (lf 108863999754296) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1044943972181000240) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 7084324427007554584600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8265042170506912530496) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 8707538817509052563464) (lf 16577781927) (lf 16577781927))) (node (node (lf 94568470151306) (lf 107212987547678) (lf 140753461969006) (lf 94568470151306)) (node (lf 4362477585) (lf 783712102304301084) (lf 4362477585) (lf 4362477585)) (node (lf 48933972254741) (lf 972862741193359374) (lf 48933972254741) (lf 48933972254741)) (node (lf 64328208916533) (lf 9003083039456151584776) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 117108257235077) (lf 1135017070347386952) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 109961766567966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1130512369127571492) (lf 778323) (lf 778323)) (node (lf 3162391) (lf 134150485868566) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667656) (lf 7084324422609508073488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1130537660042870852) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440973) (lf 13960265798) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208417415) (lf 783715955561054232) (lf 972891881070067768) (lf 11208417415)) (node (lf 127555698196616) (lf 98966247473176) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107132035269) (lf 13422411848) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 6125057697579801018376) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96216999387271) (lf 810743601377476654) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538661720085) (lf 864776895597117468) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 1684411689229664310) (lf 1071934784022118414) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 84022336846697872777953286) (lf 639043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 7084333445201925619756) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 1130531060959739942) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 1062963871335940118) (lf 3178789) (lf 3178789))) (node (node (lf 14832345237) (lf 810727102998806544) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 1008901980485697582) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 118761215713368) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 130856380121176) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 882796790993518630) (lf 1204359)) (node (lf 1466531) (lf 9664315408) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 12080218164) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130537662727225452) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 810737553593761820) (lf 8560262135479863541828) (lf 9731907717)) (node (lf 1433647) (lf 1134990677303197720) (lf 1433647) (lf 1433647)) (node (lf 1495245658989871172) (lf 16845438984) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 7449731119) (lf 7969822176946659196936) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 1008913530995081268) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 6715389548831227346974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577519767) (lf 13154607172) (lf 16577519767) (lf 16577519767)) (node (lf 210014103650366) (lf 118757188632596) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12282159239) (lf 6346364587667236257808) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 864785691690139692) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 134150821412912) (lf 16980353181) (lf 16980353181)) (node (lf 3391797) (lf 17181229094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122437) (lf 3375485) (lf 1107986671322202160) (lf 1122437)) (node (lf 10847144912193109418018) (lf 9297861658262689251352) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 774706001822973982) (lf 1062968273274765400) (lf 13624270987)) (node (lf 1071961176664260750) (lf 6641602571436743295004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 140754333794312) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1071971069651173384) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 107215269249088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669491) (lf 7379517371482252951582) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368585) (lf 16846323828) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 1062963871201722388) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 7379400270195359711248) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 9298113870836938735660) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818520) (lf 1130512371275055172) (lf 193520556818520) (lf 193520556818520)) (node (lf 3547567) (lf 129754720993336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 864780748316999696) (lf 129756331606064) (lf 2617368583)) (node (lf 12416508041) (lf 94568200896536) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 1008911876090331200) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 9127198728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 17043571204103) (lf 13087522846) (lf 1153051261475323992) (lf 17043571204103)) (node (lf 12282405043) (lf 9297942725255005323292) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 10403086356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 8781325797102559870990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 116553870311491) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 10603823134) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765570287955020955674) (lf 1098968479434702884) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))) (node (node (lf 253979) (lf 94567664025616) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 864786791201767470) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 138002669551686) (lf 942183) (lf 942183)) (node (lf 3408207) (lf 130855172161606) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 819738699561877528) (lf 1098992670636671032) (lf 1122313)) (node (lf 11745468587) (lf 8264961083723387158552) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 116553870327884) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 9002749773083725561864) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6420178585566483398790) (lf 95668450983982) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 9298023790048298139676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 891797948437413910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072827) (lf 972891878251495438) (lf 2072827) (lf 2072827))) (node (node (lf 10256632915856673923078) (lf 1008922875703066708) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1130538757541249062) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 11006246948) (lf 3326245) (lf 3326245))) (node (node (lf 10551816850382935736334) (lf 7822239221555506102288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 116559910174766) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 138004682899566) (lf 1990851) (lf 1990851)) (node (lf 3539291) (lf 130857453863016) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 936849888703348774) (lf 1335435)) (node (lf 10773348927599370608674) (lf 123154966773776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 1135006070466002996) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 5460875831733246869512) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 85767007789084) (lf 1153052359644790852) (lf 13490004101)) (node (lf 61026184060943) (lf 123155503644696) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 85221278351368) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040935598) (lf 7969876220142187741192) (lf 16040935598) (lf 16040935598))) (node (node (lf 14161191059) (lf 1135006073083625524) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 94568603549726) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004269683425430) (lf 16845946950) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141304157438144) (lf 17181081620) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301653) (lf 7084234350616960499728) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 9298023798844391161900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130511270958104632) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 1703984) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3473789) (lf 972885277557686320) (lf 1220741)) (node (lf 12282355879) (lf 7379409281792660979736) (lf 12282355879) (lf 12282355879)) (node (lf 13490512007) (lf 12214435894) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 8781316786604770230280) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119755) (lf 819744752982736926) (lf 1071984268622545000) (lf 11611119755)) (node (lf 26941189365777) (lf 774704903049543708) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 8707836055084459556872) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 9297978755151535980574) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 2097307) (lf 14564270233) (lf 14564270233)) (node (lf 3293449) (lf 1153040261795479572) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 9297861653864642740240) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 6715425586424339398702) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 972885277557686299) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342661) (lf 13960249412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 17181573168) (lf 4765048839)) (node (lf 15637880997) (lf 783709903146827800) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 12885540928) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 13959757832) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 7084369465202851627036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 85222083657748) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 13959806990) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957885309074) (lf 123158389325900) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 10603839518) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 882796796832153638) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 114359276011542) (lf 3490077) (lf 3490077))) (node (node (lf 1269899) (lf 7084333429808762830864) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 900815588220796974) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (node (lf 3293523) (lf 15570960488) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9739988966106397196292) (lf 83567984533528) (lf 1153052358839484472) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 864774696439644184) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1135030259721961548) (lf 128107668906121) (lf 128107668906121)) (node (lf 138554371817700) (lf 8707610875103090622472) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 783713206245908614) (lf 11677319203) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 99517816152213) (lf 954848888547278876) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352151) (lf 1071941933532561430) (lf 14564352151) (lf 14564352151)) (node (lf 1711436585662906428) (lf 1153052356020912142) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (node (lf 516123) (lf 810742496027377708) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 138001863180336) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 129753378816036) (lf 3309863) (lf 3309863))) (node (node (lf 105014031999119) (lf 7822284257551779889168) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197728441) (lf 819754093462863924) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 17181925584) (lf 7315726437) (lf 7315726437)) (node (lf 3440993) (lf 134156257230956) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p30993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2141a8c7f90e7d0d3e1a7838d06a1471610591c4a4a708349295255801e002c0cc52538c62016c11d5251841a044c0cf8321047605d43be88170ea50c6e0368442862f0c6c1c28316a49f1634926c5a70b95492e0c185ab0a3949260a5859509e9491e23786170cb949161d483a3074a2e22921d2431e2206ac7d95243835206bc78b5241a0163e141788f1ea47f0f442cf870ea47b48f478b8fb3033e3d2291ed23d1e22069c780523d835a06847a246e98236056a372c58d0a82172a344c6e90bc61b92342c6890bc21a1291dc5cd08f6173a91cc587237219e4144883f0f0f207c3c352378e3a174291ac62f0cad48ce3128230868f0d1c1a08266a463137c2ba522f8cc21a6a916c6bb0dc50cee35d86210dc5081e1c483830b52081a19bc33b066e0e7a127c3e907d6093a915c3e7069148a62ef85e10d3548663e6883b0fad1e363c682a68f0b48643c2522782360582912c0af01f5488e05780f6a44302bc066521f8dee1c7a90ec2cd1771486e82b90590d4a415290cc83b109144ce0ed91330ae9483e0a1920ea42f084c327824ea42b0f8c8b852138d1a2d7a2e9c4150b1a10d22e8c5d30ab217423d4c85107021edc3d4479f90621e7a262c4150bc6131421a8595028613d2908c4150c4210d42ca84ef07f5483e2ca83faa41b0a5413c80caa4170d0428d52098b52172a903c0af019548160ef81d90195209641a8824a40702bc07c520185f6056a8ffc21504f2009a8eec05323b947f6877837102b547ee191823aa3f30f8c20051f7852e1a728fac63d087147ce325869c8873103c21c51f1881e017c21d51ef80a2017c75751ed8ee6209e40b8826a3d70b5c1cf51e98426192c2fd51e7847647963bc8738a3c7020c3b8c77123c320d439d51df8ef2203a8eec40f0872020c3e0c7c110661ce28edc017003a03e28ecc27705611f9641887e4a3af105423a803d086547562fd86f90d8215d28e9c4730cb90896105915d044920e61e783f28e6320e439891d18ffa16ca8e7c8330f8108861058220a39b018c05451cb85621a728e4c63f0cb9471e37c86bd0ae9471617486050062088a8e1c60308a6195a8e0c6dd0e1946fe08d815c81a712342bd8496819f033c00680d2a22f0fa488b470f8e1e16ca8dec1d707ae05ac0fc51bb83ae0f6c07181faa3470f3c8d151b9876619e438051b78b6a1c3e1fb849d900620143d9420583b6081224cc4990a9a1272205c5870ce2440a0f3c1d50b6613440f341658dee1c3438786bb0c3617ea0afc15f001e0592204c40b07061022394c047085d1c9e00487290e4d46d63338490a36702cc06651b18b6a46be38b91ada1e61fea3aac8310ea946ae30b842ca353181411044eb89ba13ac2ba51a785ae0d2a8d2c04702c1468e1d483f6a343116c8c4519f898e14c28cec61d0859466e22f918ca333187421a5195a32a195a3a5c8350e95465e6698cd10ae946568c88810a327189402484308f7b1fe43de5191906a1dc28c7c465231b190c8c4518b899e2a2a8afc11d073d1dde022830f02c11cbe39787768fd7205c3f54763a2be1d8a8c4c417088545fe20b917ea30f08a401347378eda16d439b8806a2eb45d43b151858d160ada8c1c7330ed1443e00e81988fb3443c3ec51818cc21a628bfc651088545f6109824ea2f704840cc5179823606628bbc3c503e545d642387faa2e705540a18026829f04fc0a78026a2e309dc15b41f38b2a07ca8b7d1610b6945b61b89140a2d7084c328824ea2d30eec20347d5908e1f523a6c8170e99459e37b870ea2cb20d43dd51638e921ff2399c7330fb1458687f87fca2bf211c41b515d8f7a1fe43ba515b8f7620d4408515983b6077c07c51578cc21a028aac8190d5d20f63cc88311079454e13b82b2a2a3190432e514f8c2a1b8c2f5865ca29b177c37a514b8bd617c434c51498bbe178434c5147a1c62102422c6470de92066422884710312076399881ca2570ec48955145a1e620da8a1c5a10d1a1c4a8a0c3b9080144fe1b88400a27b0db4876513b86a60e5415d5139842a085c1cf50e98d1a43a289bd12307e91d663d7874990761d6239ac7b3020e1cd43a4513581ea081a899c123040944c63d7879790761e5a897c419083615d2880d1010d6144b616783f6a257162c3398700a2530b5c893c277077e0e7a892c1d50b16079a891d0ff0f5d44861e0814907f5447e50380e3138d44761b481cea237162c37f511982a2074288bc1db0302081288ac6150cb9444e3108432a2231dbc3bcc8330ef11a8607191108d3f1a7c2f486a0a2231a4477240ff81b643da07ec0fd002a03fa3dac7370f691e4639b87908f1b1e3438b510f903e21323c6c84d103e1e32886cc3906ae3042885c3e30e391e2e1538819108e1e2a884c11b004d441e0ed8206a20b12ec27a51038d5e1c04880c81b21ff20ec41c50fd83ae0b3c1e883f703f643ee3d690f9908e1d8a87bc5a303ae1a341ef871703f643d6427876b900a1daa879c847108943c62008385069543be1b590ed876e1002875c3bf052943a61e985a10e2e439e1fb8845108e1eb2872c59b0b3e2d7a871c7350ebd1d16083875910761d12870c59b0b6907ce0ec814b03e50fee0ec81f287f30fec1ba83f8a1bf07542bf83a703cd43760eb859f07a207e22dcc0a703a116de2dc854b0b6d436e1ad83cd07f1) (ReplayFast.packedGroup 6 0x4c860308109015e4a5a98fc03305d2088a98ec05b06424ae23f0c7e50fc14c3601a8449261a088a98dc2d707ce0d3298cc5590a394c5e2ef9188a62b0544882531382fa049a988c3e321dd4c3e93891df23854c368c8881124694c2e2b185caa61300d4308930305d24c1e3df872f04454c1602f863d24c94c0e2678422a507114c8ae51c58a1a4a0a8aec611044245742115195a38a18148ca474d8e9a1dca964c0350846088c26392c8a52f18f402f8779252e08e2980c2ad25ff192c8be416f8226067c0b752fd80ba10ea97dc3670801039e2d987a50ff9039616b8310800b039c00280e4a5f3049c01352f789de10d24f2c29f13c94bd62f4867ea5e70f9420352f189e20582384c58f0e114bbe3a490dea5db163427952eb8c06195a974c80f246905160a28126a5cf183421152e5a57249ac21d52e387760fea970c3e504014b7e16c8126a5bb0b7409352db8aca172a968c2cb21d14ad62d48202a22713bc88952a3807a4a7e30b8430a4df35346a78574a2770f9c89d51b5816646d2931c0572569495e3188238a4730fec0685201a4d649d28fac6130cb920d641a91f4a3a7187421851c987ce0d2a8e0c0bb004d46a68a491c8a26b212487f912a908f16a4883483b8c7e460241ac7c90f0208e206fc0df0e4d079e2bf81e69067114492b48318c6a49ba417c05f253d20b61d99238898b003c262481f889a4ac240bc04d25692036191882e90170144938463980be18e2402c05f2545200e08e92008ff3082c8d447f78dee47023fac61723a507de0eb81f683f7075c0fd421f8416087a111c20b044507a60ea81e883d707540f541e383aa078a0f2c1d503c91096206842483fb075c0fe41f983ae07e211ec20d047908d610682348473083411c4237841a08da3f9c3eb22691ede22992d08edb1edc3b647618f6e1d823e9c80510051eae40287d28e571eac395472d8f561cb23a0c7ab0e811e4e3fc879280131fe400447ed8ff21fb23e3c7f90f8d1f4640f87d08e8f207c3a3479990621e623d2c83b0f490e0641d83808f9b20ec3e647dd908e1f723cdc8470f351fc640b882c85ab20d416a479590661e522eec80d0bb91fbe40585dc8aaf1fdc2ab47e18fe6155a3efc7f50aad1f763f785568f4b1fc42ab44b98fc212e23cac7dd09711e4e3ef84b887031e941c042d58f260b52395c79505a9002639580088e5b1cb400444398e0a186c931405980b210e296cc5912411493e29a924ea4eb017c93a528f889e4a3a18dc4170635093e109824ea467084491951f580be47d28dac419236946ee2d191ba8e531054394514187c645028cec4152339466620a9198a35710548d5412783ba049a248c419092108c61088230885f10542174435882a10d2335c6fb0cd51c3637b870c8e171bdc38547098dee1c2216fc21705bd080e0ed82028413076c104420183b60802388c6f70e21446e1da911a88631054218442d882a10b28b5c07322d5464e20a9192a5af0e541c7834aa5ab12ec28c52c582f2009a961c453258908ee318820d258608ea92cc45324b14b4e3269188a5a300cc92c52cf80ce4b363249188a597198433f51298c3a4a6a3d3c3e722511d7e3af8381100a1e9a964c2e102c11e063d58780a58f0b0c53252c58066470c8ad9258a587477c32b52c1801a03ea95fc7fd0fc720ec3f15259881a180c92c52318eb20fc221dc40f087513b62769230a57b083415282388847103421152bb8c02195a95cc20d047549be1068439054a49ba942c61b25094ade01581ab010949961069264a56b18c493852b3816615d2958c60124694abe3318574a55b1c1433f52ab8f760212954c113034205d2949d1e500fd49ce28892928da3190c22291888cdf19bc368525180b64942221c41700ce110a417c0510c7620ba8d8c59d23611d0e41987428f47185c27392728ea7211c3d183808e7b1d4c40b873ca513190c94452a7822606842678033027149c61069270a54b184c04344398c6a127c21c529f881e18f494f92a3864249d2950c1c1007202a2417c0890d6a13ee377882f0f0113de27b855b09f549b602f926c88671054219529fa4d610ea94ec38705611d3e419874ea5371054021843086070c2427486e685f70c0c17d839ea4db49b49358089841a022294cc5ed0bde009a19ac335073d4a5e14b80fa8c73103c195863924ea49ae93587c6a52b105c309804308be10c2944c61725114a4e2858574a52306240e7528f80a649b21a1c343068a0e7a417c7ab105d202641a88090bb94a363778823105320cc414528b803a03428fdc20d00a2022631d91fa810f19843414001810e0004044528988be1972943c40d005e108a939c41524e54986930867ea50b1aec38286e0a507144c2ba52818e921d928f0c27f073d1eee8f087baa4ff07b40b1527d805e497a93dc20d0c760cac11d52798c86105c2348442a4ef18543735273808e49ca93ac20d0c7a08ea939c4730865479e10681a30642479c0435271853608e2937c7c724d608e2936c40f0c7149ae3fc877ea4d317fc32b45038a0613fc2ba5267a39e203a932c29d0471498e34092618be21b8292fc40d0c1a133421145218d1a285a28fc51f0ac6148292ec07322fd496e25d851ca4b3133c21151d78c4213948eb5113882a444a929c32b24a518e631c843aa4af48d402988150e7f)) (q (ReplayFast.packedGroup 6 0x52ac227844b1b8152ae6da84551bb1513e022944e994f329c22b8dbaa9531aa46e44cff8d5234ca668ccd119d233fc40b8113033a35cc0ba831d22f932ee026804f199e141c65d54a78d52378aa52c6490d31528e6e0947f1b695286317949f80a6526aa4ec6a91a1d526e04194998e72525e8e79490a2ff45fc1345495890e524e3249180a923014c21d548f8cc247a2a46c6030c0a35f40248d44a91718b432b54898c3a11b4218548780a652160d78084a53307740ef9298a907184c23c865ca9031dc403f547f88c64b32a3ecd1d089234aaa3dc6ab1a5551e62e384aaa8ef077c0ed82ad020151d619e92549a9307740ed819b035206746a48cef067a0662a39c05124c951c6a38829f053635caa38c5730ad215842b78cc3053a465aa37c1df03b60402991c1df03b604048ac829702064c8aa36d1e5010551ae2f685f30d3151a62f785f50d31519e1d3946587a20fd2a31c46108be09a23fbc59307861fdaa30c15106de0732a2fc5271415517630e861b09e11ec61e6832d07ea1e7c3d8545b8df6199c2ba54598afe4e3aa2bc03f281951560c68193004d514e2ce81d50afe1e92a28c4bb0a6e13caa27c30f2841513613e82b6a89715ec9f054498dae1b6c2fd478d84e603743c6544787d216ac0ca8204a88b17ac2ef86e6a8870fa40c08200a88316ac0c18202a87f16ac0c182048f1b0afc1ee86970f1950f61f48191040150ee8b185b2a873166ca1bc57f285650d68b185b4a86715ac2b2851ca86307eca17d1750b6550b629c9418a8570ec40f45429a1163acc22590a4a84f198c248542587921c329f3c59727cd50362cb940ca8470e1c1c193bb84824eeaa10c6230461503e2cb940ea83f0904132541d86d209161228264857312ac08842b585720e3c15a541b847e0d3aa0cc14b09e5505e96b82b2899313243ee5415830e073aa09c2cb0cea4f7aa08c5912241503e0a4940d87920feaa05c5a70a7a172a9fbc58f27ed50261f182b2a80f04eca02c4c3024d500e1f1913ea8030eec97d53ff877a459a9fec3bd0e32101a9fdc5cd0ab614723c8c68f094f0f7c2d28716854f038c1538791094d4fe61f1913c8e070ec49bd86cd0ec2210c38153518c364d4434153f78e32459a9fac5870e014fce19e806f22f14fc616093a6a7df0edc202518581aa46123c7c2a70ed61e3a9b8c58d26e14fb624d85510b5d4fae11f82b2a7d309cc16082888e0719e42c38702a7cf0f248b351b98b0e46e29f2c3c903e54f8e366883ca7c3123424d53df87a64f7634685a122a94f6e125922aa7b30f4c38a53b98b424ee297dc3e125f54e7e1d786cd0dfd206e8aa86af0aa24e7c40d53d181864f429ebc5a307be4ee29eac22706214f4e3478716a7a302f401353cf844e09929e6c2d706294f2e30e8432a79309141a453c7a2461c029e2d36b0929206624684948d5b206435653c38b220fec01f80bf0276009a41ec3af107a1bfa9e0c79f0ecd4efe3108430a77b16441fd53bb81de0ac29dcc68d0e2d07f62d180e303f94ede1b8808f039d4ed611393b127671c1414a53b1844e0c4a9d7c3b927014eb625d851aa757169c29e85cca753123425353a78d1e4552876c28d073e0b7c2f190eca74b12bc2e853a380e245e28aad1550e2d4e8614d832ca73f1f3424d539da306129a88bc5a9222d4e6e1de9380a6ef0fac9bb539987be1c5487a81faa72f1f6425053958b4212349c453938d2e1c5a9c8c37122814e3e09681eaa71b17a432e483d907a0bda9c5c36b08114e2638b87d9094d4e1e200838f05294e160ab83faa7071eac427538187c6101a26dc4db0ae94b8e2c892e2a6ff158c278537d85a61d4a9b8c5a726e14dee1d5858126f304cc0f5537781e2211a9bac5430b1a17329b9c37108114dc629a85cc8fb703c415b47918f221f6a9b7c7d10eb94db63268442a6d71eac4205369892215d29b3c365080143b62f8867e9eaf0f841af90ec9cf70d94204434d82ce1bac1a64e4b847e0ac23b4c1070e8e1da2722cf571c96017c02e8e449c973d5c73d805b1c953d5e027805100a63d5a4cac9a31332038c4ca5365809a041403f536383524c7c3b88000a6c300fc0b181d903de15d29afd1cf087544260349108a6bb18f411c535b858a29929acc35100014d5e08e82dea60301ac980477789d21dda955c06d2599496601781af2556497a3ddc02b256e1eec92c52e789a64b9a972c31d25c91f7e39987dea6ab18c432b53538c62470a9a8c5f10dcd4d3e1dd8400854718140168631009a1cec39c91910ef21fe4111881724ae4ae416983ab05420a8c3c1c7530f060a220b7c0710a39037e39c874f0ef21cec106931d0642044c2ec823501be05ba99bc625266d4d3630782f100fe4d2e3b88222a593184496453498b56441a9a3c111019d4d1635f82dea4ff00fc93f5343808610ba9a0c625009210d299fc3e122794cf63d783f4a67700bc04253398be217843735337809210ca280c50109fa15d209cc13904454cd622d929aa667139c39453318c224c0a997c61708de4a6a889c04722254cb624d87d10fbd1f0630b87c0a4cb18dc932532985d64ca2995c0712319473632191cca653183c111532785ae0d323a6c643063504e63a68138a64b133c8ae53238106479411c51cd88ca0c6a3e0c45f0861020602680590f8202020dec1bd2399) (ReplayFast.packedGroup 6 0x184c22287c51063520c2f48683018612ba3e2cdbb08963752151c00b010e34bc15187b724f200fc0218dbb19ce010ca588051008200a43e2873b22ca3df49988dee8f8b4adc6f742a3810e002c8c782a28f7706ac8c542a3810e0a8c68587bb04b2010c01f80410f89205e308931e9017202c4cd812f1361202e099813113251f166dd8ce71efa368c9848dee8f77002c93c47b78c86184c368c4650cb90a8e00586d1010f01dc6978087088a44a4a6a8d2b08a2115c6538db50546002c020917e8547105c69781d903be52fc90280d11abe042c14182910c6233246a5880b005a44443fc41d38422010401340879a5601dc69781d903be1f1420b8087005200bc016802b297e20c406887bb24dd021e3e28d2f0f6e074c1518cc503a634bc20b8437297e51dc021803f008233246dd8d7d19c6352c02681052946020c0d5873b269a46440438dcc85471f143db8417054652fc02194a91af90a8e3e287b703a634bc15187bb1bea1aa46c242a39afa357c66880511afa332408282a301051eee30e9334854735f4a388cde83a734bc0e981d903be002c025807300da034490288170522040ca6b8d4b0106357c1518cc88f6f1f14697839903b20e440ef87b70f76002c025806d0562533c90280d102060a0c148808323c635146a18cde902f361440b8d668f771edc3e28d2f0f7633166628d6700a233fa662c3990722533c66282b099ff18c467f4817999a0414a36881699ff34bc1cc8391299e4c8c15847bb8f6e1f1420b80770f76356c0288cff008209a267fc1dd03b2077c902802701a2040c108828323c635123ddccd128e21eec0268cdf19ef04140414cdf8e721de492b8d6c99a303543ddc6a91a911ede3e287b71a1e1eec03981051aa51eee20b94bf008200fc039947719761eec6c28cc1820a33323ddc10303b251fc06782831982013408287bb1b1133066609325199d32ee66f810519711ede3e28417297e00fc3288d2f0f6e337c354918119d11ede3e28417297e0104301807300ee07646aa873b0e7245948c887790e9e108c97387b7197651dc6688f7d0ff20a0c9a34cd19a5e51fc6a88e07010f1fe430d8283010d32ee0398417297e01043018cf7007e01dc1cc81d9072233fc15b916b04de0da419e8cbb1a8a36146c4822308c604cc5164cbb8ca232ec03986a919a133fe06a8d490d5233fa6aac0730106000402681ab197651dc6a9d49d1a9315cc2b485610ade465c6628df499ef3524098822299b7014468548319a96338c30f829104620c1413647c59a5e20c43308d5519ee00a4017802d0056364c69781d903be363406882911efa352c66d861d086a52242778d510f8a355c6a991df103d33de0ec81df19ee360408180ca9b0333dca508d2f03b2077c6ea9205021603446658283052201346a680830ee21fe267bcd2f0cc233dc020800b0506030c6c091910ff2341a6c0cd810f86537468e4d8183be076c0298051009a358c66582ad01ed33de020803f008607640ed80cf0206360439d80830002014c028804f033636d46728d4d1ac633dc301936328ea36826c0cd2f232236046718d4b0c0a088c34182f10c3637326c0d1651a5e528467292e71bce186c3414d559a5e07640ef8d8100a63554a5380830e7645948c894d301a2010c01f948d1afa337c21192e7098e365c21c94c8a9a734bc14182910ff23512a53c1d903be534a6aac05303b2077c0818d550052032a6aac10303b2077c0658103294d20c641881031aaa360402992050052529e31781d90082351406782830ff24d7c3b74d55820615cc2b485610ade04143549197240a002c8ac483190623554a5094a6a9bf0a0c0684d8d83b2077c6c680cb01a2042c937c2911ef935566978029005a1aa46aa4d938ae607642b485610ade077ca70926e9aab07640ef94e11aa936360ec81df29c23302418c8311a5e07640ef8d931b1a534e01494e29b2701ac67fcd85198b042c8ac483187320e4415994d300a233fc6c08d931062537c66254e3805a3514a70c29101a1537e0ed8d85021603f2a69d4d31ab55376317843aa9b718f44054dd9998201646aa4d8d9bb236046628d8d1b2618aca6cc49f23b9535e22d91d2a9ab363422b8d7c9adb35b4a69c6a91ae5534622d9192a99f1984a66c6490d35467e8b7870099df192c8c047c58c3a10546a88459042615cc0ee85690ac215bc0ef8047297e009c937806f0c5e33bc0d292fd0f8a1fac8cf8434a99706240e554b783ba077ca5b54c98712158434286830c361c32a63c1dd03be17cc2fa8026a547191c34e447788ee4a8a419c1ab106504e630782f10271531614d81a306424d948f28234a987444411054c187320e240ec81df0196033c0208294a97f07740ef821300e6009a8f1c611006a478c11054bd8b4a07eaa5dc00b020152e66c28df524ca359a700c58b076a1c026eed0fb07e937666c684511b013716227882e9b8337046ee844908a637626e0cdb51b8a11346e04ddd9c023772a5bc5e50bce009aa5ac61d296700f42388430a8fb51f468b4e01888e38026a1cd43053633026a9cd4324c6354aa37c399072251baa56c5e5295952c66f784551b754a4e028929324c951be159946e93bf345c2258d1c939f0e241c884009397272c16282c1139d272e4e582cb13bd52be309938d0d0552b62f98682a957))) (q (q (ReplayFast.packedGroup 6 0xc42a71c3a71a9553862c281e8a9bb0ea48748c86a9ab156c28d53938b424e4aa69cb0f1a9631f2a64c3d12529531e9418850a98b061c21f851ea97f356ca5cd0f503f10d366ad834d03f152c63a482c90f5e0fda9e1c217278552ae16786fd27e152861e994a0a30b129c8c294bca953451c67253d582924f52a53c5772241528e37d827b073d4c7e2d2931ea94320dc421949d9a9a4a0a962c17f2589492629c84bb249152361ed81faa24f077416c9126a90f162c1da948703d550b629f81cea7eb03d49fa536ba3724daca165487a28e446aa42c7870eb94c2688380af2611520e3708314a8ef05040a98026a8eb312c1ad8a9ea8e31f449f0546f8eb20fdaa36d0fb03f550b62c3867927c150969a0826ea83b0f3c1e88b26a833515410253f784e20e7a9fac0f3004d4fce09e8026a7e31c947d653d38ce62e9a9e1c2d9004d4ec61df912722720b6c2fd478fa3760f6c3c7539f8086122a9ccd38507f54e3e1e883cd16754cc61e79330a70b00fc066536387f600fc910535d8eb20fe2416c2c910594d369e0832ea68f089c1345331879a2f3a992c2db073d4c8e20a841709014c7e06c81faa61f0e7c89c827b0bf50be61df82f8a61b37748de5309840a441c03480faa607010c21a52f7a222088a973c6c10bf54b262588fe899d333a489352b789623e7a94ac0db0b4607ea17cc29505f20e7a8d1c2c32345357e2ca8d5e897b12f427852838f6a0fd293fc545283120b61d491b9105a210c1be87b507ed36d61e08db4a4fb19c49fa527984fa33fa938d12b0b16451ca15526f84ee0a5206fc05b01bd49861ee93f0a4af18c4987523388920dea3ddc4550f7548be02894c4a3ef0144a4251f5889e521a8f3c0352505477e308930ca32f01448f3518b8c4210b28bfc3dd27a54576300948a9977183c65d5159811e507288fc4bb28591e362d0878c9c9716949cc4e07875a4e3a6fac3bf276137be01a915c9bcf00cc981479580ae49c23c9c4130f251cae20987948973104c25c420f841e1caa16ac20f05a9378e1d88d4a9ab716946ad4ce5876a33926ecc05f26b937562c1939e9b9b115493e4dc980664b9a6ddc1b727e536d62ca93849b570f9442347f383b61fca66fc3bb03e5333e30f8cde86030c046674cc98c4233226d1c417297d36861de93f69b2f165ca124d93809248ca6c2c3df21f243cc6c24d8da7ae46b48704d8987ca50fa6c2c5a51b03356c0fc86eb02ce14726bec57b0b6935ce2c4923103d135b62c48d6787ea1d640f44d63a8ae03326afc3fb015e45ca6adc3df0e29355e2c1812f076a07aa6aac3c302a21b7418a4d53847e48aa6a8c3a505920fc26a6c5a521f243cc0fc83250e29352e2c481e89a9316742d94d45878a4f0a6a1c16b21b934ae1c783830529349e1e081f29a3b167c2da91b10ff61a2c87c921501aa07ea685c5b3235a1c5267fc3e71c9533a61ca838519cf089c14a4ce58b1607a2671c22704dd337e02082910461336e30d948e86f718bc30192350663525c407432f86620dec1974cd1807e07b4945927e999f04749a24ccd80a2495a665d16523224b22664c04725ed331e01a86110845074e0ee81df03a5331630d926099871c142e3871a9983010c0684cbb85e2088a65cc32b125108ee190823a994f01a408049df86e2099241acd171a4e111c68e42a381520714133405980b232541518d209063447c4f042a3806e0a8a3e2c05f10691cfe31e805f0ef247dc11c42a3821e4812043c0350c22088202ccd2f00b220c4222808722521f12043cd2f0546016441880870e7e277a4d8c29d120120c602c84451a5e021c368c64323e9016669780870c2620c402c86430da120c6418805980b23472418c2a3010e34bc20b94bf252a26c441891590206336c68b841703be0774013821103b203441418ca69063105c15194bf106201440268cc290630e4420b82a3297e0e641588d0f1362531c0438d2f252a190c34e88309363021c6979295082e0a8ca5f8d0f07320e44025806d056220c4321922e906333046dd94b9005e51b202cc059005a341c69782a303b2077ca70405980a60a8c0438d2f03b2077c65c88310e7e481408580d102060a0c14880830e72473c6ec91e3199201646e448319972014c6878831136233040418739239e333402c8df49363076c03592030206014c0418739239e37d431a843a9063014c1cc839103b60acc4d880fd0206020c39c8779106126c666689b11acd32e6043883b1a5d329e8f18d06906334cc9328d0a8e7f11bc8e942a39a1e010401f80430052021c69782a31062329c6628ccf04b2332c0298cc7197206a465d80850e7e1ce48e78dd8997737246648105010132e601f802919d232ec65c863529b1331e6d58cc7133718d44cd473f902e06a439f8774999736d46728d4d19963684308810526c5333e005915902163482662c645008652aca4187c4994f021c4188645230234ba418c831054634bc043883b0016010c6af8d63089600a46b9946f0c6a330c4cdc10529b120c6151800b0086021c697823300a220c4a55883b28de51c44cd87390ef2499411c863d1bc5266e01f8029010602140828cbb0356333a418c2a31a5e021c4cd88311076329a41ac63d1069329e1198029001651bc66689b180a208cc08280830e721de4a5c48318c2611e4418499b8086) (ReplayFast.packedGroup 6 0x561453b4917a2e2245c158558587d609dc11f8cff05ba454ca3593f48f630d5c3d854d3874e308616790e892770bc46104927a2e20ac4330891784861a62456c8ad122e24ec4c58927267b0eb41e9958b06ae4cf2878c0f30452032a49cd13912720b3c6ce50ed87d6076c08192070962003c1148dff21da49ba53bc3eb03b635041cf483d8bee009416f4799803a003c065475b803a032a168c2d10eb51d7687c90f323091d6e5b280ff190d0b461688b0e8e271b342c1813110790b463c78c27075a534caaa95bd0e260ee40ed83e304ee1bdc1cf90f105a21d5c87983b928061d6caab8c868eb71d6c3cc875d0fa256541d68a77025a0bcc10c926f0cda56aaa75c6bf268a56140079206a24b49bc385916704561afcad050f18772076c1f182770dee0e7c89c823f06ca33fc87882dd22a603cc07a864728d64604013822924dd1c4e3c78c270772500c892875721e61c4caca91250eb61e643ae87d1075a2a7c0968c8718960b4c179821924de19b4a7595a918fd53ae2c593e118f91c4e38985a1190d44961d68d4b18fe4494549471387c608fc1b290f10e26454a9b3c71b275d05de1f0936682e70e9ca75400782ee001c0b942f585a60d5c17a55c3875e49f2ae0d379228e3752176c3b505d94a0e1ae95391c0d0bb6424885105da4a0aadfc2110426099aadecbf902061a7c25895b9058e4162addc2c71f4d56e6347868d17dd56de01b80caab6b177c34d513f87ca44faab7c12d06b255ba9fbd3f70ea544960969124ab670f941dc8406ab630d5c61347358e6a0fe20f1c12d03c556be1f19366ab5b1aec37a55ab987a310cad4c58927c1569e1f083650805569632185faaa870fa4aa15485a7d252146a555a38d76511437a55a18b261b9aacfc3dd07b22f3a89dc23f227556761f3823f06ca56743b5884f1ab6129c375868b282d56761b283df0b4a52f40fc80d502ce5666acc8cfeab370f5c3cd90f9065a07dc11980d5056156661ca8d5285db0ed4176559785ba354a6a8c3cd1aa143c611f83e521e11c4e34586eb0e25565654f959386b2312aa38d471107d564616e839e869b43e4879834d072a4612ac7c2772b1621243b2918485db1d2487f912505da446aab7ce070eae1d6c3b087530f32210c138956ea6f30eb42c29378a7c7162c09993e2ab1b0f341fa558b8e9233928c2c3df230955be1798701043219b414a552baa56451c93e55678bbe1b8aaabc3d927710fc609082de85eb0fc489882f4a9bb185437153b5803e0044065478fa76a1e3c7ab956729ed52ae20d841509e110161e1953b08091e3ea55878f29ba555ca3a87232a763eeaa55c36b2add1e3ea5594dd0f1e0f0ca01558987a64ee2ac3c00b02b9561615882b72b0751ac8f45581856e0acc0359202aaff005400580cca9cb08b4a72557daabe1d5aabdc3d91a9a1d5aabcc5a507be07e2abbc3c30dba164c388557587be3532a5ec3df297951d6a3a8c64aae745e41fd557187ea43eca7f556f8f1e55b61db91f8aad71a148015569887a1222ab3c2cf059a2e6aab2c68b01aa0ad2a63d4c70e2d4f069e0832caac7018490155618c3e1a02aadc2430569478637d91e08ed3036c3b4955aaabf43ccaaf868b094d557e1eb81d721f243cca5e832701aa1d4c13882b6aabb54fc15a41918322062c013555b87ae4a52193c3d90b4a356c19381f8a64b1be49925559801a02a2aabd3b52aab040c067553baa76365aaa9c6bb229a1b82a74c4c30ae9054e1e0815329d11d9e1d283f683631d9c3aa81b092bf256c4af8026a79320dc380478fa76a2fe45dc878d190d0d362d283df21f243cc1a647898622188c18a478387d24f222aac2730f1d126e133826f00ca45f2144c2890f061e242aa87ab09355546a428288aa9f187c8ab554d832a3d92aa5c06903315526322917caa8f448c1fb554587ca441aaa1c5ab032a0822aa0c64d0de91e3e348878eaa7f193c37a552d87ca44f29dad3b52a5a0b3ca7b553d8986146aa9dc309281954e63ac83f4aa6f12d47f4481b858e0f74347881aaa631614a9854e1874e5382a9ac597281a0c2438853898b424e22a99c585074e54c609781eaaa5f018403282b0aa5b4ed463254aba95631929edc18527b54ed61df94dd06d610041b583bf071a0e3c9da84088ac31bdc1df82f9052a158418387108db70efc36d867d0e1552fe3758167297d54ae1da8d4aaa530b1c7d65527876a4492a6ed4dd18ca54961b595238e361022a90cb4501fe3172a5cc3df0b4a52e4253551f8d1a401aa8ec4491d4d540e1ef95029ecb0b5c1a44f299e5206747b2551b840a01a488355199f0e3b6c1528fa6aa2f018c0cc5515806e02a2a89c6410de954460309224aa1f0f6c98f550d9fda3fbc3528feaaa1704a40e6550384ee0ac48a980d50d16540ca5e5509888a195aa83c6f90bf55416137826700ca485a97fc06525fd4c7e347931f2a0743d425353c983224f22a6ed4dd1921540626886fea9bb0b3ca6e54ff8b4a46f2a7ec3cd06b60fd2a7dc27b052947b68f686d2a9f30ea437f54e7a43e3502a55d4ab29cd53de3918faca9eb1bac6ad54e7859e539aa79c7231f75539e1e98b0f074e539c1fb54f186c6532aa77d29501b61da2a55c1492956503464854ed87864ed2a75d46f1a9505968978164a9d308b418854e78f5e1d24a6954e5829a)) (q (ReplayFast.packedGroup 6 0x79c88d56438b520f9410241b182d646f41ac81b09e7f00bc3048422844b18441124771850e1dc22ebc5d70da53b0e79f8ec3035a390279fc1af03523cfab20c061015158fe0288082a3e318f48f8563d85d64242b1dd46f21bd585eb0b93d8ac7316342784e859d06111c74255878b4e4eb2112c22508494afe00b95868e170ef438545b1a57e16c2a0cc3e5283158de0b583d7285d517638c870ca20b163429a9104a2c3162c2d7916122354abea2e867f0df64aba940d28103f158d61658766ac670ee497d563187520b2c33993c70ecd58be2bf89bcac5b0b2c1f9562b86ae0fca8d6d1ad0b6d1ea613987a922fd58a63da83f8a4ff165493f51f5805a47d25cfc3a7173d565e1b49596a7270f749c94cbb806232eaa2cc3ad28b1589e0168f7c9a3b0f7c68e4d73876235ca8cfc57d233d0f061e0947727860c620a2c429028a009a5e3c3d9178d359e1d38d66ac4b0f7445d51af8b3a46bc2d95621ac420342b11c31322260c42b10c01d02b9587e1e5839e973f0ec45cf5313802a002c068413d827a4c4a8a3d1472371523606c948c87db0fb41cf55e9abd216d2b0ec6510bf557ce2cf94349d7b1ff42da4ea9abe63b7a140c2810cd53a7e8428e9f1d523af2b0dc56b0aba13d2b0cc3c30e21585eaf0884eac2b0e341c18312ac2716741e991b6ac23007400780ccac1f047c0ae56078422581ab06c5970e2157de1e991b0816b02d41cf4b9f876a2e7a25fd5f71415051625f8144ac17115c8444d6d876235b2b04c41b0bee17b437a8518a15f106c2fb85ed0dea148a84bc3a703d142168429097089642bab03c21505293aa62248ea8a10b114422b908498ab15ec2bc8c54930715f42bc8982ac0b19b402c531389864c4a15fc2bf15760b0c55a42bf85920afc5654a0d8af615e4506560383123d92b00c0af1ac557fe30b8432abfb0f0ca9a4c638afa15e46314aff8afe15ec2bc8afeabf715ec2bc89589a17167468546df89e613d436f8430abf3059ca17454586de05442a255ef842257baafbc52d134d051616c8144a6270b6498955f587a20fdaaf9cf9f020a397a270c57d0afe15ec58140f7801a002c07b44db89c2136a987c3bf261d2c362be857f0af22c32af8cc59173a378c57a53f3807e4fcaaf7c21304c957b63a48de2abd7428c85a84511d614be630e9302837706fc0dd92f8abd345d40fc542f8b3e50bc0fc546d87a251b211dc05b0475579e294852d18e157960c1853f0a35578e03381109f270a7c14d8f92abc31f4c2da545fa8be286aaefc5eb0bbe1b82aa3c3a92a8e53e2aeeca470a522d8aaedc59f07a257662da917503f5575e630852718a1575631b9250a907156c09354318b3e0f44a184f61862a1aec3c4c78929053c9e7b08e89033a3c9a8c2d0f321f209dc1f39184aba7005c005816283ef0f6c0eb81f6aba3378c3ac8766a90b17dc2f286e68f0b4fa43c2917e8f370284088432d8cea5212150d17f228a49f20fbd0f90f361d4c0fb82a10659573e8a28700ab9b1d5c7034eef8d223bbaae5c2d3070157260f986e6a2af184c8ab50fd875243f2ae3c6230dc5447e2ca911e8ee302143b88220ab8b0d941b582deab5756acaa555bd8b2a13caad8c00d001603e2ad5c01d002e03da973d12f25ce15d2ad3c26704ca029c32e55a187a253ba116c36f045a026c13246c38d860b7aa95c5a101ba1afaa21d40d027654aca21559f8b2613c2acbc17b2b2d448e8918838ab370d9c20453ef86d64fbaa0cc5ab2831563e0b5959aa98f0f8cac7434d87ce0d3280ec2a520390b46a6382d085ef0e8c17b552ba8ae4fd2a90c3a90e014f4e3078220a43b515c6b19221289947567448e8b089a3a1284ac64d23a90e0613983ab070120f623d92a08d7f1a5c9d442d1a7a654aca9082d127ce365c1e486f70dfa1e3c081921d0cf6569cacf861b03b20f8c13b9139107a0e7c35f85fb0486333c8a982b10c7e4252acfd59f17f24c7c5b2521dab422d9490e8c4b0ed2321aad0c3c92b4d5656006801d02c1561634f8652aa570b449e9952b18c955c6a06945702c154ae1e492f2a7a70b44a9593d32a4154a687f927ca97f0f9c11f83df0b4a354ca5f834aa7a74f4c9d7952917f1558e8a492caaa573194a83c3bb25e54f4e34290031317262c63f86751775262e33893d28a8b15142dc483d931620f4a75c3c7073d531e1678faca6fb188437343d587aa4df294ac6bf0dc544961da952aa1e300fc0ad48ad8d8a130c16f42d1aaaa56f416888ad0f1e2d948688c270f1e43c45b283df18ca0e8c1fa87ad21f24a5464350f198ca56c462550ed87be55c2868c23f07ce540a84ad56304d13cee11f83e722a529de1e994c69277119c05447b185a61ec2456c2d12aaa22b41e389398e42249e08192c8922f0b3c20548ad83b656f41f5955504ee22b437b839f22720b443c78723224a19ec33e8ccf124e245c0ed83eb0dee0e7c0819207096253ac021803f1efa3cec84a870d21a2134c2c9893a924f0fac11f8a7722a600dc34c863f04d122b6168871f2b7a0fac0ed955504ee24e4ac288ad24de249c3c7871f21d922b63c795552b7a0b4438f81db07d624e4ac288ad04ee08ac87891710562090ca83914b05be0484100550787d6076c8f09507073d43c6aaa95bd020643c2ac2c3eb047e454c8a48a7704524b2c9374a7784ee) (q (ReplayFast.packedGroup 6 0x20541a88ccd005e0b1cb1f4cbdacbe4d5265bc6f90dee326a329cd1100a249943298df7196e100a64dc3072b8d194e201863124c601449328653101e326c65bcccd195b0a5c34f4c9ba39e18946699335021602bc6f2929725fa01a4680465380a249946d286250092105420181b904be08bc37d85710df20e742b3855f0dee084435586530c8e425470a8de529123814343881f268e571c70c46539b4a194c3248c9a8ca73694a6886529937369466682972b09248e37d839b072619243c4d2ab2395100e0dc825f1a5906e60dc822f04d906e66d68cbd045e0e2c2b38393072e15b410886191b62248c32086590696326c28c8cfb0806328c0dc8a8f18720d6c62841b98df20e2c37b83970a7206e43c44ca3a21a314264dc2110c3236c464d8cfb265e37fa64dccfb196e37b2491c2110c3236c464d8dad197a08bc37d86f907260e5c6d285fb195a36dc6b2802f1246328c284834b1a2637aa491c6f912461bd428481891ac2376a491cd6507260e5c1a58deb23f60c8c3bf892306a247dc6ed84791bad32b6656844b1ad635bc1cb83930696344c67d8d789adf366c6bb946b1b4e386a6b5ccad08961be437a850903120c7465a8d6b1ac306bc4444cb5a40247c2656c6f91ac218f46568dd10dea142418e8ca324ea49aca484cad9b86358264dcd9f1b5a32f41178211195a186464d8da51b91326e64d8ca107360e4c1cb86410c7e0d2c65a82b31ade32c26e4cdb1194a326c37d86f90bf6372465a8ddf0a12328a6efc63d00be1be497286f49b93326c6e1c393072e1bac191834b125936c637d86f9082e56926d7c64304d936b667d8db09b4f1a34b304d9f845e19541364d9da6be203a6bdcddb1b8638143248da49aeb115c99d4cbd872e0e4c1a4822f0ace15b41368237197a190c2914cb79ba6112c65b4cbd84220e5c1c98349045e09b430c82370df61be465e85fa9a270c8c4964cfb871633d61c98cdd8dee100438e4cbd8ace15b420b85229947328c6558ddb0896370a651ccbd1946113c6db4cbd888e115465242378df2544a117c25304ba08bc222823719ba33ec9b68cbc99e3015c92b4cbd997a159c2b6851a997b11142828cf51b4a4cdc2828cf509ce475c3239663220a32f46ae8d7b19c249446784cbd8dee1c6c65e4cf5872e0e4c1a48d75089233d46b08d9f064235fc6b0839b0df20e4c42282b31a26372a6bac39707260d246c186f90d5221146f24cfb99ba33ec2b3856d0a4533ee66e85670ada147467d8d229ae31aa469a4cfb80ce51fc12e823707160e4c20086f70e3a32f46ce4cdd99ba141c1178cdd00c608dc67d84451aea114c9668d709aeb11146c586a9259e38126b8cda91afd33ee67d822e9adf0c8c689c29d17a133761178cdd046d33ce6798d1e9a07112468f4cfb888a00ec312843099f333e4224844d1b8533e66ed84531b6d33ce2268d2899bb347c22284492326346265ec6a91c3908de1308d2c845f09841178cbd046e377a65ec22f04c249b41298d6f0877473c8f8423784c2094c12e822f1b1e105c93687791b4e35bc37d8571073a159c2af821129ae383c31b829d046e10ec19190951c2110ee7078d8f0c3e1a9c705422fa4da473c3bc825d0df634441178cdd0c62498c679843b0ace15b465e8cf91a06146c3268cfb08ce0c6a67cc5670ada1bac28e4cf3a4c618c46898cf3197a35c4681832324ea08dc67c829d08d64aac6804d718a0a47c467c4d138c621bec21dc05b263a494c11c92651b5a36bc14b92a2845f094c12e8d111ae220448b2843b0c5218c41179662887749b468892eb19ba344c28b91cf0ef2499411c82970df610ecb334d1384ba344c9368779011234ea66ec2531a1908be129841700761bec37c855f0ada08446d285fb1ac2188c1178d751b9233740da811b0a0e4bc2975d2eb0a2e52d2b33d2a31bc952d612994b4a5d7094c97594b59a3e017c68652eb84a6097497594b51a19535e37d94a4a96b344c1918d3aa5d7094c936877925d608dc68652eb84a6344437d829725d635dc14e94cd1c354bae1298d0d24da344414e829710524bac20b86fb0df2084421e86ef0bf61a8c35a86231c314bae129825d072e0e4c1a58c38a4db094c130880f24da363c6ae86310cae49a43018d911afe52d46c3526d84c2094c12e880f1ae234b26d2c6fb0df2084420a86250bf535c601d86fb0df208446d284171ae218942fd86490d561aa470a94d71bed35c620b86fb0df208446b885fb0c5219249758da98d52372a6b8c61f0c4636a431886ab1ae136a635592bb1c2d36966d48da52cc61a7c14b926d25761aacb338de11b6e37a49a98ddb1bda330c6eb56679bb259963bf87c723e1598e31786311ac949b66b296531ac1369637d86f90422105431285fb0c8e36943558d71296a35a26d2cda50d56598c9368de1296a375ab31d001296a37ea6d2cdaf291617fc6d24da99b521aa46f24da98d521aac70a96531b9652d46fb4da59b5252d46d25661853a1f12b2fc6030c02373ab2ec63d0f2a4444043545d877a5172b2dc2870441596600a8490acaf170428056558c4244128cfc671233d284e33a86731425594e30184492469594631f864b04d1593e6a4849d2b19593634791b0ac970f442cf91b68aab038c2aa5649876619cc8cf564781b6576ab22c7af0f661d2487f87d303cf) (ReplayFast.packedGroup 6 0xc52498c3a929f90d2616b835f07c20d22432c4171fb6451c2248ffa90b7458c2db483587ba46ba240c8351321106620c84810bda179420b841510ca197220cc85b0b1e1bdc20c841b1262169c2ba493180264812484c95913212376254865c90cb12a4052848290b717cc2f6869910b620d44ba868d214234ca42dc83512ea1a3420b84151292120c2f985ed0d32179400980210cfe25a4863885b014a032a42dc67511da4b6406288dd10c921662d3851889034ac44a7895524ae17cc2f28417082a120442d867f10b224c44a386711a5e24dc2f985ed0d321a3486c8e15239521668e182cf07a620d44b48975091a1a349ef938910b2035406e884707d624228e1c83510c9216e4aa894f082a105c240885b0d1a470a42dc93710b60b3c37b80131f5a48148e551c38be6105420b84810bda1a6437b8d32929f105c20a8949095212024a4d2570be617b44a786f712921a6434691c31a67401c69991caa387495c8e1494fa4ae20d44a74955a5d625542044859929e25a425488dd10b12396338867311c92376338897511ba4bc6246868d07be036c9c44955a5d62554978840107220e4c8e552f187120e2c8e54955a4ae2552975c41706ca169cb0452e58b4e146a958d25712994a8e1f29348a3b30f8c8ec5257a4ae4ac422692a3088a17b42f284150cba3f0a958c4152546105c7de52a3a4ae111c2298417228e3f4a94bc5910b9949b61438086a4d70ab407d525f87d650fa92bd257228e3faa92bd25f082a495a934c6372639497e20b8fd0a4af11247e05087a07e112c8265085a10a113c22c8455210d3a86223844d1d41089601a8224a4a7105420d959e9d57114c75552519f823f442258e60a467167c1eb95e892b32564459520187d6441a41ac9590dfa17cc2f288352402164433f88a10ce23f82900c8351b9a49328e1c5f30bda1a644a48d178d1a3f8a4aad323129920d64aa883512b2345c2f985ed2386472c4a486992a3d470e4aa8835129242862f985ed240125564ac8d170be617b485088a112aa16448e192018d321a3469a50a18dfa256468b85f30bca19fc33890a0a3af0e6c0dc8294a38717cc2f686990952105c00d8419083600848e585751fb6401c2d4849f01f23ba2850d0031a62472a68bc1d9116520d620b84151069256620b841512b2428441acd1723ae470c6e68834a3af105c68f8449228e34b28e1d1c30832106c8e591d723d316f42e18574a3af105c8a38d8aa397106420d85bf0b8a15d28e1cd17082e3f6c2238dcd1fe5451e22291378bda179432e4f1b88ae547270ed1471bc537a61b196029baf0b3c1fc4dcf8b164f1470049599e3626244ac8dcd9bae34846918e1d1fd125664ac894d226e12a492649599bd237348e18dcf12b1470e7ee85c51fe5456e06d94bc92b344944ac51378026078401080ca9bd3253485085411bd144361f58204a143262478dcf1b212b562c3fe4f1b8b163c6a6e6cd17131237344b14f1b9c2216d26e6c3b50b16467c93e86710aa24f1268bcf1b1b9a10542df85c51a32345c8974f1b882a3efa789d0910b8e428270ec5c30b7a44ba70dce110b6538661e983f49c23166c4b84de9882a106c2c68de909e6383e3638dff8252521a6f4c415083658e26ebc5c71a7e171c2dd85c11a8244ba6e8d4a91c01373e26684cf290d373620a8fcc9b93134c2124dc3806e4e7a3b8c60b0ee136de3308665056d36b62ef85e90d0536a6027802d034602126d3cfa11cc204147704da5876619cc2be87009b17362c7ee4d9f9b3e3c4c2668f1a9b3f13442678fc89b2b13cc9df84f49b1f182cb2d4d8b9fbe11347e74d838b1a172a6bdc40908020ef438d4d798cc256d433f4d778b1e51726b7c3b5226e38026b5c5ad0e35358614e8ccc924749744914d13a4be456c8e14d038ce219cc5d44d018df60e6c1c986990d3e192c1584cbd80a600ac0d4808499371be4327833f0de92166432867110b11e06654844b1b79194e2e386f70e35187e6968d03082a346211ec07328fd08be70286a91b15083610686b5065617743c0823c837308bc10881b90ca6187c32882551936363c6c886fb0d4a1a646ca4c9b842206e4329861f0ca21bec65e8c9a99a71aac6f94cbd8d561aa434c8e14845f08bc68f46538df61be420b961c845f08bc64b8653193706e412a8d2c8ca706e437d86f90c5e114464d84150c4a47a432986fb0dee49a465e86a90cfe385265ec6fb0dee19fc6c84c9ba466326c6e78623037235fc37c86ab1b8e1aa46e58cb7a8d6523a64dc4512562194e40784510c5e525a0dcc1b91a19100e37c9540837308bc64b84030ca606e422896648373194c3bc880f0ef6459420181b919a6326c65b8cbd1afe362c6e68d98997b597c9aa845908ae1aa46bd4c9b8df21bdc6808c9b1979340631895092325334e2018cd31b4a340423691929a03361c6eb864919f71aa46fb4cd38806334c6c38dd70d521aac6fb94931be5334e0dc8cb70ca61de440784030c621bec37b8cd308c6360c3558de10c3e0a443434cd3acbe334c22b865699a735fc6db89231b51194e02884030ca6111422b8451232635fc6db92651246372a65ec6011bf253446f4465383721be437b8c9b0806194c65e8cd300a2100c3298d11101e473c9328ccd052e372c67d91f11b6d33ee37d94cc99a7100c3298d11197a))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c464898900a64bac4bf891d0af20e8c2d987fb100e1ed4430488986c64c6a430c3f50fcb0d541a6441991922624009841508361064afd927f24ad106646489890c56014c97585b50ff643e487984190a7e004a3e7c05311ad17de46495fb131117963ab90f32b11014e857801280371f943e74013802623244c44013802622cc00d852500a64e7cad240538036149402995a502ae4362029c62b00a617942fb86e31176251c2d588e5123a235c87c83a30f5a5192385d2571a9100967f1870b1f9d006e00d802512811c3e3da8930804b004c02988b310c222240ec890913221bdc012897f0af235243fd880721e61ed438783a3074a247447582cf21b624b43d38903272625c2387c05310c222244848991004a25fc2bc8d49100e1ed437b8013116607641e9859d0e1e0fd416182c911760d6c48188eb0f4e24b2484c3d30b3a51ac2be83a91a921c3c40382c305921ed448188eb12623cec4964025802622cc1e9894d117624741d183f50f661f4c6a4857b12c5004e00d81e11f26004c70d87fd0e922504484849d21be22ec09490a08027149448480250026252492986dd02b5386e2bf8e1a893b15fc6a4849d11f53e4e4448f93025e25fa7c9c62b2b4a15fc86f87490ffa386a708d2ef0ff9373607883eb22e125360ab90a0919f0e8c1ae83f490cb1a5c8d747db87d61f6a30fc3a9247d17b62d5920088330f4c20b93d90dd6147c0b390dd2772233a029c053129a21944c484190bda014c2f2865d082e105430f934928fa17042dd912e90cb16b46e6801b0e4621926e6c053129923ee1d38e189193373420c4053814a014a45dc01b111225041ae891c91431c8c7f4405380362284222946b082e105439190071f9a3f6c736802f00a5228629d84188c6b475c91c405380a618d4081949a90e316b4391462b80362502240c0d50c55006e4508481131221c497585b50ff61f54879801b28d623ec464917f1176485406a90bf119d23ee4508481131221c497585b50ff623ec45084811312347400d48fba1e623eca8e48a1a0aa006c24089890afe15ec06288a090e3470c24089891c220f9400d83b90802472c37b92570b6a1fec3fe90f30e9245fc1b8836b1f2621c28e5c48100361c6cad951c38036031482a50bf8d1a4ea282ac48128d612c468b8970a03b0b1c1ee93a680430f840104ffd8b3a45fa7c9c3e300360ee4200946b11da09dc01285f72b8a0964778d47b073d358e1ee964c93073bc480e906491db0f8c8a9462b9f2654622f9c59d0b6911fe29292b08037006cada402186be4c9a00dc47f0be617b42f2801b0776008431585970d061c44a4288ed281a513c18491f9021e3d5c8be826491db358c31548e592e221848ad88d68c5712047fe88eb09022624010898328fe1ff487f8da5132100862ca88ed082a106c01091cb09e1008647680211b6a11fca549055088a239400985e50462043c08185f30d0e11e43154ffd8e36541a315d46b082e3fd47328ffd1dc63dfc7ea862b005a5362010c595077600849cc48ed83b2567c2ca912f077617cc2f284810d061c44476940d09d216ac8e185ed0bee1bd485f51c387c244de1b28d7aa17f105c012801b0332147a3d4c3dd0f5123b623f88ed090212c2476d0bf11da4dca85fc0130042470c068505588fe1204255470b893e3b7a23fc47f295a3f8223fc47f0e1619b4a3586ab243511fe23f91368e1751ac82a90be88ff105c0098415004211fc3858484a0ab1a9c82a447f88fe105420b848300260084385c0a5019911fe23f80130042033223fc47f0be61794341801b0bee0084ada83bb02221c2ca0689470b2e1c4418185ab23f20402385c70b11db120438d470b8be6179434188ed0be61794341870b27fe164c9c59484ab6b004c01080d0ab4b2224294897eab3f12041c583930dee561638d8406aa830f7434b80dd271152a60098021021603324b4c7310e0112064b48719090125a620c85ed082e009400d85f708360084a5485590b8255044b483b9275e56cc203810108120f8408886f5038a06642914969a952163c4b48418aa8352a42c880210026032aa54c5a70b9e12046d0866d0dee10642dd94a891f71a3c34688faaa3f0eeca01551d894e589438b551386ce4502a7ec38d227922562ac852290e3225443854d787b246c2a68c3b9227d48060789200a99b573c25354b587a258d2a55c355264d52a602c912e92d317cc2f286810b8223b686588e591ca23b433a8968a92f0dc49a7547b80b251ec6875491a3b2095c8a0461f882e187aa47c37524f90cb61d8832ca8ff4bac2da545d83720e6c1c58294a73f1654a55512d87a20e9c8964f0983523c229a4c417082a4d1e7df8fcf08923f7a99dc57f074e592a432c41510ca3f32454c57f0af222a299ac4511d394c8e24e83f4a5fb57b43fe48f192e2235c8dd8902912b2254a2c88f0a5d7166c2cf88cea4af15fc2bd88a0a387337c1dd8597281e52148e18710a39717942fb86e31b6a1b828a3c0c5228d42be20b85ab0306511c8574d638042358a8e1c5f30bca031434151638d1e3e9a8a3c68327cd436620a841b2b7924de1db8936a143105420d86dd0b2613e2699c44b1cc525d639182d092b30db420449558b5657924a7c0a303a1252620a841b0b2613ca4a3c6f703b2165c89747598eb207aa49bc2d706be) (ReplayFast.packedGroup 6 0x8444ef50ed842a085c1dc96072c0a0e7a439c3e5077a44e2433c8730266219a453c12d114d24264849250a1b317d42f390af878a428633f96069ddf084c10b91c8926723d416381030bea17bc00c801f01f61a7449980dd1ddd4156169835727c5406e05095ee820f036c0834f938bde00648d04897825e04c444b4f559c723cc42258f2e9e230b0ca8c494383ae168c4a14e9b82ce55e24a1c48d265924361d6928290f324341ac835710f12436439835b121923860ec86f7079244e2174c2e9123122460818011003e0332435c8e110d604b4448491fa8da0fe2445c88b123e0d744a14e1b813608a41324e098dba4c52509c23f234d276650989d10ce22762702c2b7196e0ac26fdc78f141137e67508e9a9bef005400580ca9be70f949fe4ddd9bba07e26dec015001636f26f8c151220937ae2c187a48aa7125c2a984d69bcb0fac4234de187d603c41004ddf82360fea6edc6791ac935161f58d449b9702a472c4dbd8b522e2407682029b0f456c8ba90e09ad30eec2c88d6907f535e6883951b12fd35c6261818d0a3935a6b218cf71b5535961d493c707ed357e1d394b12855354e2ce87318af21cc46ea4759874e1d6447d4d4f82521d24a934d4da1f243726a3c3a30b164a0a6a2c5a9108e004c1024d3581420742686c4a90ba13426016805129864ae2414d3290d6a1dbc41486ee9a030c94190901a86473d8c1918f5499f70274048802699f301ac9354cf7815e00fc0094cf385924d74a1549718b1e16a41e483fb28ae211c10280af00251a1e4b886610daa1a1a3a8c04d19ed0b5693191e526c905d633086490bf5045e08b831f05aa1d440ba4cdd8af216ca66dc5a725a9334e08592209997010c97c8435196b18843884cb18cc632ae05984908027004c8844ca9802650620a2c01302890f0600983c0994b004c9874c9b80264f0a64cc01327e52f7e00994768323004c0c84b8980264b125bfc0132885264600993f49313004c9d8497f8026357a4b8c01319b525a60098d4492c7004ca2a414f8026053a4a6c013289125260099172928f004c9e84941802647fa2fdc0130bf5009e0098026925b46242f484909247463c00587c0923b1c6c16845d78c02175c95d4909921239742238e5a921311542278fbc9207139c8d248f18afa16744b448eb807a10ba472c837111343cc9c94653823606d401c8cca8c8f0d5cac64403a6da146a1a0c5670ada100c28d422f845e19cc3388b7e845f306433a8b88837735041c981bb045d0aee1ad90ec845f0e2c66e41c58c261a020ddc1bb057634b20ddc2bb037223940dd807704d106ee0dd8d11124635c20ddc1c51a7635040dd81c50c8e344447283411112113447586530a1208ba329c5670ada194c28d48eb8df2159c2b686531c12482c42248898df2159c2b68deb11122114329920a911322246b2839b072623c20e2cd410376191c0e288ea91e30acc6f2829d16f122260dc8d4f0dee0a1c3428de0838b33cc0e2888886830d043298cf891131bac0dd85670ada148c03188888c8f344447286470dd606ec6a085670ada194c28c46479a76343468f8ddf0d52191c69a48e584ae239464b48eb994a11343298caa91cb35040dd925d11ca116422886531bb523966a081bb1936194c0dc8d091a76347c6948605251e499ca45462d8c5a4b0a46bc1b91a8d06ee0dd8d108f03162c6b341bb83760aec3c08cd31be10ab615686a2919306e464c8287195d22ce92e82688f030d0437d86f70c3a1a1a1a0c38b2252475a0ddc2bb1a5a0d0467d8dbd0dee06ec654878105061a123c0c45703723df401a86fb0dee1fe43b791911af219fc3bc8811052e186c6668df922ba1e020ddc6fb0dee06ec2f3867e837722cc6808013006e0e5c2b68109015e06ec05448b380c234023c4c1b91a110d066f986ab06811e066fd8c9b1ad10d066f882bb84b2350437d839b07260d0432187890f02194c8e692470cba098c3098d1111660aec46b84551192381246bcdcb0d4e371a15dc39307360aec6868d35053a2f82459ccb10d4e32ba3c4c6430f111e0637d86f70f02361c4598df691931a9c70148b38d4e37ca1a0cd410682194c69143419a820d042b685670a3122a6347868d17bd1e06309867e8683159c2b682370682146c68f80130ca608dc18e86410df61be4454826306ca1e0490f86170a6a17ec0088432915332d46864889821e5452432c03900c606d40544861823e44cc1c183fa8f9f0e9c2bf95f303d11c2e25d853509e118ae09781e48bef0b3c8db447f80260a540579186883709dc67f83e7073e354c02c80690cda014c14a4419872a0e1c1884417802603048e044159e8a39640ce8f1083a74be49be871080a7074c009c41908fe014c20a88610bee1bac3e7862b07a623244c48013082e106c4bf8579285e059c44a912080a7105443085f70dd61f3c31583d31192262402992eb002622a42d9942f0ff6201c0b390f90f6a23c4459888911f6353449645f78832219400944158c560f4c464898900a64bac009841527b2342c42787d30bee447c38548618832004c43088658a724ac2430c6eb10c223244c4862b125a25fc48e857907460d5cb2748618026105c0c4851f0a72218443248bba72643d48dd48658c560f4c464898912fe25c4481857910c9218620b80130312147c29c87cf0c56)) (q (ReplayFast.packedGroup 6 0x48b4284847709ed1a861aa8217077e106c494469b91d21a8434d80c5115d1a6e35085f50bde084c10a869b07ce1a64159469b8d360d5480d469b842608440508269112e359c00c85770d36502a00cc0110032008c00f8d6711a615fc4af46a1a76a0f14b0385f50bce43d433f469d99ba519234dc5ef0bce2372191c5f50bce4282157c38321ea17d42f782af10fa0fa434d83230d4226c434e8fa722c61cfa34ec3cb058a1a72350c5f50bde43d443e869b10de084c47a8f9309023b940858fe2864717d42f790f510fa1a6c43786a11f2622647d380c506451a862fa85ef21ea21f434d89b10d42224c6a782c51f4d1a8687a887d10de17d42f385f90b2e031419186831f321c44a9a95c906e50abe87a886f07060abc65c86a107ce26c410985f50bde1a6415a80d50bce228c47b888f0b2e031448986830e46405438848f78796234a451c8c521ee2542447c8a321ee223a350c5f50bde1a641098019003e040435088b98902352a350c019003e04042fa85ef0d3221bc87a88f90e7e22e47d384a70646212406296070f9a23dc350866d2b5132e6437893c93630d54489469d91a623da157cfad04263e5c87a85f50bde0abc43e869b1362401a157d0f510de3eb4489835504263e5c88483cb0bea17bc00c801f055e1a7408090070d420a7447b88f511a716246b342af84263e5c15785ef0032008c2fc83e70dea06648068cb91ea50abe46982af21e91cfe34688f8855f066c2fa85ef042600641088f971f0a3eb405082691cda0144016807f25261ce4803873f1fb6463c08882af0d3921be37b887310de43d41fe891290e743b4064486f877a101c439939b07c217d42f7869b04263e5c803886f053a3eb2437c019004622e447993730332385c4375109a1ea17d42f39146a1eb234c42e5015aa6a40541b94f118e464f9a469cf1111a624f217bc35705a60bda469c2cf11a6040c95b50378b3a50d2788cf1111c20f8c4808f1111c217d42f783e30d361a3cadd4f7f87c643b26a5ced91dca0a7476d496d859e0b1c47a4933875a352a469d0371e2223844b688d307ce24a416783f90f5a43cc7bf48d3a06e0b3c4b68f1111c2234c1f485ef125217d434d83cb07f21eb48798933277223e2469cf1111c20f2c469931f120125b678883c90b1e4054388866d206e23841e582cf27ba25b281bd0370e3224f281bcf111b2e179c2fc893d081254ec9b886e6a02b179c2fc94112b911d163a294e29f271a3c47a4f7fab1225b2439c1db0dee21ca7b1c5c71f593c4608193b4926723841f282970206006400f80fb04263c444994e0f9dbe3e3c1528fe29a9f1a3c4494d0181c61a4477d46a19126223c35088a292f70e9c2c481ea8d473dfc457431187a6237a0e2c8af12f626343518311038924a6442835b12510c461f7821106220e0c1e98e0f1a9d238e1f4954c838b263447188af0bce004401185f903891a8e4c688e3115e179c00880230bf234040e2c6e302b644140e286a3290d34064c6897b1ec622ba4bdc8af11c60d541f788851a020f4c46f897a9b0716849ec48838d8e220a471c8e3115e0dbc2f385f90dc6360c7bfcf7f1319360e29e85a70b1a1c2c88281b7275a3e4c6c14f7f92f6570448c4d4f8b160e9c1fb8d4f2a8d3d8e1df83109eb75814b034a1386c2284a707c213042a0c8ca3482b29a9f1b1c3d78d4f062d0c4610b82110626383c1884d078b520812680c71d26e133763d690f921e622fa477c8ef06aa085c108812906320f0c1fc87af0e9222bc672898c924314ec2e848ef842e084418983c311dd244e2f795bf0bce57bc052865c921f360c2c6937e91df032438e8fac91c708442f785e70426569a44bc3cd079e225c43e88f28e270b4c38948df874e54e4a9948bfa97a559425348a78b3e15fc1fa889dabc21eca44bc3d1079a22fa441c129220921f6109821507d623ba43cc59d0e2d21d643794591125219e44e887d28b2243a429c52919b91a8e351886711051a8e44b88a712250e0643c890b12420d7443a43238646237c16588f486470b0416288e281930e041b585f901920f842f786f50d460e041f283830426085c108831110a657bc6838f631a020c8c7ad4d018656340480a4f63a06e34047b14d078032008c0da819890a70e047bf80c90706085c108831307c6341c42988df059a2152429c2c1058e214a351c0c907c224a21c0c0c907020f94469438181920e041f1890087031a8c06483e1125203241e5891903ae0e02351c0c9079616943b281fb07c617d42f782130d4612021c0c2d3070223a2776c59f2919385e0b58f529b231a2c4c1829f053a3bb24b2c75f26f5032606486f70716101c38d88e921de179c06486f70bea06ec34089650bce17e437b86e30ace157c70b8d91038a150416685cb095221727bfc36b2b7d1b9625486e48193004400f80c911c20342683c5ef222a0dac05295ee93bf341c1438d0e819323a406489658ce619d44b241c5931a071448c48ef81e20ac2064c059019244e20e2c6cd12f503264ef83bb076e43d42fa8213002208542fc8211003e56fca6e81c5019204247d28fb71efe3e447ff82b11dc60bac14d88eea1eb0eec1db801100460ffc8fe89190bce17e437182112481277e1dd83b704260044011821104ca277c8fe88af110a24642fa85e7025a1a0478c49df8426) (ReplayFast.packedGroup 6 0x3fe4238825b1f2911c611e8ff9009239ac151c261087508f611e847100930a8c7fc86871ea201247ec80712335012602486251f061a1c7a882110a6218947c182a31ff2012412a8f950f463fc4227825f1f7206bc7d594db020a4d643bf468780920a8c7fc87a31fe218947c1825f1f721a1c7ec8dc504aa3e52343c04905463fe402387c08c4b086402482a31ff21e8c7f880470f823f646649009120a183c01691f505d64d2a151c049047a11141518fd90c5e33248048fe708da3fc4198881e8baf3d44298ccf71dcd11de95d900885471f0c11ec049008e444c804860108ee14c41518e6b23263e0c0169329232220442eb93cb20021a94802823d246a3f6403992cc847b11642288ff11fb208f47f345d7a3263e0c23b8049222640241518e6b005a4ca48c888110ee6209c17584c709ce175c22c8ff0854714c415185ff84a63e0a151c5ff1fe214c423b80492226402430086250092444c80482eb043e44a41518faa8c4b4644408881f12a117fe9998048887710ec7c1453188ee0d5432a84dfa326099a23bc049222640243008fb908ee3e0c1089337098e139c12e82511fe23eac7358f9508b24d5440788130ef21fac9318ee711f214c223bcfb9009210ec7ca933304ae39ac0168fab0bfe01247f884df1ea2013c0d2877108ed137e6dd85ab0e52137c92e85188bff086412b8e6b08a2254210cc43b1f2901260248faa816b49747ca408181f607fc05a404980920864343892880930204773891300923f647fc8fe70ff21aa43249004809339ac7f389131ff21a1c7c185ff05aa3c74015804912263fe4a4488331fe117fe4898ff90d0e3e0c35490050c4a18042ff90092002198433f870520191fe622d831a8d0f02047738913037a3e547fc8fe70d524014057810b19f102064af808108e339ac10cc4711fcd02064af844501023e0c0de8f9512263fe478e80310ea225c439d90012322187497c87f919760a0c8048687043125c6489896d8d563fe24afc9131ff21aac23b4951a4ba3f6216ac6ab2001020678e8625010200ac73594b31fcd02060408e6b1fce11c48c940818c4a01244898ff91e3a041404081a91f7209447ca92630efe0d44b1f8445086102068c980810f863f62040d193088a0b547ca81050d5602048008cef200924a68c98f829233097c7dc4913a65e3f9a482c2591f7104e60898138887706f47d542a3850e400210cc6a9200906f60de8fd9043239ac0338fe70e7e40148c786a91ff1086621d8ff905463f2c01681bd1fb20864417cee70f6f47347f3443b85463f2c0de8fd90d5610ec3549001052e533c80242a380a206f47ec82a31ff21edc9329263200a3b9c95587c388b63f9a3dbc02d0ef61de48c889051b1e111423bd12920010a8e0de92891fb1086614d81bd1fb208646c7900108763fe41518fe68877014422b8ccd0ef22412151c1bd0f6e3f6210cc0511a7234ec3b787750ef20d449328751200a111422a8ff11fce46d4b2b84aa837b086415181bd1cd6112c21d8fe6837b0a8c22282190c7a017c23b8fcb006a111c7f38ff1021e098c7dc81bd0ef646446c780872652400414190091b5a44520dec2390f2a4c7414b8ee71ea2018496081bc88ef11dc10c42a384323f9c151843ba65e3f2a151c219054639ac21b882f0876098c7dc42a39fce00b410c932f1f96184415187390ede1d446c782211dce40041418900854718f402f877924ca08e4656900484333f9c7fc821904661f0c2228451089211347358fcb1fe2043c01b82a31bee55fc9a18595078a139c1fd47c38c7a017c3e18e6b26be241601686050e721dbc04182cd04411f0e30292e90ca71de499092631dcd10ee3298f1d102e10ec3b746538ca61f0c8f8482f9fb2098c7a8882f1f712406669810b0d0a515c06748fd9e3a194c40848f98356069478e8cf71ea123de1e4960c91e7139c97c48e988aa4962199c33d0666049a46ec1dd128d236613b8cfe918b0f9c13b82b104961bdc1e3894703ba5642451c7fb0b6922661d387ad0f5e43e43a490dd034207aa44bcf2b033a3a5a17ac3a305e9224e4ef8058911f085486c488b8a723822315c5850c5522160198dc890eb113c750455585821552437c53519b521562d58d708f6323844b8470b8b1a1c2a39fc467259d1a860dc8d5882cb1bdc0b242f5879a0bd234dc3a30f610e066da934285c70dbca724217a64616ca10ac3c71eb6085410b82e2803323a410a821700320ee4b03866d00b21a6c171c2af0d450a666c88eff053640ca00cc38111d2085410886a12c0e43ac1d083c7078a24f448c88af038a240416183cf10ba00641aa82992036222a14cc1d50426084467287570ec2210c88d82e305d61d4c14c8f748d430e04474866d127a1cfc15786a08e7f19b402c8215042e1a8c350c6a1058a25b442a46a38dee53aa350c323077e246416280c5038a22bc48288fd1c024cf442088f321c621d41b4891287030e0449e88e91efe1bdc34dc3b906450e06474869b0701106e48c835d11090e0620d81e107024ed220dc3810bea179c87a90af115d0e0606288af04260e9c1c0869d10fa085410b841b0dee0f1cb0388c50cda162402c961f1acd106e1d3887d11b2562c3d78e1887030d5406283ef0bce084c0088023042e56fcaf780a503761a841c0815b08363bbc91583c70d46))) (q (q (ReplayFast.packedGroup 6 0x23122f3c01111b9175e0088cf68b0b00446de4531802233ea268c0111a8911fe0088d7888ef00446b44471802211fa20bc011082d004e008801288bf0044654443b802236c20a2c01102890f0600883c088730044973441b802232621bdc01117bd06460088190865300445c4432380222dfa17fc01113210596008816485d300444bf42d58022258a0a7c011029d0aee008894c855f00444a442158022251a109c01112d1084600885fa804f004401341c5998e1844983413980b649ea064c1a10356391a00fc4d1003300c409c40118022007c2fa85e7111e0324340871d0422400c7d68f85050e0062064c2af11c1008e2c8940a803f223c0644011802203241dc821506450046457893d0426071400f83290dee0dec68782bb083608447bb80110046056c1748f0e85770e9c1bd83f70f5e1d2410a801100460b540ad8f0f10d6574415d42d586f60e9c1fb87af0e923eb410a82ff0e0a0b54477963a85ff55dc17f909686f71bdc108801911260dec20dc3c3055e44e21bdc41b00320e9c1fa8d6d0f5e1d2415d4329803e0ca20e2c37b003f24f40e282150022007c068437b927a10e4109843b203643d442e837b27e110ee4578355130a0e9c1fa87b30fa615fc45385b50b36232a21cd43f055e22bc194c2110e3e26347d68f8500320a1c6e842138426032444883d310ae0f7c1ee88c110fa23d2109c439042a0a0c1e585ef0bce084c00880230bf221cc87783b908020d948fe86e300321bd46708d9911ae35746cd82f10652242a21cc3d312790dee164801885fb19cc17e4331a37a43ec86d430b8af648ca17fc57f0b0a25da17ec57d22050b5645588e71ae6256a15dc86712b50ab62d180db21f908ee25d85350a3908ae0718a16837b0fac3514175845649ba06fc3a9057502d629d924c810309b401d826680bb180411d402b8c8602047f2802b016a01742349114816b117c889402b9f3e097c7d882551f1e098472f8f15016a00ac0d4919b00da01c476f8f4701be4d9205acf151f7e00cc130825504be020472f8f8f1f623e7c7f2805d08d2141c7a3922f1dbe4aacaea8fe28103098412a825f1cbe3e3c7d880810a0a2034024408184c2397c12a8f8f00a23e7c12f8fb11fba06bc4748fbf233601b40388edf1d5204447a381cf05360c844cc95991339017630c82111f7e3f74130825504be397c7c78fb11f3e115401791f70e761ce48b2877928e647ec7f180490d7605d47f086091e7e379c2638f15061e1b9a024c0811ff201247e5805d08ae39ac7f384491fb21cfc80286a91f5501767d581bd1f2a02047fc86a9200a192c17e90010cc20ab40408ff905aa3fc402e8fe708c63f6431780491f9602d4735802f1dce52643a842fd810225b216ac0811ff21aa480282d50102012405a805d0a4a52520dec0491f9602047fc860326aa02d473580491f9602047fc8fe700ba0bf47ec84631fe206f47c1821100a2203c40a877906a2498c6ba88f91dcd0bf605a8e6b01023fe4318833101023fe431880b500923f9c02e8437090e1aac800900d198611da151c2fd252902d602e80811ff201247e580b51f2a3f9c23d8ff126a601747f384671fb202047fc80b51f2a3eac329880e816b02047fc805d016a18bc7ec84671fcd02d67d5805d00923f2c0408ff9016a1aa4355900520023f9c806866108f63fc468990090c364ab205ac0491f9600d42ff405d816a3eac40a8351101e1de41518fd900923f2c02e8e6b005e02047fc87511dce4aac18d90050ca235847ca42a380923f2c02e8e6b01020dec7fc40b580923f2c0408ff90c0648d432b80b51fb108f692e826c816b02047fc8631016908663828cc480bb02047fc823d1fb218bc10c8f9500923f2c12982571f063ee402e9653232a23f202ecf5100ba02047fc862f00923f2c6ce9652847b02d410cc0491f9602047fc8fab04323b9c30192630ef2203c9aa42199fce043425740838be21a0a040c0811cd610e41518f94810310e47ca843b123210e47ca805100923f2c017808301021dfc1a887c70431020e0248fcb005e10e47ca844b08aa3f647f88fe70a0e47340418f50810310e47ca805100923f2c01780810f721efc8e78741043347dc0428ff103463d4428391f11fb102060408fd904323d44038918f1fcd08660408fd908723e540248fcb005e3f9c8e680839f5648bc773408184323e0c21c8f9500a201247e5802f1a7234ec4028dd924ea3d4414b831d08e21f243a091f7047a02140418ff11e3a066c081804502361ddc804860d250e131c0b082ff0616020477381051f55020603480812b5511c621c91f11f29086610c843980923f2c322825b04aa09647358f831f563ee40178439088a112c22a8fd91fe23f9c28391cd1ea23b9c0d193650e7646449949115201110e62388f1d04aa3e0c12d8e6b04b23ee47d582130a621cec8c884391fcd14c60248fcb005e1d446d485d6887301247e582551f063eac12d8e6b08723f640178d8f010e400414192a5120240144cd8ee6887301247e5825b1cd600bc12c8fb91f5609547c185310e7645948c88cc71b1e021c99484c720020a0c8048439201914c60248fcb04b639ac0178fab0ea220ba238c0491f96096c735802f04b23ee47d582551f0606a440b877506a24d94773823d0f6e3f6211ec44b197901260248e6b047a) (ReplayFast.packedGroup 6 0x1034207897d0a4e252c42f940d0e82224421f8fbc89af462c46542e98c2a184c47b4143830a263c00193e5110e14b44a583c90a4a1034207940d241e050c46a896f09ae3ef421f82e9082e3b7406d885e89af104c27788f712c219b42bd8942892f050ca06445d910e14a44be4185830a16742be8413082211740f9917724920e0c1d086c7287e1bfc41b87dd03ae205a22ec185000614944be845d030650fca20838107960fac24b806d2449125e2ce8413081e104428f86eb0e2a212468d8dea88bb149422e91210ab2156c46a859d0afa104c20881d707be1e9442487651b01117624b859d0afa104c20887dd08b913560a4813d082e061c04581c8892f075c46a445d906e375448d4381870251040a3813b1155061600188870a5225f437e84991b6a061446a85ab288e224c495871f127e0dcc1ad8fba830b16742be8155882610440eb87dd1145050e0a1815501ce02bc16a8027087e1eda073c5ab097616540ec8203220e0b541c992b2800722c444784d70afa000c22e80e7116e21a2073c45d0afa1674a23887701ce21ec95180d50b5e1fec3ea81851101039e1ec859d0826103c20880e71a16226c6928d1b064a141c675445d8afa1bf42ce84990826104422e88d51b12230a22ec57d116d0e060c1943f28820e341c180ed07f6520c20b437f8b560de645588c10405000e2be859d081a104c2078411116e000c07385b306f21ff487f86ff1a2a349468d845d0702464c6829333118e335417888bc8007125c49f857d082610342ce85b30ffa1f8c26a88070f6a1044073837f1a16131c00185d9113624c44148d152682341224bc59d0baa125c49745d58afa104c208859d01ce0de42d987fd21fe1bfc40387b506fe342c2ed85d90baa227c498928d0da5135e44788b109ae263c46287e111a9216e8d693d68fc325842bd88b689af263c3f0888f1162216c49f83d30252167424c840d0826103c20884d70af616bc3fd87fd0fba1f3424a866d11ee33246df8db31b7213a4231854889af21fc26b85b712ae201c0ab87b5119e244242dd40d11611f86458885b114a24fc447859d025222c40a58d8912fa23540eb87e0914b223c1f7859d116212642098411114a503445789810af2230e073871f1a7922bea0684990a722332452c59d025205240a584d7122a22bc452889b11a20d5ca23892489af1034209857909ad055e25d859511861b74abb8157225213e2466c71f1fe5232e97c88f6918f16ac206840f25460f94057820508be010c7e085071f7923162d592a307ca50342eb82049187165c25d86dd02ae14dc27a48c181760b5245bc4130822075c2cf80e68943103c208859b094122d68dc82bd2245128e261818d02824b7a0c2c40f0822166c251417b82f6061420b48af8932229c4bc858112b9205e2068411116e205c46348ab81da03a401347e1881a104c20885790fc1229e2bc897c8317229c1f482010316105a453c0ed28792296209841103ae039a44dc413082216cc44d87fb06f21f7244fc3a306ba226e2098411042e0dfc0734497881a10442bd849691270eec1f2847e91230f242cb8cca892f125c2d8c7cd23a1135e2d884d6911f12644c3401b892e006c26b48838b1e1c642e6487da1fe1d24a938883223508ee2d3823a90e706ec2ba486b88621c2a433c51b0c9a0c6a268c3c5017e0fec06384d090c310bc216800b262d21762f0849090b750344c747e18fc2135a42bc0670151129609484a490670e9c1ae92311c0d05ce167817290270b141d48812905f14ec05a85d1104f163c38e48138d22102a24cc96f09320f4c409481f88525142409d3b90fb2204a40bd1b90cf24f12409c5a1081e104434684a08ff316a42c885ce894b1b7488244998ff212944098da10cda37cc46388cd0b42103420784110d1a205c24c48138ff2103c208892f126a230c2d0868d09421f5c399884d1026162444d87b107964ee2409c7cd081a104424b44a5881a103c20884a5128a24bc40f8934894b104c207841110261294463896708ee1684346889f094207542c587de894b10342078411104e36ac25280d50b12125c3e587d50b42128a413c40d081e104446d881f8b0e19c434685a1092a205e90c84a0894b1a342524813881a10444b98953119a19c423b8dcf11491296206840f082211dc6d588b501aa161c33884a524321252407c1290dba586a406c68d27111fe64b785a5081e10449eb868d272d1db620784110945155e0eb84130822155c3b681f88fd70ea4a3247c98b22172a3e3c2cf0b0e19c46b242c3858605ca3e1c0a303911f063388e008f6f16ac9d6478386563422104c2ff0411054e16b836102a61e0c01347a386c24f323bfcf291d251dde02080268d3b0f9c11f82b30d3a0e541aa94be8a9b195c2a695408ee7104420987a48ee31dc41ac835b18151dc65378357150d1d462c787108e8304ec20b473f984e32343668c90832316a40c882048e770e94b1641c5806a071239cd0e50b691ab61be828528de07a2343c1d910c215d232bc3dd0ca71a5c8d8464b9aae14a442d46318af617ca312c3a52c251826165933a8c0737ec6074601804e02fc0ad45ffab121a3435645fb8bf617fc5168133151517fe096813115f117ee56c8a6b025e30322fcc29b00ae08d22f7c2f10bdd17d635a86ee8bdf47b411140118022)) (q (ReplayFast.packedGroup 6 0x2b6414684b10d3e3e7c2cacfe10d4e3f8a22fc1d911b60ee414185ad12b612d47cf8a5d098e1654063920f07f6180405f845f0e36233436186a3051a0a2c3888f7d242256b47df864123ce3f7a466c0fd1d5221944664a5dabce29724bcc97905292bde06c8af694d70e7c53586c30a391d6e3ad819894c73b0c74c8a6320f51eee4ad8fbf1e2a1eec72f4c0d834638b2035c06b00c209b25f5c3e50b56076c102845f016e140a5efd2431c5a39640d68e60978f4a8c46d4b898bbe4bd25bfc56f14d5079e3b290f90e9243fc3fd81e695f33f7c7df8f8f1f3e33c476f4af781b62fca56cc1dd22bd29761638a5c951745ac90b851e94f33aa46fb951494c706ac7964a5d94c6149c52e48e9897623a2535c56d115a0e7a4f8c57d0af62faa4efca3b14c24bc452f40dd81ba03645af49bb88b2114c74e488b8b26222a4d5c9b9135e46ec4d5460585c20a0c1138f85043e021c3028fcd08e63fea4d8c9e70d2e285a4d2c723133b16b4964499b89761464038925a9323190c28f41858a923f720b2c18502c9235646a8b68931f15f42bf8af6931b1c7c80549878b3a585a433c1830b56219c92549858c3219720dec277037926062bf897f8af62c024bed5c118e925e6020920692ef0dcc0cb8fba92e73f3c7ef844908a23efc01e8e5e92e300f48e9496fa18a1a94865496d8b5a54da4b4c96912da1124699496d9fa6115c72e49699f7a3f0c2288e5a92cf0774a7449638dce1af428c496186e6065ca79495f874e1752405c80b1376269409689f092bb0dcc0cb8fb292b716b425a8fdc92af0f141fd49558b3e57624a9c63b0c221e0a316cfdd1f7e3c543168fde92a3430c8608f352116134c30686b50bdd253631182689297065c1b98fb0929319ec3b8d33911ed199e33380b70921065e0cb87711865251e1359341090d065e3b88946831f065c0c78026928f29e41ae8c02928b302c63486cd18c124fe1e987fb293a201a49ac935223d24f62ad93189277286c51086cd13e524ae494892a926b4efc924492f8bbe190421a8486925324a450d492b944227cc6a98a1a86a70b5c1a949298a52269a492c3d3119d247e34b8bdc923750a478d9335210524661e983dd178d244e05f891284130fac10449158a4e16da489c0c705a9244600e84c326d1242e0b6890786de089c047941e8c8f0e8c32348cb830e232a0b6c0bf02d9241664185291531240616e86a291fb15e42bd8c7a91f331d420e8c8e91eb02fc01348ef9b0e317a474c3c50ab6130c1fd80c702c1239e033893a91cb12c475448e1892217c42f486f491bb16ac1f59107040a063417f48db8b5a228a46bc53f298913260c393b6892b1234264849491ab2d8c468c6cd16652336033851e919705f401348c793ce27246808a16918723946ea48c1a9fa3d82298c53f0a6122f64a0839e8a63009c2989414916f10fc28d47138fb22a6a1acc3590e2522c63ec8a80915f01b401348a7878a4f522d8c5b1289520ce2cf87371dd91e5e1de940288330d948a0431788324ecc18b472d996215d2376d39901621b3e1cf808386024d5c47b85e30105177600b800b02c10c9e0ce8f2c85eb508466788f685e7036c48f421d87d61ec210dc589106504d61d183d307ee1eb48798d5b21f255e43d78797026a1b3c10e82f482db031c0134135a1e6129c31986ed02da086c2ee81350e59086e1d590f3094e18cc87c86ed2aea0c9c0b682f30436087400448a586b6359a451c4b11141227e33e867b0421226e1f393ea91270eb40f4488f9bee480a446c71d1a81221e1da858b0ce251c493e400980121f5a440c73f0d123ea2404c14903951fbe1ad85a114ed13460938026841b1644268400380060832396c0030e591f5e00187ee8f17000c40445dd80061772004c00300111c9e001872686ef03743488376866b0f8c1dc8277066a45021bac68d0b4212349d4880d0fae0dd4a9443778ce20b1c20586af06ee0dd43c5487f88de13c243dc1a51ea51f2e338858727c21f2c3e890f3107e523c9dc48779f9a21a62e38fc090c7162c703485f8592189240bc3d31abd1f66a9587d927250bf61d982fc8fc30ebc8cf47b786b64c323b9c3bb07c656123b6c5d728191c5634b939487c30f841b2934e8dff168c24691bb01c61a5c9ce45db87a60b14873917e8bb30f4c1d29393057a439a250c57d0941175616283cf236d155e34b95f689df1a34afb44a1a2de46e224cc0fd1dd111761ef81d721f243cc193875288270b5c1b094be8823162c3ab942a881f1c649d744058e321012206d2fd1af90bde2c483df11a655ec84b42c381aa5102001c88f0b3a000c2bf84130822514c75e41858cc6459a0aac3cf0585000e24c8003130d050e89882f6800722c4001814308ba050c4538003030a050c25084ef0aae135c206840f281a515c09d8155288202bc013806d1f7905562ce81548aaf000c0c28143094213bc1e485970a4a1034207940f0baa155c46a89550982074c7de45578b3a075c1ef85570ee6059c42494f50a3d1756a06813b28ae167421f8027015e51040aac15511a913be4c085790a5222344b9859d08261044aa089070baa1e940eb84ee8bab1f5c3b680d501b6510446d44efa4be236a250c59d0286061400184ef1302218c2bc8529111a0e0446d81d70ee61f5c4b9868d094113be0a1800308ba) (q (ReplayFast.packedGroup 6 0x195c3618b788feb15ec32b86c30d5e155c2ce85b5100e1ed45d887d7879e212a0a0c5ad0281195e35787f517d22c042bf87d70afe195a444c7710b69215e1d282bd2c25212e15e87668feb15ec35787f50fae2fc241ac5b510631ff43a490968faf16743eb47f58d5e15ec27745578af6155a3ebc95f16111f16073894a89d31a4427447938f261f5a3cfc7fd0e9257c23b8c8890ff51b0e06288da8d5f31641908bdc8d0f04bc60344e98cea13a21bfd4470b560de41bf8379288e16ac34380d5040606340c984168d0f1a1c38a8a7506ae29b2343c6870e2a0314529437f953629ec538835707460b4c38a939301aa212c42882030f3e1ed40b393a11071039e08580e6828305041bf4687875222d2073c0c101cd0de62d584a301820de231ec2d5040513fe1d881d505a62592274c2c10d5d0dfe2d586f727ce165ca2b8cb10d0e0dfa0a0c5ab03b21c7c90f859707925034a2b837f0282483c343891108bf32c43b84419858e0b345b7435f8b361282140c48f05010b7e01b885680572e7c0f4400f91b600ac9d788db00564e4446d802b2622236c015841909fe0d7c46d802b07c609dc1dc85ad09621c6c37b8d21073e0b7c00e800f241e032a1afc8db00560f8c13b845f06be283439c87fb0eba27221afc8db005613a4ab6835f09fd13a622f88db005618f450684e88c7b117c49488db12562314a23962f0b3a16cc3fd87fd21e61d2450b955713d627dc9bc89b289ff076c27f802a89d334744e4422b84562722273c6430a3108ae11589e6896b00f421a43218af6358a07bc68f106900ae46d83b90056260c07b41b18d8622f207bc45f178e1a7c2d681b08057236c1dc81770e0e03f4383845f0b5a00ac07b92ff036312c446340f781ee1c1c22f85ad096206c2185d19322520a5214fc2e90cb906c676f8f9f1f623e3c14d89dd06420c2a015c45f0b5a12c4015916b1dbe3e7c34f802513ca3f8a015c1b1088a117c2d684b101ee1c1c132826d1cbe3b7c7cf8fb11f1e00ac7e7829b0c7a465c18541b188be16b42588707036245ac14f8e5f1f9e113c228844b12b63f7c7df86450fe90a7e50289e1140e1bfc4e341b188be16b425880f70e0e099413691931cbe3b7c0158fbf1062112c7e740f78e0e03dc0d88061244506c607b825711b60dc4383845f0b5a12c476f8f9f1f1e265414d89c113ba05ac18540f78e0e03f407b88db06d60dc41fe870708be0ee42d684b509ce16742588edf1cbe348c7cf8f47132a06940ce8fdd1e2a14dc0b08ad904f606c414f829b1fc647cc7c741b193b627040d889dc89cf1c1c22f85ad02ce12c476f8f9f06160a7c25fc69f1fc50c2e4f189c10616277225ac0f711b60dc4383845f050616b425f84b512b63b7c72f85490f8a3d1c4188995033a3c5427484e71fca3efc306845708963f7c7e7825904be14147c78f7d00921e0e31d87828f8b3b7c2838fcf106211442258fdf253e3efa07bc03711b60dc43839255045203dc22f82830b5a1f1422284b11efa3b7c7a38e5f009a26548f1819d1f7e011c78a47c591b60dc438380f706d6117c2d684bf096a16dc76f87fb0ffa031c87c8749132a26aca2c89ed13b627bc37f89c28e0f236c1f287c489331bdc14a80b30e0e15d222fc8db08be4ebc24c4983a5e603f2193c3271ed50a6614c898289331a7c22f90071f5a236c1dc840707ca102424c81051cda098c675c6a91ff533962968be081bb03745f880db165133862cd93a899ab14a463d47bb86e209b222fc8db08be4e4446d845f0832236c22f85ad0f76450466683e304ee1c6c25886f70d463354ad891db05be0beca06920685bf0f8c13b82df229656023ddc45f199a13fe46d92a301e623742d583e3040a450413b85ad0e3612c437b86a328ae25e466d867d0976143445684ff26060bec01b84830f75337607f8a9892f309dc1dc897899b71c1c33d936880d301a48bd4cd5a9223aa2666c0590cda53023ddc5ad096a15243dd4cc7829e0742661c68d14c132f66b18a649973178c8a64ca9a41e05b222fc8db0772117c20083e50b5a12c407e869f195132b61928bca99533e7c76f8fe3053e32663468bf095f33e7c7ef86a91fc518b6316804880c712ec57c80630151323e8e991130e212be601e803909e5018e0318067275929e6113831688eb497423a4985887e01d2472d25d26da0d3a466c4830912010c32d843488eb36bc235c26d130a099222fc45f08d614dc2d684b308be11ac29b88db06e20a0c23a80fd1f3e3aa4131825704ba00dc7ef80a90d56019c7f0912911c911d646d83fd0f8911ae466845f11b60ff453c83710b5a15241418ea904ae0974235847511cb3e7c76f8f8f1efa3f3cb2e8fbe88bf16b4258845e8c0349546fb875a88bf1804263845f11b60ff41b5836506e223943e280fd1d52095c131825d013e236c1dc82832b6e48147ee8d231fbe3df400e827923ce545c1cf8fbf0d86518c28f48e591b60ff44728a798f8a03f252ec4551bdd239622f88db06e229e2300c601119b16b4258460191b60ff43e280fd11b60dc422f860107723aa412b809f04c6097490692f915f23f723e2c5ab261118067ee8a5d1f3d127ea8c8f871f4e3e7476d849f0f89117e46d83fd06d60d941b885ad08be35ac462940d017e1804157809301fa2392300d40d11b61bdc1dc85ad2ae2) (ReplayFast.packedGroup 6 0x19d4a2547ff80120084062857b0ffe202442b8db51069215e2bd82f5103e20d641a8d8d120920d62bd96371b1a311240fc3e304e2090404680ef056a0ac4b28827f0d3120262d680090ee600823ffc3e100411f166c68c1c8d6f36345d842718776483c20b41198ff61ff487c8749237a378c5c940218232002401082711565195e06a90bf155d09c6138857b167a484ca6b42718b3a09c4325c40d163d09c61f1827704e22da2010c0210b3e00242bd820f0ff643e48de959d1b1a2b92010c021001112e689385610cda19f402c9325042a03bc7024271802203bc2f386a305ba0852010c59f07c615ec10787fb0ffa43e4879875d0e9246f4abc8d5b04ee381c6f181670dd609c40108d8d171909c62bd8d8d1701083e2cf8d7c8233002437e83e30f8a167432b81190942192c56141198b3a15ec2468d7d09421fec3fe8ac3163e43e4879874921fe514c0ea83b52abe0f7c3ae95791ab607ac88d86b7023212e413881a1041d1f1687283e31afa09dc3fd87fd2b161d7455942fd8d220b0417e47aba7ae2982153c2c104e60f6c2468691054d1d562bd87d30f564fb2334c0c51601194eaa88de28a5b025c134452987ba572a04cc57f1601002604c800917d214a42bf857d18f24e4c45d884f0fa616dc2968a9714822314517452d8afa15fc2968b57190223f424b8b008a530f743298c7889ff2a445a98c77187614a42bc963682b32ff48dc8b788133002427f809902b20c841dd8b290b5a1c6c97944ff8132056419084ff001202642d6871b0d3e56cc7d690070d0a1a9c80144ff96562a9c1da84fe82b307d40ac42e7965e2abca2c8a42841f16dc3fe87490ff60ed4a9391610ea6044c35a82e7041d17ce334849085ab3e7c7f1829d1f1d06ce33886751641061658e8de3155d026604c857b030a358c6728cbc830b02642d684ab0dee00240c285930976056434f81db07ca16ac2ba92a3040a3f745f58fe3016e141c454849112e617849c641858b5a061204cc09902b20024007857b118a16742da87fd06421d240d98ad528722de204cc09902b106ce5678de316e505662bd90e50b6a1fec87987c50642129c59440998132002408183bd0dee15ec2d681db07ca16ac9518205288e03540748167031a35ec16a83550be606cc29285291012164c25d8429103e15d4278815909224d14334c669073d06ce014869f0b6e1fec3ff87d50eaa06cc4258834903f164c40f484b8d1a1a3c5f84835888a3fbc670846308f23f5c7fb862f23b917ce2bd88350ff617ca41ac7d51532166c85f40998d3e15ec04c8fe30f8b358c3e288239b1a2fc2404cd6317ed1f762cd8d7c8f8b1a34592409980121a7c081844507ca16ac7f192a3040a03a416a80290132397c3e28fdd0fba164c214803f28a11f7634689048f8b142428380491f9e18cca4f47a5833e3842296c52d18d51e4e0238c8e8e2b0f7438a44978a6e125a02dc57f1131000e02d800288330b3c20c4771878a32a217ac04105e91cae1b688088da70dbc45346c38b3659220c8c3e903211ae61d292d08d5f0f9c50946958c1a2212349c103199919de1b586888c4b0f446ee40038c76000a20fc3b52c890be6a2e82f886bf0d6c61f41158afa0ea410b40e187520e9c58140d38afe0e9c10b4009883e0d7c004811501a603845f4859f0d862ff42508b7882d319c4a9040e196462cac2ce84a10d862c4a069c9f101a62ca42cf83d10c49034e0708a3a8013107c004857b17d10026349835f01a60f442cf841f0b6a201c3da88cf178a107c5f4867702ae034c349835f083e2fc41e8859f0b6a1fec87c81f902d2576c02a87fd0f9a261cafb863303ae12343d286b911fe00245fb4693883e299233bc41f0cee15fc2bd8acc8cef107c1af80d307a203842cf86258b6a1fec3fe880721f21d243da81f90c4a2b52070c59f14be289c2bd883481a7107c08a8b2880130384349800901a518961d390df033e519220fc1151ac615ec20f8421917631e220fc57b16ad0026210841f001113fe8cf859b1649132e2cd8b5e84f309e413d849086ff29fc8de8c2a86bf2f7462c81150af616742da87fb21f22d1c8dd8c5e82830d6c47d412b84e613fa08ac1410d5e04545f48c790b3604ac3b885b50afa17645d5412b8b36236c44480c509c104560a086af022a0dfc095835f09962dcc5f9859d0941132e2bd859b0b6a201c3da8bfd075212844988b6d07a6261c46783f507d2065437594ab16d504ae2bd85570c4a04ac26585f282570f3c1bc812b288e1f12312c85717650d7e5258a6106be299a265c7fd100e43fc3da91b92346274a1bfc6af02821b0c08a412ba88e0de42bd837f0aae04ac2ce85b5100e1ed4467893117fd04ae60f8c85188e0d741d185292c9d0456425811517e215ec2cd85b5100e1ed40958ad70c4a0ea41e98987119e0fd41f481950dd652ac563412b8af6166c2da87fd21fe1d243fd848d03aa437ca998e0702562ff4a9094f90fba19dc35b872b10461b4a08ac57b144e21b45308a6703aa166c24695f7130e16d434986950ff61ff43ee874921fe1ae486f952129f2045433b84cb0f25212e2ab8b090af6322c2ce87f5a12a16d232bcbb119163874584462595ae24c456441418d5e195c36181410c4a2fa463c85d90a9a2742312c6af0cae05043fa857b1096189416489e69097)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2451b8aa1074e4ddc53385db0b422a6a27fc4a30b0e19c48928a3314564ddc1e98d65058a289a251c4a3152913868928a2a8947128c51191251491128e2518a29224a29ea251c4a315120bdc51b44a382d22a0451593d7228a1f020b4c587075252840b4447f8b0e05a222ec60f0bdd106601f9620872b0e94165964a86ff10644e5437d86c23d921afc2cd17390c5633a82e78ce22ef2104c27d0c55080607888d883cb0e541c38314832b2b640b041939eae27e20c5c0f1031503d607883b9228248548ec914b229232dc128926e81c32ca434b8b5e813330845484005800a082202dc4110752528422e86ad1c01002634694b8800b016c0c983c9000a026407a835f01c216ac00483eb032a003c5088c3f175235442ce87b30fa6214c23f8c7a81eb03840ca809900b6001400481932a86035400780f514222ea460b82c906ba1cd20c9c195001e02640028a1119022ea42be885e81c306540078099000a03840c94195801217b404c805b000a0384062819397520e945ab8c3f0b3e0f443db40e1813200140048b570b321eb44928413182d02660ca800518b1016e0028b01000a026400780e100b6064ca23857f06be28446798ba88327003c58d943916a503860ca8099001e00145ca8aed2872314a02dc3a70afe167c1e8805b0b66085c3d2942e81330024002819501c207941f580f10402064c0c695430b56076c10a809883cb038400483eb01e208040c9818d2a8600140ca8c59160208541af88fb0f5e2ea464090ff1b4903860ca85ad000a1c8c5ab80e105ce25843fb8aff19aa0df4b1b880718562b8c3da81e511f50b9e07081950b5a1c8c004800521a20dfc3d687fb06fa15fc57f8aed0fee0b9a1bfc00907be16741bf40e187be06542ce8009000a13841be87fb01c20dfe87c90f303f607e46ad864b0e2d0df62cf837d0b65038640387b50ff643e40ca80050b3e0dfc070835f28c9026604c86f70b3a128c2d9852519aa2c0462c84bb0b260d7c1e9890d0eb215d44078c168947201c3da87fd0e9257c4580835f11f50df6580805b18b106560ca8209800a2a520cac00906fa17b42d68209118a0652104c009000a0df42f6800f18f2166c104437d800a2d5c1be8005142203fc63c437d800a2d5c2d6800907c600141be91690e3603141f0881f19aa216c27f437d96ae2c0463c857f1b1908265d4943716010016251870f000a15ec10484ef06f918c6540936b1511128e387800f000a295a1bec85f1345092e33a82cb06f9054e16595d0800b15ec10495f70d16092c0a9870f001e002400283eb2439054e32b82090af6217c32b82090af60024002870f001e092c329857b0c62201c3da885f124a550c0798b870946054a32bc2090e1e003c2bd88350b3a16d440387b513ae0e9470c837b86b627e21a9c3a507462732125c2090e1e003c41a86568413082412586310ffa1f3400288c50b5a1c8c9f3866d2896317a125c70f0e85082638787fe832b1c6c96440f58792550c07a80f3032a16ac1f581db09460b5c125837b06a608248f080410de60aec18c4835a88e0012387c0050b56480400446578af6195c1d2857b0b3a16d43fe88070e921ed46f18e1906b62ba232bc59d0b6a201c3da8ac302822e4a329c59d0b6a201c5de870f17250df61d295d106fa194a002c0050cae291a40cd3d71501202651294b51455195e00286568f47259cab846578af6363454c420fab3a28a2002c005041e215a002c6570ffa1f342bd80050cea4f845af4005800a003c58f8657800a16b44d280050f461fec00780090cae1ffe2d6871b13391e8e0028743801e033a32bd0f3094e1a2c1f1921c8c97059c06a868b0dd644ea315c3e723d507161658b1680430d6c59e4005800a071442b40058042201c3da81c5000a031458f83d32c69008601081c5168d16c607580ef004d07162cf8d7d000a07142cf87fb21f246f440387b50b6252d40628b928b6300840e2859f0ff643e48de8c32849b107440c424b8dee07641e483e705ae0e7c13e91e1049a092c15d837b0f450466a5a8ab880b70e9c08c805b28ca1d5c0d38d4c899713bc5724185a30a1d5a08cd0df074e016c0d69464800b008400284cb02321ffc0c287490f5e16c45558aa5155218161e696348b632d1c0a08b3c830b35f42cd81848233167c08c8d7c899700140e288570ffa1d240c2859b0c962aca173c3d1119e52d455b41c5801216c410740058042002417388090b5a15ec391896110da1d243e688350db61fdcaee93031fe63f342a487390ff61f542658445077e0b8413b8103052e089c30282951f0a1dbc33681c50e86512c31580050cae3ba2436c7fd10af132c6be48358af643fc5b4958b02d22aaa404c5ad0af61c8c107880903ca3eea404c7fb21f243cc7d688bf094e096467542e7801200842d694e70e46434469f87a71e76236434580d50b3a35f43fd87fd0faa1d2467082e68fff1ff43a48b1f1bc62aca0f2c7fb0ffa43e4aba87492af2067c0f28ae88233167c3fd811921f22bd46a18ae88b631fec2ccd0f321f208fc45f402180120f8c010934f018a1ffc404881f2bba1664afe866d0af62d7c2cd85b08b331ffc0048021018a202440f95dd281a515c1f183bb03b2058408e91e10b31207e0ab82f5103d16662cb86f703b215ec48885990b5e1ff43e68b1f16be) (ReplayFast.packedGroup 6 0x4e22153c5a3054d12fe1588257022112661488268865b0e1c13e939882d3378c3ab83d30fca35b20a9c58702a5055633a81690f09027e2c486751bc64dbc9f04099953e026404f832d081e1c64ad9815515290cb654a84bf077a1c6424c832c897f1c649cd449988ee4e040aa8a5f14822a442aa8a5082ab291c53286ff1531027e04f8154830b40740b4c54b103505565438a570d722a6204fca95013e026426d815514b605a4062849882d3055452d818502d21266458899e82d3296c34784a9097d05560aa80c5134e29943ec8a9882ab12640b48a6502aa43a43ec859a82ab268c0aa8a308b370e9c4c94499830a12a434f8d1714c20b148b1409f813e126410689a719ba291a24cc0c5013f027c54a425585221d4204fc09909b61c4c32b8713030a16fc2e3809f08fa119413b8445078e1bdc32c8ccd04aa37941f580f30d461a5c66d86c5113d09562c782550cf61a6424c8259111e0ad224cc67b0b1e1bdc24c829104c9126679d8ccd04821924447871684ab0f1c388926f0d2e095412f82271bee1e641f38197033256b47a28faf1f1218e4024409f830a16fc3898277078e1bdc66684991bca1fcc1f580f30d460814090847105fe336c04f82290d8a09a4121889e89330614389849901aa2a1c51a89a70c961d1224cc3c70b361c1433d8ccd0bde171c2df82770b1e1bdc67f86010e2e116ca4982b5048618c4108862d0982126466d47178a36147c26088452ab9166e13b926f044e223c2cd4713830a12a4417469784ee49bc0208255240e0ac2251c3c70cfa18543884185830a1a7c34b84a31f4d1c3e7d08fa308a63e6a356d08b216a11547594697a6b62a1a0c2c18506ea171c32bc64b1f3d17be1e385ee8c972a1c16789a686eb163c257924c830b163c9bb83750b8e0f1c13b830b0dee02f40c28d211f7e192c2f484910a024d1c7e786450c7e112c15a81091cbd192e1e386530c964d1a329d1890636578a325c65d0bdf19f40ba4375a6ee0f1c13b830b0bde0dd4322863f0c863cec15a81091212192a324c1990b4e24421bac5ef26ee0f1c13b830b0b1e0dd40c2ca7d145a28fc3258589030a425a1bac37512d219243294375821e04241ba8d8a8bdf4ddc1e382770616163c2f7867d0cf6197434c8f3b0c96194e926810b021e0ad492e89688c5b089c79d815f12ba367c54e45ef8bde0f1c13b830b0b1e1c4414a9115017a51ec31182270dce057c99c86bb0922471c2df862c8bdf0f1c13b830b0ca6177c2f791510c8621ba2f7c5ef0e0a1c2a329c3c70b1e18c438891150b1e18c42f7c5ef249d192e53e8a2d147e0bdc53946318e0a12f444f45ef84ee55dc085859b99fe0dcc0cb8f991f6e1aac7da44ff84ee0f9c48044db89b61a7c251900689b7026426d858f0a7613fa2ccc4a91fd1136e26d84af1fd1136e2c783c722ce19ec38691291f9a16642cd84db0b763fa22cdca8f083a2a7226dcd3f0dee1fdc26d8977092203ac00845998b1e13fe2d385cc89d33a7c8428df889c328ac541813314d10dd6324925d0569083e98e8f5282d305a452d92c7133105a616282c7133d026654f8a9501322a8c2c381690d0a19c410780cf0b220eec23b939901620dd427083b3237220fc3c393e913be2662270c9971036292a1bac3e306ea46e441b875d148d0dd63e58a52841f19c4107847706ea295c1d991b9106e20fc879878727d21eac51d4375841e11dc1dd867123f2295c8dc883721f243cc5238fa5117e129c35482591fe9083e8928a25076646e441b90f3041e289c9c98a30841f0f8c9bb8a232abe083a196ca6514ae0cb451a4169952a0dd455186710b0e05a44d3881b14c9128e3478cc286eb2a8c25184e106ea08345234375944636ac06a8375146113868928aa2894709dc1f18aa30eba20dcae1931114dd05a654a80c5154605a425184e1144e288c1ee868f1b5628c406a939489c31f0441b90f30faa13849c98a9889c328ec6d58a6101aa168485f44a3954605a40629125144e1bfc5184169818a4ddc52394c71469054e15e83cf1bb502660a98099154205a454480c509c105a65448a9702d2292425184e194b21ae454d44a3935208343898a6682d326a407f8a9a8133054c0b48099150a29fc4cf85870ce2128c51e84e1041a206c52d44e18c62293a251c99f01fe2a0204cc09902d3054c0b48a8514fe031452791b9106e20fc879881d018a293c40c8a3d26ee296c2748a8082d3054c0b480c514a21ae4548416987a6161c33896311aca0b1425185ed07a6161cb1883a924fa20dc3388d65058a43ccac488430f6a0fd41aa84e1018a29340b48a3889c3128c27f834d018a28e2251c0c51495054e25184e1152e2a2451b83d3074e054c52c8599288e29222ccc5a50bb6434453344e18b3202642708a7e81330ea404c83a907a61f1c93e883721e656244d145998b3229fc51587c11c3a20dc527859b288e28f22cdd0f3230a1e4452d459987a61664517858b2c6229442cd94471481166e1d485a50bb6434452f459987520f4c2c3867124fa58c46b2883710860b1487987b52b1213fc6e88a231012434451344ff94c24ddc07888d914a9128e25184ff15262a5c53f83a90b32026604c89a08b330ea49bb8a5f0bb6168454844ff89fe166454489a9146e0f4c0b9459989c219c41e987c71ba2264a27fc4a309fe)) (q (ReplayFast.packedGroup 6 0x156002805527f231a4640816905ee313202acb0d000a01544428c610822016c62483630699015670e83b10b3e075c29282e1000a066c0f3841f110a20d462c83d1082243743b383f503f601541aa81170142127241ace9b0a4a20d4002945f06de1b2605381ce822f0ec488d8e010d920a1408b4835918e2c3400288db114e0f8c45a883491b7231c58687cf11a7361c58447cf800a231ca1c87cf161a50ac3ab8c5f07c622d41d8955f103d231e4118b1f117f2acc45ed43916bd22d611f8de89163363450b48a795861f3c5ce4899910a2e72447c57d0afe2b1241acb9307ae20d45d8488990462c7a442d3f9000921b6411886c90eb208c002886da7f22d1a429cb5716d22d1c58f882d139120d606d895488370b5c9ed841b0413077c104409d8a7e02740e6482387d650fc002481f972650e462248179b0e322a407c05125ee08d22abc67127c113a674f84e9210a21d47554327864e155a3fac19f18191f961d8857f03d51f6e1b095988cb3196432d821088433c24726432188420c840ac442182b210843ed40c1827a052405d80c1082e232c04581c68fb7080c5ab4787812a1e1a36dc5d7039d1b1663d852718d5079e1da81e681c7038c06c8a18822f045c3a9455990924e4a24ec837108243e487181f90d8a549a0acc159178905ee0a4817b101d0566002849d0afa080c594859f0fb6056406287f515a905665bc86db16f20ecc37e91210ab615645f4867902b220dc47885251b091f6e007859f16f212845f447b78a7e253a36dcad51c3a2fa224ec00504062ca45fe940f0939187e1b181890de60d3c328851e8bd71a9c478449d95aa15fc41143dd85962ad2171c57d0c3d080e10182e3000a2f14a968bdc85fb17acab342e38db6001417194d10fb62e1c1ee849d05fa1edc60c47db87ba2e0424e8c148f6f0ef489f4707a872301236dc2e30406302a347c3b3170d0c9e19381a903463c322abce511d32067c72043298fee05441df836f14f10b8e0028707065250fc1c6838305c51276160849c8aab1e3457742038aaa080c5e24555840630742ab8c16893b1674347867522a9080e101855506f2001419481830d2e02540a6852515aa071c1aa849c8daf176458242038aaa080c062859d000a3ff44c0884f0fa616bc29286968407001436b9121018202ec10146d78dae2ec42ab8ba88d2f0ca40a686968daf1f5c2ec8b090f5e1d242bf90968d2f0ca40c18095039115561f788da8a972ed42938ba089b715fc40b43db8a72331a0fec3db03f9134629c94ca897302540df84d087e33ac418bc9bb0d590c4e7f68e6503563c62188cf171e02069471642479d6657ac2268ea68437011c218420f801a52ea102c5550dee0814107821b04ee03c41f582b1224e090410a421b841e081426d819b0aaa086c18895b281933c9c0648f03034a38ca10dc2050e461fdc2aa820f018a136c0cd824728ea086c1ee8312848f076c1e382d707d20d84a518df50576091c4714313903e319210dcbdb15a62fd499888de841f08142aa83c70dee086c10782772ada0f8c25c420f841e136c625883516c90c4606283c7044e0dac18b80c306220b64189431186d653b41c790ee8437083c26d819b28ea15541028723041e031426d87f704360c441f883df18ca2c3c2a583a70f6d0c4e189815c87e30f7c0cd947518ca359c5874313aaee1b746fa821505b6023444f8249279d0c46618938f0fc9083e1028f5709b6066c3918853040a155469f87f70db60b5c1e382830dee089c1b08f8501ca3eec18986d719923f34043876f0ef2083c1c78ca5048e4b5c3208266841f0f1c14a889f018618a412391bf041e3e5a10dcb4515620c445b042058aaa081410d827703b61f6c07881bd1bc2452c00883f08437309c26d886d2b26086c10283e30aaa09dc0628b0f18960b4c63e8b650b12563cae642058aaa086c34b83e50b560814a8d818d042921b62aa821b078e05da34bcc7d0d2e2d9210dc21b09b6066c4b08555002203bc2f384ff0429219e13c85748db319f436c88f68437319426d855518fa309c5fc83cf058a031410d8b0e90b716244864857839e0c240e447e595ce234c61e44db8aaa0f1c3f2809928061f9404c8d890aaa0f1c97d8c4b18fa2fe45b28c8707b2136a194d441027a22aa101c3290ab615641028203071a03b4455841b024d214e0628554903f2c3c46f8c8c901f02840e3463d8b5618f23cbc52910911926050911c8aab2ee42aa880f118a19222aacbb90aaa207c3cb880e8aab2ee45b28555153e312c0b594b90d1a321a41ad4ff0ed6213c3c88bf88aab203cace85548c9331f43248b0e901f203c632481f96ca15565fc8555190d203e63e8bb90cea0b2c407481d814650b240dc86728811f963f28c7c903302f410a88cb0116073a3f2c7e518c9203e9ef8c86901b08a40b1480981aa166a389c7230e251f9640480c50fca2c3a404c7231f5a0b2c5dc47ff8b120f4c6b34657827a195a3f2cc872b1221243a494e28f571a3c16290648f4b0dbc2dc47878116009a0bfcde102f305e40bf82148f0b168c35fc0e30d7d1d0e2cb912127ca1c4e9f393511b2d1b160b3950a8d2f321c37f8bf88caf241c10a464b86d25662324c09f190d18e629c92d48c630ebca66462d8b1e1c642e745ef8b0e53322cdc48d1019136e347848d01c6) (ReplayFast.packedGroup 6 0xd3608a940d02524f94095809505920c8e5b1801b169d0b26a0687410116515c05d88cb02764f94448853f0a6210fc241848719a609644c2401b8af6107429382c90ffa16bc2a8854f00350b263e687e30aa504ae08a809502562d5c1e8834d064649243638c810afa551c1648a10869b0454190832380aa04ac2d68689182e31ec4c686cd19010c860a58539223e010c05d893511961f0a095c11527ca04aa17bc09516ad050e0a183cd2c550b8e07f8c5e83cf30746ea8c82822b02540f382f705c615fc08a80d507be255217bcaf503cf0bdc08a81e701aa15fcaed431f812a2d8a17bc1150232167c06a83d103f643e43d682f7063e2ad445d8abe863f1f5c56a42f781aa2b0c2cf83d103f61dac42790f90f5a01541d28adb0c8e2ba4253868b0d390b8e58c8b411bc61d243fe87dd1685053e59687dd165d045e2cf857f022d0456171814f0b3e045417b8b950f3e35f217bc59f081a3162171c11515e9053e0a7811583ce0454304857f0b3e20c46be90e1174504562cf805505c62af455b81151af90b8e2cf94b50f661f4c15fcd7d16010a169eb8b0883cf04640e6809503cd04561d183d10ff6201c87c87b521ba191c08a83f6839b025458f414f812a2d1a08ac1670229046604a8ab2822b04543258118812b053c04a85ad039a4f9466f8721259107360a780ce830341cc1439034829f0254099d44101da03a40a781830a721f0c25d881a812b497c04a813303022fdc3c68c82826702540998a1a812b04cc92f8203012a36242d6871f00aa1a2414281cd0af20afc6344095812a04cc161d60128810afe42f8bbc850b285c4f388c3144107e61f581db0dee50342cb832307924e6413e86ce839b1b34805413387020252095c0550b5a1c4a069c055170d025609581331b12034c04a81cd03f1034e0c18d89026604ac04a81f90afe015426d8b83175a43844c388070dd61ed432380d3171d07e65cc943918b5073626d818196ea15345d640958256025450d4133961604ae2bc812b026606049bc87490ffa36248708c5e830301546c4870716f904ce09585790266080c81b9378826704ac04a8133030215e44c386eb01a504ce2bc81cd02661d641ab881e839b0f4c2bc8055039a357c5c341cd80aa27ca095c12b24be02540e68d8903f107366c489b48257497c1e9820307460fbc2bc80950b3a04ac15f91b6825726b44dc85d9135d034e1b4941a812b511c142925f025636240ea8203012a2f640e68c5a812b080c04a8357058502562ce943f07960e340c194410afe1d6406981290a4a501404a81c885872e3c5e685d918810a1692f812b15822b446c486d715e104ae92f8203050a4de41d687570e9243cc3d787fd0586362409542c38af250fc1e5818328820fd41aa859d27b23524375852510aa073c04ac09511550a166c4925f2882035456a828515da1c545774285a4be2b0c58485d915a908b6a1a937883f32aec2aa8aca8257497ca23822d03aa0a140958b9703f22dba095c91926f61d5c8798879123e30b40958bd6850b314c6158b9517aa1e5c9c9422da4be080a0fcc2c30e29079638d9372839b15645cc8529185d045616283dc80b73ff4ac48ace80ab0b841908115000a01544118d27156607340f281151046016c5b441e583ca01543fb83ef10e107ae1ec859a83cb001408a886c839b045444441c5814251820b4c36f05ae08fcacb93db045a009c0759278822b001408a80a106de0154693859f02a214e44458169039a059c0e283d121ba43e43d69635111e1cda0e2c00527f20154693888b038a167c4c785b4838b167c3fd87fd21f243fc86e81f907ae30d456f912b1715045608a85ad0e360154002854512d904560028055022a337c43887f6822b167c08a800500aa1fec1b786dd02a207946aa838d0eb905ee2bf8ac2822b26042da409d879a2cfa02ac00500aa0a1404e81eb07de045441185ad0e4a0b8c0bd8fad163e18140e242e3800a1ecc3e984d50a4a16da142c823022a07ac1f7809d10a507ae08a887483d307440e385252bf105ee1b1817a822b04540f58525000a015441184d5082607a41d288fd07be167c14285f713f10a1649f873883d3045402a81eb0b3e07a4442964918d107ae292800500aa05243d2854a822b001402a8115013a221414294a703d50a162cf8c630b661ff487f8da518d107ae1d282cb247d07a6a078004822b02744428b9d022a15f42bc8bb6822b0f448d78bbd05c60ea42f5409d800a503c02ac823022a2c7c08a8ac3022a0a142a5805507861bdc002813d03d20b5c1b193db083608240c4809d004d07a62bf8115172607a40f590e117610a1608a8ac303d2167c2bf88310b6507ae1d3893e83d3226408ac11503d2045441188bc83d3208c55941e784962d5a08ac11503ce1ae458441e78c12045608a857f000a4fe46c68c5e82d30f9c45a4115800a4fe457a405580aa222402a8ac300aa2ed4586811502d2167c75e83b50e9243fca8081ea82d30ed42cf85b30ffa1d240f44115977a015641180550f9e2aca02ac055161a00140b48b1127f22bd42cf85b30ffa43fc1d987010ff643e40eb83d1247e50c408a90dd050a03540b387530fb60c7c574416980aa2c342cf81178b661ff43a4942a80ab208c02a8ab300aa208c5b480551046016e70e8b5680ab015458886c31611))) (q (q (ReplayFast.packedGroup 6 0x1fec3fe880721e61d243da815927ae46140bc957528ce317a0bcc57f212e30ca0acc0110afe00040bf8b4709de2d7a07ac59309ea1e4c2784055802215fc02a8d6302b101562ce857f0b6a1ff43a48892802303d40bc80010022031413b83e300aa167c3ae87fb057d05e600080c502f2072c56a41798cd2000207ac001002201540628b011566000400880c515aa2c2438a80d502f24b8202ac0c501ea2aca008c011018a000200dc6a720bd004657a801b00aa26042cf83a3002206f42ea8ad70fc22b320dec0110b3e0004aed85b501aa201c3da864711b22bac3f08ae28023167c1d1801109de176c56740118002167caed85b501aa201c00887b50c8e132a02ac97f039a06f42ce80551af907362778afc837b00040bf8ab28037006c58081bd02b2072e37f8b08837b2b6c32b80008037000400d8ab280ab167402a417b86c6106a0b2c02d101d05561f3941681a71594069414b8a4a0c5a08cc2cf0e89045e0ee84fe822b076c0de41078dee336a069c55d02c902561df8a7881070774488405b8c9a24ba018c03108b901563fd90f300b645fc565401b82fe080a000c0010036015466f817b0106015435b4083839a015602a80950b3e50da02ac00100aa025400d8cdf137a03fc5844055800216b40f280a100020dc400d8cdf00aa0ef42c9817723f2020c6c9853909760744a2784f0812b000400d8cdf0295020e050826f04ca1914989917c8037020c5da801b012a15e404189d71b0e2ec200dc01b01a602542cf81d70106041c2bc8bbd175237543388837107e1f4424a8bb0820f1cc45de401b80aa000404181070036149408b854a8037041c000940d02520eec04a859f0af2020c02a8ba9003616bc5d087fb022e43cc0e1917f23f22de2069c08301a5041e041809501a6167c2bc822d01062b0a04ac095163e020e0418115020e03fc6414115820e0c7a041c0831436041e04a80550af2041c0e58119022a05546ea8837108243cc3e981e90b3e16d20f4c00107760254a008b3d07b221e4a0180e082ab15e440b8b68822b30a4599859f0942305a083c11902aa0b340008579012a1ce44008747020e20cc08a41558232015404a800103d20eac1de9403165205545ab41e98af20b34599873910021d1c0838c1c839704642bc814b0b3e50dc469414b812a22fa08cc083012a27242bc88b081ef426479e84d321a902ee3cd808b8db60742041c0830a4a000404580f700aa02ec08bc371281a04ec20b82f50146073c0378264811700041b8808300aa000407b86c50cea022c3448685022e0eec8fc86c50cea16749308bf6822f149c63a8c110d9a3ffa045c00101ee015417a808a81ef00041b8811701ee020c29283df014215fc2cf81e9039e04a40b392810fc903de58580f70106000402a85270232052c1b8881d0f6e05f401f8162829725f457d41198106149c08b80f7000204640a58371103a4de43ab814fa1f23a6a0a5c0f7022e020c293811900020ef42cf81d706e20eac8fc881d15aa06243d482d315d104662bc8afb26f21d243fe90e118dd045e04a8b63022e046407b809516d21c0c5ab4117812a2d8c00083bd0232075407b8083012a149c5a783710b3a0eac8fc881d165206243d482d3167903de02a809516662bfc3e240838002020c05dc5ad03c9022ea06874101160dc4132826f04920a7a041c05500020ef405d8117281a04a4164814b0b3e075c47e83df010623f407b814f0036500c5fb414fa8062f82041c3ab0002503402a81d9077a1bdca0080f7187e020c2d78be905a61fec1f193f682970e0460b41178176167c57f81170b5e1fec87982848177025405d940d02520b241918b568177025402a8b3305ee167405d4115877a500c5f840bb8af62acc5b1943b26f500060008b9d0176045400080950af62d1c4778a02822b000408a85ad02964f9462c86850e4a19d4801414b8296045400080952bae2d1c05d82c90b3e1284634414b822a0c84000809518aa02ec0a7814b0b3e072a0a5c14b1691072e2d987fd21fe46e4634414f8176000408a940d02520b24630801b18a1052e8dc88410cf21d5205dcc590003085c0a580bb0b3e00042bd814f039616d41d1857b07a2167c3fd880721f21ed486e81fb28ca059c06a89d717260d54419959916f1053e2bd814b017600040a7421780022ea20e5c57b0b3e2274323414f80aa2734b238b80829702ec000814b17520154922859f233e2ef20a5c11501760f442cf800100aa0bd49f2940d0e82022c5d4857b02960e8c164854b042e0d541ab82451725052e00080d282570f3c3e340bb839a0006000812b0af60e52000c001025615ec04a885f1391001e0c4911c800304ac02a834d0002167c00384a10af60e942cf80bb02962274a32414b81420e941aa8357039e31342929431247e035415e864b17f902ee0b381890c4a0d5c62640078b3e12846144001869a0454081812b012a066c02a814f16d246e442088430fa61ed43ee8647029602ec34480a116b6234448a8f4f1cd2000439e80068297062459c40bb829614e425d81f3039607241c280bb011612e20a7cb35237221043e9814e869b0454095857b074a015417a93e5281a04a43a0834d05920e041d8859f0b6a201c3da864722b231221d8c01b076251943d987d30fba31ba1d8d15919450e06611801b1821) (ReplayFast.packedGroup 6 0x180a29bc001131514ce00094748a630004522452f80022dda294c001164d149e0008bfa89ff000463f44f7800231f2277c0010a5d13860008bce89b7000457344d580023002265c001186d12e60008c30895b00045a644a180022ac224fc00116a912760008b3a892b0004598445d80022d1221cc00118cd107e0008c5688370004627441780022e12206c00118110fe60008a3287ef000454f43f580022a321f9c00113a90fc60008b9087db00045dd43dd80022eba1eac001174d0f3e0008b9a8797000457943c3800232221d8c001160d0eae0008c42874300045f3439580022b4a1bec00117dd0d360008bda866f00045ae43278002306a179c001190d0b660008b6685870004636428f80022822130c001181d08a665c91508407577c88a41f38dba03d20f1c547039d063e24285c7090d05e62fd8f1482cb1c74971871a80d70f9c11f8165018e2364057818f06fa0f1406281f31e7623a4ad794470e3a078c035956324dd01ae0b280c711b202bc0c783c504ee076406280d50372480c036806b066e148c2d3817883c700040b283c52b5e0f9c11f80c711b202bc0c7837d018a07cc04c827703b2035479d828528ba0a541cf826104be0b74193816126e205e649c834c82cb000446c8f3b047e0a5c18e822907720efc149828f03f609a4132965106d202640bc80c303c61c748a594dd02ca057c37485371cda21ec7f94165a482402c8018f971cda3e14303816483c7452432e41798002236479d822907720efc147823f03f609a4132965102f20da404c83550742080c16181e30e921ebc1fc82cf1441080e06a8203137e0b3c39a420387421a2c4de8917160105e657a8203240e00fc02183692292197438e82d902f225143448f4085b3150427b914b0dc507ee05781092b6d078e0f181fa85870f4c3c042299e76236411f827707ce08a407785e7042a0b741cf914925965172114c0af1bee1e6490395b708e208a4965861304d101762c8912100b906f62d181bc851319d4342908c850b184c96542758df21bec108421780021e3a0fcc001161d023e048836f0da6052416c80c7017e05b4465808f038d07ce04886d305b2242a0f3c48d0fbe4ea20e9cbe326ee2d4a0aac63f02a9050e33a8fa4826b19cc342906281b7204c60e40d78142073a02ec05d03e60f3a055c3d107ee1eb43d790f921fe53240f38c8a80bb0244055805d03f25444a20405d879e503405581b5079216440ec85a70dee502c0489457236615d4260853d2c024e64058805d042e12bc233871680bb02441e785a7281a02ac0da81bf2c02515c37b83c927ca16440ec940b236615d426081d3072a4e6405880d70ea212bc0488dad0a7a1644a0581d908ce460428f8343056a0dfc02e40d781220f3ca0680ab036a580437b83c90b224e6405893e5288a4ce41d8853d0b22502c04881d9088a119c34c851f06860ad41bf849e815707641e785a70b221bdc0489457236615d426084b7281a14f49f283c901ae02ac32a82e90dce1d44336800701b60f2c09a835f07ba4f741f68c4506ae307209ac2850bfe285a06bc091058502ae1e78591079202440a18751273202ac2d3853d0cda50341e181b706aa076437b9457236615d425b93e506d20bcc1e583d507ba0d7c9ef8c4518f225ac6418c1d16be2ec42c083ab05a60a2439a827501ae04d21f6c6b12c5220821eec35f27ba317a1eac28513ae2844a098a16850b27f44e289ff050a27ea0a1c143079e16441d8c4af2815050e1e793e503b2169c2c886f70122515c8d9857509821b9c2fe853d0d8e50341e181b706aa0f24094819b088a0ec4b00927306d20bcc1e5814286a74ee442887b50e75050e0a18da706a60d7e167835e86a7000429987ed102a0124a458fa28287280c1a981430596275a0a1c3f30f5a43cc9dc89ef028627d21e1c3cf0b22502c1e184ae872b50340e081b505d2029c1ca43cfa5921c7c04887230e850f3600088808787515ca06813b0a6202cc29f93e50b2e1bdc0ec81cf238a0ec64488486872b0a7c8a8899082970fc40a5960b0d590bceb0880cd016229aa109c5a505e5072e0008c72812302441e294030122072c29e84c90425072e1ca8091018e525c264838d03950e5604880c7292e0e341ca81cb817e072a1d2c1870382019c1fd855b11290e56048853f1b12023c07e84ad07033aa4116405d9f323e1c7a18fa30e1e01747d4434d800228045078a1507a6166a048c8a3012207ce2c885a70a7a1c742e640919146084c1e28591018e07cca0585a70a7a332c4a486f7002a0764257849111ae10fc048805b090e0ba421c432d8002312a191c27706590b8e1718b46864300045dc42038e4a080a18fc00116c90c5e17a82f780021e3c50f42f58002309a168c6730ce22e92164c00112e90216222808481b70f242cb81d90dd9036600080db01b22fba15fc00117f10a162c08942848b1f64645422d8002287a115c00118c9085e9ab83ec840700041688a0083fb000462e401180023242007c0ff1839001637b87a2800300140008011001d07ee60c94e315b9038e57b80e2813b0f4404e41e987aa20da06ec0dd04550736322834e81c7038c4f441cb9196501c01341bd8d7e460c0fe417989c21a1c096813115e105661de817680ab060c0e44011800201549c8859d00020154008857f0b6a)) (q (ReplayFast.packedGroup 6 0xf8c9dd404188120dc42cc83e3080e0e1c204804102f2095c08682b082f30f8c20380bb28464ebc8b4937702f24954945819882f34ebc1f193fd00821a1404c81b3067e0c442d68179097106ce1f18407070e102412c810b056105e6355877e80830d2c1f1840728460cfc1c393ef08124ebc8b493fd09b601048c681790b1a173c2b1914f09f105e62ac8178808312fc07580d1008214b492e891b26e206ca26dc3e30812101c1c38109097d0d2e1f193af22d20d2c05284a9022203ac660434b80864dc4217433f87c645a49f7937102bd06ce2fd8f1e81770f8405d84db07c64ff41a586eb03660cfc58883af1ab6212487f927d16010cfe0d983e306961bac2708d5b10921f342979141067e540a297c4db07c64ff45de8c810cea16249f08c8a89c306cc1a586eb09c221246ad44e181761d2487f886322561f0404c9513175106ce1f084db26ee0d2c3758ab309c20f8c26d93fd26ee2da40d98e0089c34ddc41b90f322862d7a05dcf5701760f8456d40bb89b64ddc7ab8b3306961bac7ab84db07c64ff405d8f5709c209dc5c344e18696138419f83e3056203543758e4a89c3136c1f193fd26ee0d2c3758f57228213845c386eb0177356c89a8c288147151c05180ba89c32cd458a912b106e43cc8a18b2e89b70de473d44b98b8e3fea216c58f040910861d7868e845f1bf460e822f182e1a342f7434b86ca0f9c8fc8385047e0d2a1fcc04710d50fce31b92bc825b04b40988b0a808f1c2c023910487ab10b48ce8cb4879f25bc86743cb975232049388b00876317042814395a0ce41ac2258e9486f70dec5014353840a08b2100c72103eb154434f835281e30e5410280f102ff15440fa40f187aa0c8410080f107e637340bf80c50d1623641d483cb07620fe43f784da8797162c1e583ab0baa56221e5c3d3114a0262100c3d5072a0fcc1e780c50796080425c81fd2aae212487f87c1083d08061ca83d504020f3a1eac28308420e561028011072a0f9489b43958bda1bf438d81532b660f541d88ac3072a1684339926087ab56cc1da84e107ba14bc2d082a107a9138634f855105e644ac41b90f309c20b0483244e1aaae13822ecc7910bab562c4244247848e57ac22c844f214907d634f81f48b6f3fbc73381a51e9916d62ad930a8b67493c05a84328b5f163c25145ad9e9639940ce8f188b3f167c7c0860d1ef1167e308860f1f9110d630e84348b3b06bc7a44311862216740ce81ab1e91167673081a11c85166e31087508b0b0e6443345818aba4b6a2bfc93d281513460a884d08afb12ec0cc925522f2020c27985e1086115ee2468dce894b12ec261816088bf169c29e888285730ae41e782c50a5d0fce102801086f3081438d435988720b142934353a0ca0ae429787ab079d0ae616082cb0699015605080551b120d4c15c869e86a701541a98551057303c415c435380aa08140fac721200d079610281e483e707cc7428e8883e7421c22a844f2075074e8ea81d3209a116482741d3889e114483040558a7a01520a0c1410396039c628418d8ba2209c2e54055a88e4ddc2c294410306206c0748a8b0ab6130c01392090f0e0154022852d239a08a428f41418396001416293770d3e22a47d341338a1e23842ba40e79b5603b406a8df32c8600140c682150d0a039c1608fa50cea19cc64040e797621c545d44005a6ee00146d580d50afa039ca238bd081cf07ac5f44005a6ee2f741f9800501324ddc073853517ed039e9bb944707a605045e68bcb1792493c25d80e70b42166c2548ae90266035442d8bd3040e07cc5df4141a6ee0d6c1ac83d30282074c5f68ad106a603145ba41d3a6ee039c56a4141a6ee07d40a087ad0f5e43cc3a4955717da074c43e885b12f62fcc2528bc286b3493c96c8bed15a21a342d083a714ed00161f9937714ca00142bd9377288e0f4c1ac835b11be2b521accbcb08ee2b22002c57b288e131c1f99377018a0de4002835906b60d745df435987a60d645e5835316d90d6622f835917860d4c5b5445f97e60d4c5bd400586f216442d486f72ae2001422f808285131074144457da6ee2fc22bdd37717b90fce1f993770af6445c5e8457ba6ee2fc4299c3d91012510223bc5e52a650fce9bb8be882670fcc42490ff08fe21443da83a90bb604ca1f9c3d327720fca099d44726ee2f240a080990a7a04cc34b8be520aa2f021f9d377075231e41508bf087db0fb410283f28843081434287210a6e400a209c17d027e5012168c2d1176d10468808e0083bb19cc3388b708353105472181a91e0106b60ee8421035e06b471541dd9c923da40d58f0483672da43388b56831706cc58d867316b105de0c581dd0712076c2d8810902ee00fcaa58099057b335c64a819d19d9062e1b883e3071210020a9d507118a11dc38d40e587ee066c299835504560d7417a8217045a0394115835d05ea085c11682050022066c299832102a607e438f841121e6062c15f82bd1f59062e35782f30dd6360a0a9c18b063e0814008822b0826054a0c5c205002208ac0c5815389ee054c15f40e5840a004416b8df5077e089c06286c701ca37fc0fc4579840a1c9221ac047086915667ed8e6d08963f322aac6710741154e1a691bb03f90006000941c8aa30004adc42058002081204cc0010131153e000891c8a9b000439f454b8002) (q (ReplayFast.packedGroup 6 0x72c3a494e318d5072e42487650f5e129c6ad94bd2af223ec34580d5064a45c41f38c38828304340a08a0a821b0104628810d15f60e9c6108c6e821b31bc0208c51039604345a78c6b0fb22f8410e820d18ea20b45d04041839601041038c751be604345a74207840e2d3c0a98afb224a31aa103c041021b03fc63740418396282c0a08b4f00821c6463a820717c20f8c034810d01762e846388c39076619cc2c1955f2791081e0e580410e3231d45058141169e1e442ec884915f643fc0628ba1237231aa020ca0b02822d3c0e5804117c231bc37f8c6a83e30c4404c41e5882a1fd40d441e18aca17320d9c16b0755060e99b9622805701bc12c8257005605f40c18111015e009c6e1804302960dc40f081ca830700ac0be818304ae096419e806f0466059c1aa81b3004e07946e18043029612b42a584cb07be55e416993c08367095c0f880af036507c601581e58b4e0dc40c641e18b4e0632015c25704b200ac245820703c209d4215833d00de45f446e825704b200ac245820703c209d4215861d0716157c19e806f22f2066400e863483c3078412c825700561224289822f0f920cf403781f10332007492a81e50916081c8be924f0222466406882ab05520be40348372845f0cf40f881e1005602d42c8860083c30cf412c8257005612240f081e583b649546d141e1867a01bc0f081e503e249543ad41f184b200ac103833d00de07c48be41e583c2096412b802b09160cf4037820722fa07940f8cdc311b90796128833d00de0664b0883c50ee24be493741e184b2095c01584890a26081c19e806f22fa08140f2920122f60664088930105560aa41cf81f10776259c65881e083cb096412b802b0912144c103833d00de45f46e19201040a096419e806f22f6066400e80d104ee044498082ab073e0ee414981e18e420f3a015c25704b200ac92e824682f310c4b2a842e805749740e581e50b5600ac2da851880570cf4037820722fa079412785ab02f208cc0b383550dd608bc197879d0e9202640ed85cb0abe15dc2c7858d1c0e07841b586f5197217c44c4802a83c307842fd9527182508be19e8c3883cb05e419e806f0466059c1aa81e50dd61454126822f166e55e43b5884f1ab508be1aa832f0f3a1e843a4876b2af228fc2e5858f0b1a2d446ab8b4a82f30cf4037820704a208cc0b3835502f249548bc819903ca0074375824d04ba2ab4516822f15c1097697183732b5a0f02126c4ad07ea132c117c5a5269a46f20bcc33d00de081c8be85ab02f208bc900828e845f4b649bb89b682f30cf41198167045e093410b8178849b4b6457d422f82a62bea103c25704b20cf403795690ca2193c12381e50b5614642ad8207045e16d40a0822c845f156c2d5822f0b92249a117c10307ca16acaa283ff0b6a4c2415482f716fd081e2d585cb0586106c078828f0a960e8c61041e58332048c28c85a7039506ce088838082f3132c20d869b04c104be2c383a082570c84055c0ab2c6605e46c4812b07c604ba0bccd89063e0afc45d82f2825f0cb417a831f03f213dc1d6957d126504ae0f282f681b7155429340ab83ca031c66f83b90122503c0a4836d017e04f446580270e56071c46083a4801f16441fd951500c2081a002c005015627cc13e800f11a902ae002827d11aa30a405580c5084208ba055c54d184630a456d80ab04e229bc0af812f1e2902ae2548c1d182e3044338841d0af500166148c230b0615344a2800511aa02ac53781b31276305c338847f107e21043e890e30256036ca718ada81b7031406d412b895230741268c1081b72e1c60b8c23246e151c6089343051102ae4a2800511aa0f4461483a91846160c0cd81792c622e1c06280ab13e5001660b854d04ba05e44a28c29000a2e1c062820d13e604ac5e240058a9a2514614882d1276036c002417994de05e456d427d84ba29bc0a98adb18520ed461195310eae43cca238c032aae3072138cc1d04ba23546148c230b0609c456d83b5182e1a3433894cc84e3008c2a6425da4be2f146c48c17128a036c61441b398520ea4055c2cf015505e661189452a661d844218c290f82305a051c4a9014505de2d2833081b3036418f412586a6004205cc0b9073d04260b5832c80d30314086914106e24c440af83b900820f8c9fe80bb02124be40348613024a06ec25480a50a76122a092c3e301764ff402083b9262245041b880c5021a057c08480690bc619b402c809904ee0e7c45695c5024205e4336805900820c442de85c30e5904268a083710132030c062810d2622057c13b83b900824ddc05d83e3052a517412e825105660ac4333817701de16c41cf917b024a06ca034c09926ee19b433f80590df636dc33191e100d2042445681b3a3d20c420bcc1092921043608683e322da04348a080c504ee0ee42c683e327fa02ec0bc81bb0a6a12ec18584f309e20c24180914f1de105e62c684a90a821b942da85670ad20e7c0bc84f30602243a0bcc4270852200c15184f4821b493c086827d04fe0e6c1cc858d008216fc24884bb0ae9043602083e327fa4ddc05d8179249e12a42e385bf037606cc04c931104e20c4408682b104ae48f2138c58d220a15f417e95ad133506ce02085c706e234d20bcc3e327fa00fc0bc827101a20074075944d2622056c3cd84a92292452c37183f882f3) (ReplayFast.packedGroup 6 0x177c22142f782720cac27d42dd9cb23ecc0d28f4485b716449d540ed89fe03b416c42c38aa61172155c5372ad50aa60728fba851f0a3c7e98feb038e3f0a153cfbf042a3f72151cff31f9a08547fd42938cbe000a147c28f03e608547de428f9fa2074c7e0428da756156c49e936d25c90a2e2d385d12476119ca6a427b8b1a36520d4c5a70b6a100c0d441e18aba078213cd041209e071c8304261a07e07cc81d4251888a108a020c4550081092622b8040842b114c020407b80f60102107c451008107fe227804083e7113402041e5889601020e9c4490081071e2238040835b116402041a98a7a15fa08fc473023d069e2c3855681a715cc06940958b26025202bc05707e50686081805c833f101413840e781ce03c20c8c2612c3105be061881882bb01040f991ab03a5056e24a82d90a62351c250408b841e022c0ae41278a560102091c5a1066d047e04c8543235503d613b83b907c60e7a077c5f30ae901f603e804081db0a9c1e1401d8ba616ca009c013021e0072075c097011a009a074c1d117be026203ac0e9033e06a200ec075040a004c062842d078e1bdc2d3801d0b8e14f429a9167013219b433d8059010632c41d880ef03c9007610285a700ea004c254842d078e1bdc00e84bb01ea1614093830b08ea02f6020851922a213a200ec42d040a004c25483c707aa169c02086f7017a007400b808312ce17842f4892d0cba13a205ec0bd00ea031404c80ef17bd02f603a81d1007e206203ac205002612a4062842d078e1bdc03a87110e1a19b42df85c700b232c42ba80bd07aa03b4075811f0392061c10a411f807e0dbc0b140eb8952171c07680c5013203ac077c0c302b903ae075804081db047c0918100817b081400983c7085a01d4388867d09520fe203ac2050b4e03b409380ef0dba01d410280130952031421683c70dee161418584f3017a19b433d870500b24dd42ba8491001a00740ad40bd81da10b403a812701de081400984a9078e1bdc2c2830b09e61b7402080c5052a097c05e80c309d205bc2f484410106009a0b7d189002e266c0ad80072b59049e1028013085a0f1c37b867d0c46459c14a85bf0b0903be10285a7085a081407680750dee161407785750b9a0f1c3828295017a0c1c99c849081df0814009842d0dee161425483c707aa01041c885e700b219b414a856104be1b9c6e086bb02dd03b6102801309521bdc2b1856b0ade03b4275918a81db03b4009820500ea12a402a40ed81da004c10286bd0952497425d80ef0dcd04060e481f081df10b4251894c81db004c10280750952010436e934306120dbc04c80eb862214344844075885a0f1c00982050b8e459c33680590cf616ec37b8083021632c410a91c70762595c03a8249113d004e1028013085a4932009c205002610b437b85a70a7603ac57c808d0bce085404184c328b503ae10285a7002610b437b84a30cba02342f48083042903a60d688970342069471a40958daa12f2039c1a514ba3db2009c013249e0812009c013085a01cc0a584a3040a03a4321865d078e1bdc2d3843f0b9203ac10a80830be219ec0d38751012a4ce2075c013040a10b42d385c900e6052c25180e90c86197421f940b018a057c10a82050b4e10b437b8083023a17c413d81a729d903a6039801309060156484804080270444102842d0186502c009805501de03ac102806900e6009c08b80e906e6065c0e3853b0a0e0e5402040e980aa03bc075802701da10b437b808300aa09dc1e3867b19cd004e07680e900aa03bc2f380eb04ee0814062842d078e1bdc080815f0186326c01380132c1e15d424886630ea2049c14a4101840a10b4a0540ed8b4e0812074c53504090156102853500e60814062842d00aa083c04580bd194e0404036940b016a02640ae80411eaa3d1c0ce8e5e8117007400b810080ab081421683c70dee076c6f985a901d203b42e78215018606440458251071a07fc13c87110522041c08f8319038e0dcc2a38054838f071c04c8197082909e621683c70e0a0a543118127238e089c37341278ad61244093830f267109460ed82050d460484683408b871e09e4899407380e60944272808a80e701cc08842898cb209ba039c073011710b41e38cca80e701cc04595770dba19ec06191d31bea338c16d8658811701cc04580c3040a10b49048073018a0f1c05e80990b962f7c2b48cc902b61c4400b811d05220a3408086a305560992039c073078e030c21682050e2219f42d94251885a0f1c388866d00b21c3410285bd017a332c26c810680e710b41e3807309ca332a039c621040a10b41e380c31996332421884dd0dba1b54a05828b06e6069c123807304a20a2410a807103e10a2696e82dd06720a22039c26900e60ccc10a428b840a1c646864289834e091c13480710516014c35141a7878e097c32c867b29f5052e0a5848b0081067e0cf81a7034638ea13fcfe11fbe1aac7cf427da3a6166c2184271840a0bda130c42d0b1e0bda12ec37b134d091e24482470081093e35a8030849b25a40204233890a246c020422f89d20102104c41d008102de05b88ae840f1e6487841cb841256520a0cfad0d563fea086c3d3119e1eb4879835d0b4a356c31281670dd608ea020c04118a204345d086b918dd0436637804118a2043450580c515f605045a788bb17c2))))) (q (q (q (ReplayFast.packedGroup 6 0x63c49d8979025505760ae8ea71cfa4c1475b415d83ca0c44a399024813b18642578f7d0c2e184c30a85df02ba027417480ce813b12bc104809d03220a1c0dbce8703ca412a0c8c70b05a105761b7809daafe462200dc65b04c6184c30a85df02ba064404e81b700360c541bd401b8c26196c2ef83bf02ea48a4867801b06f906de0ae836b0c2a184c0c8871c813b06dc0ae836b0c2a184c0c882b309261c7430986190c2a06441b5867106c209641aa9149062a34ac1df80c502ea042c14c8847013a2b5a159c1b70cb606ec30982630566098c19842b38c2634bc30b85e10bbe0bbc76691890082005486b84912cad06de32d815d06d606ec30a86130322186439284ab219637f482f86710a6e0d646958ce882bb196c309826302ba06dc159820506960dba0dbc61902ba3df432d820904c6185c30986150b4e1c2c19e836f061e19c433a8381064e00fc1c38bb7018a057c0b1853d036e54f21c3c01319a21d421c0cc2500262e0a193c32705e2079471c433d82ba196c159c2630bbe0cf20aec65b04c6184c2f085df02ba0acc697838109564624995801509220e1c1c883318b8e0cc21c8c1bb0b4e34bcb2b93fa870f169c282850b07064a5c98943838b8a21ca1c0c6130cb6098ca2e80c50956184c69786170c2a17842ef870b23124cac65595d32cae16b40e480988567196c0ae82b30c2e185433883908567177c00982e9262646220aec65b0412096413186170c2618541c68675072a08140098da10ea20e043858b9907060e1c8a4815d058a0acc5ba4395871a19c432d86170c2a0e461c8870b11f10276634809d1acd0e4632d84aa871b098c30b86130cb60c2a1c0c2050b8e1c221bec26306f7194c1b7d0a703ca3ad21aece5f03ca3f3a1a5c67100210cfe80881e51ced0cf618d8110867308dc2e3828e866f069c9c193d68437086c27683338bbe217400a918886633fb473281ad008207fc7fa8fc512463f52197c5a31c021d8c8de43279e620bc48554319a0ce3a54124907086230794854430fa1563ae40f29090861739947e2830983ca3f52183ce6d1f9a0bf60f28fda85df3b3485881e521390b961728ebf1d46085476242e585ca42640d6909a85cb092402090d2859b340c64540b9817215d2153cf7d2c4e00d474e420b8416397a151d0b7214e141c7b741f39cc207cc72e41379cc604dc7304271854617141538fde83fb081421c87c1106e1f543c281fc836706cc1168321059a0c7c1ef94ef05e506ce788822d036614a407f837c83670f8c13b95810d1609c40488099045a0c7ca5c80ff21a206ca13cd181045104260788109063d098619682610eae24cc27b4261a1e6555c1794253a09241440f28e92846f3f3c7df81d31fbd065613b83e70f4e0652114c3e304ee5602101c27904c2074c10a904c831f0e0c94e413f9d4a08547634137842a396a089ce5d038e396a023c0ad03de04dc1728371027e011c2d38229031e126c13782670bbe194404d80a70c72044a0c7c103015a0b941b8813703de04fc02382290406063c1298080831f0dc420487bb22d64d040c7824c84530b9409b81ef02061324aa4808181fa1a7c06e88b919323b92023c371139e10240818cb90b4e132490b8047046e08a432080a70b72078cad3811b0a1e03f402280271d521714959404786e2132490b8cb9139e040ca82826d0102029c023843325a60a3a023c0471be208c209fc0ad06e2102438c81ef027e012465c95530d7656b4916858d097654fc32081510a8a137c279413f815a0b940f781030dd604fc1b884c90b4e102438c82030d12577c24d82270c46513c37085b90982462428c420390de493c8b5826d0363029c257413f86e2102438c84c9027e21bc8c7924e827f1a24aef820322fa029c2dc830f04c9011e22f85a70b1a12ec02392af28b9011e25d91770b1a117c2d38575008e0e341c7841307724abc14a80b31bee1dda023c5a708be32e41dc913d080248b48828047036e04fc9d681b1087e0fe2172c3712282547caaa41ef83de14f405582cd0641088684990ad03ca3aea105cfdf04923efa0f7c53d059104de92f813702e30b3c1638bdc816f163425d93ad016e15d209bd25f29a20b1c1668b78815b0b3416780ac82570b3c4a2411388660a3a064c32707560d5c0fe40ad825608aa00fc2fd0612473418386431eee082c8c4932b0016012c11095ff003e3a0c64e8e8d1c4a391c01a861103de38cc06484cf022613bc3f487e722ca1d2c393874f084a4a9c09b80ad255205c424982e505de224c1eb875e83df190c32e801f0c86462400595ff1d06184401a925d1cf24cac7238e8d1942327c00a820b0bc21854747849106163a441889273033607bc95f430b899a0cac31d86b50bea20ac8b288250f1619bc212401f8c86462400595ff24ba4cac0208f5d1afe0c2c0d291510bc21854822801f1e4a0c4628585110c86462400b801509224d841b78098861700b48218f5d202e411c305832b0c7604e43bd877d23221fc411185f50dde0b8482286b324ed088617e83070612395c3219189001600549958f771246010401684c720863d7430581a5013213bc88f87e92322537c11043098602185c17e86430cb90c1e36882fc86033a1c020903c85fb3e7417e81ff038e4cbc74142fd9d0e07fc82540fb815e480c46e80fa85f3) (ReplayFast.packedGroup 6 0x13c00d932b00a2096400f80190096177c8c4802d009a185c04e807320263c84282829303861774800836106562f2204ec76f0ef204e403dd0010a0a3fb2039c4c7005e177c8c480170bc217f411182e10d9601cc80085110a0a142c70180f719564d82039c63b05ed01367278ecb1d7e1414800863b0d6a0bda016c5e30bfa01047398e7f1c9e3b2c01a84cd084a1ee43bc80570bf204e4764831d108a400200dc04b00fe013c00f825904c61864039801b1ca63954936911100f5006e03980190c32196c00d94791f09006e025801f020a013403f802f00e649b4016876f0eea066c3bc87bd009601fc0278019003e096403d8f970b8e006a03dc7950c761414024407380fe013c00f865b0bc201cc02086a7294a3fba039c07f003e098c30c86150bfa394c7308e69099a00d493687750f7a01ea025c07f0032013c8e6865b009601047708019009e02748e6801f04b23b643538072813b47343098ee280e7013c32d932b009601fc00c91cd003e1864282829324523bac76b8efd050e254a025c07f0032013c8e6801f04b2098c30c86130c2a196c2ef85fd1c4638847138e29006a49b43b787750ef21ef48c480510096109434a9265099a387c149807280ff013c00f86170c2617847e286a7294a3f1a016c02d2902363a027c07f0c2e013c7de407f8c2e098c0278e5b071a196c0ff809d0c2e00640278869003e1a9c32d86170c320064027807f025646a4807412b8c2e00b46c7876f0ef23764a6d82c7045a042c76e409d809e098c30b8e5b1f7a184c30b804f1f8a013c30c86171ef2185c00f804f00fe00b46c7876f0ef23764a3982972452427a03fc2591f15013e32d804f03ca09647c6865b009e079400f8619013a0a647eb807f222251ca04ec6130cb60c24027407fa4da3dea03dc0510849013e131804f1cb9006e00c865b0bfa006a027c65b038e013c03d826304b2395200dc549098e12cc00d8424809f1ee43b7804f0032007c13186190c26196c2f085fd00a201fc01a808724da088c21288c91d7e0b8426381c30bba057caca803f195615242c880270b76259a03fc2631ca501ee32d861904c6007c02f81c7009e1de46ec9265052e48a473a8073806a006400f82630c26196c2fe92291d823b240e1926d0eea1ef40288425098e15242e38ed0809f007c12c82630c32184c30a865b00e600cc027833f1d5e3a047658d8f23de1dbc3bc8dd924ca0a5c9148ece80e738dc7188e2f1c7a017c01a8d8f0ede1de46ec9265052e48a471f404f80e6134c00c801f04c61864309865b1ce23ab41788287009e0892039c4d30066007c12c82630c3217f402884250f721efc3bc872f197639bc02f8dd924ca0a5c9148e7480a3196c00c804f803612ba00cc01f04b2098c30c86170c26196c7be82a7003208846c7876f0ef2057432d861704c6096400f86191efa01cc03d80190c2a0c3c15386130442363c3b78779009e1dd43de81e51e62134c34a823500a202b40ba404f9d3a408c84194731bb206dc847401980e618647be801f04b2098c30b86130bfa141c00c908d1d3a408c7b682870f061414849401980e610dc03d85250c323df430986150256013c86482a300323cda027c25900e6141c095804f00f618641318617054e3df400f86150cb617f46c782870eea0d443de81ef00fe01442128505013a134c0c7409d9e463c1c3c18f3880a3006c04e822c809f01440278f5883df07bc0bac07d013104ae039807b0c32098c7be801f0c26185475a8eb91c720a1c17884d3044a006c04e831680e718641318617054e3df400f82590c26185432d85e30bfa05d4039812b05a23ad47588d8f099a1dd43de84250036027411686a71d6e4aac75442d180e605d40209027216e363c3b7877928e642e49558ef70bf21e5418e863b108a42f2039c1752112423474e90231b1e0a1c3b787750ef20d44a39908f25563bd43ca93650c76049c849851700e505d60ba90891d3a07fc841417582ea01040f290a282eb3a9c0e38eb080f7070c0ba807a846b18647be801f04c6185c153865b0c2608846c787750f7a17f404e842480f718647be801f04c6185c153865b0c2608846c7876f0ef201ec04c422186de423203dc01f04b2098c30b865b02ba196c1318617003e096403d82e928e6094c9148297047208d431d831d05a20882174d02303ca4092168c5e328e62114129c311211d057674e8ea71cfa05746ec81b7852e48a20bac65b036e196c0dd8d210cb617842ef8174836f070c27185490b863fa200fc01f1f3d0066269819d0031007e0db82630c32196c00f8fa0836f196c129829324524734a3c81b7056715448324293a39a09648d482b484a7196c30b82630526171c12942998cb646a2149c2630c2e196c259837904a506de7b1850704b2184c30a865b0bfa415c82d8f5f0a0a41748d490191c1e0a4c82c419182e2280c16289e6831f06747b8412b9d72010485d409d8036096413186190c26196c2578f7d013a0a0ca2e8ccd010e1dbc3bc812b031e06448d4815c832317842ef91890b4e005424885010b95063e30b85e10bbe0c048298e8703ca412c0bad1892cb21402095c65b04c6006c04e85af095e177c2c8858d1bee46240db865b003612bc30a861704c6177c6fb9189061e18647be8283010e1dbc3bc82590c2605749148175077e)) (q (ReplayFast.packedGroup 6 0x8b2039c10300fa372a037cad921e101361648073042e040c96487230e360bd4026826103f1017e34f86850316038470a405b80ee036408183bb25c6164401f805f013201ec16d941119be502c2e385bf01ea01bc1fe8689236607649cc8685095e02c402d406f80be026408180770b22502c16d85c701ea16fc971803f00f604ec66f941101b20eec0ec81cf030e232c05886850d1200fc08191b300ee12bc02d839307c64d8434f84c10a1a19ac0378231051101be03b85df22fa000c4a3405b96fe15d41cb81b900b61464232843d08b6189c13a405f8b2201f429d85a707c2066c97180d90206054c0ec810500be04e49a7917907c601bc040410580fa066c03b8103097603e49578da7034a04148bc8015133655fca2e813280bf01f429d85910b4e17341fe83e103364b8c01f83bb03b20dac08e405b9972016c13a86f50d82017a08ed22702c2129408e851d0682017a082ced3020a3d0a07cc0af01f2175c45b413980ee0b740d1859c81eb0d9c94840d9809a4f9c2cb83bb0e1a186c49392e3081232c406c85a7110503660ec83030b4e471a026c10301b204e409e82770dee076407a81530e320a5c0d983e3281a04740b684b1045209e4a97806d0c7e013209ec0d90206165c1dd93628273054c08180fd01b1009e0638241004d036638c810302a6036414b83e3036636dc09c8683242a33bc8ec413987c61c6414b8153036619f48a4921c81b31c640a9869f0aa2036477241318d0a14dc7ff412b8c3a12d206bc58903cd02e626192e4811314fc36440358112035c07b8035031202e207bc3670e39035e38d8089806a14fc04480d681df1a7c15940d7a59200d429f81890516001a056d0c12122085485d4035806a06242d3853d015a0da447293ad268603bc14740ad8a7a001a01ac4ab1fd2035c29e812b01ee028401a80d70a7a14e409580f70382044c49b822d015a044c97d83bd079904ae1b3811281ef035c29e80f7022715e445140f781ae14f405580f70a720624089834904d60d3c6c985050465044e92e8233266e09ba07bc18901df0da40018065039a197206bc007031206a4050822d288e0bcc07f831e80cb000c8a84035806a14f42d3818901ae019411d93ad26da001a032c0350a7a06ec0c4868910ae53c4889806481af035c01a853d06e9035e01a853d011306243244035806a022410280d70d124cfc38f40d7840a062429c871f06ce035a044c22d015a12cc7cf403586d2022407792c9040a566c34482d702d2028423a85510d3e080401a83bf030503be04481890a72044c92e851f025603bc07b412b831214e428f86f1038a081419d94dd014208ba089c539011206241a786f10de603bc08995c70121044e0e292c881ef14e4378822d015a134419d94dd040503be10292c881134dc4077836301121a22077c0ef0a7a4a42077c53d03120a32032c1890a7a169c1b188e50a3615bc2b5851f051a053430f813d061a4a140bd836311ca445434f80f7068a0d0c03280a11282100407740f79eca0d241c7871d0cd60aea077c37f040502e605381e2813b28444438a168123569c00182668113163c9d54087a0fa41a40e9906c810b0f7c1e9845c80ff1c6402e407ba8220242039c1590a9d017e05c80ee80af0edc1b590ef044e58546629386809f285c0c9822d28220264027816b1422015c0de89e680af0f8c0cf83371441013e0a989c8809b08cc4798246806700cc408881522ca46441a88251044604c4042404b8006197201ad09f21660794768402f85ce2ea200fd0ef0e39000e00f86170cb6000c92e825b005b0d747df401984a63ada001c619003e3df400c86170c26185432d85df000641cc84690c9205200d4994876f0ef200b4221831b1df2452402b402d8032007c309800320e6185486486191efa185c846803526521dbc3bc90290cb6429c02f8dd9009e49940174003a292013430c801f1efa006430b86150cb6177c2fe802d08860c6c99582a70006012c03980571de63bec9348ed480e7407c8168e7d20563d6402090270a0a40bc31983251051015e02b8eb720ea47ec02090cd0a0a42e2025d023211e015c77a40038ef64644111804b0ef64644111807320ee407c74a90751de63d9c020865f054a000c837850520f101ce1758fe4805b18647be80190c2e184c30a80730ef64644016903c80e7006430b865b009d01461748e7c809f40d481e90192096071c02f880520a602247af850920b901362fe86150c26185c00c801f0c323df4143804d0ede1de42ef865b04ca110c8a482d50d4e42a46ec902a809b00b410f804bac7a419a017c2972452431a016c035010e0604994905b050e432200fc01f0cb612ba00fc10f0cb612ac01685c7003e196c92e8617005e0bf4736402f8a4a21da016c65b003e4974016401f8032196c00f402d8c2e00b4730887703ca3f42016c113008207fc7de401f8bbe11aa00dcb3d189a30cc1568c448033012c00f801b0536006200dc613003609647c840198c2a184c00d8fff00fe17f432d86150c261864131804f00364cac0288259003e012c016804d005e006421287b90ef21e5431d807a8033196c30a86130c32098c12c801f0032013c03f804b00364cac028802d1a5e178426384d300e633f47b98f0b03861524655965680e701fc26984c70cb61854309861904c6) (ReplayFast.packedGroup 6 0x4008801700e6009c062807b032e0dcc035826d00060994063820d05ba4e8c2d39193094a02f2042d3bd000101ce00080c500f6009c0088373032e0f142c8804d018e02641fd85c7002a14d429d86890bba01cc49d9080809b0004062807b004e00444a540178002013429d801681030004062807b0131005e00080c7009a031403d83c504ee1644b2080a9056a0ac4033801707f501d60cb8086802f000400b8015004e0044062807b1206065c1b991a92216021a026c001004e0134062807b0b22169c0358039094a146c28e88e7016a4db2035c001078a4ef2026c001018a01ec1e2820d0b22377ca8b40158002009c062807b041a0054035804d2a2e046ca06406b800200dc062807b0a6a14ec03580a8809b00042d38037018a01ec02682df2c821c5a026c001006e024c026958708c210f4042404d8002169c37b85910101005600080150a7614d4062807b004e00441b983c504ca11aca228254802b000402680c500f6009c008837301320f1437b820d0b2207642d380ab0946031c1328075016e21bc25d86410aea1bd4ad680d3012a13143a88199002a041a05bc0010b4e0a4447b95a312c501d600085a7017201d49d68160815700042d386f7018a01ec2c881d9006a2244437958702660054887404d8002031403d802700220dcc026928904d9013600080c500f6009c00883731b5e0132042c0010dee16442d3843f010a02064a4808311e901360008081009a031403d86f70b22169c21f80851292020cab840858002169c37b859103b21b6425d809528a215d4108848f055d0206000853b009901ae00b9570809b0004062807b004e00441b98197009a020414f806a8103000402680c500f60dcc0cb864300d712bc18c404d80020f14063827c804f00040358117018a01ec46c876d2ae2045c06388d90dee07640134035890e08ba013c0010b4e14d405b401180020f8c9fe80bf22824b8c1e28277041a004402d8035009a095c1208027055e2b6433b88d519650136000820d25c6476447686670002031403d859103b2169c4748575037614ec07c40358002004402d83e32a06000405f914107c64b8c1e2827704ae009c64b8ad8802300041f193fd018a288406289f3018a2844ae1883f0fa2069c50b40018002013401a801106a64d9a01ac2bf006a0204026835301820b6201ac011009a08b401a80c503f100d62ec8081006a125424f83af02460a82000c0df00220204026822d010a11740628000810b036c1e98035002202ac0cd8081009a0d4c1168085018a056a042c08521a2004201ac0e1017600d2070c0bb06c2021205dc04d06a65492008c0e1009a08b407880bb01da07e407280ab01020d4c008831f05e60cbc19640ed809a0d4c078877301c1039602683530a6d038619080e105820afa070c2bf009a0c84040835301da0c8417983b30d22102c27b40ab81c2013411680c5009a0d4c3428537015603d411640ab81c2013404c8353015605240b28958815701341a980e1013202ac66f86890a9a04c2070c0df03f20bcc44384f6800307e42c583b50002044c7fd81411f5a1aa4a66400181ca000412c80e081cb000412c8035820601341a98035026a4dcc04240018002013411680a50142098c00183530cba18fc38d810501de0afc097840901c9041602683530e36102404240ef80020134116800304c6029432e806502a9036e026835302fd0006026822d06a603bc0858001057e041406285370d0a042406d8fa482130dac1b28081063e0c8417a832d084213dc0eb827303d246e2082c1f901de000406f83b50216041405582bf06aa0204026822d06ca0dac18f82f507ee0cb408482d310c607dc3ab410583f20afc32a804d06a6041419080110ce61042082c2c10641036e026835307da0b0429340018216044c0fa8113021601341a9800106b23eb2000c0ef02160d5404080db0cda04140fc8e01106e43e41618081000235ba06dc04d045a0314089812520063eb416280da824b07e4040804d045a0d3422e81fd083d042e077804d045a049412f813b1a5609dc93782b10772042c450413b809a0d4c0088321024a19cc8018135809a0d4c38d41258c2601341a9812522ae1a043329409026904960268353024a4d9c042412590763cea077c0ef04ca03840928291009a0d4caa795610cca04d644d8084824b03bc1328291024904be83f9039053a4082092c0e1057253da082c04d018a08b2081c04d045a15e415440f58af2400a077c04d06a6548c07780f1809a0d4c1168579055503be07093cf09ee0134116857901020d4c04280df00d6161c33882bf2062418c162829d08ba18c420640e1809a0d4ca9140db809a0d4c06d40c9999e09a2060c8bb078502c63218652810b037c11583a9010201341a98721010a03bc2a882c50a5204bc2aa94cc810b01341a9872101be08ac058808101c2021418f804d045a0d4c06481f9018a04d406083dc81930ea4afa958b0f5d0216040831f04560b2c07080b1010a037c026822d01820f74062865703f203243c040c1a7ae212442887b5009a08b43f5958b0c8e0d540fc80c1018a105a070c04d01be08ac1d480b1010a0204116849d07564f5c87482cb07e2031432b81f905da135206fc04d024902160408084816301341a9808107ee08ac18f801101be0cb2040c04d01e2))) (q (q (ReplayFast.packedGroup 6 0x44a400c830f1096012c32280510c520a0c14b82390ef6464414882a727a63df2011c0230466026405c919c804b00944b88029008e05d40038061254201d4a57895703f50096014800700f23d1c0338971046e184c8a891a900961914131804911720094aad834f195a3ec2033cfcf06ba397c7df820f26663f7c78a819d023d008e1199333233a474c15e84d9001a008a023c029000e01e4894813d046d00a6003807902c2001c03c80bb233a00a403384410096082a014c0070176467405b84fd018201e48c69189171236b4690820b2ab2041a003d129000e012c092864300b5001e0b28219015a001c023912902de052c033936d005105be02384ae82cb011c25780d2815b011c89484af02c9001e02384af000d011e8948033027a011c2218174808f04f40199129006a02b4023823d23124974342931304d250341828cce8137026c09b4125827a12ba023c13d008e25c403c8124808f04f403c8047225200d2023d25d09310106023904120c2010474541258066110c14740ad8296034c8ce40a9826e026c0d682490249026e7f580411f8501360f981ad041e3f4201dc04d03e100a605480ad005200ec01c809b1efa02640b790bd1e66422435a84d3006105be0938951042a424c1278f2e827b00cc0254063818a0274031407f827a029c04d80b7086210bc17c807e827b04f405081b0827b02dc05380c500f605b405b813f00c904ae4e48ab302e62d1a065cc791916449458440919602534c63c408987a205ca032c0c5009601942734023a84e15d2003c0ef00be02245c4804b02fe02dc04080ef00be02240c180d3025610d45c4804b0906001c10c8685050a157c09f813d0046073c0be80b7018a175c0b7803f26c20a4406580912c2a51348b5408981a604ac21a80b7029606fc0da80b701de02240b6412b830203bc02f812b03072e24053804a825703bc0698181016e04ac053816c8303060406992f8830302dc0e880ef00be052c3098b890cba05fe1b8811282f70314275405b80b63f720b2c17501010586019865280ff059425d81b502c1000603f800082f30e0c0004175867200020b6c271000105a616d800082cb561c000416184f600020afd2ed0001017602e8000823f047c000410d821a00020aec1a90001056e0f0800080d301a4000415982f20002011c0230001003e00780008147028c00041559be600020a6c45f000105263e48000803b007400041419242000209fc5b5000104f62c0800082770634000413583420002099c62d000104c62078000825f0834000412d843a0002092c8690001048e94b8000823b1fe4000411791060002089c82f000102d605a800082171ec400041099bca0002082c70b0001040e789800081f3441400040f7a5c6000207acd77000103c6a08800081df502c00040ed9b420002072d3710001038e9d2800081c348dc00040dfa22e000206dd2b50001034e9278000818f482400040c58b4e0002060c5bd000102f62dd8000817714d400040b98a86000205bc53d000102ae29d8000813b163400040958b520002049c7190001021e254800081031744000407d8b9a000203dc5cb000101e62e3800080eb170c00040738b820002035c5910001017e2c7800080b73f3c0e38fbe809b02840e44047808e40fc1248e88808f06b410a8e82806736b40098b88804f1954a8682e5035a1a9409f401790b20002008c0010ada1bdc2af83930ace0e742b880050b9a0e0c2548011002e00cc9b18685108e011c34f805f009a009c02d8c97197e34c412b848103ba038a013c69f0dee1a14013404d86fe3442023c3930df60e6c37c82b1056e4524ac140338002157c2b380050b9a1bdc38e80010abe00142b3839d0ae215b42e68383095200441fd803f00f6005c0dc839b07261bdc14a92af06d60f8408e40279362276470a4011800200442b3839d0ae215b42af80050b9a0e0c25486f7002e03dc38e8015008e344200fd4dd10fd005e00085670abe001467a85cc802b26f404e8a208023001400880010ace157c2e683930dee007a008c0010ae20e742b685670abe00142e68099070612a40088015040e336200acd290356325a008c005000215c41ce856d0ace157c2e6838308fa119c25481b9072607ec42385190a360d1c3004005802200540dd80010dee151c23d854108c611e4254846d0d1202640af800519b206e440580791a321e2468f8d2d0b3e00cc3179508800b1bdc3448cb3192604b400240118022005617080010b8e1a840dd846308f211b46f68e1323be374a008c001002215040dd4011800214ec000855f07f6171c00882db0bba20f404c86f70d1234dc49d807d192d004600084a90375000e00182410022130c0b640118002083400880c500f6000c11f83730486090406380151972005c28285350a7610cc054804b0466171c03a40178002000c1e2823f041a00440638241002a169c062807b0b22005cab9851a802f0004001823f0b4e004404080c500f60dcc0cb80c70a2e063400080c500f6239c16e40158002031403d8373078a1644ab980010b4e1474291853b015211d2001c001018a01ec04c8001018a01ec013801106e601cc00b8015000605945314003800201ac062807b004e00441b9801704da000c063819700e60054026846505ba11bc91385a7094a1464916870a80d7) (ReplayFast.packedGroup 6 0x27e2007c005139200042d289bd074e176c4f38a110496275c868800507de27240008a11137a092c4eb87ff0012286c01d832904b900060028009143600ec00080990086055c4f94009800a285c002800f142200ac025803b0002026400289c9007e0024868801e805700144de802b2b1100fe0028a1113921bfc4f3400f800a012404c8a17001e11dc01f400f800a2844007804ba826275a024c0051422037c4fc8533142d010e1d1810c807f00144de403b800a2844510847f106e00ce8799589142d003e00283c5017e021401f812f001e244c31e89b10d3e01342db402b90921d24a70400f800a003a014c38500dd00460088d22804f005c09a4001800a00040b44025825e317c9b58b9c80472d7ca698ab2803f00144fc816b1391007600280ce80330354084400f8156003a006c69f003d0016013801900520034024800500ee0444012801d0046184c06280ab016a050406981490076017c20c808b25960152011c01d004a001403b8111015e00640068023048e052c03692f9028a032200ec0770032003401580ab000a00340a58dc30c3a0072015c0250092026401982590271009603b8019001a02ac0028111015e00a465385d7001a020405a80d301d2017c97c802b02960a1402a86848033001400c811100863f7472f8025034a06ac7a385d71e29010e002827f0067003423480328053039c021804b00ea00a2025c095000a04ea021c0050046031a019c033004f006401340338046001403b800d006602744664033801a001405a402580920262011c0ab00190066052800d801a00a40dd801900ea023404b80250046001432984fd253215d401980b301d500ce00280190052009432985e9037601d40118082801b0034002820b004a00143a68110804b010c0258033235200142ca80248087001402b400d801a001402140238046006202cc0170131004e01f81cb032a4e12007c05902a602dc00780bb00f21c7426b801280b312bc08e405780ae010e02191d304fd015e01c823680ab442c8a9405387720dac1b28c81187e2c0460b83b50b160f6416981d52add01460ec888d0f4d012605b8019000a005c089402d805a02dc0e78355002e017402483d300a20b3c04881730256084c584405194221ffc4de4049802e0b8c501402d814e028425780b702b9004e01680130415011603c8f9e806b2da407f8c8a803f212c7d34017806a005c05b8065009204fa00bc035029a02dc022809d007a034c25d846508de007c00b86bb020901160228371014501161b880b7006a029c0e7817d0312061c0e8814d008a1a1404780572282058caa48e1a808b02dc05381cf02fa07440a68045011e0ee402b880d270d011601a80b7014e074402284c10cb2033c01f80cd03da0a04a01869e808b02dc05381cf02fa074402a80c5019e00fc8d980f126c100d603f837100a6016405b81cf03a2046c0288055018a0114047814723664d8428694250069011608d8163008a09ba02cc0b7039e061c02a80c5013a12ec1ed81df2565014e1b680b72ada014a02ac55f002203ba029c36d00a2212c029869f25460374772403d8a8a00f2029d52d01f900f605c8019095e027405c801901c6001cabb815101c204fc1b686df02be00f488c405181460062026c06101f5012600c84ae80730014257400f801e00e4432964101b500461c58010808f2d5ca958b28808323ac018c0bb00c500a60028fe8804700140114027800a397a012c0051f3d0036021929e8017002c732800d1faa083c7fa400d80160c2c732800b001a3f540ff8fec801b02ec8d5400b8016004c73282491fe9002e005800d1a5e009c7e2400d9c16371c30b843a801734bc0128ea3195e00a47658621231610c4006800b125a05ea014ccaf1a5e00c480085110c9a00a48c4800b02b100c635a8caf1a5e464c7398861098e00c471e80c5005100967e28041004a141c99985ac80833f140d68025018a380c69783130053086c3944025835a00947018d2f004f0314430809d097615d41998431001a002c4964025816e0262011c0c11fd100660118019013a4d0a011c02302da0062011c0050162016a00cc005018a01ea002c0c50032043c043800500e601540098137013609240d68fc08027190c0254005810e001465585e9002601e40258019021e021c7fd8e6d04923f32009ccab0bd2043c00c80870026012c01a401382b632ac2f0810f01660064043892d00e250cc8a880a8800b001400c810f010e012c321805500f20c1a002c0050ade15b400c810f010e004c280824c802700640878087015201f2002c087000a01643368087000a008c03e81d90032043c043802500264c4c0328053116600d2012c1d903be0094068871d07120e6414a8019021e021c03489cf0d3e009c12f805900821a9c706402580b2076c08780c3007e062c080816700120b32011c087000a01e469f400582f215d4002807c8033021c94d93432326010c89485e1013a32ac01180bd09b200642ba80058716001200cc1d907120e6400c94b68047021c011810f009a043c043932f0046398c7f581ff1fa5008e94d85e11956177c89491932686462406280e5097605e40ec83890732006614a9312800f06ec336800700ea006402c8cb10a0500660148007018201d403c81bb004a008c8d494af009619145c48e450e0a)) (q (ReplayFast.packedGroup 5 0xc0058b09153244b4016814f0f59002e07f8000800f0004001802700160b3c0038a992b42291a003c00100160b3c00180070dee07640068b5f07a64ee435c90e9109a214458f83a30e661ed459980471bae1e9c010400d800200140058007059e0f44a7783c9281a1bdc01381d900d6543c0bb8bf1188a0c8c009862b00863072005c00100060b8c00080d90015000e0088003001e006400a800d025a042400e80c50dee076c096910d07d609dc08a812105fe00dc72b801b008a3e8200dc19b035e06ac7cc8f0f05f600a200cc001018a076c167817106be317c096910d021203cc3f983c704ee045434685a115ea035409081d508e2041c62c84b701ad003e062800300be003a00ac01524be026200ac005002206440064003800600460aa800b80120162001c00700063162004c001000631e400480ff16ad0026003800318b2054c1f283cb0772014c20040078002000c6408c7907523082001c0010006001c004800b02a604bc012871d0d0a20b4017900280170314003800900d60044005871d001f3fa403e80ab0071002e002806b0646076407b83bb07c61004ac08ad9073e452cae240038002001c00181530069000e0008c8b000e002463482cf0016000c028812f00361da45b4400b800231a4167868502862ef2004c001001209145fe4009800219c43e5818517e1001e0658007001200041bb888715a9002600080cb091a55045fe40078002032c0038009013e2ef40058c690112046400c8b688017000406280110d2600d48868109066a03540f58c4c8013001c44380ca800f032c3e58b10800300145088001000e024c00a8a2102a6013c3388587139227cc1d785212999001e06280050002001c08b8008800f02ac0628001000e00e40994007800a000450880070176005450d804f26860824344893b0205001e0628005000e00260918014800f00140008017000e0024007800b0062286a007c005142219c400f8a1c801300140038a11001219c45104009800a28441048001002e0264093800b00824262000c005140600140048a1b001e27cc000803d0131000600280010012286c00789f31b6a26f401d95770cda076c1e983ef0dee284412589d7005627e43d3819127ba285a015c0050012286c00789f31b6a26f4508858900761b741ad8759025203e2007c00500020f4c0048a1b00762844007809910b626f424b801f8072034a007c005001e27e41ab83a300020fbc00f83eb13ce064441c80330f59007ea1f8000801f001400083d30076284406f83e90132042c42d89bc8003001450889c90b4a00044de83a704961ffc2ed89d713ce003c4f9835721a2) (q (ReplayFast.packedGroup 2 0x291c004809301da03d4336861b0d1a168480e9007165219840988682800f000407f8001000e001462f8093077a543c9c08bf0800f0014004800b18be005c54c4005800203140038005001a002c584912d0f5a1ebc3a49533190612ec05d8d84801b000400380030045001600080070006008c0008005000e) (ReplayFast.packedGroup 0 0x8003000a001c5a38b5f002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30993 : (runProg 6 (evenMask 217) (s30993,get4 s30993 0) p30993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h63 h64 h70 h80 h84 h88 h102 h103 h107 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R Z7481 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z4854,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5593,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6630,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,(R Z4091 u103 103),(R Z7731 u64 64),Z163⟩,⟨(R u93 Z1088 93),(R Z5004 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1865,(R (R (R Z5814 u60 60) u102 102) u124 124),Z1865,Z1865⟩,⟨(R Z2782 u120 120),Z6815,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4410 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1343,Z1343⟩,⟨(R u107 Z2220 107),Z6280,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z544,Z4667,Z544,Z544⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5435 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2334 45),(R Z6458 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R (R Z7408 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z4901 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1730,Z5633,Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z6734,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4156 u102 102),(R Z7767 u64 64),(R u84 Z184 84)⟩,⟨Z1160,Z5049,Z1160,Z1160⟩,⟨(R Z1998 u40 40),(R Z5984 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6842,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4470,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨(R u107 Z2240 107),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7210,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z569,(R Z4742 u102 102),Z569,Z569⟩,⟨Z1500,(R (R Z5470 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6498,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3578,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R Z7646 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z968 84),(R Z4928 u102 102),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u107 Z1811 107),(R Z5680 u103 103),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u113 Z2603 113),(R Z6763 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z284 70),Z4210,(R Z7805 u40 40),(R u70 Z284 70)⟩,⟨(R u56 Z1205 56),Z5095,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6114,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u113 Z2933 113),Z6865,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R (R Z4544 u60 60) u124 124),Z491,Z491⟩,⟨Z1396,(R Z5259 u102 102),Z1396,Z1396⟩,⟨Z2279,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2279,Z2279⟩,⟨Z3359,(R Z7291 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z606,Z4770,Z606,Z606⟩,⟨(R u93 Z1532 93),(R Z5512 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2472,Z6542,Z2472,Z2472⟩,⟨Z3642,(R (R Z7446 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u60 60) u124 124),(R Z7667 u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),(R Z4971 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,(R (R Z5735 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z4318,Z315,Z315⟩,⟨Z1307,Z5128,Z1307,Z1307⟩,⟨Z2174,(R Z6188 u88 88),Z2174,Z2174⟩,⟨(R Z2993 u124 124),(R (R Z7075 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z509,(R (R (R Z4611 u60 60) u102 102) u124 124),Z509,Z509⟩,⟨(R u84 Z1441 84),Z5293,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),Z6412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R Z7336 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z671,Z4816,Z671,Z671⟩,⟨(R u93 Z1580 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3706,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R (R Z7486 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z776,Z4863,Z776,Z776⟩,⟨(R (R Z1657 u80 80) u88 88),Z5603,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6648,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4112 u60 60) u124 124),(R Z7741 u40 40),(R Z167 u20 20)⟩,⟨(R Z1119 u6 6),Z5010,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1869,(R Z5830 u103 103),Z1869,Z1869⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6822 u88 88),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u70 Z380 70),Z4416,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1349,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1349,Z1349⟩,⟨(R u107 Z2225 107),(R (R Z6296 u16 16) u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3205,Z7181,Z3205,Z3205⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4700 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1487 93),Z5441,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),(R Z6466 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3533,(R (R Z7412 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3850,(R Z7607 u40 40),Z35⟩,⟨(R u84 Z921 84),Z4909,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1753,(R (R Z5650 u60 60) u124 124),Z1753,Z1753⟩,⟨Z2575,Z6745,Z2575,Z2575⟩⟩,⟨⟨Z189,Z4164,(R Z7772 u40 40),Z189⟩,⟨Z1186,Z5061,Z1186,Z1186⟩,⟨Z2074,(R Z6000 u40 40),Z2074,Z2074⟩,⟨(R u56 Z2847 56),Z6849,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z459,(R (R Z4502 u60 60) u124 124),Z459,Z459⟩,⟨Z1378,(R (R Z5232 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2255,(R (R Z6324 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3320,(R (R Z7237 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z579,Z4749,Z579,Z579⟩,⟨(R u29 Z1504 29),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6516,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R (R Z7651 u64 64) u88 88),(R u65 Z71 65)⟩,⟨(R u84 Z972 84),Z4935,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1821,(R (R Z5690 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6768,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4220 u102 102),(R Z7809 u40 40),(R u70 Z294 70)⟩,⟨Z1215,Z5103,Z1215,Z1215⟩,⟨Z2138,Z6130,Z2138,Z2138⟩,⟨Z2952,Z6874,Z2952,Z2952⟩⟩,⟨⟨Z497,(R Z4560 u103 103),Z497,Z497⟩,⟨Z1407,Z5266,Z1407,Z1407⟩,⟨(R Z2294 u124 124),Z6358,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3397,(R (R Z7300 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4781 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5523 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2482,Z6554,Z2482,Z2482⟩,⟨Z3651,(R (R Z7450 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R Z7696 u64 64),(R u65 Z125 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4980,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1852,(R (R Z5750 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,(R (R Z4358 u60 60) u124 124),Z328,Z328⟩,⟨Z1321,(R (R Z5135 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z513,(R Z4616 u102 102),Z513,Z513⟩,⟨(R u84 Z1447 84),(R (R Z5310 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2321 109),(R Z6420 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,Z7346,Z3464,Z3464⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4824,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3726,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7536,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5614 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6668,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z4130,(R Z7745 u40 40),Z176⟩,⟨(R u70 Z1140 70),(R (R Z5021 u102 102) u103 103),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5866 u60 60) u124 124),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 Z2797 56),(R Z6827 u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4435 u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,(R (R Z5190 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u107 Z2232 107),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3209,(R (R Z7191 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z555,(R (R Z4724 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1491 93),Z5449,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z6476 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3543,(R (R Z7418 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7626 u64 64),(R u1 Z43 1)⟩,⟨Z934,(R Z4913 u103 103),Z934,Z934⟩,⟨(R Z1761 u102 102),Z5658,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2579 49),Z6751,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4179 u60 60) u124 124),(R Z7790 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1195 u88 88),Z5068,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6016,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z6856 u40 40),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z475,(R Z4520 u102 102),Z475,Z475⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨(R (R Z2266 u43 43) u60 60),(R (R Z6332 u16 16) u80 80),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨Z3331,(R Z7257 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u16 16),Z4755,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6532 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3616,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R Z7659 u64 64) u88 88),(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),(R Z4957 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R (R Z5714 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R Z6778 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4227,(R (R Z7816 u40 40) u64 64),(R (R u70 Z298 70) u102 102)⟩,⟨Z1254,Z5108,Z1254,Z1254⟩,⟨Z2152,Z6154,Z2152,Z2152⟩,⟨(R Z2967 u60 60),(R Z6880 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z501,(R (R Z4590 u102 102) u103 103),Z501,Z501⟩,⟨Z1411,Z5275,Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6374,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3424,(R (R Z7305 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z617 u80 80),(R Z4804 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2486 u80 80),Z6564,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3675,(R (R Z7454 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R Z7706 u40 40),(R u65 Z129 65)⟩,⟨Z1042,Z4989,Z1042,Z1042⟩,⟨Z1857,(R (R Z5771 u60 60) u124 124),Z1857,Z1857⟩,⟨(R u56 Z2748 56),Z6797,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z334,Z4372,Z334,Z334⟩,⟨Z1327,Z5141,Z1327,Z1327⟩,⟨Z2183,(R Z6248 u88 88),Z2183,Z2183⟩,⟨(R u107 Z3041 107),(R (R Z7117 u64 64) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z534 u43 43),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u84 Z1456 84),(R Z5422 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2325 109),Z6432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7374 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R u70 Z717 70),Z4831,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1627 u16 16),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R Z6608 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,(R (R Z7472 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R (R Z7570 u40 40) u88 88),(R u65 Z26 65)⟩,⟨Z883,(R Z4881 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6692,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z4146,Z7749,Z180⟩,⟨Z1149,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1149,Z1149⟩,⟨(R (R Z1947 u6 6) u40 40),Z5976,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6838 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4458 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨(R u107 Z2236 107),(R (R Z6312 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3306,(R (R Z7197 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z559,Z4737,Z559,Z559⟩,⟨(R u93 Z1496 93),Z5457,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6484 u88 88),Z2382,Z2382⟩,⟨Z3566,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R (R Z7642 u64 64) u88 88),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4922,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1788,(R (R Z5669 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z6756 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4198,(R Z7799 u40 40),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),Z5090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2107 u43 43),Z6102,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u49 Z2907 49),(R Z6860 u40 40),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z483,Z4534,Z483,Z483⟩,⟨Z1392,(R Z5250 u103 103),Z1392,Z1392⟩,⟨(R u107 Z2272 107),(R (R Z6342 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3351,(R Z7270 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z595,(R Z4760 u103 103),Z595,Z595⟩,⟨(R u93 Z1528 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6537 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3632,(R (R Z7442 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4016 u102 102),(R (R Z7663 u40 40) u88 88),(R u1 Z101 1)⟩,⟨(R u84 Z1024 84),Z4964,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1838,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1838,Z1838⟩,⟨(R u84 Z2664 84),(R (R Z6782 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z308,Z4246,(R Z7845 u64 64),Z308⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,(R (R Z6176 u16 16) u80 80),Z2164,Z2164⟩,⟨Z2989,(R (R Z7069 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z505,(R Z4596 u102 102),Z505,Z505⟩,⟨Z1416,(R Z5283 u102 102),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R Z7324 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4811,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5535,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2497 49),Z6574,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3684,(R (R Z7459 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,Z4078,(R Z7710 u40 40),Z146⟩,⟨(R u93 Z1076 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z1861,Z1861⟩,⟨Z2754,(R Z6806 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u103 103),(R Z4390 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1335,Z5150,Z1335,Z1335⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7147 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,Z4655,Z539,Z539⟩,⟨(R u29 Z1471 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),(R Z6448 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,(R (R Z7401 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4846 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5578 u60 60) u124 124),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6620 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,(R (R Z7477 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨(R Z772 u80 80),(R (R Z4856 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6636,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4094,(R Z7733 u40 40),(R Z164 u20 20)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨Z1866,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1866,Z1866⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6819 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,(R (R Z4412 u60 60) u124 124),Z353,Z353⟩,⟨Z1345,(R Z5163 u102 102),Z1345,Z1345⟩,⟨(R u107 Z2222 107),Z6288,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3183 u61 61),(R Z7176 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u107 Z545 107),Z4668,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z6460 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3527,(R (R Z7409 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R Z7589 u40 40),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4904,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,(R (R Z5635 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6735,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,(R Z4158 u103 103),(R Z7769 u40 40),Z185⟩,⟨Z1165,(R (R Z5054 u60 60) u124 124),Z1165,Z1165⟩,⟨(R Z1999 u40 40),Z5992,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6843,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4476,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z5226 u102 102),Z1369,Z1369⟩,⟨(R u107 Z2241 107),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7219 u40 40),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z573,(R Z4743 u103 103),Z573,Z573⟩,⟨(R u29 Z1501 29),(R (R Z5473 u102 102) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z6502 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3589,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R Z7647 u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z969 84),(R Z4929 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1814 u103 103),(R Z5682 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z285 70),Z4211,(R Z7806 u40 40),(R u70 Z285 70)⟩,⟨Z1209,(R (R Z5099 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6118,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u113 Z2934 113),(R Z6868 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,Z4546,Z492,Z492⟩,⟨Z1401,(R Z5260 u103 103),Z1401,Z1401⟩,⟨Z2281,Z6350,Z2281,Z2281⟩,⟨Z3382,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z607,Z4771,Z607,Z607⟩,⟨(R u93 Z1533 93),(R Z5513 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z6544,Z2473,Z2473⟩,⟨Z3644,(R (R Z7447 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R (R Z7681 u64 64) u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z1035 84),Z4972,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1849,Z5736,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z4326,Z320,Z320⟩,⟨Z1311,(R Z5129 u102 102),Z1311,Z1311⟩,⟨Z2175,Z6194,Z2175,Z2175⟩,⟨(R Z2994 u124 124),(R (R Z7077 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z510,(R (R (R Z4612 u60 60) u102 102) u124 124),Z510,Z510⟩,⟨Z1442,(R (R Z5295 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6414,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R Z7341 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R Z4817 u102 102),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5551 u102 102) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3708,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4865 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5605 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z172,Z4114,(R Z7742 u40 40),Z172⟩,⟨(R u70 Z1127 70),Z5014,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1870,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1870,Z1870⟩,⟨Z2787,(R Z6823 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z383 70),Z4422,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1350,(R (R Z5175 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u107 Z2229 107),(R (R Z6298 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3206,Z7183,Z3206,Z3206⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),(R Z6468 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3536,(R (R Z7413 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,(R Z7608 u40 40),(R u1 Z37 1)⟩,⟨(R u84 Z922 84),Z4910,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1754,(R Z5654 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6748,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z4170,(R Z7773 u40 40),Z194⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6004,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2853 56),Z6850,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z460,(R (R Z4503 u60 60) u124 124),Z460,Z460⟩,⟨Z1380,Z5233,Z1380,Z1380⟩,⟨Z2257,(R (R Z6326 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3325,Z7241,Z3325,Z3325⟩⟩,⟨⟨Z580,Z4751,Z580,Z580⟩,⟨(R u29 Z1505 29),(R Z5479 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6518,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3613,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R Z7652 u40 40) u88 88),Z88⟩,⟨Z979,Z4952,Z979,Z979⟩,⟨Z1822,(R (R Z5699 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6770,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4222 u103 103),(R (R Z7811 u40 40) u64 64),(R (R u70 Z295 70) u102 102)⟩,⟨(R u56 Z1216 56),Z5104,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2146,Z6134,Z2146,Z2146⟩,⟨Z2956,Z6875,Z2956,Z2956⟩⟩,⟨⟨Z498,(R (R Z4579 u60 60) u124 124),Z498,Z498⟩,⟨Z1408,Z5270,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3413,(R (R Z7302 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z614 u80 80),Z4799,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,(R Z5524 u103 103),Z1553,Z1553⟩,⟨(R Z2483 u80 80),Z6556,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3671,(R (R Z7451 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R Z7697 u40 40),(R u65 Z126 65)⟩,⟨(R u84 Z1039 84),Z4981,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1853,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1853,Z1853⟩,⟨Z2731,(R (R Z6791 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z329,(R (R Z4360 u60 60) u124 124),Z329,Z329⟩,⟨Z1322,Z5136,Z1322,Z1322⟩,⟨Z2179,(R (R Z6233 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2999,Z7091,Z2999,Z2999⟩⟩,⟨⟨Z518,(R (R (R Z4637 u60 60) u103 103) u124 124),Z518,Z518⟩,⟨(R u84 Z1450 84),Z5418,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R Z7352 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z696 u6 6),Z4826,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1593 93),(R Z5557 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3729,(R (R Z7468 u16 16) u80 80),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,Z7547,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6672 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4134,(R Z7746 u40 40),(R u84 Z177 84)⟩,⟨(R u70 Z1141 70),(R Z5024 u102 102),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1941,Z5964,Z1941,Z1941⟩,⟨(R u63 Z2801 63),(R (R Z6828 u64 64) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4442,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5208,Z1355,Z1355⟩,⟨(R u107 Z2233 107),(R (R Z6308 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4733,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1492 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R Z6478 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3555,(R (R Z7419 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7629 u64 64),(R u1 Z44 1)⟩,⟨Z936,Z4916,Z936,Z936⟩,⟨Z1762,(R (R Z5660 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2586 49),(R Z6752 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4180 u60 60) u124 124),(R Z7793 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1196 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6020,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2893,(R Z6857 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z478,(R Z4522 u103 103),Z478,Z478⟩,⟨Z1388,(R (R Z5244 u60 60) u124 124),Z1388,Z1388⟩,⟨(R (R Z2267 u43 43) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,⟨Z3335,(R Z7265 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R Z590 u16 16),Z4756,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5486 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6533,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3618,(R (R Z7437 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,(R (R Z7660 u40 40) u88 88),(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),(R Z4958 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1832,(R (R Z5717 u102 102) u103 103),Z1832,Z1832⟩,⟨Z2626,(R (R Z6779 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R (R Z4242 u60 60) u124 124),Z7818,(R (R u70 Z299 70) u102 102)⟩,⟨(R u29 Z1255 29),Z5110,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R Z2970 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,(R (R Z4591 u102 102) u103 103),Z502,Z502⟩,⟨Z1412,(R (R Z5277 u102 102) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6378,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3427,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4805 u103 103),Z618,Z618⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5530,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2487 u80 80),(R Z6568 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3677,(R (R Z7455 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R Z7707 u40 40),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4992,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R (R Z5780 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u56 Z2749 56),Z6801,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z340,Z4374,Z340,Z340⟩,⟨Z1328,Z5143,Z1328,Z1328⟩,⟨Z2184,Z6252,Z2184,Z2184⟩,⟨(R u107 Z3045 107),(R Z7120 u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z535 u43 43),(R Z4643 u103 103),(R Z535 u43 43),(R Z535 u43 43)⟩,⟨(R Z1462 u124 124),(R Z5423 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,Z7378,Z3493,Z3493⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4835 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5564 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R Z6612 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3737,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7576 u88 88),(R u65 Z27 65)⟩,⟨Z900,(R (R Z4886 u60 60) u124 124),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6696,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4147,Z7754,(R u84 Z181 84)⟩,⟨Z1154,(R Z5034 u103 103),Z1154,Z1154⟩,⟨(R (R Z1948 u6 6) u40 40),Z5980,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6839,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4459 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R Z5213 u102 102),Z1359,Z1359⟩,⟨(R u107 Z2237 107),(R (R Z6313 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7199 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4738,Z565,Z565⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2384 45),(R Z6488 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3572,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7643 u88 88),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),Z4923,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1789 u43 43),(R (R Z5672 u102 102) u103 103),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2590 49),Z6757,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 Z275 70),Z4200,(R Z7800 u40 40),(R u70 Z275 70)⟩,⟨Z1200,Z5091,Z1200,Z1200⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6106,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u113 Z2921 113),(R Z6861 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,Z4536,Z486,Z486⟩,⟨Z1393,Z5253,Z1393,Z1393⟩,⟨(R u107 Z2273 107),(R (R Z6344 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3352,(R (R Z7271 u40 40) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4761,Z599,Z599⟩,⟨(R u93 Z1529 93),Z5501,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2466,(R Z6538 u40 40),Z2466,Z2466⟩,⟨Z3633,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u103 103),(R (R Z7664 u40 40) u88 88),(R u1 Z102 1)⟩,⟨(R u84 Z1025 84),Z4968,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1845,(R Z5725 u103 103),Z1845,Z1845⟩,⟨(R u84 Z2670 84),(R (R Z6783 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z309,Z4247,Z309,Z309⟩,⟨(R u93 Z1287 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,Z6178,Z2165,Z2165⟩,⟨Z2990,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z506,(R Z4602 u102 102),Z506,Z506⟩,⟨Z1419,(R Z5285 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R Z6402 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R Z7332 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4813,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5537,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),Z6576,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3688,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z150,Z4079,(R Z7717 u64 64),Z150⟩,⟨(R u93 Z1077 93),Z5000,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1862,Z1862⟩,⟨Z2769,Z6809,Z2769,Z2769⟩⟩,⟨⟨(R Z349 u103 103),(R Z4392 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1336,(R (R Z5154 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2188,(R Z6264 u40 40),Z2188,Z2188⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7148 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R (R Z4662 u60 60) u124 124),Z541,Z541⟩,⟨(R u29 Z1473 29),Z5429,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z6452 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,(R (R Z7402 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z748 u16 16),(R Z4850 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5579,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6624 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3758,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R (R Z7484 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z773 u80 80),(R Z4859 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5600 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6640,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4110 u60 60) u124 124),Z7734,(R Z165 u20 20)⟩,⟨Z1099,Z5007,Z1099,Z1099⟩,⟨Z1867,(R Z5821 u103 103),Z1867,Z1867⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6820 u88 88),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z359,Z4414,Z359,Z359⟩,⟨Z1347,(R Z5165 u103 103),Z1347,Z1347⟩,⟨(R u107 Z2223 107),(R (R Z6293 u16 16) u80 80),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3195,Z7177,Z3195,Z3195⟩⟩,⟨⟨Z546,(R (R Z4698 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R (R Z6462 u40 40) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3528,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R Z7597 u40 40),(R u65 Z32 65)⟩,⟨Z908,Z4906,Z908,Z908⟩,⟨Z1737,Z5636,Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z6736 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4159 u103 103),(R Z7770 u40 40),(R u84 Z186 84)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R Z2000 u40 40),Z5996,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u56 Z2841 56),Z6844,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4487,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z5227 u103 103),Z1370,Z1370⟩,⟨Z2242,(R (R Z6321 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7228 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z574,Z4744,Z574,Z574⟩,⟨(R u29 Z1502 29),(R Z5474 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6504 u40 40),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3591,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7649 u88 88),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4932,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6766,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z287 70),(R Z4218 u102 102),(R (R Z7807 u40 40) u64 64),(R u70 Z287 70)⟩,⟨(R u56 Z1210 56),Z5100,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2128 109),(R Z6122 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),Z6869,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z495,Z4547,Z495,Z495⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨Z2283,(R Z6354 u88 88),Z2283,Z2283⟩,⟨Z3393,(R (R Z7296 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z611,Z4773,Z611,Z611⟩,⟨(R u93 Z1534 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z6546,Z2475,Z2475⟩,⟨Z3647,(R (R Z7448 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R (R Z7684 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4976 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1850,(R (R Z5744 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z324,(R Z4336 u102 102),Z324,Z324⟩,⟨Z1315,(R Z5130 u103 103),Z1315,Z1315⟩,⟨Z2176,Z6198,Z2176,Z2176⟩,⟨(R Z2995 u124 124),(R (R Z7078 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z511,(R Z4614 u102 102),Z511,Z511⟩,⟨(R u84 Z1444 84),(R (R Z5304 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R (R Z7342 u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4818 u103 103),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5552 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3710,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4869 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5610,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4115,(R Z7743 u40 40),(R u84 Z173 84)⟩,⟨(R u70 Z1131 70),Z5016,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1873 45),(R (R Z5844 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z6824 u88 88),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z386,Z4426,Z386,Z386⟩,⟨Z1352,Z5176,Z1352,Z1352⟩,⟨(R u107 Z2230 107),(R (R Z6300 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3207,(R Z7187 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4722 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1489 93),(R Z5446 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R Z6470 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R (R Z7414 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3855,(R Z7609 u40 40),(R u1 Z38 1)⟩,⟨(R u84 Z923 84),Z4911,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1759 u102 102),(R Z5655 u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2577 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4172,(R Z7774 u40 40),(R u1 Z206 1)⟩,⟨Z1193,Z5063,Z1193,Z1193⟩,⟨(R (R Z2078 u102 102) u103 103),Z6008,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6851,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z471,(R (R Z4504 u60 60) u124 124),Z471,Z471⟩,⟨Z1381,(R Z5238 u102 102),Z1381,Z1381⟩,⟨Z2260,(R (R Z6328 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3327,(R Z7247 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z581,Z4753,Z581,Z581⟩,⟨(R u29 Z1506 29),(R Z5481 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,⟨Z3614,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R Z7653 u88 88),(R u1 Z89 1)⟩,⟨Z980,Z4954,Z980,Z980⟩,⟨Z1826,(R (R Z5705 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6772,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4223 u103 103),(R Z7813 u40 40),(R (R u70 Z296 70) u102 102)⟩,⟨(R u56 Z1217 56),(R Z5106 u102 102),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2150,(R Z6138 u40 40),Z2150,Z2150⟩,⟨Z2965,(R Z6877 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z499,(R (R Z4580 u60 60) u124 124),Z499,Z499⟩,⟨Z1409,Z5272,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6366,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,(R (R Z7303 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z615,Z4800,Z615,Z615⟩,⟨(R u29 Z1554 29),Z5525,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2484 u80 80),Z6558,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3672,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R Z7704 u64 64),(R u65 Z127 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4983 u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1855,(R Z5763 u103 103),Z1855,Z1855⟩,⟨Z2734,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z331,Z4364,Z331,Z331⟩,⟨Z1323,(R Z5139 u102 102),Z1323,Z1323⟩,⟨Z2180,(R (R Z6234 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u63 Z3012 63),(R Z7106 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z524,(R (R (R Z4638 u60 60) u103 103) u124 124),Z524,Z524⟩,⟨Z1451,Z5419,Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R Z7354 u40 40),Z3467,Z3467⟩⟩,⟨⟨(R u70 Z714 70),(R Z4829 u102 102),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1604 u127 127),(R Z5559 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2513 113),(R Z6600 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3730,(R (R Z7469 u16 16) u80 80),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7567 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4878 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5617 u102 102) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z4136,(R (R Z7747 u40 40) u64 64),Z178⟩,⟨(R Z1143 u88 88),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z5970 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2804 63),(R Z6831 u40 40),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4443,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z5209,Z1356,Z1356⟩,⟨(R u107 Z2234 107),(R (R Z6309 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4734,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1493 93),(R Z5455 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R Z6480 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3561,(R (R Z7421 u16 16) u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R Z7635 u40 40) u88 88),(R u1 Z45 1)⟩,⟨(R Z957 u20 20),(R (R Z4918 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1763 u102 102),Z5661,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2587 49),Z6753,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4183,(R Z7797 u40 40),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z5088,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6024,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u49 Z2895 49),(R Z6858 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z479,(R Z4523 u103 103),Z479,Z479⟩,⟨Z1389,Z5245,Z1389,Z1389⟩,⟨(R u107 Z2269 107),(R (R Z6336 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3337,(R Z7266 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z593,Z4757,Z593,Z593⟩,⟨(R u29 Z1510 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6534,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3619,(R (R Z7438 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3994,(R (R Z7661 u40 40) u88 88),(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),Z4961,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1833,(R Z5718 u102 102),Z1833,Z1833⟩,⟨Z2628,(R (R Z6780 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z300,(R (R Z4243 u60 60) u124 124),Z7824,Z300⟩,⟨Z1278,(R (R Z5112 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2157,(R (R Z6173 u16 16) u80 80),Z2157,Z2157⟩,⟨Z2978,(R Z7060 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z503,(R (R Z4592 u102 102) u103 103),Z503,Z503⟩,⟨Z1413,(R Z5280 u102 102),Z1413,Z1413⟩,⟨(R u45 Z2310 45),Z6386,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,(R Z7320 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4808,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5533 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),(R Z6570 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3680,(R (R Z7456 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z4074,(R Z7708 u40 40),Z139⟩,⟨(R u29 Z1051 29),(R Z4994 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,(R (R Z5786 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u56 Z2750 56),Z6802,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z343,Z4378,Z343,Z343⟩,⟨Z1329,(R (R Z5145 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2185,Z6256,Z2185,Z2185⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7129 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4644 u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 Z1468 29),Z5424,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6440,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,(R (R Z7398 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z724,(R Z4841 u103 103),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),Z5567,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6614 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3738,(R (R Z7474 u16 16) u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7577 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z901,Z4887,Z901,Z901⟩,⟨Z1723,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z6700 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,(R Z4154 u102 102),(R Z7762 u64 64),Z182⟩,⟨Z1155,(R (R Z5039 u60 60) u124 124),Z1155,Z1155⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5981 u88 88),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6840 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4460 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z5214 u103 103),Z1360,Z1360⟩,⟨(R u107 Z2238 107),(R (R Z6314 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7200 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4739,Z567,Z567⟩,⟨(R u93 Z1498 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6492 u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3574,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R Z7644 u40 40) u88 88),(R u65 Z65 65)⟩,⟨Z962,Z4926,Z962,Z962⟩,⟨(R u107 Z1799 107),(R Z5675 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z276 70),Z4203,(R Z7801 u40 40),(R u70 Z276 70)⟩,⟨Z1203,(R Z5093 u102 102),Z1203,Z1203⟩,⟨(R u109 Z2115 109),Z6108,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z6863,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,(R (R Z4542 u60 60) u124 124),Z488,Z488⟩,⟨Z1394,(R (R Z5255 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u107 Z2275 107),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3355,Z7273,Z3355,Z3355⟩⟩,⟨⟨Z600,(R (R Z4765 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1530 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2467,(R Z6540 u40 40),Z2467,Z2467⟩,⟨Z3639,(R (R Z7444 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4038 u60 60) u124 124),(R (R Z7665 u40 40) u88 88),(R u1 Z103 1)⟩,⟨(R u84 Z1029 84),Z4969,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1846,(R Z5727 u103 103),Z1846,Z1846⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z310,Z4248,Z310,Z310⟩,⟨(R u93 Z1292 93),Z5125,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z6184,Z2170,Z2170⟩,⟨Z2991,(R (R Z7072 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z507,(R Z4603 u102 102),Z507,Z507⟩,⟨Z1425,(R Z5287 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6404 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7333 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4814,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5539 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3697,(R (R (R Z7461 u16 16) u40 40) u80 80),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z159,(R Z4086 u102 102),(R Z7722 u64 64),Z159⟩,⟨(R u93 Z1082 93),Z5002,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1863,Z1863⟩,⟨Z2778,(R Z6810 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R Z350 u103 103),Z4402,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1337,(R (R Z5157 u102 102) u103 103),Z1337,Z1337⟩,⟨(R u107 Z2217 107),Z6276,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3158,Z7168,Z3158,Z3158⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4663 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z6454 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3503,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z750,(R Z4851 u103 103),Z750,Z750⟩,⟨Z1639,(R (R Z5584 u60 60) u124 124),Z1639,Z1639⟩,⟨Z2522,(R (R Z6626 u40 40) u64 64),Z2522,Z2522⟩,⟨Z3759,(R (R Z7479 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z9 1)⟩,⟨(R Z774 u80 80),(R Z4860 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5601,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6642,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4111 u60 60) u124 124),Z7735,(R Z166 u20 20)⟩,⟨Z1108,(R (R Z5009 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1868,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1868,Z1868⟩,⟨(R Z2785 u102 102),(R (R Z6821 u40 40) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u40 40),Z4415,(R (R (R Z377 u6 6) u16 16) u40 40),(R (R (R Z377 u6 6) u16 16) u40 40)⟩,⟨Z1348,(R Z5167 u103 103),Z1348,Z1348⟩,⟨(R u107 Z2224 107),(R (R Z6294 u16 16) u80 80),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3198,(R Z7180 u40 40),Z3198,Z3198⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4699 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1486 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R (R Z6464 u40 40) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3531,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z7605 u40 40),(R u65 Z34 65)⟩,⟨(R u84 Z920 84),Z4907,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1752,(R (R Z5644 u60 60) u124 124),Z1752,Z1752⟩,⟨Z2574,Z6743,Z2574,Z2574⟩⟩,⟨⟨(R u84 Z187 84),Z4162,(R Z7771 u40 40),(R u84 Z187 84)⟩,⟨Z1172,Z5059,Z1172,Z1172⟩,⟨(R Z2001 u40 40),(R Z5998 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2844 56),(R Z6848 u40 40),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1376,Z5230,Z1376,Z1376⟩,⟨Z2253,(R (R Z6322 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3319,(R Z7231 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z575,(R (R Z4748 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1503 29),(R Z5476 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6512,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3595,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7650 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),(R (R Z4934 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1820,(R Z5685 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R Z6767 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4219 u102 102),(R Z7808 u40 40),(R u70 Z290 70)⟩,⟨(R u56 Z1211 56),Z5102,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨Z2946,Z6870,Z2946,Z2946⟩⟩,⟨⟨Z496,Z4548,Z496,Z496⟩,⟨Z1406,(R (R Z5265 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2286,(R Z6356 u88 88),Z2286,Z2286⟩,⟨Z3395,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z612 u80 80),Z4774,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),Z5521,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2478,Z6552,Z2478,Z2478⟩,⟨Z3649,(R (R Z7449 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,(R Z7689 u40 40),(R u65 Z118 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4977,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1851,Z5745,Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z325,Z4350,Z325,Z325⟩,⟨Z1317,Z5133,Z1317,Z1317⟩,⟨Z2177,(R Z6202 u40 40),Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R (R Z7080 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z512,(R Z4615 u102 102),Z512,Z512⟩,⟨Z1445,Z5305,Z1445,Z1445⟩,⟨(R u109 Z2320 109),(R Z6418 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R Z7345 u40 40),Z3463,Z3463⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4823 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5554 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6590,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3725,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7527,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4122,(R Z7744 u40 40),(R u84 Z175 84)⟩,⟨(R u70 Z1138 70),(R (R Z5018 u60 60) u124 124),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 Z1917 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6826 u88 88),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4434 u102 102),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1353,(R (R Z5184 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u107 Z2231 107),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z3208,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4723 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1490 93),Z5447,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R Z6472 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3542,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3857,(R Z7610 u40 40),(R u1 Z39 1)⟩,⟨(R u84 Z924 84),(R Z4912 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1760 u102 102),Z5656,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2578 49),Z6750,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4178 u60 60) u124 124),Z7776,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1194,(R Z5065 u103 103),Z1194,Z1194⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6012,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6853,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z472,(R Z4519 u102 102),Z472,Z472⟩,⟨Z1384,(R Z5239 u103 103),Z1384,Z1384⟩,⟨(R (R Z2265 u43 43) u60 60),(R (R Z6330 u16 16) u80 80),(R (R Z2265 u43 43) u60 60),(R (R Z2265 u43 43) u60 60)⟩,⟨Z3328,(R Z7249 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z585,Z4754,Z585,Z585⟩,⟨(R u29 Z1507 29),(R Z5483 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6528,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3615,(R (R Z7435 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R Z7654 u88 88),(R u1 Z90 1)⟩,⟨Z988,Z4955,Z988,Z988⟩,⟨Z1827,Z5712,Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6774,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R Z4224 u103 103),(R (R Z7814 u40 40) u64 64),(R (R u70 Z297 70) u102 102)⟩,⟨(R u56 Z1221 56),(R Z5107 u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨Z2966,Z6878,Z2966,Z2966⟩⟩,⟨⟨Z500,Z4584,Z500,Z500⟩,⟨Z1410,(R (R Z5274 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6368,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3422,(R (R Z7304 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z616 u80 80),Z4802,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z6560,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3674,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R Z7705 u40 40),(R u65 Z128 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4988 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1856,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1856,Z1856⟩,⟨Z2742,Z6793,Z2742,Z2742⟩⟩,⟨⟨Z332,Z4370,Z332,Z332⟩,⟨Z1324,(R Z5140 u103 103),Z1324,Z1324⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R (R Z3023 u43 43) u60 60),(R Z7114 u88 88),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩,⟨⟨Z533,(R (R (R Z4639 u60 60) u103 103) u124 124),Z533,Z533⟩,⟨(R u84 Z1453 84),Z5420,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2324 109),Z6428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R Z7372 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u70 Z715 70),(R Z4830 u103 103),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1606,(R Z5561 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R Z6602 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,(R (R Z7470 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7568 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4138,Z7748,(R u84 Z179 84)⟩,⟨Z1148,(R Z5027 u102 102),Z1148,Z1148⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R Z5972 u16 16) u80 80),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u63 Z2807 63),Z6832,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4452,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,Z5210,Z1357,Z1357⟩,⟨(R u107 Z2235 107),(R (R Z6310 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4736,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1495 93),(R Z5456 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R Z6482 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3564,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3873,(R Z7641 u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z958 u20 20),Z4919,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4195,(R Z7798 u40 40),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5089,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨(R u49 Z2901 49),(R Z6859 u40 40),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z481,(R Z4524 u103 103),Z481,Z481⟩,⟨Z1390,Z5248,Z1390,Z1390⟩,⟨(R u107 Z2270 107),(R (R Z6340 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,(R Z7267 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z594,Z4758,Z594,Z594⟩,⟨(R u93 Z1527 93),Z5492,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6536,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3620,(R (R Z7439 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R (R Z7662 u40 40) u88 88),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),(R (R Z4963 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1834,(R Z5720 u102 102),Z1834,Z1834⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z305,(R (R Z4244 u60 60) u124 124),(R Z7826 u64 64),Z305⟩,⟨(R u93 Z1281 93),Z5113,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R (R Z6174 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2979,Z7064,Z2979,Z2979⟩⟩,⟨⟨Z504,(R Z4595 u102 102),Z504,Z504⟩,⟨Z1414,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u61 61),Z6390,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3451,Z7323,Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4810 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5534 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),(R Z6572 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3682,(R (R Z7457 u16 16) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,Z4075,(R Z7709 u40 40),Z141⟩,⟨(R u93 Z1070 93),Z4997,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R (R Z5789 u102 102) u103 103),Z1860,Z1860⟩,⟨Z2751,Z6803,Z2751,Z2751⟩⟩,⟨⟨Z347,(R Z4386 u102 102),Z347,Z347⟩,⟨Z1330,Z5146,Z1330,Z1330⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7145 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z537 u43 43),Z4654,(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,⟨Z3496,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z745 u16 16),Z4842,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5569 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6616 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3741,(R (R Z7475 u16 16) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7580 u40 40),(R u65 Z29 65)⟩,⟨(R Z905 u20 20),(R (R Z4895 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1729,(R Z5630 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6731,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4155 u102 102),(R Z7765 u64 64),(R u84 Z183 84)⟩,⟨Z1158,(R (R Z5048 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1996,(R Z5982 u88 88),Z1996,Z1996⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6841,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4462,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5219 u60 60) u124 124),Z1363,Z1363⟩,⟨(R u107 Z2239 107),(R (R Z6316 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4740,Z568,Z568⟩,⟨(R u93 Z1499 93),Z5462,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3575,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3877,(R Z7645 u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z967 84),Z4927,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u107 Z1800 107),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2602 113),Z6760,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z281 70),Z4206,(R Z7804 u40 40),(R u70 Z281 70)⟩,⟨Z1204,(R Z5094 u103 103),Z1204,Z1204⟩,⟨(R u109 Z2116 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),Z6864,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z489,(R (R Z4543 u60 60) u124 124),Z489,Z489⟩,⟨Z1395,Z5256,Z1395,Z1395⟩,⟨(R u107 Z2277 107),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3357,(R Z7277 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z605,Z4766,Z605,Z605⟩,⟨(R u93 Z1531 93),Z5509,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6541,Z2469,Z2469⟩,⟨Z3641,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4039 u60 60) u124 124),(R (R (R Z7666 u40 40) u64 64) u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z1030 84),(R Z4970 u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨Z1304,Z5127,Z1304,Z1304⟩,⟨Z2171,(R Z6186 u88 88),Z2171,Z2171⟩,⟨Z2992,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z508,(R Z4604 u102 102),Z508,Z508⟩,⟨Z1440,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6410,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,(R (R Z7335 u40 40) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4815,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5543 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3704,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4087 u102 102),(R Z7729 u64 64),(R Z162 u20 20)⟩,⟨(R u93 Z1083 93),(R Z5003 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R Z5809 u102 102),Z1864,Z1864⟩,⟨(R (R Z2781 u102 102) u120 120),Z6813,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4409 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1341,(R Z5158 u102 102),Z1341,Z1341⟩,⟨(R u107 Z2219 107),Z6278,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7169 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4664 u60 60) u124 124),Z543,Z543⟩,⟨(R u29 Z1475 29),(R Z5434 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R Z6456 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3505,(R (R Z7406 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z767,Z4852,Z767,Z767⟩,⟨Z1645,(R Z5590 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R (R Z6628 u40 40) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3760,(R (R Z7480 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30993 ok30993)
