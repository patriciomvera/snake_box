import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 828752495148138532) (lf 90117)) (node (lf 1026919682161262724) (lf 8264916047727113371672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806492703664571351088) (lf 963870384271835190) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852630117) (lf 1153059506604736582) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 9664225296) (lf 1044953867785797680) (lf 13624254603)) (node (lf 61026049810447) (lf 954848891231698972) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996941) (lf 131955623329876) (lf 5167996941) (lf 5167996941)) (node (lf 131957302050988) (lf 7305586271203111387150) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 29139004497941) (lf 12080021539) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 810742496027377708) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 1130538755930636302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134706416615604) (lf 9002839851673342902292) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1261056275853262868) (lf 1335420) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105565532897432) (lf 7896161322331974303790) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 129753513033766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8560262117887677497380) (lf 1597579)) (node (lf 3825606695) (lf 105563317338136) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 116561118134336) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 666609713886167052) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 89620399226904) (lf 7969876246530466807864) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 8855211861385427648542) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879004368910) (lf 123153759043680) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1080995317913796782) (lf 135249460641806) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525703317) (lf 963875879145463872) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 109962706092076) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 137998776008726) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 129752439291926) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 85771570872336) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 1080959576537169966) (lf 2056383) (lf 2056383)) (node (lf 123160135106716) (lf 1130531060959739942) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326247) (lf 108863999754296) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7305739406784581795878) (lf 13221666949)) (node (lf 15772016811) (lf 8855148809891132719132) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 109959619117128) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 7231862344203410636812) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 10469531676) (lf 9003056044246666379320) (lf 87420906365067)) (node (lf 62126769446957) (lf 8855256897381701435422) (lf 62126769446957) (lf 62126769446957)) (node (lf 102158438002440724053245970) (lf 891797947766325260) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084153393) (lf 8707691943194918322190) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 47830836387863) (lf 116553870311491) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 1008900882853265452) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 2056240) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457101795695841518534718) (lf 7305739397988488773654) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282651873420) (lf 774698309066784784) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107757) (lf 116560312827956) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450695256) (lf 129752774836272) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408183) (lf 118760544075846) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10268844167) (lf 3359103) (lf 1044936275599491120) (lf 10268844167)) (node (lf 130303739125901) (lf 100066027552796) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028807) (lf 117656066375756) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 8707691942095406694412) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473615) (lf 810742501865848876) (lf 9003074066341757288518) (lf 3288473615)) (node (lf 64324987412517) (lf 954849990743326750) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726246480931749908) (lf 1130494775464869902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 91269397528596) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 116559172304980) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 864786791067549742) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627771322520) (lf 16510050422) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141303352131776) (lf 101166076067876) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 319523) (lf 79173159321616) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 8265006136212335362102) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 135255500439656) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 1062939679261065252) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8264925054926368129048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 734172511369134104) (lf 1062977062656868400) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 117658213859356) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7315497029) (lf 123159664394326) (lf 7315497029) (lf 7315497029)) (node (lf 8523751535) (lf 9445408583757311688718) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004465157) (lf 98964502765620) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 810742499248603180) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130494775867523092) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7969885233938512265236) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 1032259) (lf 10268893333) (lf 10268893333)) (node (lf 516147) (lf 954858786836348974) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1130537657895387172) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 140748629475366) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 7046832165) (lf 7896161310237346398232) (lf 7046832165) (lf 7046832165)) (node (lf 97926681079912863791333380) (lf 117660629778496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 90169349013516) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 783712101566103580) (lf 9445615772429915291704) (lf 95118293049477)) (node (lf 3288719405) (lf 7822203200455068467230) (lf 3288719405) (lf 3288719405)) (node (lf 630801) (lf 1032316) (lf 630801) (lf 630801)) (node (lf 1974385) (lf 747675606690611214) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 1080958476085723180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 1044920335768289302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 140747555733526) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 7084261372214724771856) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 100067638165556) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 3440941) (lf 130854232637496) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 7305793449980110340134) (lf 4764917767)) (node (lf 26941055082509) (lf 774704906136551452) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 123158724870216) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960349040712) (lf 8781388846397831544844) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938927759) (lf 819744752982736926) (lf 9445831945212029468728) (lf 96217938927759)) (node (lf 7583703057) (lf 7896071241543333707806) (lf 7583703057) (lf 7583703057)) (node (lf 16309215443) (lf 1130531059214909452) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 8560181040999756775438) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832447049751) (lf 131948912148547) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 1080958477025542188) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438467608) (lf 13288824902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70927023841345) (lf 8781541974282720559126) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10551816850382935736334) (lf 95667175669776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 123157382692916) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 138005219033136) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440955) (lf 134153707094086) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490069637) (lf 3473791) (lf 891820483057057840) (lf 13490069637)) (node (lf 130304812884109) (lf 8265006121918684200988) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745221) (lf 123153758814284) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 9002893890470824935436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731948684) (lf 954857689941966892) (lf 9076870059731589120088) (lf 9731948684)) (node (lf 64325255864341) (lf 1008893186271871006) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237829) (lf 882790748645785614) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056519836713138) (lf 108861583835156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 105564793733166) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 17181925504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326211) (lf 127554355527716) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 7896107283534492270646) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 140753327095916) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 8560118002699601379364) (lf 1335429)) (node (lf 819750800901554310) (lf 7084360455804573614104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441906360) (lf 954868679756578880) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 819744752580083736) (lf 1099008059235991600) (lf 42334217707533)) (node (lf 96218744414351) (lf 1080949680798302236) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 1080981566769725526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324271) (lf 101164599672846) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657363) (lf 12215148598) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8855256905078282829868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1044920335634071572) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162423) (lf 90170020102166) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14563877015) (lf 6420151563962208682000) (lf 14563877015) (lf 14563877015)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130504672680280102) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 14496235568) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3309923) (lf 9445831934216913190948) (lf 1155205)) (node (lf 1333122668064718884) (lf 8855446045267516456984) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 117111478853765) (lf 1008911877969543232) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907479523466) (lf 864776894858919964) (lf 9002902921859335503928) (lf 774704907479523466)) (node (lf 4362477615) (lf 783713205037154334) (lf 4362477615) (lf 4362477615)) (node (lf 925793) (lf 738675560435449868) (lf 925793) (lf 925793)) (node (lf 7584211049) (lf 882783596853985294) (lf 7584211049) (lf 7584211049))) (node (node (lf 6641530511650192507012) (lf 107215269642304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 8855392013067104190508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1107970730551590934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 7231871356900223533078) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164980977407000588) (lf 711647914283483152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 107762541953072) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 108864805060676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3219847) (lf 9003056034351061729318) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 8855220867485170778140) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 13422805064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957033582820) (lf 972854491231944716) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 711647915559436422) (lf 954852741804097566) (lf 9445705851019532632132) (lf 711647915559436422)) (node (lf 12282405043) (lf 7896107270340352737310) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1130534357749841932) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 8707908115977032499214) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879251) (lf 1597516) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 15570526312) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926889525345) (lf 9002983967960930648086) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 1080962874937835572) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 1130522266074546232) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408193) (lf 129756868477016) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900803498022584452) (lf 734170311808974864) (lf 1098986069003108400) (lf 900803498022584452)) (node (lf 1062952877763674252) (lf 1008892084881031196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638012103) (lf 1015884) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 8781713105571002810380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 94568939765804) (lf 9003074085033454960744) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1080950780444147742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 972862741193359374) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300533) (lf 134150351650836) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7896026205551489900690) (lf 15033172035) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 137999715532836) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))) (node (node (lf 3557138469) (lf 7084252369413516525592) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 1008906378532192310) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 1044943975603830854) (lf 1925315) (lf 1925315)) (node (lf 3457359) (lf 140753863966836) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 8707745998485074772004) (lf 1335431)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 105561438388288) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 78074720927756) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098442) (lf 954870333587488792) (lf 1153052355081388080) (lf 81000834017453136398098442)) (node (lf 131404458746023) (lf 6420241643651337650206) (lf 131404458746023) (lf 131404458746023)) (node (lf 909327) (lf 1080987064193646688) (lf 909327) (lf 909327)) (node (lf 132507192090799) (lf 127552879132686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 105564055633984) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7896071249239915102252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 16845553686) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 107762206408726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007061) (lf 684626316519211024) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 1008901982364893230) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1130512369261789222) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 16375513136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 1044926379994775590) (lf 10000375941)) (node (lf 11745468587) (lf 10201563160) (lf 11745468587) (lf 11745468587)) (node (lf 1026930679425286276) (lf 12885934144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 130851279847436) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 954852741669879836) (lf 8707836081472738623544) (lf 25840603766799)) (node (lf 4362477613) (lf 810734802801426462) (lf 4362477613) (lf 4362477613)) (node (lf 7583932433) (lf 85221546786828) (lf 7583932433) (lf 7583932433)) (node (lf 62129722695729) (lf 1062927584633159694) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 117659287601196) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 16845684774) (lf 53332287348761) (lf 53332287348761)) (node (lf 70927023792239) (lf 1062931982679670806) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 103914386137229) (lf 774698305845559312) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 12080218164) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 118757658394672) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 130855037943876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 9076897053841562697766) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 98966515908636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 14227767372) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 1098955282677366796) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 9002983994349209714758) (lf 783713206178758790)) (node (lf 16308953267) (lf 1080950779504328734) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 10403037198) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 9445840929321540042766) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834823) (lf 1080980466318344259) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 15973179502) (lf 123709622493337) (lf 123709622493337)) (node (lf 141303419248833) (lf 9076897045045469675542) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552459918) (lf 7822284257551779889168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 7379562420672666271798) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 891820488761327684) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 140751984918616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109961364504708) (lf 79169938022416) (lf 1062958370958917680) (lf 109961364504708)) (node (lf 26941189349415) (lf 7896161312436369653788) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638143177) (lf 963886876812034132) (lf 15638143177) (lf 15638143177)) (node (lf 132507057823917) (lf 6051207674188580175886) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 11678277678) (lf 9445804952201567518828) (lf 14161436819)) (node (lf 99517816152213) (lf 783720898263105580) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 1130533258372415502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101521842143284) (lf 1044916484390125588) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 31337759301653) (lf 16107044931) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992472) (lf 1008901980485681198) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 107763280150566) (lf 3408145) (lf 3408145))) (node (node (lf 125906229436549) (lf 702645113209454616) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 8265096208204882935862) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293523) (lf 7969741127546529169444) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 891802890870849572) (lf 548869)) (node (lf 8412526040113556504708) (lf 94568200896536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 123157516910646) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 1044953871208480856) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 13087408144) (lf 1062968266563715120) (lf 11476787339)) (node (lf 61026049777679) (lf 954848891365916700) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 1080980467123880020) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307833233580) (lf 7969669057857863204878) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46731190542357) (lf 12080930868) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 8264952087519248678956) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 10403086356) (lf 1761367) (lf 1761367)) (node (lf 134706416484532) (lf 7969876226739257507860) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10330573028832560988180) (lf 1015875) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532881048) (lf 8265096203806836424750) (lf 105565532881048) (lf 105565532881048)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326231) (lf 130853024677926) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8707836070477622345764) (lf 1335443)) (node (lf 7046832167) (lf 109961363914776) (lf 7046832167) (lf 7046832167)) (node (lf 1613893) (lf 954868682575216704) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 8707529812508821061644) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 89620399243288) (lf 8707746009480191049784) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 94568603549726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 630857) (lf 16107143280) (lf 630857) (lf 630857)) (node (lf 131957436268718) (lf 140747018862606) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 99516071190661) (lf 1008911880586788928) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 954857684640301100) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1130511268676403222) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 130851950936086) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286299) (lf 702640715028725776) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 11677958190) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1062940781927301158) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 118759604551736) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8560118003799113007142) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 7896161336625625464904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 7305649320498383061004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387275) (lf 13087506460) (lf 9445777902016500924472) (lf 96216999387275)) (node (lf 62125695672337) (lf 100066161770526) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 1130512367516958732) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 8781478919489890746382) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447000599) (lf 116561319460940) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 1008900882987483180) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 12349300792) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105473) (lf 7969822184643240591382) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 7084333429808762830864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 8265105214304626065460) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490649) (lf 138004547862576) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490069639) (lf 3383707) (lf 1062950674377408560) (lf 13490069639)) (node (lf 103915460010125) (lf 819740902410338332) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 1080987063388209228) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 9002839847275296391180) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473613) (lf 864785697394393132) (lf 9076897071433748742214) (lf 3288473613)) (node (lf 64324987412501) (lf 8855401012569777553438) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 85221681004558) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 9932505108) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 116556554731587) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 7822284274044454305838) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 16509788278) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 107763145932836) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 352291) (lf 116557896908816) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 105565330604086) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 140753058660456) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1071946878650023972) (lf 1106053)) (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 12214829110) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1099005862830047336) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 702645109250031640) (lf 1099005860212703280) (lf 42333143932939)) (node (lf 91277957943850287122169870) (lf 123155772080156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167947789) (lf 1008923972597448790) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574767) (lf 90169483231246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 864791194952532022) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 810742499382820908) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 85222083657748) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260759) (lf 9002983966861419020308) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 101715094462613) (lf 1597566) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 954858786970566702) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130538757407031332) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 12348489776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 9445777891021384646692) (lf 4630618117)) (node (lf 7046897701) (lf 8265096191712208519192) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115941660810297348) (lf 963875881829974080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631))) (node (node (lf 6346382602072256233604) (lf 810737553593761820) (lf 7969885253729721565240) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 8264925058224903012382) (lf 35737416622125) (lf 35737416622125)) (node (lf 794697) (lf 698136016963354636) (lf 794697) (lf 794697)) (node (lf 62129856946281) (lf 8560036925811680657422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 11543347244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1071941933532561430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 8707601875600417259542) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 7822131135164449013776) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 864790089602433076) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130537658029604902) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 134152767569976) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 8560181054193896308774) (lf 4765048839)) (node (lf 59926672416805) (lf 783712102170083356) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023044231) (lf 131954818023496) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 828739301008605196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911371) (lf 864780749256523806) (lf 9002902928456405270596) (lf 96217938911371)) (node (lf 62126769446929) (lf 8265006123018195828766) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 1062934733606715404) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 9076689875064563744782) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 622627) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 11543740460) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 16845946950) (lf 123709622509781) (lf 123709622509781)) (node (lf 70927023743073) (lf 9076689879462610255894) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10551960965571011592206) (lf 783705508455759888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 1008905280899776564) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 140747891277872) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 135253218738246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490135173) (lf 3506559) (lf 972885277557686320) (lf 13490135173)) (node (lf 846771849111306380) (lf 105563585773596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047159881) (lf 16107044940) (lf 7047159881) (lf 7047159881)) (node (lf 68727060930637) (lf 9076680866765797359628) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 1080958476085649452) (lf 9076897081329353392216) (lf 1204243)) (node (lf 64324987297813) (lf 1008893186406088734) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 1130511268139532302) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 118757188632596) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 14362894422) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 864786794422992942) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 129753378816036) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547)) (node (lf 3375437) (lf 135255903092846) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 8707691955289546227748) (lf 1597573)) (node (lf 1035927981531652258) (lf 8264952076524132401176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 963875879145537600) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932933) (lf 864780748853870616) (lf 1153051255569743920) (lf 42333143932933)) (node (lf 131403384971431) (lf 1080949680932519964) (lf 131403384971431) (lf 131403384971431)) (node (lf 614471) (lf 14362312790) (lf 614471) (lf 614471)) (node (lf 8523735143) (lf 107761669537806) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516071190675) (lf 13087719478) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 100067101294636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1130531059751780372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 91269531746326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007063) (lf 6641512492847125954576) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 963865986225324078) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 882796796832153638) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 15570108464) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3342691) (lf 828753594659766310) (lf 1220741)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 1008911878103760960) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 108861046964236) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907278172292) (lf 900827138327379996) (lf 9076689898154307928120) (lf 774704907278172292)) (node (lf 3288719377) (lf 8264952079822667284510) (lf 3288719377) (lf 3288719377)) (node (lf 794641) (lf 1130493675819008012) (lf 794641) (lf 794641)) (node (lf 7584210993) (lf 891790796242944014) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822122132367603810436) (lf 109964249628744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 116559775957036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 11007123492) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 8781397859094644441110) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020038606868) (lf 711647914417700880) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 109963242962996) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 138001863180336) (lf 1040479) (lf 1040479)) (node (lf 3506479) (lf 118760409858116) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1630343) (lf 3375485) (lf 9445777892120896274470) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 95667980976156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 963886874261880908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1044912086343614476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783705509597364358) (lf 1008895937332641822) (lf 9003074065242245660740) (lf 783705509597364358)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 1130537656284774412) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 9003074035555431710734) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87421443301511) (lf 10939760716) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 16846225512) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926889525313) (lf 9076843001849941131286) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 855771350710796430) (lf 7084369458605781860368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 12080611380) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181)) (node (lf 3473729) (lf 130856380121176) (lf 3473729) (lf 3473729)))) (node (node (node (lf 109960827551876) (lf 734173610343907344) (lf 1153029265336860720) (lf 109960827551876)) (node (lf 8707709974640019669132) (lf 10469605404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 1032268) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016824881924623630630988) (lf 9003074034455920082956) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 900815593925050414) (lf 9445795942803289505896) (lf 14161191059)) (node (lf 101716973740197) (lf 10604216350) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 1044920335231418382) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 135249863294996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 15033983072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 900815591442022446) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 140748495257636) (lf 3195149) (lf 3195149))) (node (node (lf 6778429477) (lf 8264843990133075312664) (lf 6778429477) (lf 6778429477)) (node (lf 1581121) (lf 1080963973643862070) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130531063107223622) (lf 1925283) (lf 1925283)) (node (lf 3211601) (lf 140753998184566) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 9002893903664964468772) (lf 1597575)) (node (lf 3288653861) (lf 819738703387082776) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 105561572606016) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 7305550241306580729868) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136398098436) (lf 10939990040) (lf 1153055653616320560) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 5033746447) (lf 1080987064327864416) (lf 5033746447) (lf 5033746447)) (node (lf 132507192058031) (lf 129751902421006) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 105558217089088) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8265006130714777223212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 738675561106538518) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 108861718052886) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14564139161) (lf 6641530507245635469328) (lf 14564139161) (lf 14564139161)) (node (lf 1564851) (lf 1008901982499110958) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 972868789379727398) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 16509747248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 1098969576328527910) (lf 11074117765)) (node (lf 11611234443) (lf 10201579544) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 954873077803089992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080514063) (lf 1080949679992627228) (lf 9076770962947600744504) (lf 2080514063)) (node (lf 3288702993) (lf 7379517371482252951582) (lf 3288702993) (lf 3288702993)) (node (lf 12396716473472743178256) (lf 137998104920076) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8657969261) (lf 1071934784022118414) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822230220957885309060) (lf 109964250021960) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091735) (lf 963864886713696300) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 393243) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457138711704186634747998) (lf 1071939182068629526) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 846763051944411276) (lf 7822194185559232315408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 98964368621620) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 138003205521456) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 134153572876356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 9445831935316424818726) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 7084369465202851627036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964805) (lf 116556554731596) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 1152998479011119116) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 89620801880094) (lf 9076770970644182138950) (lf 1187857)) (node (lf 16308920467) (lf 10603823134) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 16845488142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896947) (lf 82473304375316) (lf 7986896947) (lf 7986896947))) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 8264961095818015064110) (lf 1515577) (lf 1515577)) (node (lf 123709622395033) (lf 16846274670) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248944352) (lf 9445840933719586553878) (lf 17248944352) (lf 17248944352))) (node (node (lf 8191210140077751713934) (lf 105562780467216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 864791189114060854) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 129757942218856) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006739467) (lf 107212048007184) (lf 1071965570347876400) (lf 1006739467)) (node (lf 26941189316623) (lf 8265096193911231774748) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258756) (lf 123159530176596) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131957302051044) (lf 6124994650483552600078) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 9445840982098098176110) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 8264925065921484406828) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 1071941932995690510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 1062930883168043028) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48929945346069) (lf 16107724912) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897460) (lf 1080959575597350958) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 108862791794726) (lf 3457297) (lf 3457297))) (node (node (lf 810742502000967812) (lf 8264852997332330070040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806492703664705601592) (lf 116560447045686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8560036937906308562980) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 972867685371478052) (lf 155659)) (node (lf 1368103) (lf 774702707113295896) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 1008906380411404342) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 1130531064315183192) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 89619862355984) (lf 1108004263508508720) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 8265105201110486532124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 14228095060) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302001836) (lf 8781325797102559870990) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 46730922074117) (lf 12080144436) (lf 46730922074117) (lf 46730922074117)) (node (lf 101716973625493) (lf 8855247897879028072492) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 1130493676355878932) (lf 48934106587207) (lf 48934106587207)) (node (lf 1103514964915290292) (lf 8707745989688981749780) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261056277933662230) (lf 1597564) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 516157) (lf 8855392014166615818286) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3408225) (lf 9002983975657512042532) (lf 1597587)) (node (lf 7046897703) (lf 1080947480969445400) (lf 7046897703) (lf 7046897703)) (node (lf 46734412161093) (lf 8265105220901695832128) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 6124994649384040972300) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 734173611149213724) (lf 8781532985775163473976) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 774706005648179230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794701) (lf 16107159664) (lf 794701) (lf 794701)) (node (lf 131957436235950) (lf 738668407435853838) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117108257235077) (lf 1080969471201927232) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258007) (lf 963864884029259820) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 891797948437413910) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 134150485868566) (lf 1024123) (lf 1024123))) (node (node (lf 1302683) (lf 6420178585559972954128) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 11677974574) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (node (lf 3457321) (lf 127555697705016) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 8707691956389057855526) (lf 1543626759)) (node (lf 1417261) (lf 774704902915325980) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 116561655005256) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 7969732107153134878732) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 89620667678748) (lf 8781713129760258621496) (lf 87420906365063)) (node (lf 4362477585) (lf 864777994974527518) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 1130522263121756172) (lf 16309199059) (lf 16309199059)) (node (lf 8657969201) (lf 9002839848374808018958) (lf 8657969201) (lf 8657969201))) (node (node (lf 30238650327059) (lf 117653516156995) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 13154607172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70927023841393) (lf 9076626829067826954262) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1302559) (lf 783705505100316688) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 138004682096688) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359035) (lf 129755660517446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490135175) (lf 3408255) (lf 1071957873766367280) (lf 13490135175)) (node (lf 130304812884133) (lf 864776895462899740) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286981) (lf 15033172044) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023324234301610) (lf 7969876222341210996748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225005488064806924) (lf 94568939356204) (lf 9445840960107865620550) (lf 1225005488064806924)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 137998239137806) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 116559172321364) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 7896071250339426730030) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 16846340214) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 108862657576996) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 954842294296150032) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 864791192335286326) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 130857722298476) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1098968476816900132) (lf 1138821)) (node (lf 127005875364007) (lf 783709906368053272) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 12214845494) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 734173610880778264) (lf 1153049056546455600) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 1008892086894460956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315496973) (lf 131955757547606) (lf 7315496973) (lf 7315496973)) (node (lf 7584210991) (lf 91268994875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840614172431630340) (lf 954863187500105782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 819749695282135084) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 137998641790996) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975260727) (lf 9003056024455457079316) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 119307280507029) (lf 10939777148) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 8265105211006091182126) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 91269867372582) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 13153894448) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 8781713118765142343716) (lf 4630683653)) (node (lf 7046897713) (lf 116558433779736) (lf 7046897713) (lf 7046897713)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 9395634188) (lf 6912794663) (lf 6912794663))) (node (node (lf 702640716170477700) (lf 810733699330375708) (lf 8707755016679445807160) (lf 702640716170477700)) (node (lf 26941189365777) (lf 8855220868584682405918) (lf 26941189365777) (lf 26941189365777)) (node (lf 925769) (lf 1130481581190922252) (lf 925769) (lf 925769)) (node (lf 7584211053) (lf 9445480641351349747726) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136348821) (lf 105564056043584) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 94566456328236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1130534358420930582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 70926889558125) (lf 9002749780780306956310) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537050976269) (lf 8855148803294062952464) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 7822284277342989189172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1130538757541249062) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 135252279214136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3449251) (lf 9076689888258703278118) (lf 1171591)) (node (lf 59926672416781) (lf 7822203199355556839452) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 1080973870188331080) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388489) (lf 882782497342357516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 8707836088069808390212) (lf 96217938911367)) (node (lf 3691421747) (lf 8855301933377975222302) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130533258238197772) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 8560262105793049591822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301523) (lf 1335372) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 11543756844) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764553) (lf 14496784472) (lf 119311441764553) (lf 119311441764553)) (node (lf 70927023743041) (lf 8560262110191096102934) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10551960982613777399830) (lf 7822230214356251344912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 1008905281033994292) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 140754333728816) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 140750776959046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490135185) (lf 3539327) (lf 1044942872669356080) (lf 13490135185)) (node (lf 1062952877763674276) (lf 864776898818342940) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13490512069) (lf 131949717749836) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 8707754992490189996044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675923) (lf 11544059948) (lf 9445840970003470270552) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 131951999451166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 891797947900542990) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415253) (lf 127553281785876) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6715326495144419672198) (lf 15033172003) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 900815588086579246) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 130852890460196) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 9664692240) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 954863182198439990) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 972886381565771846) (lf 1892515) (lf 1892515)) (node (lf 3457357) (lf 140753461313646) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 9445561718239270469668) (lf 1138823)) (node (lf 1035923583015338118) (lf 98966247473176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 1008911876090331200) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1108019656671526939) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 89620398833688) (lf 1099009158747635760) (lf 42334217805837)) (node (lf 131403384971407) (lf 10469998620) (lf 131403384971407) (lf 131403384971407)) (node (lf 909383) (lf 14362329174) (lf 909383) (lf 909383)) (node (lf 69826438291503) (lf 108861181181966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235091) (lf 100066497904694) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 864785691555921964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1130537656821645332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 10066722838) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12416393365) (lf 7822104113566684741648) (lf 12416393365) (lf 12416393365)) (node (lf 1548459) (lf 8855446057362144362542) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130511269750145062) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 15838576688) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1351813) (lf 3211625) (lf 891803990382477350) (lf 1351813)) (node (lf 3154485291) (lf 1008889887871205400) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276696404162) (lf 131954281152576) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523460) (lf 85767007789084) (lf 9445624779629170049080) (lf 774704907479523460)) (node (lf 7583703087) (lf 98966650126366) (lf 7583703087) (lf 7583703087)) (node (lf 925713) (lf 747682759690207244) (lf 925713) (lf 925713)) (node (lf 70926084186217) (lf 972855590743572494) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957885309074) (lf 1080973874818842696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 8265105209906579554348) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 16845668388) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672121417788) (lf 882787994900496406) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020038606860) (lf 6420241635954756255760) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1008905279020564532) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 108862053597232) (lf 778271) (lf 778271)) (node (lf 3277107) (lf 127556503011396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 9003083055948826001446) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 7084360458003596869660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 1008922871206674508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582792) (lf 1062926485121531916) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 783713206245908618) (lf 10603487262) (lf 9445840959008353992772) (lf 783713206245908618)) (node (lf 16308936883) (lf 963857187447865374) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 698140415144149006) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 9445804900524521013262) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985504407) (lf 8322121795) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 7084369475098456277038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441666201) (lf 15838961772) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926889394241) (lf 9003083047152732979222) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999886538786652302) (lf 7822239221555506102288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 12080627764) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 1130534360702631992) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 134154915053656) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109961364422788) (lf 864780748316999696) (lf 972886377069330480) (lf 109961364422788)) (node (lf 1062952877763625100) (lf 85770229088284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564270277) (lf 8456732748) (lf 14564270277) (lf 14564270277)) (node (lf 110016382146554406048989228) (lf 81373390077966) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 95668450983982) (lf 9445804950002544263272) (lf 12013723795)) (node (lf 101716973740181) (lf 10604232734) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781667380) (lf 140747421515796) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7896026205551489900678) (lf 123156242071648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 954858784151928878) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1130504672546062372) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 11140464678) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 85772107743256) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 12214435894) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 1062958374113345606) (lf 1990851) (lf 1990851)) (node (lf 3244369) (lf 747687701318516772) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 8560181053094384680996) (lf 1204363)) (node (lf 3825524773) (lf 7822284261949826400280) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 7969633027961332547596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321394720907) (lf 10201096216) (lf 1153056753127964720) (lf 86321394720907)) (node (lf 855780147877691534) (lf 774706002426953758) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449698319) (lf 15033401440) (lf 7449698319) (lf 7449698319)) (node (lf 131957436268774) (lf 130851414065166) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 86321931657349) (lf 107215269232704) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 747682760361295894) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 118757322850326) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972878684850667668) (lf 7084252365015470014480) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 131953073193006) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1130522264866586662) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 17180917808) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 1107976775717486630) (lf 13221601413)) (node (lf 15772000427) (lf 6420178592157042720796) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276495052932) (lf 1080973869248512072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 135249326424076) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 1080971123422527516) (lf 8707908139066776682552) (lf 3154255887)) (node (lf 7583703085) (lf 819741998700740638) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 882790748511567884) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 1152999578522746894) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 109964250038344) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8855446056262632734764) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1269808) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457138711704186634616894) (lf 1107967979624464406) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990878240020267148) (lf 8264916043329066860560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107765) (lf 98964502839348) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 127553751547952) (lf 14967038111) (lf 14967038111)) (node (lf 3506485) (lf 135253084520516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 891813885987192880) (lf 13355901063)) (node (lf 95119232770189) (lf 819740899189112860) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 116556688949324) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 7231952416195958210572) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 89620801896478) (lf 8707908146763358076998) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 86869740716062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 738675560569667598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 675621311187435540) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638552) (lf 16846323828) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17248944320) (lf 91270471270436) (lf 17248944320) (lf 17248944320))) (node (node (lf 1335331) (lf 109960827043856) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 7822284278442500816950) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 972885282054144068) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 130857453863016) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597722763) (lf 1080943082922860560) (lf 1107994367903711280) (lf 9597722763)) (node (lf 61026184060967) (lf 8855392004271011168284) (lf 61026184060967) (lf 61026184060967)) (node (lf 630859) (lf 1008922873085821012) (lf 630859) (lf 630859)) (node (lf 1080994218402152620) (lf 675618012652552206) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 95668451393582) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 8855220876281263800364) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 1130534357884059662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 1098959680723877908) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846103) (lf 131952335093872) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992472) (lf 11677564974) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 3178773) (lf 118758396592166) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631049378) (lf 86871619387416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806492703664705601584) (lf 8855401025763917086774) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315726437) (lf 1107994370387132486) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 9002758795676143108132) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548883) (lf 3424599) (lf 1044925280483147812) (lf 548883)) (node (lf 3691372583) (lf 783709903146827800) (lf 3691372583) (lf 3691372583)) (node (lf 106115624304824) (lf 1008906380545622070) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 89619862372368) (lf 1153040260453302320) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 8855401011470265925660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710733) (lf 14228111444) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 9076473702282449567758) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 98966986276916) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 747682760227078164) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705476960436) (lf 9002893894868871446548) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1261056277933662228) (lf 1335422) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 499755) (lf 116559910174766) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 135251071254566) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 8707908128071660404772) (lf 7158066364012550996100)) (node (lf 3825606693) (lf 10201169944) (lf 3825606693) (lf 3825606693)) (node (lf 97926681115943860034904130) (lf 8855401031261475225664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 675616913140924428) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293082253) (lf 783715955829489692) (lf 9002893914660080746552) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 7084333437505344225310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925773) (lf 131949852065904) (lf 925773) (lf 925773)) (node (lf 131407344877742) (lf 8781388847497343172622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136316053) (lf 12886237248) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 1008900880974053420) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 1130512368188047382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 135249997512726) (lf 1040507) (lf 1040507))) (node (node (lf 1269907) (lf 6715326490739862650896) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 8264961099116549947444) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 1071947981182058534) (lf 794719) (lf 794719)) (node (lf 3375405) (lf 129754720993336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3162487) (lf 9002839861568947552294) (lf 2617434119)) (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 118210990497927) (lf 117661166649416) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161865) (lf 8707601870102859120652) (lf 7584161865) (lf 7584161865))) (node (node (lf 96216999387271) (lf 85770363232284) (lf 9076897063737167347768) (lf 96216999387271)) (node (lf 7583834161) (lf 7822284265248361283614) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 1044920335097200652) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 7969885230639977381902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371463) (lf 131952334995532) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 1080958476891324460) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691760790363645214744) (lf 16845930564) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70927023841377) (lf 8560181045397803286550) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 34636696838159) (lf 7822203192758487072784) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559213) (lf 963869284760207412) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 138005084799024) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 130855172161606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268844165) (lf 3441023) (lf 1153022668266995760) (lf 10268844165)) (node (lf 130303739076749) (lf 7822284264148849655836) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 123153624596556) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 107213927055404) (lf 9076843038133824847960) (lf 9731956877)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 1130504671069667342) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 14362632278) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 8265006131814288850990) (lf 3825655833) (lf 3825655833)) (node (lf 1007711) (lf 17181139072) (lf 1007711) (lf 1007711)) (node (lf 3293443) (lf 118758262374436) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 117657408552976) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 864791192469504054) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 135255768875116) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1153011673150652452) (lf 1204357)) (node (lf 127005338427527) (lf 783709906502271000) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 109964048269376) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 1153059508886437992) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 810737553325326360) (lf 1071986461069115440) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 131951865233436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 1080981566635507798) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 9529851918) (lf 8523735147) (lf 8523735147))) (node (node (lf 83418980840616371454885892) (lf 1080963977066709046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 1130504671472320532) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162455) (lf 9076897043945958047764) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12416393367) (lf 5756068777307456864272) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558540946620442) (lf 8855401021365870575662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 137999849750566) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 13288128560) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 9076897052742051069988) (lf 4630814725)) (node (lf 1333096279248781348) (lf 117657945423896) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 101164465455116) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 864780749122306076) (lf 8781541992974418231352) (lf 774698310208405636)) (node (lf 62125695688749) (lf 95668115193886) (lf 62125695688749) (lf 62125695688749)) (node (lf 598033) (lf 10403020812) (lf 598033) (lf 598033)) (node (lf 62129856946225) (lf 828740400520232974) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 105561572532288) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 8265096202707324796972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 1130537656955863062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558077) (lf 747680004737122326) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237020685) (lf 86871082516496) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 138001057775664) (lf 8523604055) (lf 8523604055)) (node (lf 3408175) (lf 140749837434936) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8560262118987189125158) (lf 1237127)) (node (lf 59926403915789) (lf 8264925057125391384604) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 13422788680) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461640) (lf 891789696731316236) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6420178585566483398790) (lf 89620801486878) (lf 9002983993249698086980) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 1071941932861472780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 9076770939857856561166) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615582834835) (lf 622659) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 94566456721452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 16846094424) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023611969) (lf 8781623039076013375510) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10551960982613777399822) (lf 8264952072126085890064) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 131953475846196) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 1130512370469748792) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375425) (lf 127557845188696) (lf 3375425) (lf 3375425)))) (node (node (node (lf 83572548485252) (lf 1335363) (lf 1062957271447273520) (lf 83572548485252)) (node (lf 1062944631225090188) (lf 109961632350236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564270279) (lf 131949851967564) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 8707836057283482812428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 94568939749420) (lf 8781713156148537688168) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1080950780309930014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 1130512367651176462) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329300565) (lf 129752305074196) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7895918115861830975622) (lf 15033720928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 8855337970971087274030) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 90170355744804) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 134151425392676) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 9664708624) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 963870381587398710) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1130522267014070342) (lf 1990891) (lf 1990891)) (node (lf 3408207) (lf 135256305746036) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 7305793448880598712356) (lf 1204359)) (node (lf 1035927981061849222) (lf 810731504132325400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 12885524544) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 5534662810227242549260) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 954852741401444376) (lf 1108016358136594480) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 10470015004) (lf 105015105872015) (lf 105015105872015)) (node (lf 581647) (lf 131956428636256) (lf 581647) (lf 581647)) (node (lf 8523735087) (lf 118756785979406) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626131) (lf 100064014393398) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7822284272944942678060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 10403102742) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 101165136543766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14563877013) (lf 83572547584016) (lf 14563877013) (lf 14563877013)) (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 891803996086911014) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 15972810800) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3228009) (lf 972868784883105830) (lf 1613957)) (node (lf 7181033515) (lf 131951596797976) (lf 7181033515) (lf 7181033515)) (node (lf 954873085387358340) (lf 12885917760) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 129751768203276) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 107212853313564) (lf 8560262128882793775160) (lf 1171471)) (node (lf 35737416622097) (lf 810734802667208734) (lf 35737416622097) (lf 35737416622097)) (node (lf 5167980561) (lf 1130494775330652172) (lf 5167980561) (lf 5167980561)) (node (lf 7584194665) (lf 1044913185855242254) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822230218758660702340) (lf 13422362691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669491) (lf 8855401020266358947884) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 11141341222) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852565098911132447113276) (lf 891795194289455126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 7084324422609508073488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 1080962874132234292) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 138001997414448) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 129755526299716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 9445804913718660546598) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 8264952078723155656732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 1080980466318344268) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 1071933684510490636) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 783713206245908614) (lf 10940039198) (lf 8560262136579375169606) (lf 783713206245908614)) (node (lf 12282388627) (lf 1008893184392658974) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 1130485979371716622) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 9076897040647423164430) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171548823) (lf 10939777100) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 819750794793762862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 16846258284) (lf 123709622493385) (lf 123709622493385)) (node (lf 70926084087873) (lf 9076870023447705403414) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 999903581552459926) (lf 100065222246416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 98964503232564) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1130537659237564472) (lf 843843) (lf 843843)) (node (lf 3522881) (lf 135254426697816) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109961364504710) (lf 864770297789153296) (lf 1044943972181000240) (lf 109961364504710)) (node (lf 1433647) (lf 85770363306012) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 117661971955796) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873069) (lf 82472901722126) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 107214061273134) (lf 9445831971600308535400) (lf 14161207443)) (node (lf 134702591025331) (lf 7084333445201925619756) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 1062934733740933134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724904574675183108148) (lf 9002758786880050085908) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1253401) (lf 123156242088032) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 963865983540887598) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 882795697320525860) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 101166210285606) (lf 3375377) (lf 3375377))) (node (node (lf 125906229502117) (lf 702645113075236888) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 100063880249398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 1130533262130511942) (lf 1990819) (lf 1990819)) (node (lf 3293521) (lf 6789149506826970382372) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 8707755005684329529380) (lf 1335435)) (node (lf 7046750245) (lf 8265006119719660945432) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 13087473688) (lf 7305793459875714990136) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 8264916051025648255006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 15033417824) (lf 7449665551) (lf 7449665551)) (node (lf 1080995317913796782) (lf 134149948997646) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339658901) (lf 954868679756505152) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 900814488574951468) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 85222217875478) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 127553416003606) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 237595) (lf 7822122127965194256400) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 1080959576402952238) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1044926383417786406) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 107764488110136) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 1153012772662280230) (lf 11074183301)) (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 13422395464) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 140746884644876) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 10940022812) (lf 8781695115361749106744) (lf 3154370575)) (node (lf 35737416605713) (lf 8264961087021922041886) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1130511268005314572) (lf 5839167571) (lf 5839167571)) (node (lf 8657969257) (lf 7305739393590442262542) (lf 8657969257) (lf 8657969257))) (node (node (lf 30238650343447) (lf 116559171977292) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1007664) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186097745982) (lf 1153003976569258006) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990895282651873428) (lf 94567664025616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 8265096207105371308084) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 138004279394352) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 140750642741316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 972878680487821360) (lf 13356032135)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286983) (lf 14362001484) (lf 5973286983) (lf 5973286983)) (node (lf 15906726059) (lf 7969822179145682452492) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973581) (lf 783720904101576748) (lf 9076843028238220197958) (lf 1140973581)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 747682759824424974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 90169885884436) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 819750798149206062) (lf 3825655861) (lf 3825655861)) (node (lf 977398781112287384) (lf 16509747227) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17248813248) (lf 11006246948) (lf 17248813248) (lf 17248813248))) (node (node (lf 303139) (lf 9664299024) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 7896071254737473241142) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1130522266879852612) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 134155988795496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 10939924496) (lf 1153030364848504880) (lf 11476770955)) (node (lf 61026184060943) (lf 116558702215196) (lf 61026184060943) (lf 61026184060943)) (node (lf 128656485138570) (lf 1008922873220038740) (lf 128656485138570) (lf 128656485138570)) (node (lf 1080994218402152620) (lf 6789077437138304417806) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004465171) (lf 954862087988478004) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 95669054717996) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1107970730014720014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 1153002877057630228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48932092846101) (lf 131949717749827) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717040857240) (lf 95665967956014) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 127554489745446) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284114751620) (lf 711652312464211992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806492703664705568816) (lf 117659958689846) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258181) (lf 1130538759688732742) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 9445480653445977653284) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p32908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ea92bc78b0f2d495612083aca4a3010492852538c6a46ea928c4730875493e20a86290a0e110a3f4c7e9249e192228ec5ef0d4d146628e85190b05493e4108838a49b17bc37f452f88261814269842a8a5b14b42ba852ea32b017c8ca524b898614aa924c4d50855491e30b84ef23b91a9620d86a4a48b18a42888442a4870644920c04f00e90d5e31e805308a50d561aa839b06ad48fe01880e70e4548f63058652a4771bfc16a8684a473003c005816ca46f002c0b7444d883a113291ac47900ed0c6e02c8450862f0c6c1c98316a467068439385a907ca1cf488681cca463166c917c5b90b9145c602f9170a45b055c2de852aa45704842cf84fa82eb00c40378015015d05c60ba801702e148a61b49222a44f3fc47b982eb1de948960f3803b03f5488e50a836f17613b6e76d8eeb1f4605e478e4edba4463b940be8edaa44705fc0bd8f16a44303bc0984e539ca61ac472b521f8de629fa383c59b0e07155c2e446858e0e178438146818d0a177c340521d8e4a165404891c50ce2095c42d87ab90861eaa42ac75d0b9d1ebe145885510ae1eba34fc65b0d3d486e36e86170e0107661cb83910b76076219ec33d066e0eb210cc3ef07e2086290cc3ed069d485e077816ea42b17742ef869ea2430a2c3939120a4270244538521181de04da907c65b0d05480e03e80d28e4701f4057471f8e3e17a439141198232480a906c63f0431482e1f491848ba3106c2cd843c8b9f17442b585cea41321b43e5c38f0fb21f2a903c32d240b219c3e1c84d0f85480e2cf83fea4030d0c29441c1834607028ffc5bb0b9147f603e80aca3f706a40d180aca3f3131437451f780fa03428fac2f5026147ce0f5823b004d47c61f48406a3df00642fc51ed882a012c2214845908221128f5c2d1075947a60208132a3cf07a431d85f8a3cb03dc28c84cea3c718ec02882148fef20843fb4e3b81c638ea8f0c017003a03426ebc23905390b966eb82e51a29477e42c87ff909a1ffa8eec41b08ea00dc21d51db8c5e19428ecc3d507f110a62098428a3af213c3f251d5a3aa475c7bf821b1ed1475e11482231eb947567af8f93043e3dd28e9c04f00e11cc63928730a3a314c42af51cd8e5247328e7c4130bfe119c21451cd8dbe160a8e5c2390106033a70cc0e301c2386205ac0ef026502c6058800d0169443e1f7910ea39306841ee813f0399471e0d083e1017e073a8dac3d5236947161e086710e69470e41388290fa9075e0d281d688231d1464f413b827630cc6168745186104ee09d8c9b0e92326209dc74d0ea6328209ac135001e04ea207c1e7006a1864183820080f310441c8840e80ef01e40058076a383010421b445580ba11528dfc86110451e1e426878688ab1074292863d08a946f63068434a37707a419f8216a3730b641d651b785a20d428dac3b707f946ce00e816ea36310045398091148d46be0778172a20b1d3488251ad8836079c0218026a357184c21a51a98c2610f28d3c23904d533ee67e8cfb0b05469630d804308711f8e41087e2a34718cc8cf51a181e20eb2043c1a9010d20464208810a2df02140684795a2de1e52227c41d089d467e20e8450a33b18e4320829ea32b10748ca519b85f618643708704a31346243ca51998d0e0a8a8cbc65b0d3946563208450a32718fc10b519183d208628c7c0f502d94636077816c8f2316743c8518b879e06fa8c4c8631045461e0958119004d049608a8125004d461611c82a2837f167c0df51838c7a460620e8454a2ff10743208454a2fb07a43208218a2f70f242065179878e10228bbc7df0eeb21243ba516d834645b28bac7e10eff21043bf483d909220f28b9c6dd0dfd1f7642887dca2e3190410b4803907a21243ef47f190c6200a3b6c76d0fe145be4318852901320a4404476b8ed6201a8b6c3c9038145ae1e39146a2d3151c8b3c7dd10a2203a8b2c7dd10a220d28b1c1a5035203428b0c7bb109a21628afc6370d39457611c829e8caf177438e46558caa177432b515b8bd217bc34e51598bba177c34e51578ede21728aac0890cce451a8a9c6370e3944d61df9134a2a32184429473b8e4e16cc344873aa29f0f1c203514d86ee44228a5c3a3054d45260f581ed0759451e11c8270a20b1c9c3449104a2471c948915145809a01cc00680d0a28744b41fd51418fa21e2e42b878aa27f44b41fc513d819a07623dcc8570f7144ee20f84210b0544e625f8514a26f03f437584faa26b16643368734a2670b44898c23907960eb2897c19f0b3206ca896d1150fa144ae1e6811f07fd44a61e58270a24f07040de83cd026d44961038f74a2471664399510f834a05540eb46a58c2e10ea351c6a30bce1a9206bc0bb221d035606a801501ad1f5e43683f90ee31dc43eb51218e7e447e43487b190861ec288ec3e90eb91eb643187aca23703bc0135119834a076288bc4c309f5445642b8854a21f1c9c88751138f9e44464318794a21f16d40d0868907ca1cfc0e7910d90d61e76414879c90c3218c430510b811209c2884c3c5080d441e1e5826ca20b0f642d9873f07fa440e43088630f9d1e461e781c08edf1dbc3c847798f16215c3bc440188022cac04789be8803023404a89de837f068c09081be87ff068c0df438588020e141ff5101833e16341da81b2a1ff06842d583d7039943f625884a518d5) (ReplayFast.packedGroup 6 0x14498053078c1e07fa982c59b09f24c0e2ba85c884c7098c0fd52c38c5e4b0a980c6350c1e4bfe9308215040244cc0ff52fd8c36080297dc3c7080e4be61ce8270a5ef186c0ff52db8bfe4b6a97ac04f031e01ba979c03503f54bc6029847100e54b7e0299280a52300dc23b807284eb03bc13a921690930a6c424521d899a1b9407d44e789da139a8b2c5ff22ca2fa240ec049252114be36c852f0e2a20743f04e8ba43a3a2a32fc375080d0986130865f25bd4bbe1f38408a5db1b0c358900aa5d70b4418852e98c7e0852973c2d923f14b9612085f8a43b125c90e52e38bce19ea970c36913a1198e33192df80fe090a90ed21d1ec94b6e3ec9165a2ca192290ed17f1d16125c90e51778c0601ec015824d012e45dc214521da43a4b6c8ea52dda2b2476a8cbc62f232d4b6e2388f64a043088c81052d98c1219423f4c5fd0d6e1fa296bc39503814b562fe86b70c914b4e18484f6a5a318e48c052cf8b3613e2966c075006203a28e7c11b01f52fa601591ce95a318142154abb95762b4409f8be89577050c0a08abaa59718c432952c987920ffa963c3eb03a54b1616980faa5871b2c327521da43a3a2a960c05100e5487695d921ca02318c492f4ff785ae03ea425c84b20223fdc11190009877136461d52bf8aee172295ec7f50fbd1a962dd81d489eb13d435252bb80a6113a421c05310854ae601b92b78c1a10e2943cd791af6160a924cac306be2ad2922c48b085148a6304864ea43b125c7b251cf8916473a8fac613087147161f68350a27b1b2c32a5135813a009a893d15b252d3fee3ac80789d4f219488a881e90c70fbc42bc5bb223121462ce81bc909b125c24a8ea69097212c80382211ff5212e112822d1fe9212631d821488a7190422948438c66114a3c0c17b0f0120560bd88149083068c893483387824872418c6af250d20be20a9244905b0fcc914482981e247d2413c725238906ce0cf81b2839306840e441cf8342073a39bc7250e6d06d60cf81b4836f067c0db41b1833e06c2213c413084d10b6209842c83a306840e841cd834207320e5c1a1039508260f0820888871054221482187e244f23a0c7270e811cf6393873c903f1c9489a47338e4a1cca39ac7250e691cfe393873e8fb311a4924479f8fb21e7a3c9c7d90f251f1e41487c68f9b20a441347698f9a1da2260c82109811d9e41087669027208440947ed90861fb23d2c8430f491dee421877a8f7721343dd47a3909a1e8a3dac8570f691d9642b87648f93218c3e447bf90c61efa167c841059d2076420884a8feb21243fa477390a21dca2edc8330bb5206e41885da903320bc2ed4817905a176a2b4c81f0ad11fe640d85688f93205c2b447c7903a15a23dac8190ad113063fc84c0871f1f241c747658f8e0e3a167c7b5059d00263b280088ecf1d9c00447698ed2002295ac5ef0cf949ee0d1927aa56716748ff52b18a9648c2957c19b24690c6e20e831a843307a410c51e383d2478a8fcc72923f1479621091e4a38f16d48e351c188364702956c3e9229d46ae20d91aaa353106c8d451bd883646f23c8c1a30f2103ee0d380fa8dd31ca4374424383d6090a10ac1e90429084e0f4821288ff107c23f41bb834606ea0dec1a30379070e0d181c28407079c101420183ce08020fec1e703f907fe0f381fe842307a41084437883610da21ec41b08791996395866488a7107422942dd83da0b72267c421099d07ee0f381fa83ab06940ea41db834a076a0e9c1a503a5448e1e191228873106c21c4435883610d21a6c05b0699149631e8524a4a7016c929517d80be45f28d2c41b23494aae1d1839d06a14aa61bf83c507014a9e2618526a54b053401342758182009a137c26f072a09d2951c05323014a863558648a49300b4924451f8c72467a1abc46f083a147c1ab529f80de4a7601b847aa4db184c936513387da44ca10bc05103d2478c31d82930532085a94dc051235d1e863e687a0842f085c94cc33307594a5e31b871aa3270214069478380de0034069434d83d20d348c9414b8f06052a8d7c1e9235d1ff642b87fca493104c2ff9248a52b45041fb5291882a4a428bfc05f22fd10ae209842aa41b016c0f4834d24194a4e3089172a2e307a48b852918a12110a403c569100e213440d5171867e45c2947c059230146be31f91aea51b1cb4651528b8cb619ea941c1952505139e27385828a4b107402e852508a54a263198451883a014c228453d8a7a28b241dc85110754a1e1268603091e49a2942c197250700cc03a52518c1a13c492847c590c61f141c7410d89aa00b4086484f87960c62406c6dd0e3519fe304865b0d8e19fa3f2c2e909b204322a3c7e5109e20342a35281883a18cc2388450a4ff07a48b84501806601ba27ec4fd0ada140293ec3c704d5205607684d50296151c3c1c7830f9a205221dc41b087549ee2cf81bca4f318c4328527787460a7293ac395053949ce1f3834f0726101a938c63524bf11dc92f4781805a1354076842b02961f6c4278780a4df0d0c0b9526d883600f421c526b87060e041f782f586020bd41d652698cb219d2933c5eb0bda009a932c3350759498e3468ca4a4c307a410b4847909e211a92fc60d0ca5497688e83aca35f0d0410b418b831646ba350c6c70c5e1a828cbc6c7232d494620d9250a4b71b1c3505259a49a)) (q (ReplayFast.packedGroup 6 0x14444b54c41834e06a493347398e723102a32c5e70d05518e5e994618e922f5265cccb91a79517e071848b137132e665c8d54997b01ec06e809699730e5c1d48271197a32e2665cd4908ba354265ec037006a332c65e8b2a8d731ae46a85177891e45da41fc83f0fc610a2a2cc33f247146262d591889b0318d410a4ccb9b0251646654d81849209346c04dc19b8209fc13d8da69b8316042bd85730afe337c13e8cfa9b4706a40d280d899730e5c1d482711b46370465c945f1ade093c24688e4a8bf0e5c1d4827128bb069c0d4945c9bcb32d410d822319624c1c6634da39b460e5c1d48271034e06a46f2824b049a51746584de59b460e5c1d482711bca32f4472545d83fe079c2f18026a8af0ed4473c3d707f523960d381a911ca239c0134de5872e0ea41388de5034e06a48d6945728b711dc6cfcd9f0452088c6b54d9f9afa086c6cf54578352069c20d80270bca10e26d1c397075209c46f281a70352368ca2b802703ce516aa2bc397075209c46f28da328ae516e10d8d809bcb069c0d481e9004e178ca2d8ccb1bca07fc6c04de588363794124848b11cd516ea2d841b0496239c65ec48d091232f2a2dc5e30836516c12688e7091e07fc6bb545b83fe32c2a2cc24b1961515e2f181fea8ab05040e545478a0e151c9275453812a06d2a28c6130c2213daa27c7550b16450c39a544d82c2059c013544b847e0a8a156c235017a0ab2a24c3ef0b7a05a40eb544787de05540e954458b7a055c0ea54438b7a055c0eb42ad855a51061f18697224150fe1f7816503a550f6325844508f546260e7825ba312170212ac25b070e0952a13c54f284d50ee1df808d036950e62ee85e7286f1a0c36854338b221bcc39b91df286550d632e847ea86712fc29b84dea7ff0f949ff542fa4760c42382c3b3055650ba152c5ef0e090a86152839d054150c6090927aa81b0f34a06542f846a095aa16c47d27a150ae25f87c8a8531a1484d5427824213e2955d2ab053d50962ce912a85171a5c1455423a2061cf2a10c5b90aa61722109c63f04250bc637982f0a83f1d0c03c541d8222506e26580faa8330f2432f5417806601caa0ac56d0a5550062db83e50e265002a09c0570421504611a8207050d4fae9f58858a81f0f942db873e85df1eec177540d823e06eaa05c61503fd4e9607e93a4a8130fa48a65373877e4dcc379879310be4fd2a03c5950e695016105837e848f091c1765403878a4dfaa00c1490e824ffe88681d0a33302dc8cc47a78f8a1e9c12947b38f660a2a9fec05b04211ea61dc82cd06be07c417687a904b54fee30a81fc8f671e743d953f9840e0a129b4c59b26d14fde3b781b6a7eb19c42ca8736a7e721849db48278b2a209a3d4c7bb0f514fc637993c6a7df03f426e53ed8b7217329f5c7ff09bd4fa61059218a7cf19e433b85f8a7cb1bac89153e387b21cf29f0c36923b14ede2d993b68cbf0f9c32f53df877a1bcc3994515901214529eec3cf014e06ec088811d00c247cc9d953d7814a4f5a9edc5b507ca4eda9ecc68b0e7d4f5e04f8026a7ab0b4418a53d38c2610ea9e8c7c710b94f3e89f8732a79b0fe49e5d12d0e694f262ce879107fe00e40508111004d4f1e1de91610e654f163e18798a787154c2e753c18c2e10e29dfc63b04254ef62ce83fea76b0f3c9da53bb90c21cfa9dcc4c701f520063c98800a76f1a2439f53b58b3a4d6a9d9c0a7037609c4135811d27594ec62da80bf03a14ebe13593ad8c2a08029d5c3c30b32199c39a53a9878e4dfa9d3c4c30a514e9637583148657081c19553a3814e06ea3dec5990f794e862dc85530b954e7e07e8316a73b015c013539b8bc24d5213cc27906554e6602680d8a72f01748c653958b76443a904c7270e260b34904536f87e24dba9c9c3e50e7a4e4688681ce8f7b0b341de86f302160bc43de87bb0ede21640db87370112199c138538f8d2e1cfa9c6c8610e794e2e3898c8ca71304040d9464f8c1219ec2f3864ea2c345841785387884603f427c5385825a0ffa9c1c67115214e063e3886aa41348243a0537f87d210329bec3e9054513962728582a6f7167496453798e261cf29bbc57509ed4dd616687c485c30b8412c53698b724da29b9c3b90b1e02549b8c10b036d4dbe0648856a6db15649b5c59b0b954da62a585caa6cf032415153658c6a084a9b1c03500e92026404886aa6c318f4228535f8c3207f29aec47f0b054d6e05381c0a6b31e2c3c253578c221c049aac5ef0cf54d4e1f3837122114d4601f81faa69f0f940e8873d269b04f43848352a697183c0fe53498b3a45b29a3c59d03814d1602e844e88170f9c1ba840aa6871dec3cd53418312485a99fc60f267b00d40ff533b88e2210a88dc05522354ce607882dca66f16f40eb533580b2147a568c4d915a1212602b8848a6670f242035331807607fa990c61b26414c7e01f931ea65f16f488c532d8dc20b72995c215226649828ddc05b23754ca601f8619061e0802518c4a514614c9e01e8436a64b186c021843ca6470f9c8a65321808610ea28dc51b0a2e160a27ac04109e94c7e307931d860a080298dc607085149163039244a6330b441a9530180b64c0298bc6410429098e17f8262a3a706448e953158c320802989c2d107da0d4a988c56b0a554c3e1e59146a61b054407d530b809e063c03a5309806a) (ReplayFast.packedGroup 6 0x15fc2c08177032a066c0c782a7113207a48d788e50a56238440a845309de345c6a48d4d1a0635146b080490a8d20560f488e5031e066c0ca81a70352115c0358c41004e498420e831d1a2e352468180491a8a3534284881491c30ea41cf81a50c1218d410a8651232e194c470806d23ee0a8a44cc581031e066c2bd857f11323004304847128d24cea600c2a7113210746658ce891330a9c44c91631453039c1024899854e160443d889900da01ac8fd8204913318240c7857b0afe066c29483a9073e0e9496583591132019c62092290d8e0a745144899913201ca153c581031e066c032804d00a2014c43d857b0afe14a41d4839f074a18248cb92cb054e0d64514ca291a6e30046768dfd1bf237b414183270a162d62600cd59093e33c467f8509064e2d6434b8c00945333546718d248b031604514804d00a2014c0278d1d1a3e335469282231a52465c671c49f1a5528a62c081a7034a081401880751882337c6718d1702de05b41a18a2899c733a48dd8d1b1a3e08a46944cdf84ce5172514c57b0afe23de23884790a4d16062c0800b113300c410244f1834e06a427845818b0204f41cb839f074a337c44c804d00a2014c674860911ee28a423c92cb0caa0d64366840d070128a609e857b0afe14a49698a2904363a2a47bd19700a6013447b489999be160409e857b0afe01d4037820501ce338c674847108f214a49698a291d16086c44c8db899c7310409e83a9034e15ec1cf857f035207a48d78215004e0a8c20e85311d1634f411491971aa1337e2c08cdf00ea23940f48cf299bf184c09e857b0afe0134028805319e633a48cb92cb0a623a2c47b821b19bd23de47b8ce299d3367c6744cf388ee516c674cdbd1a1636322c0c6150b0207fa479c477257116061338205009a014c47991970b0128a62bf857309f215ec09e85291b36365c6c98d070a1213540bd8a2899bb063ca2c92f499b30ea41cb81a3035202b4058803b04d9333e01880729997069c0d4946c9267016c19f821091c324cc0748205001623841cb83a904e219fc499839f00a2014c14e8ccb1bca333c67b848d049a26e2667c4971bea365c246827b1389332e67184971b69331e2db81ce9983002c06c4cb9a57a10a265ac59907861cd2658c1490e2634c2657d1c71957444c1fd4933809a08122c0c58111ef126424b8df891eb017c98b4401880226822c0c5810af615cc2bf8cfb092a33b2470c20500a6238436388f3840a014443dcd3d1aa2088c69b467f840a34f465780dd009a3362277c67f09de11742348dec8cff37646f084631bb913be2778df089e3178c2f2802689df116c701420591e613bc278868703d22394102867f1bb2125c6f4467f8352069c27781e90cfe009c69e84f1109232bc071848b01d221ea33fc8f31a7a19fc27784f1109200d41148cdd092e35e2479cd3d0cfe13bc0f481a7035210740138035045234ca33fccb909de07a447284f1232e212469e8caf0752069c1cb81a91bc2122c33f841d004e00d41358d7d04922caa33fccf3092e37c2278c4ef03d2069c0d484f1006a009c20e88e089e334f4277867f09e207a44728cb907520e5c13588f311ee190447a893328be01a48cf49339bc208a46bb48f7999e23dc245945f00d2332c58f48f7a8d63762479c1a70352009c2f185f10d0513c6122945d0af615fc47984f10c8223d41248d7d045a35cc8b891af2302467c237852a91eb32c41148cc691e710fc6678249092a361233fc3a9073e13bc31a8215054619fc470cd49092a356246fc6cd0ca1229e3048652909b041ca1946a19a66089c6a1467f88e20c6a277c67f09dd13c62c0857b0ae615fc6608249250d13be1d489331a7a32e41cf829d09de37046cf865b0d4113be278839f07520a741cb893304d6068c27788df114e025447a44ef9a7a13bc49988e511c2115c6cf85810af615cc2bf91a3109923960d381a9083600dc01348e19a7a13c41d484ef072e24cc13585810af615cc2bf8d9f11c211c4426c84d1b2d23866cf85810af615cc2bf91a31b4e213610d928689e324cc69e8cb5043632c2277c67f19560e7c1d4867f053a23dc1cb893304d634f465c84ef09e233a424588e1109a092458f806928bd238647088e489e30e7c1d4829d09de069c0d480371882009c2f984f11b82496c6cf48e18492213624b8cdc89e3516c47944ef834e06a422c8ce9006e310401385f309de496c6e088df04922132277c397074a115c230845f27a635f470184ef09e209247058d1106320bac47048f791ee19fe1cb83a9126609ac65c8d3d073e368c33f829e91ef0e5c1d4893304d632e420d8d3d073e0a7465588f71b8219fe33f8d9e91ef23dc2458ce9892e33a2655c497195524ce0d481a703ce00d4013946f1a7a32bc0d481a703ce00d401391ad126635124a1c4790ca524ce2b9857f091611644998d37044608846a88d4308f24c7c27c8d4d1a0613544a1546f883a3522a36c1e7006a009aa2ec03528b9333e6608495199d37a66f48ce91092364aa35c4951bd151a6965852a9b4f364c6b5848b04922c7a66fcda71b2e127c66f454789aa151a910c5ef0d0536c602092209adf196c8f34d0b843e35ba44cc533034e15cc2bf81a91b624b4c68584f909aa05ec44c8897004d4b4e0d381a30ae615fc09992d30261519e0fa826aa4cf))) (q (q (ReplayFast.packedGroup 6 0x9ac0b985bd28f9548ea8b952186ee036c0fa806eaa3f3dd474782831f2d480e90181d2aa3b00c4037551b8dfe0c4aa8cc04f02d9545ea7583cb080e30baa8ac6ff0631544e31f8057042953be1f0874529dd5446318871c9d130504744550f899e160a3bccce30ef20392a86c5b107ca34940a494acaa173f447e986ab1f9d54262f08650aa0f0d9c519478383a601343c154d78e261a5c2d994d7223e1d02a82c3cb03ea04a41885503a9d630baa80c04f02e553fe018826aa9fb08e414e915d016e1a1ca768cc6a9f7014497454f985460a7431d94f780a24982a7acded0d321a6c6f48729286553ce00a80aca9e300cc18b54ef8d164e14a76d10d281d53ae1f994b6a9d316bc6ec54e7860a09aaa72d23925e9538e1f891309bdb19e46f651398a6e44e2a6bc69729ad538609f832c8a8331242a08c7aa3df167c8f754df827a0d62a6ec5b72391536e2ca848d0e695366109917d0422016c29654d7817a0a32a6ac3d306ca0feaa69d12f2246509e07e9426a9a3059c0ea54b985a603bc1884c05a9723012a67c75f1f3953361db8732a9970dbc51954c98ebe3ebaa63c75f1ad1531622b8648a987055c0ce4567896a12a463141c9a22202e40e48567039d51cea398388a983495c1c454bf811a38b2a5ecfa71ec2093c717532da8264cb2a5bd4b7193952ee1da8388a973081c5cc54b7993e1d7c3a482c51f394e3e2d9938e8327064c0eb54b5a22252ce1eb925aa96346b443654af82b6111c29654ada21a07329a6cd31269a0732a55c78b057e52a63e883fca94f07b4a1d54a5841a4572a4fc3d9293d4666a079199198d528e8ab8ce2a9431cac11e83ac8393068488887ad03921f129c2c5b72709527e429885f1a3e46b2952c153254952760268072a93751cc89747958f2a1cdaa4cc14d2771525e06a8e8ea92b153c261922aa927166439a549187c2073aa47d1150e6952360d382d32261522e2cc83c3290e06caa2fc0cd28bd522675794132065521e8ab9122a90b1eac3c754758f9e4444a3a548386c6300aa40ca5f07122fc2969c1f523f909ce88c807d25a507de1e5867903ee09caa3fcc890a6e31eaa3ed11901064b4aa3dc6ff0629200e4018674a8f3045c0948026a8eb2afc2da9474a8ef1bfc18b5475957e501c0e75473a2820ff2a38d11307f951be88981cea8db196c136546b840e0d8c819546987460e541d492e4a8bf032c013545d8226009aa2dc313062a516601f81fea8ab2c3c1b28a00a8a719b4593544f8b2a1664538543b85a6009aa19c3cb2262452416a85f88f67471c1f087b283930a1419181c89a23014468854278dd60c62a05c037250d4f7e14f93df05454f761ff93dd03814b968a492e50759501e05d8abea73b0f549ce53f5a7922e5a9efc05724c14f7601c80aea7b307041ff80390e454f4e8a0838490670afc41953c9840e0acc7ba53a59c3238b406f8e8ea73b0f4c5ad539385aa0eb29c4c41b083a11ea9c2c0b9039d4de60a481c8a6b717842ee8720a6830eb48a4823d0bf149161e59244a65b3a3c98dc0bd01762aaa98bccab23914bde11d80d2a5a7075c88c805501a54a8e00e81728dc71b8c2fc52a1840e49b47ba5287a54611ea936c0510421496e05d85b5039d49660fa826ea48b09b4914c2f3075947ee37b8845103147be09681c2a37f0adc8da4d338b3e34ca8d6c77107f545de2d881cea2c70f5c0e74e83827e0722419c3b7104e20cc42f838b0ee20ff2705c3ef0759380e1e68315062604a4a0547058f561c126c6c3cd1b1937f633594069bf31664a1d4df586de0e126f8c3cd07fd37b61e581f7047209b26f4c6990d3617e26f2cd0b27b937861db944e9bbb185c21a4dd987c64f62600c61f180121361de884c9b83130ca1342ad8b660ab26dec5b128a936e606e91769b6b16dc9c94da787764e22014c0292489130620c84c0859f07941674d55877e3552698c5b71a6134961ef8d2499c70f0c6714da3805e4c6a6cfc59127bd2b460168ad09b37013c9a04d9787824fd26c9c3cf26b536362cf93849b0b183c10042638076098a417c049105d35f61f588569043069441042fd879206fa078c2fd01e135e602192f688a7017c2294d7387ca44444308d729aef0faca214d738b6e34c40e68709027a14aa6aac59728a535462cb929528a535362dd85590b95350e2cb83fb2282514a69bd1a524da09aa699c3ff038201f48c3412b8256070a698c3e50e7934ae1e185990f1644540d993a5224534a62c88103078606ca692c5af26f1347e2db911110c20734190873c8713165c1c44d1d8e9e16a42e04d1b879e4f22688c04d0541342e053940c9a0f0e74681c39104d933fe1e681be99f716c40a081cc99ef16ec3ac85cc99e717048df873c99e311f42c7856899db05541f7834e99d30a7c151807d2739338e2cc81b499bf141c7414389811e06d2198c713188d0cbe1988389065d086610c81d681e303c49964cd58c2a09940ff4c018bfa4a82514c04f01de06240b9499b8282050c56149938c22496201ec03d0165263e02a80d891cb013451448e1803647ba46fc8df1326040c4cd48df8216041c4c74899854e355240ac457234913be01d84ee8d43182446f458182ba06722a3c18900dd13be30a826703fd0a9e2778d3700a20a9c69e820519be1a82277c2a71a86088469e42a78af6) (ReplayFast.packedGroup 6 0x331e602878893f70f7c68f8788851716dc1f281cc83ef0f9466340e5993a54dc07295590ebe55bc7ce40e5a65a03944fd80db078a0ddc0fb83f1272507dea2a932d06ee07dc06d955b051551560fb9566a65b54dca2a82bf265a557aa2ad32d280f12a460a5393a5ee033402781d295974e4c01a831093f732740fb89fb1595368e22b8da293f74d4c4fd5331823e4cc4a0649fb93f607dc56545418a8228ca565cb3f2ade557a4fdc9fb06ee0f140fb80db167e559c565945525ee0134a038e8ea8ab036c52f955b297d2b2e0fb83772ace2b9c51980db027e539478a4a698c161bfc2f4865093f729a49969455157e2bac56589fb0e920d94a645455a65a07dca2a8b0f180e2f841e083d9057e51d4aa3545583ee29a499694552aba54840fb9455078255b4a6e8797222244543e788272ade551c60a556f857e30baab6c3dd143e55bc7c595471a3e1f3aa90cc33146a0afca90545587ba2c6ca2a8a012ada2d0c1db94b787f6444ca6e532d81ca472e1e291f094d307dc53494b716362f845658c33182a0f74aac875f1f5e472c4134a6994d20f348f880e494d307dc534914d01ca07dc1f48a69a96e2c6c5f08acb14d24cb46fc4c638ce2318aabac0af03854e7e375939eaae7183c3058316aae34cfc18b556f943e0afc500556d963655ae3a48b42aad31a1c05b82a08e4317bc2f38720aacf0aec59f556580b60a82ab1c0bb1b6925dea58873e9247248c3a48976aac307ac0f4829eaa9b4f141945529a81e4e461f285b727214e4e188955103fd49563898740a4271cac92a4c0590c23014343940e980b1c9c1ee81a1222221846638325016e1f1411982a282cb05940af802695d31de402d829c864b0f7c2db8d31064a07323d6c72927251e0e01c803b062d1de6151829d0eef18ec93040e583ee5534a9480e506e2557a069c00b01a50a2e1458e2c8393003403740e583ee54a407283c52abd03960fb95292abe2ba40e483eb03ee5534a948377172e2cfc11a87830ad6548c88c80b72ac20392145d213167d03961088b9701b638ac07292f7180a1ddc3bc87ad05162a323c1cb3f0382484c06d926d0f0638ac97a804f180a003c0b985bd223202dc3bc8a8a839307dc0e48b3f2ac302446324ae983ee54a4574955fa99e5576aac8c9caab75474a69c031002a02aa574c08903920fac0fb952901b62e5c13985bd193e300c10394d2839307dca948b97167e08d457483c103922b9a909c08d2425556664f8749185d555e36e86570dfd5156a2a8b1aaaab0ecc1fe55538f32060e3c38182a66355449988310aa9b07dcaa68743172e2cfc1568c9ea69b16dc1f2911110c24d32aa8c3110c320c52aa6c079296e5532aa7c3ef06a1553603c8c2e9c170b44705553186261854a2d534390d61d020e4c0b92a6207243bb80e495d354c45748ca1270a02e49a180e4aa9700cc099554990c234c2a42d48504ad551e1ec874907f9551602a816caa87013403741db8b7a076aaa0d12d07f954fe896912285170f8c05e828aaa7b12246d1553b87d64462a9cc5bd02d2076a884c3eb2211072688881c9270a301aa43d4871bf10946a428250aa6f07dc59f553587d6453281cc22b20713c463c98f10aa6702343bc5513aa260d4aa98c3e107c62baaa97c56b09f154b63c483e322224e12a94c2b305762beaa90c3651f15545e8a083faa65b0f749965359a6b2061aa81c5932a055426a8e94f3806253caa83c64b0da120de41e8836aa0b164c1da9503820606caa7fc04d00a20a720acc15927d1532ea658c2e9c3318dc29842f387960bcc70c54eb8bd617c434e54ad879607d4a7f54818026009409953f5aa0e300a107c6312a121c720fbd4eb041e07dc1f48c2ea65b1e24888925aa63715dc0508086a3df0f0c1c451cb9a3e214a758d31b0f311dee1e1912e83ef53ac617820f07ce0fac5cb82b3265a07dc1bb820f07d60f9c1ce80db2a42472c60141f7841e0f9c9368d17041e0fac1f383d1073632741e593f516b62afc60382b301724e143cb879b0f161deca40950503ee047c0dd808901c907de1ce83cb01b6039404481f723de10f45f8848b1d620134a90548194be0f0ca404d178eb601e243dc3e50b6e52b4a07420faa06545c1bb887b1a2e08e406d820f2a2e0dc4a7b887a841f083ca90c3cb2a3a54a2a7ac3df27e521ee1e5840d2a42345c11c829d22ba0f2c06d875b0d921b2c987826d23ee079c00d887b29e953f61f294fcaa53519c0375521aa2e0ddc68b8239053a03348ae83cb081a1d6c06d86c92a3a4c3aa8bd2ad1a2d535e168834e9a2f53aca8b8d17185e0dc493654d387c6300ca6b8c88a7931a5c87d531b8f0e061268bd4eb1a2e30ba901c3c329a5472e5cb931b0566081c0268ea89e23217c39b4e1984be0eb268bd51706e20ddc90191cb1a2e013c9e48b5b14122aac09f8f151e26086c7884d17a3960f2c1b8837705e6013c9e48b5b14122aac09f8f151a2e34641d6804d04ba38629e4c2b3009a3a3c05c93c9157d472e1e5837701b65484a94826b23964e92a95c2c91e2954a606d951ca407545c1bb9203009e036c3c15527815a09aaa91c1d700aa4462a3ec3cb025202a40dd52f780de547401981baa4070f2c06d952328fa074c90192f704d551f6a91951706e20ddca3e552590a62184692547d8796036c037951d001e)) (q (ReplayFast.packedGroup 6 0x5584674520987be48229d9c3cf276509d602a82748f03104c3c04d51877e3542b2ec3df16a959461da9650a77716a49dd85c096bf5974059454387b20f541e98b5e8a7b150c29e44f5862613d4188565f87821ccab2ec01d0265596e1df81b4acb30e441a95657a93e209ab2ac3b7291d594e00a800b01650cc61988beaaca3545c0da530d82264c32b27c617087959368ab8826ac970f5c67d510b9a56338c1d1910aa92302e4a4856498c8217e2b23c34d0a4d4eee9dd8822ac8b123c7c6564381e604cab1ec1e72c794b4e1e5826d25a609c23c1c78323f959061d182d127bd473e26391ce8df70b5437d4e0b834a382a6a1c3bf1a8558fe1da81b4ac7b07ac1365547876e551a986c4cb261958ee0ae94d6ac73469421a91c10c2e0c5a926c611249a1a0ab1bc60b0c1e0c4ab1ac713185158ce1ec9540ac630efc15c8d5099e716a4679550f85a6543a910c5e12441543e1d382d52a1d47e618291a523f1473e16991cea8cb185499e530d85a64c32a28c5dd28c947e618384fe8b13162c2c6858914e91bee37d91f8861f35e427c830f09ed13aea28868289cb13ac272562f8c261b42b16c3cb06294d061e59340ac570ed41db8a94ac533f3c7be82251f45517601c945ca85f0f2ca17562787360e4418c562585a60c62b03d607159d29261da83b3076e2922b11c0532c4300d4039425b8b56096c0e6546f87ae51ba914c03529390bfe17f9228ac3f185c37f561d87460e5418c561985a65862b0dc53f0a863112b0cc11301f5585e9928318ac2b055c2aa8528ac27015402b94d6ac2308747af543b8b16162456e49b78b16162463849b5936a26da57bd14928760eb24e1c27f04f63e0a4dbc9b715ee0aec4e149b5858a26d2b07c5e90bba1bfaa8dc1e703da546aaa0c3b72a825332b06d60f058a5832b07c9a5056226a2b06c2b3154d546e2fb85e52a35582e88a8826ac1339441279004ac0f0d8c561432b87b60caab02c58b0b12161c62d56038ada03ea54cc2b105722a62aa8c3150dba51eeaa8947aac0314e429f8c76936b0ac415c89b4a547005495149b785660aa44db519990c2444411c83ed233157fe2cf8d92abfb0f8467d428785520a1aadbc271007e4eb2a08c2bd0d165042143c235050d524e1e1878b222a338ca4980892b6d57ee6ec91511bf957e68a88734aa431664a90881eabef48949a881baabeb0eb4199829cabe7050475855f18242070aaf7c6190e0137062cf8dc0abdb167c0e055eb80aa05ba101c61504053ace2848eb2aaeb00740079574abc702a408e81ba868f0d1caf141c9809a072406840d3801a034aaf4c00d00160342af3d4e52a01579601a806e8dc744ec3718582aabf0f741af82cd2abd578e07a95e18dca0b72aefc3dd2abd49561ef871324aa481419553718776164c9b855dd833e068451f55db8fae3492896c3b706ba367c88fd12d23b10a2688f8288abb30dd403c55d7829204229e2c2cd06be16dc1f1871302920cac9e281d0aa670f1c1f49532abab0da461755d38706419a095c59f079e02a409555d187be49529c2c3e3270929ee0808a7aab030fb4ac055cf82063bd2ae6d11119f5572e0f88f5eab930a0c81f55bf8e9a56faae3c3b70e6945868b09452ab8b1774ad055c387ba0f9460355c1846a0ee43b254e1859a0d84a705453877a1cda64cc5e90a39318e006801d026d2cf659e8c67168219bc64c4b3d967a19aca294b3d98c62cf2a60c36b27a6369a92dd4c124b556fe1658f9cab7b544c3cb55bb8c2a19eaadccf951f2e1aac7c940cf803e0064067432d86c20cb2adbc66704dd4dd61ed93748dc31b8438055b587760404ab38da68dcf1b9c26582dcab2b30bcaca8c02a96f0f94a5b55b387da45724bbc3d912ed56c626686e8ab5f38bc0718f8a8df31be460155ad803a02b2ad5d11110c246629e3c6f30b22041c9e355a98eb64ea292ac5af24a951ce1da947294f7041c53d55a7877a37f2ad2d57922ae367a8d6c3c32359568e1b595171b4d46b6432886d2a2646b2ad0c5df0d4d248e4918974ab1f5684ac78b9aab431a5c3448b94ab3f04d40818ee4ab3b00c4056559b82860422897c2d706a50b8e4298789077644bc1719122ab330facacbc3c7081956561ae8bc8871f0f4c1ec8c0685df0bbc1c755938c6617e2ac8c5a3039d563e3468c9aaa730fbca9c557b83061e32a89c3c32af5131626384c505b9481e1ca84068ed30554939410987be1c4c9038d2481ff03fc084876899db511c0aa951319d9563630a9582ab17082c14e55898472451cac3c26d2b0b00ec6c25583806a0802ac0d11110c24d341d19198aa6708e48aa88650f2e4662146c2bb2a650a26146838b051155fe30586510bd21c02abec60f04dd55ee3c59115225e0ba489142f182160bc2abcc3bb0b26042c0d955778b32042c9f85155878616643c5911522a946661f29198aadf1774380515599c6455439a556d87be4eda97ec04325f9559e3c687bb05d9557e0a485b1065a4f140e655598c161c02aa4c2330f8954de1f48408aa4321743b78da6a9cb003c00b806e9e2316641e18f1119c55326138826d00764c52a5fc01f002202b2a3ac03b00720c42a2acc03193e1be63898c888deb55243e745d38df2174c37a539387b24eda12bc3b304ad4cb60058132a3ef0c5401f83129a3f0a8c14f805723ed) (q (ReplayFast.packedGroup 6 0x2d646694b7b8d0e0eac1d082a311ea2dec13f8ce0906f014c3568687083a0eac1cc83a10ae220dc59482a311ea088c6ca4b2981ce01f48fe806f004e04441ff48378cce0eac1cc8271197e12341268b2883ff08240ff8619106d2d665ac967a98031f7467348378d5a1a1c33385710afa36cc3688dc7091230f42378c571b7507fe01a86ad0d0e199c1d081e7284607fc6d986d122ba1224637869716f51aae01a81ff048a17f41048ceb197e123460088370d5533ae01a81ff048a187c2fe820909121aac41d8ce7906a4b5266bc6ad0cce378c2448cd71b7d339627b84d318b1335e6f18687041215c42be86d1187a11bc7028cd70c32383462bc4f709a6315a66bc6870742079ca11933d1b42457413e8b7a8a8f013c2a34b598fba2d62668c7e91a9532b61118d3898b719ac3368b2a91c302b4a12806e8fd333ac395872903ce33443f4860f0c5e23842fc8013260e080441783ab073209c462d848912a1316e009857118b6039ca8e912b23f9316e24b8cf8905f1cac363867a8fd333ac417848909161fa470384ef19911fa66688ceb105e122c6c887e909de377a3f4ccd119d620bc24587e8905f3344675843f041220bc40a8cad1c0e316c6df88490d7a368461e822108f6374c026819b2bca039c6898cc8995b20bc40a8cd107560e6462d8d91011209c401a915903fd316e39583ab07421a74351863b053920be6688c5b105e13bc66484971b2232b2417cc5b19a210fc4178dbf1992125c67a88491b4208846e9804d01ce57948fc9228905f334462d87e99b22125c311820919f23384672863b045a339c94d91bb1a02335c3f4882e9b2310fc4248cb70076383c6c7822d1be63642707c03b087e088c1128daf1be7013407392472bc932de65d8223196d316e6758c5b0d5208248b28dbe98b7316c67586a90412344e04483ab073209c48b28e0719fb09345954c5b99d61aa424b802b19a2082430a86c922ca36fc70780e318b633d44248da098b733ac10485710afa08846e9840f0f4237cc70684ff1a2610a426c87df18ba316c3fa87470975338667a8ce504463382668cceb04121cac0f3849523a21aa467e8e1109de18543418cd10916544470491658c464592a88c72912a24f9c3258c3e99fb199c8e884950da200d41d58399267e361424b8cfd04e24c7602680350ae2039c8fe912b2bc9474624a8ceb102a38442448dc50d7a31aa6f5c0e72a3933ae39591d11bc6183c6758de70cf61b1c6f54ceb99d637ae24a8dea99d733ac33391d11bc6183c39583ab0e520e640f3862f0bf2004c0ff827123a2378c30781e70e521cac31785f9002608040ff88e1075615c407395e522564b4a675c49719d5491e03991f9833611ea8e8c495092e37ac67588491a4537ce2ff86051c19377e24b8cac9bab37546c8822d1b1d375611282231b5d348e6ca82231b65336e394863f06821c72626d4e5026d2d6641a8c00902b1cacadd47a1807e4c722edc507191910263468697189908262ed80350412361497e84092d0637ca204c20925fa00d46c285db2d06377a104c209009a176c00d872b0e52079c40a9683081233bc6f9860f0bf218bc24c8dfa8813082420480610bb62054b4187a1009e0144026801b08ae1cac39485790ae215f40f38ddf0c1e17e466d91f916b1336e2ee92cb23a12d662ee968307420eac14e857908ae0e9c2be834f08b2378c6918db3259618bc2988b588813176c40a96830f420e84104804d00a2013c00d84570e561ca41cc83a703ce01dc6a9819b032e183c20383150bf21bfc31785590ebe10246ea8cda9bdf125467e4dd58e561ca40f38d530c1e17e43178dee9a5b0e841d3835916b234b424f8cd696b32d64670822119cd2d666ea8d911b5a36a4288832104fe2d626eac49f044237526f7c49f1ab5377e22c8de28413115c01a807507320e9c6f78ddf04124bf26f7c5db1a8e11646a54ddf88ae176c8d287a18f42119422c8dee8f43376c22f8dde8bb7176c40a8d468413491c10446ab8cb21aac33a45db88ce5442104d28503360c520f0c1e10db20c9c2ed87a1041103fe07f85daaa23354c5b7c1e70c1e2dbaa11c72b0e521074b2453ff8c7e1c6a6e7c729060e57ba5b9c5b727fd148e291871a96df1cac394841d2b25201e5b9868916dd163e2c7880696ab1d24a11440987320e8420483a7069e2d546e74d278e5254425aac3ab07420a7c6db8d991a4e37ec700831f04fa0fd45aa44f389e61bfab42c52126895a0e23084671bb55a062e4875eacff177438d567d8e561ca40f3841b0c3617e2b3dc60109a612242134cb98912180c65c84ba9c8b092c722562180a25882b3cc74f27c559de1e481baa6730be499c56758c66194ab39c6970f3a4d0ab38c1032af6540a8f6c5bb07d6075a41fc21d207d20c631691ec891f123c015883f1061508e1ec85af2846551ab37c0fd09f959b60f8836d200159ae1e495ecacd32cc43388c56a9a715d42e34ccfa9a6333ab33c05104294cb600b932ca22f166c2a59116a4af1dec92b81ccaccb369c92b8cfaab370b34acd5663878e197a160c3b7058219b49e59554a7d7367c37993eaab630eec0d9549987ca07423b4c3750ed14de61ee9378822b0454a4c544f8b16513a9c7c3e3271d35362cd8d4c85b70b6cad8566187522264333839704e14d3e2db934e99d3) (ReplayFast.packedGroup 6 0x1ae644c86b91a79426e1ea83fca0b70824136504f9186085c9564ff3877e09340da4f6984120eac1cc826c9e53592c88988e69e3b0ed4b384e11aa06040c9ac4e0f8eaa5332706d1c307f53826818909b0436416a703c20925fd38161ea83f6900307c415c900089bf55e440084de9c03109477347b3846a02fc3d94dff89a63baa6fdc37125dd37561e28dd49be70c9c8594def86ee01e26f1c3b7279d377e1de913f1b3d376e2de96149baf45040d94dd585a20dc418a4dd3876e53526e8c2d106e20f9c1a74dcfa222072a6ddc98b0e9226126d5c5cf1b531d0c6cec1ff130924ee3a186b58d6a2612459c5b90a4d02b62ce893b015a22ca6aec7451315353e61e8f1c9a3308a410d904e927b16e4294493587d64cba48ed0792006093c72748c387d2375a1fac3f51f1d22f67cf83f51f1922de2dd859d0b95227e2b583fe8fff092473746b5815a230a20fc3f1223107fe05686b503fe167445b84a7117907fe0568d4f0d6a247420f85eb0bc6009400d80130bea106c44f87ff0aae156c2a883a7073207fc37f871b0eba359446183ff026e0c4c1b892610316244c69c83271a31227e35a80ad1a9e107c2e485b9113d107e6a488b30b3a107c49e89350be217ac20e869d0d123f1a20fcd49127a24d420f8421119a35742c148cd8b76233248ec41d1f9a17c42f5869d100712547f646b5815a1ad42ce88c28d6b200c2e7841d1f9a1ad40568d491a9e17ac012801b083e17d421085830b7216ec466855b0e3605bc7f992671e51233649e88cd11c3125c24a95289007352449c80ad1a9e1ad440187ff0bc61074009841b08f64cfc10088c30036004c0108791276a2382401c7ff0eb21aa46a485bf083a106c4018d9108f61b343658f971f723f947b68489005e32e4162891c9b23352449c48038ffe352420e841b092a3ec47b28803271224e2401c6070d521b347c78fc504961224a9e865910051ad620e841b03fe35a46a58d350d6a12546ad46b58d961ad26aec5f10bd61a743448d5a9a9f068c4614d49883a36446ae8d4f08b235226aec41d1a9611746ae8d529a9f353c20f84211b3a170c2e285829b3b10746ae8a069b23107420d8d471f7e3ec46a2845f0ffe3eca6aec4570bd6178c32940ad815a115c2f585e30ca6107420d8d5d1f6211847da4d5d88b2119c7e14d4f883a106c7df84591f993386670877a9a4759346aa4d1383c607943b24d01817607da675c3f103ad257e16883711a55227e2f585e30836194494340ad927233ac05647ff8b8a170c89d40ad815a339c3ff89730aae257a3ffc0ad19ce340429983c30b3225cc4b5855b097e227ca8181030f1a1ffc26e4d018aa225ca67ac3c5081933ae6728950815b33e42e78cf519f202b40368ceb0fa20f0c3ac8d009a130f641fd4d019316227c49583d906de0fea056c883002606ac01080ad12a2106c0478ce51c6133e6673897299eb106c20e847b0bd6178c3284cef891a3eda675c95107861e2c88a94db19c5339e252895099cb122c2448cd299c3455c65a4cd78112334ea518cb4885b136421646218c4211a496d433986724a62668c05125053326261952f274d33160c7950099870f249bf4cb7878219b42c5873498af0f246994a07940e3f3c2308fc0987b30f478d850b1f9530f628485071e4d134e61d8ee709a63bc261dc4d709aa3eea600c4971d412dee27c93c109f52dbe7e78f91045a3e8a5b6c64715d92d667af8f61045a3da2503c46b08be3f0a4e2c59b0b9120be4178f9304563e2a417c229044e3e9235acd5304523502312cc970c8e3122215c02f085513fe35a928c841307fc10484752349082610481ff2cfa13fc312863f1ba9189631281ff041213fcb3e85790ae215f46ea86410a4e317c25285c9191120561e19143196918963128503138a20ba312c2090c4a13fe40a81ff0c3615c42be840f09fd27160ff883588da4aea417cd4b0a0e359240ad32503fd08260ff820908ee354a3f4c46d23491ce624b8dee8d5715e42b896808c9312cc4ef44ff8f4213ea104d1a503ff1fa41d5839903ce07fc3078b6f1bb600d499f8d85041237dc13884890c9237ec98e84fe8c931cac394862f12a217e2104c7e916de376c30782090e561ca40f384ef102a20bc66186cd1bf6122c70089510bf218c432587391bfd07fe0ff8cd089ff126467741ff83fe13fc3248d57083a1cac39481e70c2a508c2fc86390d5519260f386491bce1854a118d228c93082430f86b10bfe192441a87dd17d2079c6ab84ef0c2a508c65b44ff83fe1074104872b07561ca41d085710afa079c7038de309de185466494230bf236fc2458da10c72038c704829f04fa2db44e2846f088a01b41108e0516ee281c6e985371b9e13dc5ba41ff83fe354c6a3803507420e9c27f927f16b2014c237835700ea490c0cd835296b313fc5ac81e7284618646ae4b5983ce13fca1186190afa15c427b848918b2134c6a746259b7608b46e844ff891200d420e82090e561ca42b8857d03ce1aac31c85f90c3218946d584ff19ca367227fcdab00a615c42be846f250a342427f8c3a8c4b014c3128223044a371c6d788371b7611bc594c19b00e920de600967a8d5736a41118dc483ff1ab43438667083a08241cc857103ce00d40298cd70bfa07fc36888370912123c61e846f16f62ca43558cc50c32))))) (q (q (q (ReplayFast.packedGroup 6 0x3656040847e8027004c88d4c578026315a6c4c0132681361e00994a695ef004c57b4d83802651726bdc01328f1059600981649aeb004c9524d6f8026517a6abc0132865354e00992e49a8f004ca344d33802634ca674c01319d134b60098d6e9a37004c68d4d2780264f9a690c0131bd1343e009944c824b004c0924d0d8026461a682c01327ad336e0098de484eb004c13a4bd1802647ca5dbc01323cd17e600985f8804f004c0134b93a33e179c23f4b098b224faa582c037086d1f8e974835304210b964298861271d00be172802f0fc608ac1148dae8d57454469844f3a6c214a221dc685243613e2174c2e905d62c043358b0485d719c43368bb685d32eec584866f17a10b966a9802f1ad208241cc83a1074e101c172831309e61aaa172cd69005e354c17283a10732101c10483ab05d20bac3ae86cd04da490c0188cda85d335a401783a10732101c17486aa864f1cac304867a85d30e843948d692ab200bc1728399080e1d7c19382e90c1a00dc21d9271222e15643ae86cb2676416c1d583a1053e01d46bd804d1a5a488c6d742e99ad20e840178399080e1d749448b930c6218d41744b939ad200bc17283a10732101c3ae86cd0d964a2410483ab04da0e9c5c9834f00a23604151923f19b7077c5834b939a4e53dc174452386ca52da193c3a10732101c3ae925119b6148c693928905d31b2c1d5820907321b3413683271af634845c942e587420e64203820907561ca42bc857d05be556417282e905d6494466d81970eba1d7c29186cd1a4e09b465d8d0500a601342988d211d15341694282e4997700cc02780ef02e64ac409b42eb87420e6420386aa85d308246d78d7105ce371a172c20905ca35d46c482e91a090b9617282e705d6343a0efc20903be35c465d824f1b85336e0289284805f00bc6a04ccdac161f4265fc5992ca132ce1148d52963f08a410d8da083bf082458f81df1b052c7e1258249199900be0178d5304521f8e1048d348bf700c403a402f802635a4104872b07561ca41cc90cd03d218d466d85f90caa1a8491e85fb0c1a1b2c1368d87005e1f8c6a38d57041234d41258489163d1f8e6598de7247e1f8c2468cbe99671164659831b1bed32ce24487e3841248fc595824b03bf0934659402f841235c46e28dc31b66371c6e481df005e196424484130c4e1b6440d87e3085a33446864d87a19a35a432a83ab0d960e8415180511b0114be017852e9a43086c6d28d95049612245954327874e0e841ac8d8f1b8637246d98d2109120c9c5fa4b93841212546c34807900e2e3c3448b92900f1a5c3468c90881310244034d998d9a19ea6bdcd99041235ec10d8db6a19b082469a8d390436350282dc7290c621c6a291c72907420e9c1a8834f0c62148a279c2090e520e641d3860b09e65562821c36b1e5140e6261854b09ed3bd608181b09db346fc88993849d7b004c1f6823905a244cca4681a92cc251d401396132b1539be1d18395062109560f882549ccb004c05191349b7759147164ccb8026332a6d5c00f246d36a6639874f182d36766ce848d091239926cece6f091643326c8c36905720e126aed38f221a471a6a4c373262534761ad95809a130b141c24cf98a223f02673c2bf2aa932e606494469387163468e91c31105262e06483f1230926161d8836b07f525ee24c93ba92e70fc49b3493b8b7a107a441c3b51a11212e2458fb0804b15c42bc85cc802700946d480130ebd009601280131105200e1e181b6891f02dc24746b58a223e3a2fac371236d17c62d48dd88bd73af4ae490988bc70fa48ae448f9386547a210c0a704d510761df950283ff0f9467d40ad909602b411382290436410a056d299043a40e2012c0ad083a200c7e640218c06123a009ccf91b52004a00dc3ab20b5004e6d585eb083a009400d85f5084200842b585e3078e5664206807907ce1c740cd816d002614c449d81fe8bc700842f180ad0b3a17c434186d312761ad24b5cfeb093e3a824a8c3751ff500860108951015a10744a1ce95125712647e34021815a250c67b85f10bc6006c01080d9275224aa4a8c0ad092e125474e4013815a006c00986d5122711e403a41ff8bd617d438d83c7275210341f381ff1225250e6ce893b92f635744c2492b8d061b4a489c01b00420364056841d21f6439424f8ed883ff244c4c5871312d502b62f885eb29d6339c4b980ad03fe1d648e841ff99ce25cc4c2892b03fd24e62c884bf020e4faa498c3ef03ad24ae4958dbb126124ae3a4892a910736ec49540ada9d6339c4b980ad0eb217c42f5888327521a9a441c0ad0be2178c34194eb19ce25cc3ac8dab0bd6178c4a186d6815b24ac05688828837082413540ad9272339c4b980ad127636ac2ab94811b7653ac22b8ce701b61aa420e841b1f7e3f3477a802d19723fa43638f9d1fc6125c7518849119b088c7c440ad99ce25cc6d5855b015a1d0c6c840ad99ce25cc0568dab0ab617346dd841d1a9223347e640ad9b56156c6dd8d49015924e64a884a312714a66819821f20c1459622c91649107220c2548950a51b08e43bc504f878e413a933c3752559491e1cd914c89e713cc18851f98ad614c26fdc3c51bf540ae807902b04463ffa8e8ccc30d4d450e05b9528883f032420f5141abf2503a89fc395067e0a7289dc08901d134f624584891c6d) (ReplayFast.packedGroup 6 0xe16099886f070a1f3c3e888610f16228c698944911ad0e1645f8883070a0ae45a641dd80f6259c0ee43d3876a25944c041dd92b617942fb86ff00f6244445f8d5906e60f4c1ad83b50b26254c1fd87d10f1606cc07e886f03ba17942fb86ff117e01ec4888d59076a164c1ad895306e60f4c1fd87d10f1606cc07e886f2ca2154c0f38965102a135c476824f1ecd0f4e1e8944307a535664b389531ab226024b3c553246124462f285f712221c0403d88bf1302254c4b3948b01fa445c6acc95b2b4a240a4b3c07b122217942fb87010b720044810859b20721c1c21c49539d5a261a488c07b03d236fc1c8963b0aa616e42f685e50bee079c38e9421256215b437f852b03120c5a477c1eb03da35646ad83ac8f5f08d434687af103d223e4478889291521be0f681e7109d0b063a982c0828f0f640a341dd91de58c44a94147876a07b40f385990e922594a13910c81ff16ec0eb407b917e0ed42f681dd0bee1c6c488898707b23ab4437898112ce16bc77e807b113624346598883102a25943e7860110c21cfc9f186590e1e1c2c8fd407b8b5e26042cc886f1d5a0f641da81dd272a235c4738cab102a259488696510f9e04f40a38601222221846e481cf1a62503c481807b0e1e1c2c32c80fe9dfb26040f481ed06b60d541a8813d27960e441f78dbf11ae240cade81cc9b7f07b40f38dbe922322fc4c38ead1222220c3e788611df924461b189109dfb259c69289109d5b1d244c04e298b36152c8ff4e138f9e444443088fe9c1f086c11490509b9307a40f681e706e6535c1c88dbf8622049ca8d4dad8aa2173a6c7c9c50b364dda6c5d3411c6e4cbc97f8e289aff0b349e34cad8b16383a4b2d53f07f524361da95172a09228e451950512c923fe0fb9569281d23c62dc852a87a70f5c1e988c8917303f488b48ab91ce1f3c3e891110f16541448685b52391225e0f481eb07e23daa2c3c53f0b0d22264558889112d22ae45588b911fd19f633e83e7195a23c41f483eb0032008c6c5837702da35fc0f488d711f2226c103813f1e5d362e2fb867d07ce17b438e8cad11e20fa41c881ed03ce0c446c581e911f2081c81e903306420d9c79781891135362e33e83e91aff23e415488ec92df173c381c9810e0625ba656ccad0cf920fe0f481e7201e20fc8334cad87ce244247ec7451bb123c633e88f107d6235a478c67d07d20f9c656890711e2245447e81e903ce0aa410381f11fe932b633e8cad07d223e2656cd7f0cfa0f9c488867d07a2240c0d08cac9aff19f41e885b70f2e073c1f485f30bda07a4353848e9ae31a5c05f9400995b1c9c16695c111d9253634385eb04fe09f475649478d4e1b4a47bc6870da519f633e896f094a2532381c747130d19f677e8399081a23b447b85e51dfa17cc3a18759005e19f44a385e50bee1c042bc85711c261c0c81048f79dfa0e642038cad0bda17943298efd0af215f42fb83710e3a35c44c389110e2623dc4b34d7183d2079c6e48d8b043636b2656cefd163f07a40f38b1f1b7e35c410f8d8e963f07a40f38cad163e35fa704c1e903ce382277ecefd11d940ae356873e9dfb3bf44c08671129925f62f685e50ca1251e4a3897d0cde254a4a3c6710cda251a810c981111f223c4814f6b81920a7277ec8991ed6452277bcef71dfa088c7864ff9a0423fe2814c1e903ce40aa7fed02904463ff27b5c3c51ed54f3e1b6889a9ed7240c2f685e503ce07a48ea865103d623b40f88f6b1ebe1b1c154829f11f1223e379895a854f07ac0f683c72c7a0a9c1d64889911e042c44448b9820222e29e5c1e90032008c0f6816f2a9e05ca12bc85b10be1eac3b8825707160fe28ecd38f22064762084c13d02114e2633d963ca38b07a40f691c4a70b1c4caef432d8e260cb29b3c3d707b22372455c103020e22aa82dc5b10282416a882c2c722094bfe1258e2ca5df4bbc97f5359a8de0e129a0d32f1ed609247ca532f849e09347af531d87220d3a948c1e91eea079c7af81e923aa004400c92f5255e01cc03792f125223c547c88457032a3e3c7c680470a123b8c3038780a5ff07a40f38f619ec23ddc10d8f8aa5df07a40f396111ee9023645f808d11d928c6493875513010cb6166832c944b28c4512401b84120eac00d826b0d9233a2655ccab03994b9616893e8a3cf005400591e6a5b70b441b98314a5ab165c0479650a54f1c942c887b4a54b0f5c15b947129214a661f8885681bb0f5c1da886510d621b43c5879d0ee206d40fb80dd07f9096e0a0853904b549c61f880c903a5494607783fea47f19c489b523787e243328f9d113238d479e2dd8d75018a07528e8c60b22e5470e29c85c0a30f0f242ce934707fe47b46e38d7ca26f0edc9e583fca26b0ed404694ab2cb5446e3a7898499e71d3c679510d876a375c44150fb8f161dea6d8c4fb1b6213da410c5bb10413b663a48ed89a830afcaa34d35a22243fa659c3d9076216643a495a2864f08246a0801b1a6a0c9c65950cd8b76215c00981d6a0b70f5c6fbd553039937a63c591150ef644dc3994cf387b233ca26fc5930216137a6f3d25322e211ea132c25f04ca0eb26f2c06b00ca009a6e3c07d0072004a6e2d1191b870e440e04db787063e2a681c2391a064572215c60709aa10aa6d9c059089d36be1f28745276d161e2c385c09b4b16e49534da18cba)) (q (ReplayFast.packedGroup 6 0x35844678f711dfb3eb41138f9a9deb08a47cd4c019f9612547f58849180138367068f709dab38347c3461b8c361e823f4c7e91f3538a68ca8f868fd323cc7f08ed51d421fa47e582231c523e1a756c22d1d591fa677a87e91ee13b5676a8f711deb23cc1148fe09dab1fa424b8fca9d5b2ca47d64e29892a384e4248fea9c1b086c7cd4d6d806e35b26e4c5dd0871370e22c8fbc9b4b1af436287349adb014c23680729ad7165423e85689ad30dd438f4d5383aa074c2b58dc29a8f0c1c98a4d39801e002c0b94ce7834e3414b304cb78aa6065c90e871a83670ed43e787d122221e2c87f817b0365263668593b284cb082413249818762410a4b0c5931de9255e0d294e2885b00b4216494d88ca59ea48ac3612b35243e10493008be31d2c2f845478066151a483c54b1b4923be1e395368beb0f9c2fa48dd8b3640e246dc74d2725234e2db9498910f0e7444348cf84124c22464c60f2b0523163a88cb6917f0fb4afa48ab8b5e48221d2c3a52a1d22961cd964091431d24b19489587b65042178c3c305e10bce10482f285ff082417f488d87ba5382443c3ab1a8d1ba616c86e8910b4ca4137487387ae339a438ce0d0b811f5616b814f2431033e008802311f24dfc1f4801b114501ee476807b019e1f520a3c94d1daa09ec82b40cf878e58f40f581e704d621c405385f30bca19ec47c81e9028e0fac06788730d92123c4b048739f1209ec7514871930207ac0f383c704d60224b1e866719a622fa3eac07b0bc7249c15888f883bb023c66941478cce22648a481e91a7235a413e86c911dd01ee03d892711da07a42f188a31ed20f1c3ea8d5880f723b40a3807b03ba21cc45f83cf110a21c42548894910b0d6c1b581ed03ce240ca8d812d062121ce0ee807b002207ac0f3801f035621cc1e5952690e7240c1b5889a83bb07740d5807b002207ac0f3801f10e60e44a93487383ba06ac03d81e903d60a7c2f985e503ce52fc137867b0d8e1b247f182291ee507762f985ed0bca07a40f585f703da22fc0d183cf2c7a19ec0ee829f1aa61f563648d6883bb22fc1e7963d0cce0fb41f887d503ba0edc4c047d5911a236c46788c91ba61654b2a87d080f707ac0f38421117e079c0f58421076a21cc44288e70f9e1f443ea91110f16524c3e688a100f616342d590ff220205ec2e04885876a079c44b88db29261f449b383fa90e7225c462836f1119051e0a388ec83bb07a44738dc90fa2255c4c691150b2a571a0a3c1e903d6079c1628147110a221c1db83d9121e21cc1f8829f0d0e16cc39f886d0ee222ac1fd414783d6079c2108147076a22fa0a3c1e703d6108444b88c5114a236c0ee936711ba524c46988650fa216a4b3c814707f61c24464835b238923160f381eb0842243c0f38907118a239c3e89493131910861e78420920f07a40f383630442089c1b489151ada35ac8998906921f0b1c0f481e71b7e37241c883ed06b60d8c11082272c7a02b448786cd1ffd372670988e69b7f07a40f5829f053a1a1c8a14d5b83ee09fca074d598be617949c449879f7212247f249758ab647fa4b3c2cd2bad223e247888e92c33a7413e8e8c92b7165cb28493f8ab6173a474cf891ee6086c7ce48d783d240a4468c8d1207e087c84648d1843608a482948ab844e08847ae42a7854e19f2451c3e9054d223e7468e9d04fa3a3a444c3bb071121fe1f6835890df154ca614563831e066c29543d3876a165c0d9407b80f625d21c2d63d0d422c7a0a3c3c30eaa0d8c1fd407b8022008c03d81dd028e152c09983851112152c81085e50bee1bfc7784385917e0e144a981dd00f6051c2a585e50bee1bfc0118011026621bc46b889b12a6077403d81470a96158c1ad88bf127e24321c2c95303ba01ec0a3854b0ac60d6c1c288be828f077403d814707a64ac42b1c5e50022008c2fb81e7026651da1e9c98103ba01ec45f85e50022008c2fb87010262445c810888912a6522a0a3c35b03ba01ec45f85e50022008c2fb8953028e223a1c2c3851141051e0ee814711350e162b1890d12c1051e1e988bf00f607744a9835b076a4d9c1fd87d10f16051c4c688a312ca22e43bd4147917e01ec1c283b512a60d6c1fd87cf07a61c242dc887f098635cc46d814706020c0c88b487f917e0ed41fd87cf222224340ee85e503d2004401185f703da079c09986ff11a20c64145839129be22aa1e9c8bf00f607744a9835b11360f4ca24893b1c52150c486895a87a722fc03d81dd12a6226c4c3835b07b2220c48687d10f16260443f835b028e37e41e583010606445c4744385917e01ec0ee838512a60f4c49fc3d9130d0f4e1ad83b507f625943e886eb0f161dec07e9117076a0fec3e8878b0f9e21844b388a2870b0e140ee807b117e254c1e9856387b226321e9c8a106b616e41da83fb121a1f444b0878b098614ac09e893f02d2236c655856307a606cc45cc6eb117124fe2dc835b114224344b084c30a5600640118e2902d92446a0a85c691af24fc69188e8870b254c1ad88bf0bda17dc38e88d7070a0c0c488898d11061f3c43089678b664f8a1c2c35b12a6235c03d88bf070a445c07e8301122226341ec8883221a1f3c2b1938c9223051c4c3438591ae077403d88bf0022008c1c248d783ba01ec45f85e50022008c2fb888f8e0204c488b888f111225844c685932219) (q (ReplayFast.packedGroup 6 0x4b5c04347818f021f1a43ac111085520fe5e48c7b0de63272418c0392b5a04ca40ec5bb0fd305940eb47e18a16141c7a047db847e021a098c027026204dc05095ec8f670f3c0e047758b220d7c371c2cd27e119f61cd914a8ba71f3c43083d90e9a16a481585d28c0f3d047a285071e8500460088ce68bf300446e345f78022479a2f9c0111bc917b600892368bcb004486645e38022461a297c0111d7910ae0088e648027004400943858022315a184c0110dc50c060088d8285eb00446bd416580220592153c0111ae909d60088d6e83db004469941eb8022349a0f4c0111a41079e0088d0e824b004409240ab80223432046c0111a0901ee0088d1a8097004413a4043802217e2013c011004d00660218d4680231f6c00c80110bda1794329897d0d963e5c238801f892a3e3a008c01f070a004400c874300f614bc2f182bb10ea225c49682f51195007e04681e903ce02b400880190bda1794328801f0d9a1b2c8e295611a060fa418488ed0602012a046c1e903ce02b400c85ed0bca17dc32886cb003e55841f6871c809707a40f380ad0bda1794329847100321944365804b20c9007e2f685e503d2079c05686530032194436586cd11f2181c00f906508e2012e24a88ae803f004444d81eb03ce0dbc9e789271206441c33e4011802200643a1801f0a5e4bba00fc1e903ce004405680190be6179400f89270cfa3664b1e401f87220e641538926802300642f685e5002207ac0f3801f070a10ac3ed86a10ca6441c0f6804b015611dc04688e310ea1dd448c82bb0d8f39342448e54811b00643ed85ed0d4207b421581e703d6441c008801f009602ac2f2865308ee1d0c2978f951c5a22446dd808d137107b621585e50bee07b40f383cd023e33fca8a460780321d0c154807a88570e142158606870b00642f6867d078e0e143634703a01a40ec10f908a8d8f006420182a68c5b06ec0de83910c3f15ac0eb460786f60c7402592908a5f0ae403d44938d2e1eca025c5ed0bca07a40f3806d0047194c8ea4019804601e402580190e06033e0cd85ce8033008c33e83c70be617b400c8b1f114620c46ac40198096004400c807508f225ba025c0230cfa0f1cb1e82450fd207a4008801900f6235c41f804b032a01bc6ac80e7019e1b1c2f54023804610ae303807b06030ae449342f587020fb46df40238bda17940f5842b00462344491838307020c043038dcb1b9a235c19e82f50ca611e4238833b0a590c2630f88931215008e40e842b0bda17940f48019004617dc0f3918111a2248c1c1838102de0c2418e87e10926403c81f88d720fe382479f871b0c5a194c92f909d08ae11e483985110a5e421a491c1950855207640e88d18c0e20fa457c1e903ce400c81a821d20b9224e1b38892903b069421581eb0fc2124c6e6819524d51f8630385ed0bca235c3f086528fb7079c0f491d48857181c025ceff03d2079c41f88d7207e403c2f685e50032008c329925f08ae11e42389073210e41fc215804b0c5a1f6c8eb881d0886493c79f8503213a063c937489f87c64482448c1e71b1520de2ce942090631a9c36a47e983d6079c93e867c8fc311e42e747d7a3e646d23e3cd3d1c611e0669e8cee8eff23447b9477591c622bc04a89188c3f0d8c1b788908c0f254c49345c78b36155c2e345d38b161d5489b45058986152c29544939462248a01fcd79007e13f21a4d27f2c8d098e36a865b0dad07d61ec93b7058e1f5a0d7c551245d06b60fa8d8680430d241a283ac800b00147f087e91f7a119c0104097913e075a014c2f70dc100860028fe1035e00847f380971f0e01440148feb000a3f846b08d650c2a00d4a328f9b0402381c66a825f045a19047d68fcb05e60ce424f926d052e3a82014cf9b000a3f846b08d65044608a41168f871ee23eb401a8cd5042d00860028fe10fd23ef47cd8223045208b47c38f711f5a00a471e8db90042384c7504029881e3fbc0d680051fc21fa47de8d611aca098c10b8feb0c3e12547e5846f005106b60028fe1035a06be77a8f70835b06b404b8f8700a200147f087e9006a3e6c1168ead1f5a3f5c207930b19a230f427e84d30a5a310a0d6c0971c51043616b941a812f00147f082231f3500a641b8fd6800b00a47c38e0d0c1e00d496f8fcb000a3f5c23c896b033601d43c08652800b4b7c7e588c905be4cfc12280350c0e00a47c387e91f7a357c6b1896b263e103c7798fef09a600b456887db0fbe1f848eb87750fea1dfc4228831092e30f42d6850509263a8497a80e701b63e6c71e848b0136025c0d781ad000a1f1c086885d0a7212ec6d285d292d73eb4014896b1f0d181e22b86071ee2183c60096751f9530063f48dc292d708847cd47818c5e01344b546079daa00a63f48fbd18023bcc0168d61119e3dc430387811f363a8471e87e91f7a122c1248cbd01d21dd411387df1f5a00a495784651fad1e0602888491fd612547c446078fd23ef46b088cf1ee2181c0288d810c6a53dc1f6831d18023bcc0188efd10920a440738ce925e24b040378fcb08ae11e40a78fd71e4e01243c04efd9d4200c40288efd1eba3e269408fca9ebb3c9c02287e91f7a35844678f710c0e18d4a7b831d00a23004779843f08b21e047eb847916523d723c0cc3d0f013bf66b088cf1ee2494c77e4c019eba33442388c009ebb) (ReplayFast.packedGroup 6 0x26161f59332930720fc3428f9892ff54b48f7497d823e06724bcc66b0cda2c92492c11d015259da422c3d7076e0ff449287ce903316cc4bb46f78dee211440c49718e5246e24b7cbff027e2b924b5c0fb004d17b62ce85ec92d319d44b1c83d102d07869c78c908007000c0f040098006002240bc003102d206e001881a9033000c40c476780061d9a4aec749192925664ac8ae492b70fa41e3823924ca4ab24acd1c7172125562c886f328a5254e1ee813f129f040c92b4937926e279a4a4c47b0c7a4a1a4a2d327238221424a0c5991b4d24de2548c5e925f1eb438d492d86ca4c5a494cd2318bd24968888d0092430b44676491f87e24a640eb814d04e920761f7881d00fa215a48dc1eb112524661038363056240ca484c55d1fb10d161a280f51211245e34b897692170e0c1aa490980b605ca192c3e50e4e06848888861064a1f1201fc1fb26be00fa482c23907da44cca7e87ad1ed208340f549038b321e244298ff3196923ee3ac8cc28ba7174caa348f98b2e0f944ad89fb2c7d23b63b684a091d722b488c48e3876a05242d88caa91b30f5cb28487987aa21e246bc5af12ed23460df83912885232e8ef84e0822b06fca1883930722028c04e811491834c34a068061085518b63169445023a044445640039182000a463c3cf27452306252894e8c5b055ca2194450c5a0e6c1c880c507fe580c21548bb904e0aac88f48b98996058408b92c4822b045445682a703a522c66a988ad818a030401348a987e209d40e9489d91020fbc2cf81d32232057c2bb842b0f8e21f2440c0c5287d21f6055927a90ef0fac30f92c88007000c4b8432f840e0cba423c7590b9d1dee88a878b0ef622e489145058b721412001c003129d202e2858d30900b05fc87d47eb8872237238ac5290c7a0c6a2f6c3cf0f2202841ff80a90bd9000e00184a3126d175e18e87ea8b0f219420cc797082f503c24c81f680e300dc0298070882b0ed41b592951b4d104e2a8885480071c542eb85bb083e1c1c20a80030826106420b8983131223ec4ae87490b664e3c2c888650ffa44549538d9f033e24142c388c1079a14cc2ce93ef07fd1fae38f871300091c5644084a9129d161e46c92b3118110564c485b30e2a24a42eb85bb1312105429985cf0e861d6449683c30e0e161c3f544159312175c49491ed027a1c5420a8dad0eb224b438a89290bae47b409e8989082a16cc38a83c3125236b43ac87430bae16ec383858713121fae39381ab033e106420b87c910fa214c48545878b32164c4b144158e4e067c20c8415130625a42cc85b30b0e201428947158e2a24a23bec7592b2d1c5600188d90bc623022ecc5bb0b3a17322ebc8d90007000c40585ce800f1e5c3c595048007260c2da898900061d643928743034225e49ed88f910c9000e3f588a90006230449483b70e4a068420c84170b3a001c95385870b2a250409685d7028206bc4a245d787ae1d0c655836b1209001e1eb874310161e5c3e881cd116a05f447140038fd622a439287431016068420c8417000622c449783e5000e1ed443287971a62073c0e68cfb0e1202dc09e89210a5a16e4223852b1a02132c43b810f885603a2003c5951235000e3f587430006202c47683d70e4a068420c84170f921ed43e78797116a0734209841502fa3c242368f02800722a439287430342176400380030832175c20b889d117622b43cb879922221e7495385870ed61f3c435859512360edc1eb8dd3195626140bf810f11961df4423871527c6262245dc0fd1152234244ec80b113922d61db88e691531c943a1880b0342106420b859907861f243da87890f9e214c3cb877b2a06369c39991c901fa1bac45488ad028205e4473891f222e2482456c28b039a0f5c49748a981fa227414589091baa245a44ec413082a05ec46b488b8b3a172243cc2b728e51fae405889d0fd6173c3ac89288fd7260c44e89190e4a068420c841710f216d4445856b0fd6246c49288a9125d1fae39281a10832105c3f588ad0b320f0c48147eba2da4ed4044894f0e4a104c20c84170b2a1f243f588530922209c33588ea915b1c940d08419082e22d445d88c7115316544a9488b923216d4392880b0342106420b85c90e0e16142ce87c90f6a21f442988651292242c1de83c3115a22ec44588c728123764454490b921637f44ac4949924a248c458487d928222d41e1890a90f321f44a484b510f121f625484a710f924664058926913b202c2e785b51139242e3928419082e1644481c7c910a6255244ec74313061c9448c81a10832105c4c4889d1206242c43287970f9234c43c48853299a25ac4ae8d9f09ae2414a12877b118125ae95889690a160a2a4aac9791bfa253a4a9c3e527024eda496c955094e25fa493c7430b9d248e3358cb49233202c471490b91da260a481c9830e4a068447cc58711db16544a748e38826105446bcfc108da3eca405c55b113a15442998969131216c4465880b0f3e07fa468d37b1181232e20c84150282144a457c0bd01762ab244bd55d112e1d543a78ca8912f557444b8c36914734647fc489b853a26d244bc7471871224e11c839305ae09b48a3803b004d1f3688888611ab50a161ed820705660a122c3c41708321ed22b2c53f1b3e2c2442e85650f9a161a448c89106c20d945d84891942a0d7451047c78856)))) (q (q (ReplayFast.packedGroup 6 0x2f9452d95ab0722455282bd101076a06cc0bf88e6a0a30e048285053816e44ea828d6071f5d410e899903aa07f0e0c7d7903b86da488a815c3e906fe4cca7fac23920563fd281cc1f1154540de1e4966b023210aa815c0a7197540a61f48e4d26653f8609f83dd1fc14086a25900f81d200c4059428787b6081c143500d816e234a802c75b2b313c463379382994f19c46534a0f8f12444450745a7894a169c639478f9aaa0254a4242e1878219c43928d55012a1e243c78f110f8a1eac1705003827a495a7ffc7431fdd3fe68bd80a7073a01e4a7396768b4f12943a385a69e133c2436b4ff58792029c21095b72ced0cbe1b3832e9fe70aa48924fef86fe01e22c6c58d14e52c066d38b008b4f12cc2528b7d0b4e3fae2528c728b4f169c2528feb07d616f40eb893502c222b42558069187d3fae2528d5d15b53c26a288e089c9b36341bf4aa58cd619bc5524deb9c9a149a6f2c64b0da9283e50791c713fd2ac63448ab08a7b586c29e8a229ad7471c50549c38e8a57ea043cbd1010d238e1ee88e28fcb1c946b541f58e9a07d20d9c58d036500b601687e48007011c001497d86ee25f22ebc5030bad24e629b89388eaf0144594432d87be0cb23a7c74f138504ee3ab813a80e311b40384605809a37aa216c605085919fe06d867e99774ab411c83e92cc20f1c78447af855e1eba00dc3a10035095e1d9825692cb0ed44b24cab87ae32aa315c1891975000e31580029b873da4922432d82860cb2297c3cb0a5d2dfe05b889e93970d945fa480587aa0f641eb8ab08eab0f541ec89ca8b4f379425285a718e635745be45a7894a2b6c2528649094a3f5c2d3875518e1169e2528fd70b7e1d7c6e18feb0b122dfc2d38a2716fa29cc6388c730d2e4e3c9dd8977100a21927f5c3b7076a29d25bfc3d507b22dfa7f0c10124ad3f5e2528c169beb0b1c6fa4179876a44040bc88e69f9704342154989879626226e1c8b91b853ef69c78c38975b040c5d648bb876e22ea6b0c08d01d122e62de88b91ac2028c04e88ad03ce07526b0c5bd11723ef445881e7115a35827dec3cd025206ea5a7cb490cd62d3a6b0d119073a35846e24fad90662c2a310cee31f1a3e4c3108f9085b308e416c4f278bc217a411c8f2727bd3e6e17f91ca9237226448d9660847b08f43534989a22a26227c4cf87135d39be01a80331cde52b27c3c0bf13913df68e389c89ccb00dc21e4d379cca3a840374989a75626222f5d1a51a6e09b20a3c1470bd53dc65ce869719493d766398ca923de2a5a264c4c90a593d0e05e80bb155d3bf677e86509e7f2f441354ea9aa124e9228ed1530c6e1472752cc730e8f1d1c638453f8a7e3162665cea51d6e087c754423d847a51b216cc20b05b2332c1d64f2784021b241364cd9a416230c1998cd8807708e41e3803a99b3336434d875a99b30fa411c83c724260eb434e86c91ed119fe44c867f1237199c66c42d985b2083448d4f0985fe09aa781c2c905662e7277fc6092af93bf622286310a593bd6ae282009de70e8c07d8bd09dab15b42b585289d7b0fac6bb94491d5b0dfc20346578bc2195a264c4c90e393a8601b803309f139960278053274d1ba626486e89c9b48342944e3da32a4d841aa410d82c60432374c7170dd100ee8b5803b04d9228e4519005206e087c8404e31ab0e09c2714cfcf1efa088c7c84e13806e593a6ffc239078e4ebc8b5457f8bba4b8a2bec57f0af913666ff8fd509b23eca706c1a72341382636a82630d4d32f61f483c72416230c65e915b22b2484c5db4cbd87d208e43bc920b002e32f2703c56d1b064e5c29346e784e21854135457d8afa1b9c1d64087804e339c0434d05847634126f2c5bf112d1d5e6f287570e9e32926f2cc390e9630d26ecd43d03d536661b189d6896712cc6cc4dd3835a09aa6e6d103237d372e15b909a9a4f349c5794dc78216443238ac1570b7a1c54916408f982e023c535403b807647f26e1d44906fa0dac7d749cd806e47d24cac12509f5237e46f899f132a04044e64dbf879e339c5e8811d038536ee02a918c91231984042847e86d70dac4488be286d722441b54db982d6058c013436b94320dac5d4456598e22ee4513856518b136965d88c370de630826bacd751b81366625289de9b0715b49884d7f93a2367c4f14d7b93c627b437989d09aeb4f04a4a4d6f85a20d626b2c3d92235358e1ec83e32cb91596083856489ef4bf498a84f697272e4c2c14d618ade021a6afc01d09964d726adc0a11a4135660ae8d489a43056c6904ce78142339a6a9cc4f084a321213ac5bd07e244640eb816104e934f62aa94ae8653081c1944d3383d63da2693cadf0de62ad2690c151004d346e050826a85cb0b946cf4d1982a204440ce4d0fa48e5542686c6f31459341605080870ade1eca681c3611afd0a2634b8289271d33ee00b800b026d31360198c4c90ff083443f4cef81764d62673c0a9004d3346893829e997b456c16e4c9199224e2c5fe4c578b321d2406e8d309887035474f48a9876e544c473409787e208e41e78ad1012e22a413a82a72636446204bc14d0222025a600c5e125692c969ab94c8963f45446d749c58ab22712139c39104e52c262c8859518a507860f08b8e937326e45e24ad1879e578a4b1c96324d128c63ad917a93f745446cf49b98de631da4c4c78b2215) (ReplayFast.packedGroup 6 0x255e1d987492cad1ece45c87b28b1b16542c6490fa9624f8a471c3b51f2a0ff424687d10f1621c246dc2d1063123161ae88e290e3165cb1f482b8952265a412ca2113ea51cc4cb48238d663f723dfc3831bca0e023a7ca3b145e175c50c46af9b6617c2334cee309aa3e42324c9f1143a042c50845f18c72465415045d3905a28822d4c5a9144d16fe429886127b516a62538a368b4b413c905458d85560f5491f458b99ce1e422b2c85310c2236a29cc13d0a091456a7a8852896336bc8a88922865b2c7cad341db8282255c6d341b38286050455e417987c257320b3cfeb094a059c2c58179096231b20b3c4a502f2059c62f81b3094a19a42d2882b0ee231ac0ed8df51831076e25286690b4a14e4412911518d614547eb41b382ce12940bc8c5f0cd2169441188611a4a209488a85bf036630245fb85f1118a2d5cad48b0c836706cc0bc897a8367059c252817903b6317c33485a5104621846928825222a14e41968c7103662f6c28a8bf2836744543c581a50cd231ac2f888c50a2a29940d98b61162a0b4489983cb0412382a196c167094a05e462f86690b4a208c4308d25104a44543c5832d14ba2fdc5f98ce3103e32d42f88089161a199c8b58b56865b12940bc816703b6317c33485a5104a1e2c1968a751b4e4d4c5dd432d8cd2169441291150f16208c43085bf0eb6566463585f1118a2be4a018b0083b712940bc866902ce0cb42c5943b18da31840a081da865b12940bc8669065914561ec85d32b8e1abc9dd432d894a40a47de43139a4a050c28a4179936e05e212dc7bf065905e675284a518e615940bc84a502ce0f642d483f3034616fc3af8c5f0a72096c2d28cf32776209441587090e261a1c88a877115b631c45fa8d65076e32b4ae383ef177221c43758667079a0b441ad86cf062647dc48793188acb129463981790aca12940b38c5f0b4a208c4308c171a4a4d4c5fa456582ce129462f85a5104621846928bf5094a059c62f825b15b61594055864882f3059c252817914e6317c639853906de1d3a0bcc4a50b1a3a942528fbd02f2305c4af8a72a0a308fc013495f8b4a2094411886118e634941e28c7112be2fd20d9c1b314c905e60bc85a49d4b1294752502984b62b6a7dec167094a317a5afc03916bd2f6605e8e7692af0404abd489d88822f6243ec1430e2644e2055c881113a03040f6887d01560e4c051842b02ca4ee23d9c3cf014e1ecc4ab45a58b4a470a4d3c1430282269a641d66919050ca61ed83289c1744543c5920292b708fc6f248f787e223da4abd47d1b2606ec2b58117115a256a3d9c0a7079e51f43d981bb110215c408b8bd11c15106e1e582390836255a6f0c36f1a1136a61d183950629243e48791b69acf383409b49d383ae0fbc4e9432986ce0ca228ac7130a292eae41389a294530fac0538d932cee15ac99995230316075a4e5c0c90e8d25ee2df83e71461256e51481d4925b58d45f1474787de44640e9856b0e8d240e51492c891ef032457492708e8f220444e815f0856210401981bc8def1eb40f4469ba4e2107c2bc80c907e20694461918512b6016c34d926084b70f9412d46e78e1e1bda2e0c8611f7a2da22d5cd251585169e9c78b908b131a5c557416782ce1d2a20ec7cf120655520b3c41d094a36a40b341db8d1221ea0b3c4b30b4e24ec25281db02ce31cc2d483d918e20edc56d892d17e9059e87e8167094a169c3738c731656076c1ec8167083a12942d385bf15b616ac3e782b92aa9076e20e8fd682cf059c25941b39b4e2eaa0b3c41d094a36a42528167096231aa0bcc8250f16421a0b3cfeb0b4e129420e816702f20324a9c85a90b7e1d7c5958a73182e31c41df89cb07b223dc6f04179894a163420e84a515b606cc3a341678b4e05e41f880c92a72076c0b3928c82f316242d484a5083a05e42e08adb036729cc0d98c1682f310742d385bf0ebe359ca63903f226605e4828494b83e20af433690088e97129451346698e9631aa29fc2bd2b9510762528a271fd6169c33484a50c9210742d383e9094a45ec3a1894b2052581429f874715b5252e20e85a707d245ec3a19353095612942b28c3f00c640da3a3c3e512f6462220ec4a518e6169c20e8669927612ca20ec4a50e8e19a42d384a5083919a625287470cd237ec25290ff15b519a62d384a50cd224ec32446698e86169c2529101083b16241f48adb220643ec84d82df165631c41e0894b14e62fd420e8c05027e214c9198cb52cbe1c4438686010cd21bda881ca732a6631c2880d35315b61d0c87fc589210e43ee3c490cda222218420b509b8b12421a129c1f104a5421e5398da717712c065808a44a0ff12f43e45073857a07c480450658f16415e5018d5513e93f2e68e878895df2a843388aee9bcb0fb48f54d35841a0dfa5f2c69b1bc91b9e1f681a3079e08e405391470dce25c40f581e92949298e1ec8af494b7030c063802685b3082416c48f792ee199c47b48ff97a6209c58345ab90c234c4384940f0d0e4444145813d03ee02dc47f83ed0b56560410595ab28960e0c1ca82f5021a10ac0e1856d0ad6360c473c53108de15822d5c3ed0b3e444443095ab11fe0e5411f820b01563f2c0e141b3876a415c0d988e70f1205f469a41798b56208c412882b22221e2c3b891c914b643fc0bc8a6306de22d252dc23917ce)) (q (ReplayFast.packedGroup 6 0x2d3e1728c928ccb221c3324873a22621ca596cb4f165922961b98cc089372294a9841c7838e126c289431182260c42814c3fd200352d43e74fbd829232aa705d27f1f7a4982216c2d102b210b4089405580aa55924add6370ca510b60d4895a81db49c40a9814d197203241f880671c1500b6076842d22ea00b27f5d35b25953f5e1068d6e9f7b18fc2964f67a3c257aa784c2c905762d120fcc12f03f25872574c3f115d2074a77ed63728b53bd603795e529e11bde1f881a5047237b41e586f71315244e4898a3a9d4b4d4c3af4e0ba0a21de26fac05100dd37a617f8f66899313242944de584720f2ca3342f585ea06ea505ca0b16291e3e1df878e9ad735745494af1961a1e5a091c06702451a3634b868d15e135968be8dea9a8708d415493f8851f06849c7886510d221ac3d8879d051d34766ae8c389a1b03a4026807499e71a9c31786d699db4e6407445a98cda0f042d44cc185a20f3499847e3894a2df23b4c17f02fa495a0aac37502aa197c3b483930fc517a62f4956e995b2f549c78c9b90ca445447fc8ff177131b638f800518c31c4c5d44c2d87822c1a5fbd2f301592fce3898a6097770f045234b958e26275a4b4c60112d1021e4638d9315a204442b7808696ff2d742eb8ba496af2e945c885d716b90c06895940d01460274180432380ce0c8a4ddc2ab13751c8e069872292c719644b14b1587c24ec2580c54f0b012a7e1e495f68d9f07f4ae286ce92d7019c0ca896a8d9f4fec9a586ce944f4bcc800414f829e44ba160c3d70b320b0250dc6b71f491fa61f787e8943355ac5a0498f80aa46cc4c74a17953e07c45594a0f801a3302506c06900c6009a152c611054a1a0a502c0ef23d1202634888092ba127fe052925893f31f8c1a749f7858e326a4fac3b51c2126664cc82c705622e524cccb67056a30b2195c2cd0e824814195487d8bba45649ef4323a88a4c344564301854e15b42b581d703aa0e6c06288ad060203ea147c3e50e4e08d434b80bf0eca0c8c14746918b5e21f21dcc3b9046a1a424c8c0c328951f361c9931c8deb1bd444147b98f9a55e2123c3b90f72091c3b249219736081c60346db8db6327a458c24122bd22ae1f98871abaa2f223e9c3ad05260d621b2c365039d1f1693b835881270dcc04947158e2a51123d2cef50da11d9e10a83588db71c7c37c800483e711f434b81f28d2b11f435746918d2e22aa1e9c3ef19d90c9688794470b462dfa167c59512f50a0611c87c4810f029c45688b102a6021a117c11d037907ce39384bf270257420e7c3d92bb5024e1f7892081170b341ae95d6808b3bf432a400985620ed42db83d90e4e0ff43e687cf0fa21f4c43883d3222221843d2808b01260a2c0e7940f1a6203b402286950d220a04141876700121d9419286db10360b3c0f98369045d23de1b48dde8f8b32e447b41e5907e50a2091c061004d044e0898123004d078e0f181e50f8925ee344914092271c4c50c489f8bbe194a286c50d094120ae11a82ab288120964bd8a388e0b19c43828826890308d415585b709011d5ea9288268e0b1c1442d46af8b5a50aa2d4c68b2281120634b80bf113d0c8e19188d2870f0b349e2827f24a90a162208f3684a316a451986af04a20a143ac93a8850b289c24085690eb21d5c1c389fd07ca0a144fa83c3104a496c4c8482592fe265a1c3c569070e27fa2b4c7592b310e1e3ac8285070e27e21c4c38d051d0e1e4cb81c5141e47ba142c5b5133227dc506949101721e5c3cd878b0f620e244448387142e37ec1428a1a89031d5c1e387590b9e5664acb839d07ce27f451d8a3913ea12046718789222235aa240c5950b6e0684393808904d603a401a804d016e036403a81f7003a11d42a8879f2a021c7c0028481091615a478c850f145d1d5e9da882a84a3289c3578a330b5220ac513825126de27f412888fb0eae1e2482b475784a223ec3ac937f078a28ec1f285b7072a3fec2e783e92222073c05b829d201e00343ab855710490946513882b0eb23fec1288913255210341f589fc904b209451c491394761d642e785b707ca28147848913016e073c8328796922703a48079653001a244a502c2511ff60dfc3ac85cf0b3a363478485cd0b7211e42af48e3846a0b82128c7591bf60f9c8bd840d075e09442e788250aae3c2445386d30c5e568432948a7a8a2229a412c685026a27d450a8d0d1de2042c5164251941a281450b89f7046a0aa412846af946616a435788e31442209451348f98b3613ea412c8f9147228ec1ec87491602265c4fe85ed058a2092580c749160123e69b789fd276a28e451d8749076e165458a89f51432527c47c848d2b8d2c563a483ed233253f43e7820b116a0044416890587962412580cb01132d238e51388e31441137e37984de961b0f0c6f448e391c620aa580c2c510892be61b18a1891c728cc47186ae94171e7c3f248e3a76a28ec1ec8a390b2a1d2450589f5056244dc33388e28f9b0f643c4878b0f9a52a2508c395047e4f72357c6af144d280e68e88528d5f280c510444d8d5e1132501ca1114052af68d591bd0dad29766aa878907b234746a14a1d859a4e12508ca390b2a19c451d83d90e920ae489b49f1879a37c408b89b7885607024bdc749147523b621f88ec89270aac249495fa416347caf48dfe84a307c404a82511aa9) (q (ReplayFast.packedGroup 6 0x44543ce8d9f184235342b28ace83cb08bc61b8c0b13da328c0f28ca88b972bd456189af03ca2bb2045c9d7011627ba2b2c0bb26f108be12b8057272a172c44e875d0d0a22dc1178aed15ea2b7c2b28d9e845f23f41178c8091fb23f411780d713c523f61178c86916f30d425a89da8b970fb49ca859d024215640df94310eba0e542e5857509f248ac30b870122b6347a44ecca3113a1d744f695bf1951227612b8c3513b630e49ca80d7159d1c8e379859103a9170600b91e10ef1095e0b3911909523192048c2bf0ce2024412b88268773059c59f42e586ba28720f2c2cb0f8d06360b38ae680af063402b81e5284a0ab62548bb883cb0634a12805713a10756a928732831b015c05c815382ce03944f440b982ce2f2202bc05703ca02e49ca8b7e80af07540c680570172446c0f29395055a054c09088fd056e26ea156c7431a9a249a0eac18d0172446c0f2939503aa1d2487f89ee83ab0b9415b8722831b140c05c81e5272a178c02b82df0e3e0c3c0c6815302421a146d28c2317ba2c5c70a83b8831b02e40f285e32236015c2ce85bb02a607543a188b7031a1a940eb827387224f620eacd9f0b82214a0a9c59d0b76214413983fe80af02e488d81e50b3a178c9ca85bb05be0f3c03d918b15a20ffc00a815303aa015c02c82ad113a278c49382b711f9249e3a48c8691fb2fec3e38c86913b227415b82e4913b0b9439187430bb11c8e896858989522fd2172c9ef0e920b92156c5030e3e1a146d2830f20b23d64871850921d6156c0cc889d063e431a0f2c167172e02e428182ad07e6225c3af9119056e079438f84e121390796a2381e523161c8ca1841e582ce0adc1f9875f112e0b7c0f242ad82ce446428189a502ce501a05cc8fd223602e44938af5155e1d242c48adf23160ab4551458981722bd42d7911b11fa1d244028d9f10a621842c4873e924f26bc05cc9b311fa446c1de85b1138e02e42ac918b124e2e9457f874910662df2493c927254902e605c8ba5170e1d244d4cd9f296a214a05cc2df0d0a02e476c89a9190d271e47e911b13de27243a489c7231612044df49c7a23623f44f7874905ca278a4d9c16715ce059c88d88fd07e6225c1de85b113d24a945cb49a98de6310a47ec9ad05fa23f456f911b135a0bf447e89c7135d23f64d489ad079223f43ac840b05fa26cc5c38c871ae22fea4d9d11b135a0bf44d488fd07921d6420589b3138f0b7c34280d50de63d0c74f49b38a061c7c16f8685172a26cc4f289c71ae227524d9c0d50de63e1c76b49ad93b626ae2548c16935330bc0b38503134b506436d48cb82ce447a3fec167172d13860b39454890b16443798485090e232c4aa44838b221bcc3fe9115254e1384241895491fb23f44d284a916f923f647e8aed22360ef457a85af13862b6a47ec9a51352446c47e84a918d523f647e94ef05fa321a47ec5b111fa12e463949a9934a30d425c8c16934b446c89089a9134a26b417e89ab136616bc47ec8fd0e8a27ea890c9c9223616c41de89eb13de270c4ef4567a232059c2b34d0b90da1dc4685511f83e22c3a88dc9ed095231c263dc16718f544660b389e8985f059c6174c3382ce30ca889c1671939327e0b38c9e86bf0d7c4b34dd38722075a20dc2390796374c20d510ba5aa31ca883c23907da25c40f482d984720fb44b8915d041a0b640f5826ca207082ca7e44b3a3461b420b3c167096502f605e89aa92bf08e44af4f899e863e22505c1a11415440631a8354a1ff12a463950fd97e62a225cacb9513dd2aa62cf95f0817b02f45545083809e05ba1edc3bb05be07bc97e966f07b50fde1d88369058a0fda702c3b106d2381281cd22526a206f26b1c3eb266d1fc6393872519511e9e690941d004d0f6eab395b085df0ef417741c787861c940a0819f097e040ca8192570f1244443f886af038e36f2177c2a903e208d439283db059a0d7c3d3872d05dd2f9e1c99658975b40e47af82a915451926324874b17590c3e1878c389563113c9a2805903a5075615381d48e9704040838a6689bf12fc26f44a5818a013c963416782ce12943a54aada22a1e2c1e18cb5036e199c04492fa8d1b1a345588aac96d7358c5b583db17cd381e21184f89bcb56946404d5f9aba2f52252c06d094912ae4918ada894b12ac2528c3e9a870dcc2974d0b87620ac49f0498da2f60e744c645a98e8a16a2216c37308591d461f692aa862716bc18946e38b221b8a187c503125900fe187803e88231d4420849cb87b6350a2a0d60128fd05360a689ca8a7b14f42a048a59a1622920fcc6fd03f12d460528de4812732e404947e38fc62d420b3c17702cd21163a48844864f15ac703409b834e357a04cc399064d006e1cc801a8003026c0008098a04719bc8394e45a5be14b2558c68d15611ffe3ff9609049a39123ffd0230ffe420a87dc0fd24ad16ae57a85ab15c9426e3088700a10f1bcc6384c758cda31d283fd07f161921ce43994b2910f0a8c10688869017202c145480186d220027dec35d1f792db65b68ad2880346c4200506583ae0426166835d0211415e31e928e998329cc4138a468e2b153c03684c30e291f1e1d88cc08aef12a462c42e593920b944f6422f8de63fc20a6c41f24e203242b5857702a6053421587c7045e009a828c35d14c1413e1558cc186ba073a5f9cbf3152d) (ReplayFast.packedGroup 6 0x1ea43dc91ad00da2c34698844d0f2e07344058cf88f732b6c03684a315a51ea62cc87a7161a1f441b488b48f4f2abc3bacd0b271d172e638806d0b95185e2ec86170e861d2449f85cf157a2a546388c851aa6042c77381991179185e2d787270c2e29fc5218a73152a164425f8d9f034250b230bc7752b4a01b430b4775990a0da42c444858b32067c56f8adb021612fc6cf885310ba1f243b7848526e11d4ead28d5d170d1c8e1d88af317461ee464246e395e6231460545d9850216ec4e2848318ee324c5c8895d169d120e2dd89c50bb24e541d8848314fe29843918a948bb31d0c3a4893f0bb1120e0cf85af272a1b8c8ff85850ea609e45ae8bf517f64e3c08584bf0906219213cc19f07620f64393835d059a1c4c3e38d252aee21944338b870eca1f0c13c47538b5e31c46058ba303e63212371c55b0bb21b8c5fa84a317d51b8e1ae82cd2aee185e62284a318b1176663885cb8946313a2e0c3d90eba328c04b8a8f191a16642e08aed2b4a46b4640855926da166c7ec857515e2202a2e0d39505021c7c6048b9d0d464e2c9e445ab94c241444b345898b26371a117c057045e24da2b3c16716062d046cf8b2e84e7059c50c422fa88a09cca2141d583aa08ba2b2c3d7205112f60b38982845f12f402b89370a3a234444b822e8a3b059c3af851c897b054497984bc8a3b20fc34288971fe108be617835b045d12f61098c2f097a0b147c544bd82ce273c40089bc845f4464162822e87ef059c5818b411bbe2cba117c167045e2b9a172c1670d0a20fc86442dd82ce2c6c0f88bae857f059c50b422f8b6a33ba109c16710e1056e0b38c4882a304ac4928057126e35dc1e781a302a208e41f49419275237fc0508d2102b6257c1098f270d92454c7b4826d045e4ce41d6421387d215f48ad875b22a623c20adc12b02a24ea43a19419079e0fa411c892500ae24dc6bb81a30aa61554017875b075a3c9c2e082dc82a3015c49b8837025624940ad81510ace506432b807304264b2c28e86d4842705443a1802f0256015c49b8d770ace506488c815b0cae084ca6c83cf0346005caf082bf2596100c1d680d50a3a1b4413093a4857f2494a0c865704020f3c999839d03cb0b9405641518426056c095892500ae24dc17e83cf2832195c21e82010ace0544acb839b073a09ac05080650f4d054615f8925079e100c03281e507ee04440a8921d1de6376413643f7879e2f44673826a857f0f3c68c93330be60e7468d421382b604ac4928057126e1554a0c82130cae0804965819b0159056e095892500ae24dc6bb83f7045e04440ad82be89734ebc97d415b87ee015c49b815b00a614b21fbc12b124a015c49b855500e6015c49b83cf06bf056c0cb805307fe15b48fc42e58d9a38c215fc02701aa3412112cf8b1eea08947c9425593f634c2117cad1079e0ffc0dd8d5b1b0507961e7856d099636fc2be412b825607562ce8057284224da095c16700ae24dc44b875f0256525441f8ff082570f3c342812b155237046ba80a12436185c69e86e10f4d022e2d9891680f7059c601405780ae50940a9405780ae095c03d88fb0116274425a8bce80f7022c12b807b03aa518c0f28bd50b5e2ad49ca8c6119364f8a0f2c9d128c62f4c0f28845160d07967d68bbc80f7015c12b808b0bda2ec455a89d128c6140c0f2807b18d907962548bbc83ab022c5d841098b76247a045c05701161d0c661808b0e86095c084893f0bb207940ea874915e60b9460541e593b612bc607410981161d0c12b9395021224fc4d6874903ab27bc2578c5082132bcc4f68ca9186e0f9406bd4b322221f3c1fb4097812e035c3a987491949035e61a87451871025e6518ca90e9a30da048c2391421022e12b808b0bc60bf49bd80fd012e035c048924915861b8c56f409181160bf402b8257012e178c06b937b01fa04243429349011223ec2ce83e503ca40e404881d519022fec4f182c30cda1ea20eac1f1077a140c38f86f30b22367c81781d510b62e5460487ab057619b412a41e580ae4ab41ad89671812275c25c8bf4821330343ba8c8681af2bcc605835f1951025ea0c808a81232d145998d9f27e6214a045c25700ae035c0f2808b097a08bc04880970b760fc40eb81090b11025e28185ab158621943e39115057e367c551918b15bd02466068af506ba025c5a6809118e508be4eb89ef045e26ba25ecca915e6302c117c5bb07e24192045c3b10b62022c7de8c0d181608bc5fd918b108a2c4a117c6f30b220b1445041e581ae015c5f18c3903ca2b3c04b8b1d182e1d5c61b41e598722f8c692886b0f3a15944ed40d780ae095c06b9395135a08bc25e8af5135e16bc0f28d9f15be462c551882715b5079657a83d90762214c42f88610ee21cfc34381e515460afc1b483f8897b095c11785cb106612f2422d0011a8120ce1628844897b16c40d08257045e1fc42ce8833024215648c59431137e02244ef88270b2a19c423e885310b61f243f684bd1c0e1242419c257045e16c40d087f113c635fc25f859110a61f2423e89de8b9727bc4d48c8723162d344198c72845f4e5402b8af313da32a403d8873169501ee1f6910300f507960d183cf0f22028416c40d784ae08bc0f2875d113a17642e583bd0b62022c7de8c0901ae303244ec1e50eba08bc12b8be313b630e4692886510d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e475e418b94be293c68187e282cb012c1e485e301ca3af20a6c54110e5012e02585e304ad03d62548a568097012c07a8165258e21dc06288750299059607a809d01460a9c0a6953b0ad6240a0a6ca2901922614062838504a2178c2ae8541031503d61f583c9037607042b5953b03ae0304009811d1a71012e1f583c901ea06ec0e0856b221e54ec0eb8033009503d6440814d07d6028c21580a7013a059407a82d7048617bc2f3871b0ecd062e1f585e30792138438f818b014610ac04e80f50486198c2f390e92302125486d418b837607040c5861e81eb0fac1e481a3120a54ec0eb80f500260eb42b892c8920b0fac1e4856b0af2383496448ab936602fc527415991562aa459a8cb9031a0d6c1688159167a004444b8905193d2cf61dc82b9112e533a59acc2f02a622aa597c2d100ae047c1e68d8d126e4bacaa8815d0b020d542aa9620964f0c1c1c14919985e01ec48c87fc870f0d6c270818d0ffa273c03d80b9193e081c1c3903c96371ff4158912500f52c5eb07923c96271edc1038a2a961f1af435986c321dd2c0e265941b1de60e4c136496b831e25aa57dc3b7279908560308214886b11dc21a48cf9a8a08b411082271f6a3de44678f6295e311a48b487d895d73f3c2848fc294f70fb438c8fd6905716cc415494f82ee06acacf46e78b6205044a746d98cb21b6430086e682cf059c53d48ab82ce22aa37cc1670df12b9e0b3958e9333059c4cc49f782ce27da490c167124109460b38250907f059c41f462582ce189256bc1672bb92b460b395c2957f059c59e438f82ce0e3a559c1672b292aae0b393f49553059ca654a8d82ce520a545c167273928060b38a00950b059c57d4a7182ce2aaa504c1671411297e0b38b9892db059c4b64a5d82ce319a52bc16718c915260b385488977059c25d454582ce1512527c16716b528fe0b38a5e946b059c5d34a3382ce2fc2515c16717c1287e0b38c06943b059c62a4a1982ce28aa50bc16717f1284e0b38c1c9423059c5c149fb82ce31f24f9c16718fd27a60b38b3493cb059c54249d582ce30924e7c1671911271e0b38c8a937b059c51f49bb82ce2b5a4d9c167157d26a60b38ab2934b059c50f498382ce30c24afc167182924a60b38b02924f059c5da491f82ce284a48bc167177d23f60b38bc291e3059c5d748d182ce2f2a462c167179922de0b38a34913b059c4f9487382ce28ca438c167161d21160b38b40907b059c593483382ce2c6a40bc167165d202e0b38a8c8fdb059c53847e582ce295a3e4c16716f11f1e0b38a4e8f73059c5c647b782ce2d9a3d4c167192d1e9e0b38aea8f3f059c634477582ce32823b6c16717351d4e0b38b428a730f942db877b10ca1e5c69881cd0e1214e23a6c659102e20f492d92688dc72a543a48a968db73b8c76f82291dd9185e3ae937b0eb501f603e80e72b3917661ec8749197d172e33386791132441a2e0c59d225607522d5c00d00162d4406c44dd8f3a16dc9a144db89ba4e7c26d45898e521cac0214513876a4a54a8244df87224be2072c16701c9124e2d684bf0a6a1104289449182ce1b6a242c1671515120e2ce8df0889b07cc6174419a06649fc82e43f585623e2a1aec5950e4a16c40d0847d271e2194434886b0f6a1db43ce841883e7059c0f982f11516225c0b38c9d1a463192178c1f305e22a24649895d12510bc61fa936f272a07cc1d987f10b8211340cf848317aa32a45d28c0d190e08d41ae82cd26ea0bc2241c1f307ea12149b78482890b4e54a318bd317521d5c5dc444d87662a5c52c8a9514c2294c3a4904e87eb07cc2d584930b961fc41d983f515e62bd42d78749090a15642cd89c50aea2b6c20ec599012a209c338847d10b621743f6876f09224e1c0db43f5883a1d0c49f85cf089a14cc2ac84df190a313c08584411dd20fd40cc8fa0883b176420e8ca90dc632142c48fcb2af110761eb95a5083a433464345d98ab2166c4e285750bb232a43718a5d18e1124e2e5861709262bcc57a8adf0e471d24ad244938e461d0c2e785330926137e26f89268e471d343918ca88e9b1d4cad28c868c2f15642cd89c50b9e15d43a186170f4e2bd230bc5d9092732a42498ba28bb3166458687d11b21172e0cf87f1156a518c5e98bd507ae16c42cc841d222221848bb828b1a62503c287849d0f9116ae3f881f3152e290c52c8a950e9216ac2e58a5307da0ecc0d085af048a29cc660867108fa16544299141222221843e486871a622644287900d201d172e3a484808b8316ec4e2458780b24b420f9c1f30b0d0bc63db82f08b0f01b4286cc730946314220bcc3d19f2001213cc609258507ce0f986a90eba1d341638f9c83e7059c0f9875f112e02e459f827915ce0a043ba8b9684f3059c644806d189235742208b97089a3f320f9c27928c629645e28bd3033e16bc2cc8bb9082e2ad49ca85bb26de2ea44e28b5303e62f0220bc599033e2f142868bc1097e2f142d7872708fa1f943da879f10ca105a286c5990ab2166c4e28575161a161a20cc5af162a1a5c05f850c84f30f642e08b39148e2d2c2cc874904f22a8cad291ad166615642cd89c50aea2c3420c42798e924e542dd936f1626271413c45c18b82172c62f806d0946311a2e5c5d90c2e15642cd89c50b9e15d43a185cb14e601b42518a6e8b9716bc1ec85cb0b32) (ReplayFast.packedGroup 6 0x94c202935300aa0afc2428ff5153e40dc64f883f03d90afe129837526a6501406387c483db07b41dc82bf03e2249a0f6ce791e5a031c0f68684857f19c46cb88532222234c15f8f2b1cf23cb406381ed054901562428c9f1fea1d0c9a9890511a61e5c3ce911510d6503c3438055206e20fc2b3965f0bc7209c2c88a1c84a70fb499985e300f247c41c9839506a625cc9be813d016e094c24287430eb22a3c54b8a7d1485094e03c825315e22d66889875919452bc6129807915e2327c3ac8ca495e3094c2f191f1072a4df405b83ed07260d4c09e897300f21d0c9568af10eb22d1457688d30f2e4454599c82718d52bc603c85e323e20e544b983ed07260d4c09e937d0e864ab405b818d0772234c3cb8a55a22a19b64138a5684a729542f191f1072a4df405b83ed07260d4c09e8973075e01e43a192ad15e22ccc53e85e3255a47c41d783ed07260d4c1ca897326fa295403c813d016e2bc459987430b6a2d34336881f10a6216c88887ab04a60742599caf5154601e43a1866d103e214c42d88610f564edc129c38b04a52bc63a18ca914fa2bca52ac5e323e20e549be80b707da0e4c1a9813d12e601e43a19353149e1d645e78a55156e2f5c53ecb7327b529569a985e323e20e544b98ab526a601e45278759179e178c8f8839526fa02dc1f6839306a604f49568a5516162dcc6d74a55a6a601e45278759179e178c8f8839526fa02dc1f683930e86207c429911110c24d3c5ea4a4fa6a602e22f1c5e300f10bae17588d093ef2f3c0f88b448bc74d4c8f883c725e627dc52787590bc64b7452245e38d0e1d0c8f88393078e0fb4527875926de0d4c09e876714aa21ec2f14a5598b62d2c3378c70948b291452a9009045a409a52ac22b044e4222527d35323e20f1c9798a4f077202e429f87a8949f47c41e3935325e61b2c51f4a45a0c642f41149012947f20bc5ac49f78d921a023e2c3ed0f8927962458be9257a12ea3f5cb3303e22f02353c65b28a21a9a3a5c6332871010602087ea8c9319243a58a5491bb04040838a7e80832374020911693872f3c0808a7c9307040c608495f989e1d24628491797061ab435890f2920f05fc7d048958d0a04d446f8d7b1e011fb61b789da868f152c4838347274d1f1e47889831426340c51547758eea1edc1f18c328eeb0f641ea876c8ec3225c017418b9412062c508463b8206245a26ac7270e4a1dd21d9c3b30e9233341fd436989aa2bc2172c8970ebe0b92157c3b51bae372a0fac2070fc504ee15786a902762b9c3b0413b8f8e0ee43f682af0d5204ec1f89113034a262c140841f047245648ad8f6b1a5a18ec7b494f7226622544af81f506d2247a4afc5990d52257c46289f72981257e1db9104912b0edc882880a8fdb0abc253895e8f8f091415786a902762912157d1130d520abc3518ae708221f1c3ad82bd21310abe15783eb0d522252157c7ed08220aba3f6c7c7009624ec20889c31016279451f87570fd9270e20887c7103e214c43084a7146655b43cf489581922cfc93847c78d5240141dc42af8d521d6c0259599055e202c52387c7147e4e3c43487b111290abeacc83c3055e1d4c54285b3138620f2157c6a90d462b9c40f885310c2293c1579098949f293cab6876c84a70af41294bcb985e4ed45354bc9959e34745b44bc386de30d25dfcbbf218a1adc85f4bbf8d5a1ac485e4a25820633823b0c6a30ec107d651289a503ea22da003c007238d2ef623792ba976b3c8c7e9817d1f512ec62b69302921735bc48548db8796236a5d7c31905a20e023f0c7e121652e9e28385091ea50d9e1b7836717c52e96851848b1cc12b560d9813f15a92e766298bed0e2631725cdcea100e92e5e1eb8b969733195409d86251fc50f861f085b5017e074434b94ec972f0edca4d4b8d8d122e925c1d0f90d6e43d25bfc8ad0d492de60f98da496c315bc95f4ac5958a306c5b08c131ae22f6a5b3cd832841008601093fc96bb049c5804b5b8b321c940cf87cf20fe1f425a8c85310ba44443b7916320a658fa5a7d42504a129f65e7810714f9243e1ec890e826f130c265813696871d0cad28ca2922b0af4419487192521d4c50089e9122a21c25a0d27101920fac59fc75b1a2e44fc2064875a1261adc84647618ec204ec7f6468b8d16498a2fbc92d061e30aa204c6a308123e5a20fc41f0ad6364a28ac515103d04762fb85bb0b3a21d408e88ad1b8907d61db81f4967b1af484b4b2d99ea3fba3d7cd7d018247b43d78161141a2c8a552c4a716551ebe6be80b7154a2c8c56c804b07d61ebcacc8743165a1a2c59e94e9094e21946388c59222a367c5dc914d26a609444048bf4967b129c62f47af8f5e2cb62538c728f5f0f8c2538c7114e62cac3a287ae964712b4577c4a7187d2b662dd8706958312fc1894aa5894e4dbc5be4a9d87ae51c48bb4a759646040c1284a458d021d84514cabf1fd11b663a483b707b216bc1b782c5121a20544bb89650db22d520c3c36d030d07362db83e51d6207324d9c3b9130b07c405c4905831a240e025848490ef10b49754767965a1d9c3378c748ecf329c6374663948a19b453a461f954a2a743368adc8bc72bbc56c43858282050c56040d191ca06a40d2804d01a1090e3ac937e82cb069c0d485f28097178c0b2804b223106ee1b082cd0de64582025c04b0792)) (q (ReplayFast.packedGroup 6 0x26f2129d11300221c241f4917b1fea327c0d589050e8634c4432911514ae085e41383b8840b0ef40f6c7350b2a295a0edc3e9146256a42428b41222616641e181cd26a61d6caec88730f52159c4d48929118a0bac4bd41cd88221ea20e5c1cb197206341ad8079255a444c008870907721d0c64f8d3114aa21920e5d353007b02e41b68872802300440f69112802300f400881cb194623ec54a41cba6a6094c1ad837526de0fa401e801103562bcc6518bd3147232a43be8759020216dc1f292f31696173c0f885331dbe37dc09a81412562324a008c03d26de094c2df86a926a60fa45798ca903964ea41e3874329fa004411c809981320ce20e5cbd325e614fc5a5418797a61aa41e48ff52bee31c43409023169501561f481da807b4d4c129837500aa0ccc128859907864dbc15f8687030e022401e8af5156a04040db879310be0734344873515da199c3ac86d2807b061c04483e9057e1a1c4c8935304a60dd402a833304a216641e181ab036a1e243c9911110be072c15182a124164bcc1ca82411a6a090c0e68cd30e66199c37582e125ce1954021803d0c39072e05b8dbd03ee4ac464a4187830e0fa415f868713224d4c129837500aa0ccc128859b0b320f0c0d5936f0b7e173c2e48bb101d2085c0e682050eb210142bc85a31d4202dc19a8a0d228e07ec16b83ad05220d6409e8db10dd61ccc429911103960bb457642178b36094c1ba85bf042d0afe199935300aa0b3c15f86670aae173c3a18cd7066b155c2e787590e0e15d42cd8ea11bfe1a02167d35304a60dd402a833304a2166c1e181ab26de0afc38385570aea173c3a18759080a0b848a392f3059e2d1420e8c6a85c3155c2e784050e0e15ec2bc85750b363a8407385a50c2e02ca167c59907860bb430f83e5228214e4167966512f10afe1298375066616fc2cd8187042f2ec45cd418786664ac49a9825306ea0154128936f030d076e12187590da60e542e786d50c120a7c2ab8d350ca507363a1936926de173c0c3c5330b320d6c0ed8187156a2f140a081cc830f04044a0878d0f0e061a0edcaf517aa076c64a41ed80aa06ac129837507da21cc0f680c9258e1eec59f41eda6a607b405c841100aa25043c49111031a327c1f2828b03ee04f405b82bf0f8a1ea4129835b00aa16649a980b9033e085c1dc89b305b356d41c682e114ad085e10683ed04720f1c00889711a660ce20f6c3ed03da0cd410b840d072602dc12980550fd60dd49a982d906b20a6c42d8cb50cce1b4a16cc1ab0f760dd49a982d8866b02dc129805503561fac3dd837526a60fb41d1829106b20b6609e8251017225040c687890b6a373a10bc253080a07b4068805506661fac1ba935307da25c410b833f066a0a7c1d686c90d9607a4104802f085e0b6210bc253080a07b406883ed12e201543f5859907860dd49a98217053e083419c802f0b121934368866710b61cd210bc25300aa0ccc3f581ed01a2031c0618405042e0dd49a983ed05361b2436581e906b24bcc16b8a5b08660b6642d93e50c39085e1f682d90b960a6c449835883db094c3f583ed10b20afc10b81ed2b2d085e129805506661fac42c87c5057e0dd49a983ed042e10341ca937d0d32216c65a91230cce1bac9738bb70dae19349664217a6a6094c02a83330fd621643e2820d057e06ac1ba83ed042e408242dc2510b3221743b78da70171085e20292f303561b2436580e90f560224018821700ea1624217861d0dd6528c8914859a6a60fb419f829d11860a841ca92f326fe1b2c8ea47bb81921eec34d823f201d1fae9a9875b2b521fac4d98f728fd74fec5144567aa420ee2199c05504a6159c1998c7b26a620fc34281ab06ea04d40818ef08f770fb406492c7067e3daa199c56726a6094c342805503560dd409a83330f76040477847bb8d0a3bc40818bc086670ccc9d4856700aa06ac129837526a604d41e1835b0b9e4bcc29987bb1c222f023ddc6f302021fac76f456784a60dd4128433380aa0ccc3a193530acd1eae0d480d1201d185e11f88be8acf02e4ad28c7a8667094c02a832d8eb21d0c0d5837526a604d41968567178228b408083328acf4dbc0d581350ace27f451d8a15163e367a2b3c10306673b8c35e8ce0865b2f3c5a18c8080ab015419987590e864dbc129835b26a60cb47fa9349153e185c340808901fa1f4c12c82ed0ace187a3b3d5a712962caa30fc68117aa1d9c8398b4c85db2ad4551861f20e509663e98bcf18d62d14338882713ee216442d87bb0f560bb41c682588fa70ef46164567a6a6015419987430eb20cb47fa8567206e16fe02782be8acf159c167c2e9059e2ee22b3c5bf2b4e367c62c432da6de2a5c52c8a43151e0cb4539433399864d4c52c825300aa4ea42e78cc306ea09445238a730ce2128c53785510aae2a244268a7e82d736ac03a410f8bd248f202ac0551986121202ad35300aa12143548ff5153e2afc34083b920e602e202ac7a926a6015409e82bf090a3fd454f9037107e1a141dc80b903e23dba02ac25306ea4d4c4818055016e1214128810f02d60afc81b883f0d0a15042ae8f5082d70dd41288ff526a62a7c19f82a10d96013c81b85410aba228a087c0b7066605ac0b1810e8667094c9a981a3016e10141f682bf0f8a40dc199883f0d0a34bc3e984991ea907b60088cd880ab) (ReplayFast.packedGroup 6 0x1d64340934900524dbc00880e90f562ec406180c701e2283403482d304f215e42dc8af702e20a4407d8305057e11b40fc42bf8d020afa13cc2d317621a042e4857115ee0a4414a8279059e03ec2948305057f0afc0df88f311461c7c6c582ea859f46340b885270cae555c99e961c84f31a0423692df04f246340df8b0f2a160b841678d4718761e0462c42cf9df21adc77d427985a603ec182868103f30afc0dfc78118d503c69b182ce808308e4106875907d2004443e8041037e1cac33d8f68808301b411c820d0e8600441f4802f037e502401fc04129f100a6078820d0e8600a422b802f007e06fe956823900220fa41bf948d197653fc04640f1841a00a422b803f28121d0c01789c50af61694020c06701ce37fa014c02900da0fa41068759007e08e401483c72812004443e80410e3e15642cd8743005e195400282170d720eb465e84c50dc2030c0638994808316e43838b25008100a601f92ad276a08e41e3820d0eb20fa40088029256206fa014c59b0aae1c1c5d885790af60eb401484f901e2363a014c42f086220a401484fa837f4dbc0b8874f1576312c78a86bd0d861acc7908f1f04f23c8a01fc03f06660fa40df8395080e0044726403f807e155c95892bb041a1d641f481bf072a101c01f85c300220ccc11f81f9201d0cd64cd891283f3155c32a829505224ac438f823f04820eac1d48643066a296c1bf86fb03f2010a19ac59b098e4d7201fcbb10b364ac4008936f066608341f481bf072a101c11f87591d4205c41bf803f239e009c50680510caa4752199c3e9037e0e54203823f07461564196cbb105db01844b542eb987a2ce210bcca5271630220dfc21726f61eac106875900220fa443e81bf1f3607f20dfc20d0eb206fc167c2cf05cf1a046c542e18f02362c59541bf80220fa40df80e70ef10b667f386ad1679085e10b83e9041a1d64340801110fa51646c582cf954a2d1215fcd8b1549095600883e90ef1085e1f48011007206fc81b80b301861de20dfc3e9018e594c14e8d8d07924ccc0df9404841b01e406781cb87d2004459641b395aa06cc5f740558d521c7c87e8a471fce3c44331402395ea1d14579401187d24d4c00881cb04a601543a195d922f64ea403c840d06820d0c19b8395072e0e6414f829d0c6e08342ba85b9252e096489381fd0b9e085c09a85570045085e061874301f6085c506855e842f155c32992210dad083614e829f0e860944448820d25e617342cd88dd1dc63b8410d8ede841b04d4273936a80ab072c9b780110e120b3c02a8af3192632a4698886b0f3a07fc51c95d90cbe1d641068ca280ab00440e582cf04b20b849b7870900aa095410b42598bc259fa12ac2cf00aa1aa49a983e900220834203834119a208e40fe870904b202dc3548db50c3d0836354935300220fa415f8253072a0f1c668820d06821c6c2f08c010ca207f48938187961e2efc0c382e721161adc8484187a5da401a02ac25305c24d4c00881cb059e0afc0c3936f0e12015412a8375065a04d49d482d880ab072c9b780110e120bac429886100aa32946988aec85d7072c1708599059e094c9b782eb191a329457683e52cca28dc9338b3316890bae02a81ca85c3061c12981cb26de00443848a9514862a5c6988865222a367c53f82e1151e015602a8ffa85c3072c0c38253152a0044384936f05da290a167c18704a6004438482cf05c20bac54a82ed952e0ef46988865222a37f453942eb859e0bac2538c7085d70b8416786a904a60044384935305d6219469882ed10ba1dbc4a08a3b24ce4bcc30f42ed924631ca175c2530f1644544a0881f124609449338b2a85c30b3c0c381cb26de00443848a43042f2bd410b81cb26de12ac57942cf8396061c12983e926de0044384935325621a1412a8375026a0b3c3be875905b34bcc91342cf9946379454742559ff6328c6528aed04aa320215fc5e91019096614e88b10541061e0e5934901124dec07e83e926660d6c7fa88fb26a6061c12c8ca2830f3fd40e588fb0d020f249a995f704a64dbc0088709030e0bb430f86ab0ecd094e0e5936f00221c249a98253057e0b3c5e78a59156a0f247fa95f711fe1aac30f42cf84a6072c9a988fb14b10afe12983e926a61d0c8bd8a5884a7072c9b7935304a62ad202ac37500220d040e5935307d21df43ac805525e64ac42e786370efe1c6c23c85e12595094e0088709059e4d4c0e583e904a60d0415f8bd51a62219488a8db5016e0a741ca8243179e207c5e942cf8022094c1a083e90e121d0c2068395053e0a7434380b7059e16dc1f293910e810b3e9a98bd4857f4d4c15f874327522c1a15fd353057e08e458342bf83960fa49a982bf0efa2c1a15fc01104a60d041f4829d01a202dc14f8637066e1c249a98db516161a741e394a084a7072c9b780110e124d4c95680791ff61d0c5e78253160e2f545e787091a623a9c5e94253956e2a6c55c881f042f214c430873a8397076c12981cb22264d4c10b95d9149e4ea42428ad70b320ee464f818d136621cc1f282d8842f295c12991130e86076c15f8217090a327ca99818c83b7094c0ed801107d21eec90382ce857f214c430874300221c241f482bf072a0b3c64f8d3103190b3e938834d1ed50afe429886104a6076c88980110e124d4c1f484070cbe1eec42d880b1a62))) (q (q (ReplayFast.packedGroup 6 0x12e411d826d03ca193c056423b9192563410082ad242a1ea458784ad081100fe01f807d8eb6051201fc145080601f411c9663007d01f611d80a5055a08ec04f80a5023e598c0a2806102460654936818f00fa4b1c8ea86cd16061c7c1c342ad84ce36143d2423b878e08ec138958d04d508ee11d83a3046e094e09184cb05d908deb318490823f336c49282fd078e054402b811f281a0ddc49b80a1261a3484013897d1a1e0d7a0a2c253028a263488c414584a644641e3937f0ffa0f1c205807b078e10341e8839d00f20ddc1ad959915ae13542058485193e25b40c680b922260f0c2cc87bd0b661a5c6b880bf059a081c63d89cf0a9e295c23e82ad0cce0cac384870d0e220514aa688d2828b0b3405f813d028a14b421f84a10fde44543b287b50e6e08dc26086f110350ab6261854f073a137c13680a5013e13dc1008d210cae360a129c25327521ff2129d59904a6444c64f818d12fe295a129c25322322634242425381b603940a88484838f35dc2484157aaf2455c4aa40dd81ae349c003883f009603740bb81350aee012c06d810704a5035e003883f01ae03742bb86f3038e2a541dd95030f1244440ab41c782ee1d640e280db0b3a4dec9a48cc301aa3d0c01c92111cee05042578c93035e313a06ec0dd038e28b206ec0070de6037451c40d7800e36941eb80d684a715a405884011c3d090e43c8c58838f20fc3ac893f095e311206ec83f0eb224fc00386f301ba313a0abcd01195103762519086800f001ca318da50486285406e81351782037452c8103033e2f4c003872f0e5a1d0c17585910e4a20fc2e781571a4e15a45dc8b0708fa02540db87890d5e26e425185511765055e2e785331782040c2c885b5038e3bbc4dc855123562ecc7008bb881bb001c3a18bc117a620fc2ce804b198617349f68d2716a6168c4dc84bf0282282c5dc400785d62f4c41f80070eb203746938243142a055c9bd93490b3a330c67d8c6300724fb45a980d9242226e405f8e8882af296441f82eb000e1d645e082531429037600382eb17a62f042c8883f02ae15a40258a1517722c1c3e988ff14b22174081809527ed001e156883f1b4a037415b815726de2d4c0038a59276a32b206ecda505d6349c06e8a59066620fc9da8b0717aa0cdc2408b52866f20fc9da88ff10a62ee45ea859d03422f4c5e085910e4a0cdc50a94210d2a26e219bd3b5160e0f5c5e983b70a462ea45dc88ff14060eca199cd2717a636941db89d1058a1592129c1352b9d090e1218a59055a20fc5e982531372154c2e7875905d72ee42538bce84a7055c6938bd3107e094c5ea424382ae349c41f8bd30b3a0f24a108bd5177226e41758b53094e090c174425385d62d4c1298041041a2ea458387430eb214545e742eb97a62f042c8883f1ae22ea4b318b070b5225441744157907e055c9b782ad855a27420abcb531772055c0258a59033e20fc8f6813d17a635dc4dc8bc1097e2f4c2c88725107e11f42d687f90ed6129c24982e917660aae3ac893e82af20fc0ab8a590b3a25d45dc84a31765055e6d294630356369441f85bb177221e46bd81f30aa651140ab8bd5176202dc34b938f0b6611f429488ed10d1001e0d58bc11b4a04d450a890d06d60aac00342b787b22f5206ecda507ae1aa45e98bc10dde1bb42c883b712020bac4e89135160e0adc5d48bd5293e037462b940f196a189c3a642eb9b4a0f5c0d58bc117a620fc1758135142a5414486878906b60dac15580072b022f52175c1ab0b220edc17885b90aa62ec45ea8bb90b6e35cc5a8878905d50aae5e98bc10b2236941db883f05564dbc693946117aa46643c4885317720bae0da848d19690aae6d28b5307aa2f0441f82ab06660bac6934333a72a285481d890c85d7357c5a942b79b4a2f4c1db883f05d64e54693833316a60aac15b8564866708e41f683d7076e51845ea95ab0f9e0b141fe42eb9b4a2f045e98a152a0a1e2c3e894611bc10aaea318da4800f2d4c5e98da5107e2c1c0038a5910a202245dc94630e09001e5a98da5160e0aac5e08bd3107e06ac1758d27000e2854178815d0aa616045b3835b28c22f5438486f485d72f0441f9395142a040c7714007800e2d4a174cbcf19461bcc64042e7a76a290a16cc5b719550b3e0bd8caa857f054c45c8d8d04a215042ae875f09c21c7c44b90ec84f30edc1e0883284ef232c51a41f984724b4c57441df85661ff20dfc27705620844a3540c58b7a0314a6841878ec62e62063c373165d01569c787fc8053031c02a81df00ea031c014820d00aa077c34280410eb21a040088037006a19541bf8bf7148a1ddc1748187037d077e00883e929fe0e5475640f18be21142063c02907d2083402a80410eb21a04008806d25e60dfc203839510fa39940fc4055a6920104014820d0eb21d0c1f4936f002250248e583c501e2170c2e287ab00aa05c491c85512485015607480c704a21a0415f80550caa4d8c03a9283006e077c6c5827883bf362c523405581d2030c340936f0aa2283423c847505a6484c23f81bf0e3e015458782d91ca62a940ef80950b062e740d980f302063b7215fc0e9018e030c29982510d020a5415f855100d22bdc0ef8aa516622d245888ac1166d0afe8ac933d1cca4b74941868105ce291c13cc6db0f0229d2078d409078a472c02083e9041a) (ReplayFast.packedGroup 6 0x57a21a3c5b9068d18ee23389e4818f229406342f5879a0bd208ec17720750446088811c8c4f0fcc0f9461f8562381230bd4470e8d183606d85c083ab036c0ea45438a862daa21ac60d086917c63d7813a8013067c00445cb8b322c322dfc177207d16f60c88cb68b6716246c443098b120c222d6c5891aad051e128815b028e128c60b41478da6199c0ad8147094616a6639874918e1051e150814706de20145d183b7102a0fec52587d10b2a523a2d2c59d10a200cc42042cf8b6e16643b482cf2219163e2cd85050986445c31e84f9233e002c9e0458d9d6a3acc73e446588ca056a2bbc7c71349159e15c82b1150904ce50784ad026511f650d8fa6882f418c35b9060881712140c68c9f0b6e01ec7f080b887c32e9c7a6851121cd0d8620b8d4e863b08e41e383e90759091e7a390d70a16437a096c12d0bae24da096c59d26f6364c1f08743041a0c7438f85b70e4e012c0bb817107ba04fc0d080fd0816159c6b88b7d15fe11f4123812d170e1a4425f858e848f0f7409f81a116a60b3444683610f82091c79e45678b6e2e44b398b1488171c4c59c8b91162a02fc3cd87b113950f8618e871f009605dc0b8813f081608347ad871307c22e42205c59d1b260c74025817702e204fc3ac85670eb216746c9840a8acf328c5a28c6b0eae3232205c681063a1c7c20587131672317c15e866f1e71102e3408fe71e7a0af420545658da227ac2a0cb0f2b7114fe320805f0b72460229cc2b1058e2e120b5c04f02d5148e38f821700091456027950110c605ba27dca0702b5023604688ad01d113de007801700e913d60468a5b01d1107682181da86631074361833089cf023479f44d5810a03a2263ca511ad62902262c6691f1913060818c2089733dc43458b8c89671a340a08806895b007400b80d8814b02948d38a0e870f0e1c61444ab93860b1c1cf44a19902040c5474493959a0504613448188f21952220c84b1c6510ce7ca84318d863f6a217c6bd084b1224635441f9f42125c748441d90463e4a208c6b30d8642fa205cc5b169510268bf928f05390a16142815a87fb11040ad43e382020f7409f85b524ad07360e6911287670aec1dc43ab8f1221849c78c9e873f05dc324438d990e1bcc5ea438b8a3e12ca1afc35f089d072e3ac81ca870f14dc6104367972a279a1afd2d12a0e46021acc91d06b2390c1258e6c86b30924126901e868701ec439836101710a064f689ef0e92276a0edc36715f22882076c05d25a103269b7813b0f520324938893b0502012c34d81db01da4a8c8074281a6de03241f89113193e30bc44b875f0686511c14094430df21c7c1dc82b921390d0e6178c9f07b20edc09d87a915520d0c37b83b905720fe452a87d0868721cc5548c2f070602e48338cb30572121420f83b8866f2e942448e5c866710940ad42df81ca00fc16f898512510b7e16f803d007e26ca198c6b11f2d0cae32b92ca862335441c5878e833b034ca4e415b989e056c590833315a631440ce8c0f187e0f6418883b282b70674607833315a631444af8d5d16e2313c628819d181e257c19589dd06662b4c0ad93b514de0cdc11c915507220f2cad58330866f21943cb87d1281e34c40fb828b11061a1c05b8321230a0fb45f5433386562774628819d181e257c1ec815b26de2dc461f8c4f076e163459093b514de16cc34b938f12ee21948d6835b13122eca198c7cf11522eca0cec19d065712a461f419d93ba2bbc0ad8c5118961d642e7832b15a616dc19883e717d606742a9936927da288c622859d189e254c537433186562b4c0d08c5102b6312c3ac820d16e20f8c8bd959719ea29bc5908c4f1766238c61f432b9896056c3ac83eb009615a467b8cf514de313c61f8b210b362ecc9b98c4486371d2445a43118e920d6c413858d12ae214c5f5958116e10bb62b694d285d716e448842b79c36385c2848e1c855b0dbc1b688f082cf059c44e891f021628620b3c1670c761f92148c5091f91099e99084f484771d246e6938e82574ed4a12812a846f16b467841d18d8643ca0b6c3d9076505160a2833f00b6063c499816d069215ac2bc857b0b7a546466e918f231a0dfc1c0801d07d20f14964948d075a0a44807416d867e016c0a28933031e03dc0b681d1028a130c8dd85dd22e2494c94e843d1bcd074649d8076833b1c7c002833118a10516929833f00b6063c66294f7126605c4a72877713164dbc09d94390f51047e392847d27a2365a03ec3b9007f051408f9663046e074401f911900fa0fa40ce423783a205143a18c9f031a07966ae87fc83a335dc11b419d8e86327c03d80b9031a121452b83bb198e222203ec153007f047c0a28743078e598c01f8377229a0e6c1e88061222601f426f809f011a044c986831509c21bac64f85b30e7a219488a9123090901f6030803f229a0e6c1bb83c700fa027c133831080fb051403e86cd0d9219e433b8667007e45341ce806d078e17acb3191132812018410883d107420e7c1cd953506ee047c3a180e901b20214248819d01fa327c0e8886500a90746a278aad0909067605b944f062a1bac3988853222221840f285b503a204f411d819d0636153cb07423b862a08ecaa8854f199108ee32180430df61b7c2d095910b050796538938f0f4d00fe01f914f073a0f1c8f89663028a0184033806d0422)) (q (ReplayFast.packedGroup 6 0xb340f99361274e24f4640856d2aee1d0c9d041f3a6f62a3c1bb8bcf0b720dd4925852d0d0a0ba4640927f02163bda0b2c0bd01a619541bb810d031e0dd40cd81651ad2090c95d824703e60012121d1ed06b62db4121815b179e329460485cf0e86259a121c15b191907ce32a8c911f260ad415e8b9100822ce20b2c0bd01a6063c1ba819b1ad224dc32a8005042e056c33d40d3817a04340cd8846817b034c05e845a81a702f406981f3021a063c0cd8195260a13cc95d831b162e0a2205ec0d303e611ac086818f033606541ad806d02ca24fc3a18bb106f617cc12180bd047e4b3c1488373071e15c456f84d30dd6555c17b8303000a19241d685f706ce43f41e892d512ca2b721c7c195033607cc069806d021a12741218bb1259e0a441b986a9031e06bc49b871f000a0d845ca85f708e20b1431042918d0a0a262698ade8487066c0868bb100da01ac06981f3031e06542368663126e0d8412c871f0ba20dcc21d88f9052102f603681f301a658340ca818f033604345d8893f0e860194235835b04860dcc05e87070b92349c342858509a62b1c57088051bc502f62b584f901aa349c3428e9f09a602f2121cbb1048615ac2dc84f909b1090eb068707098a2b7a069c46b021a063c0cd81950b764e54352838f03ae02dc02683f101a652744ba893f0e0e15b43a184d9245a198caab84d30486308c1d98b6305122762121cb870486267c540823b1505090e12189e289b324dc38f8b57000a0d845ca85f721fa11b48c088792c1e2e74269c4d309b11276086819b10a9118e7c494968523349c7ea82911e49116e086819b032a2ec421b431b88c63f0c7e7845b1f69094e23383e11f6507ce129831b0cde063c0cd81f3257603c41b04253863619bc95d818f033607cc129836108c600dc12c843883e719bc614831b038a11ac086818f0336065424e914500ce173c5d884f306f61d0c95d81f314b60dcc38f8b5706c20ac43eb8c9288c719a423184691f6119a67e0845d1f6512760cd831b0cde4aec08685cf093a11ac1ad87430cee1c2438f83730c4e19a44d04677821a0f5c235818f03360d6c1b08005126e01840f98bb106e6586487e8c5f1ac258c459c466f863604340c7819b09e5127618d810d031e066c279849c8b634e84287c56d1b064d8449e449d81b624dc18d81c52576451405d83fd1d290c6e235810d031e066c1ad806d0cde24dc49f87430d1219dc4f789ed0e4e16c40d083b7063632ac48789770f9e1f444d0850f222216643da849d22c51a2649f8743126e29ac4ed8689186e02ec0e28db52a521c24496868706c22f248bf828d07da457458e467b9f9e142c78f466f88d604340c7819b0cde0d6c0d7893f1b061d0c384867b0d160f5c37a910a8d17558c344c4a9183519ee33b956314d919dea5a87cf1a1119be0cd818f021a01b4235835b035e24fc6c187430e1226844ed86698dea27ba331c5b908da2ec42944437806e170421b464f8c9e117c22c90ce8c9f436423290ca8b83166c5bd458f8ffe117c1ac424fa016423c1278e5689e716e45d884f30c910deeb0c8ff706f5158e7288e270a12393a2a4c5b90b1e4e9a27ad06d20ee116c84044e1a0d6118c834446b821a1704196c1950b3a0ffc1c98851033602741964289851212a41038bda87672d8c15989d881a706540cd818f021a0e3c2dd81d707e2034c352438f8b76075c1cd86a500ce22b45d880fa821b0434036825684a72bac78f410d818612bc88c40f184b24b2a061c0c306ea03c43af80c306ea225ca248195021a01841b9818f03360d6c6179113031a327c1c7848519b6094c97989b30d0a20fc818438f912e1bd4a2b851d0e121f44261854884a710ac93d40f181860dcc1ba8c2f0172189c66d92f301e20ee2061c19b0766446403680c3007e0ddc9798253071e1a1441f89b3139e31ec2359024871f094c1d9911901860ddc01f806d033606541c784fd09ea158c47984e08ac701b495d44f5832a066c27e806700da3724a7b44e1a5e6228c1f092f308be41dc825821b20390e3e061803f06ee4bcc1d991190bd253dc036810f23a90a163818e0f1ff9094e1d9911900da094c195818f03363912129c3b32232063c0cd80611c16030c1bb803f25e64752061c37b07664464061806100ce01b40c7819b032a0f2c142825309ce473cb128b1723a9094e0cd818f076644640368061050a094c8e7930d26424aec44b875f0e3e138487290ed08b64352142ce0b0921094e1d9911900ce018406184f5163630ba078c1f105723d7a061c3b32232158c1bd8c2f0186063c1c780c900da01ec1dc818d0572094c4e7814901e20a12129c35b118212146a88a568187063c030806700da066c0618a5b1b0e094c8e783b9139e31ec15c846b1f21158e61787fd00f6159c95043b38ac600fc1d98377007e4bcc323c9b31ebd158e072837a8a93360c2e54545a6c2158a22bc4570a9112ee22b84ba884f115c213442988ae10a229dc4570a89110e22b844282b7191c0ad446988d2056a25bc4b702b512be257815a8947128c0ad446788ce056a29ac53b02b511ae29a815a88c7118c0ad446188c2056a22fc45f02b5117622e815a88b7116c0ad445988b2056a1f0c46b02b50bc61f982f0848f0f8412340a5814a57a2204d19d081119262a98b668c830dcc43b45ab8b56) (q (ReplayFast.packedGroup 6 0xd063a488ba866f2e942468336828f0d040a38076831f12dc14041638b52305a0a3c4e9031e166c0b18b050b8a4d4c1a0825109ea13b40a385051dce0d4c2608a6a86a7128c2d44147831e058c2e2859b160a13a427693530682094427a84590a0a3ba40a38fc5091216a44c18352828f058c274818f0b362c142a285c526a613b404b9449068213d42b5856d232e182496586530a6218d4a2892430b56051a282c341031e166c27a932d250913b67df84591f9913a60b1852128920d040298075001a00c4074845114f603621a5cfbf08ce3f8a0b1c18f0b362c141418341031e166c27a82d10ae615ac2b6850f25be058c29383712a960d2c38c871723a255cc2d99570859f0f641da82ce89c308841168eaa8683063c2a9815d0a1d0a0e1298282831f054c0c7815d06e638f40c7815d09ea15ac2b685290a9e16820c7c18f06821384008875f09cb114431c86330da913861a088f509ca1d7c27044e59ba214942fa44e19bf6225c1a088f5031e13847f188cd1f39138631986530bbe18244a343718ad615b427043419d4a0dc40c78dfb0dae098c44b850509ca1c6438b8341008618543bf44e58ad615b4293856109d215121b8c3711bf6225c28284e50ca6183c276834111d113b62828dfb112e15ac2b68531067e23a2272c3710a0a063c2b985710ade15ac2b687190c5e149c29886d30ac21394276833b28a20bcc46d43718ebe0dc438c86350be90dc6168875f0ca60f141b896368a8b15147da854988b23f0a2a2c46708c23ec2282cdfb155207520c7c4f50f5204ec2b8818726a61d8a0c3cdfb030e07343d486550c4a430c8468aa91332350c0c78914830f0dc40c344f58b3e16749a980c70a7a158416884f505e21d7c44b90d089eb0f346ee91c12c2d1386900852689b3159c3db82a91065131652f8d2315091276a37945688d712b45e841678d0a059c09a8f0a88d3448c65a8df912d1074635e81d088b708e41f691331acd10ee1b18814880b13d4270845d08d241d21efc39124e90eee24a84971d8500ee1e38f6911de08e401d88be8767209451040d79a4e035c6bd43ad87da08e4a7f42bb858a0aec58e438f858a26aa1c6c3cb1bda441a1bdc37b071a142c2888ec6871b337c7404357811e076c1c0835686f73b2c76785091d0d0d5e070808f2b5e1814748435394ce0ccc532408f858a01f41658acf05ee0b2c3068a6b05ee0b2c30684a9183634043cb8c190f16023c671430381762b3a166c2cd07c2117c76442cd9d8e118476642cb85963c0c1c782f685970bdc0228ffb0596166ca1082cc85970bdc1f4914d0d0a01149568ffb25e60b2c7d582271edd0b3638f82cd00090b2e16482e883ab1d7c44b8fae80e701cc2ad82f680e70bdc039819b1ff6154c0ea800505960b3616482168597197c1f3839303220d4a0eac07303363fec2a9871f0cbe0f1c784405780ae24da072c0e503a901ce06d81970322066c17b85590aa6183416582cd2c1e0c0c7378073293a53cc9d2430381b626d4181880d1a910b3606d83171b5248a4b1082cd07220f2c44d42cda7aa0c0a165c2f70ab201f406d8685059603848a28e9e85970b146d242c39f763f2422e8fde83bf1164749419d8dca1c6a0c9c357059901f60ef819300fa036c1618d7d05560672161c2c306f6064a161c07d1aee0ace16282b316d1077e03e8f028327077c03ec38d03261ea416182cb00f9064e1f89443272a0c0c084800f2532032c2f983f1288616ec1c68ab10caa3c2411c92ad078e064c2f5831a871b0bdc1c6838f808a3fea1c6c2f707e2510c1bdd39506071c7c00282c50bed0bde16282bb00fb01f4617414b8296115a178cc7b0666295a166c45306a90b069588fcf257611847e042839f6a11947e741f39f7e119c22c81f31fc509f619a800484f70a0c13e827f04f63cca13ece7b04fa3a12141cf2f1e760a0c73e42bd8c0e0af4855851121750af628487e0856b128c4ef42919af6237c3428ef0851327b44ef89a113c64dcc4df418f831e1ea2123c67114ad090e9e99504846719c41dc41f390863f320c7c3b922261214160818c82cb0f0c5dd415b8ea6348c3cf4149a71e2842069ca8d185d033e2a982f0808b063c08680bd06ea47b41bb80d3055601140678bcf191a2bb460482172abd033e08680cf008a034c03680bd06ee0654086818f06ea066c1ad8743126e35a40a48bd50bae2ea20a4d37b23da052452189af15ea2b0c57982c90e260b34abb90851e7a2b7c284815b20f905269bd81650292259ca9589ee82cb298460595a506c2056c5fd4045821a02f406982ab00ca01ac1bb818f06ea066c70586490cae011410091d482b711b498240d3817a0434069865502ca07cc0ad8377032a066c0c782890d0a4dec121824704662a5c1c68c8702163c32121c685000e3f7a119c19b031e1fc41bb819505121a149bd91ed06ea091c1de87450466290c53f8a61243e06841f28d9f059a43dc121885308061014aa4857c848f091c54a42898b36445c261843b0a09091e642810b1dd908ce1bb8375031e066c0ca85490d0a08cc5fd810b0de63c32119c7450776067c3f8837706ea0f7c16682430ada4e8420184050afa08cc3e5886d2ad9090e0cd818f0b72151429441f3817a04340b285b901a619541bb819526f60dd40c7819b06b62f3c5478c091946) (ReplayFast.packedGroup 6 0x356410a8354836f45cc8e886110dad06ae11783e719ea1a120abc14702ae46540ae854f274e15e42b5852d0e321c5c26195d9112e06ac09386fd036e13e4021901104c506ae90d955904f1055e2a7814702ba0d5438b8157274e15e40d581cd0f5206dcaac87012136456448b41b7811633fc0c341ab82ba1f341aa87170e3206ac168921912b638220d5d55921361b5a0ccc54f0e2e446417b8b5d24365564202415782ba38f20a3c55302ba16c2085c147284100ee88c82a913d61d6401d81571ff60ddc2e785530ab206641b3871f1af61a1478789d10216278a0abc03b055227ac1e189df04a2055c88c875913be165c0d589af13ae0fac2b48cf5080227440808289036e4da43c4825b13cd055e88c8759038a16dc4eb89531fc2537409f89e313a21e5c3cc93690f161f0c4f3817106ce1c7c6aa8ce3196226fc0448257065e272201dc2a913d60ab44d783e52232254412887591bf6277c2cb81ab13a22504b32878913ce44449b489e30512055c48d866700763df2156d119055227ac3ac8dfb0786277c2cb81ab0b7647b42b49449272a01e409e89bf13ce09441ad809513a20a2408085c7036e14d4abd42a9894e277a153c3dd1d05045638f8114854b27844d1809513810a1e1438a33011635744dd4287a71e21a43d88697050e20f213cc213218642a422e90b484af0f1c11c91cb07d20bfc8d341559aba54cc3fe4151a38e06320a6c5b5027e3ac48e440ab893e3a4a049d42502a1022e12b9449029a225c64f8093015609e455484850192022c3fe8c2f076a1a5c46b408b890a27543dc83b50115053606483ef110205340aa825082cf0e4c4fc414d81924d4c3fe8093015612140b39113017204040a68c9f07864e3c432911529b6295a0b3c0c90ffa04ec3d487432b321b3c1dc82a90c8d05362cc83ab1005024e0a68087012651240b3414d81264d4ca2488970ebe0534484409387de510c04980870549024e0499535045d0a96152865f06ea0e4c12b80c907a50a96226822e84f3024c226423787ca1b9a119c55b04a105261fd87cf10c2052448688b7271e28220a4c14913e508be0a9851c83e3348c1dc4167907e15740a68166839f161c3a5928e831708cc52b412b91e658bc73241298a6e278a08cce13062d04561b38004822323d46f540a39c96037c757409d923e07c450040878096021c072812b0b761674117811110a20ffc051809d054e374a072c0870096062c0728115064a446208ac0870096039488c80c9077a0454180862d1a7634fc08c8f95039e091c41e881712522a1409489e8839f297446889fb14be271c094c4bf0c3e1dc411b4119854a20fc7cc408784a20ab40948153010e0ef4192811906de3e2a08cc2ad0252054c1e68087077a073c4f8856b064a03241ad82791eea0afc30b811912410afe060860505e909e64998931042104a61568483022e04a413c88b9115a14545bf42ad84a2012c156838f057d0ab6156825100960afe1c182bf1f150c960648364855b0ab41a080a701920c941b2c56707790c96051859d103a0c921a0c27922310ab6156834104f10ab60258251055a0d0488c838f1b6d0d06128804b01920d0404382ad077a159c6db43418b7616749a388511b8a0e4406080330bc90c9630281d90d4a18ac1ff42bf8096047213cc279009e151ca8e885084f316ec35281d7009a0e4497b4273912e1d7c10995d2823309e4128804b0192073c08c8273064a27c42c287750ace444c064804b0e920afc57d86170ce202dc41587c8864b03242b38845150a0dbc27a42738eea159cafb82ad1ebe0c9413983f68233167c08c89b6864b07c449387e30682234213cc0c90ace012c08a83012bee3d7c11ac56f01921dd42b382351252205c422827311ed08d606481f10fc6234434b823509ea1d241928ab2839f03242b3804b110203143ba911304f20d9408a83012bee2acc7af82770ade1d240e783f703e223f22b7c75303e223121b2c04b04f2094415f95f706f20d943a9966d11890d967af827704a21d241b288712cda23f21dec04b185d062e12b8087abfe231c6c980870ad6161412887b318c6062c0ddc0330fd1062e3d980c9010e029c46395ff0096444c67d821106f20ab407e8543031615bc2bb8a1311e22c4c37983bd0376411c33388848aef1d240df876c8adf28ac3a48a1e83170de42bb818b056206fc6f18a350de6285a1d7c079012d0a3e6be875c825b0734573909881f7317c2538c8d01f616741478c29192a1d6467b83c9081a2b941f3812d17fd0cb60738ec4851f03ec1b7859d1b262ce464a8c9302da317a07dca2f19262d3c07d812113721a142be40fb90a2028c07d8559176201b42e040fb8b3a0ffc1d783910726214404e8b4f13721a1458480e7065a048c0368061160a16840c880fb0aea13342e687430e66214c430814f13f216741ff81d9075e4dec6c9828f0b4e15ba0a7c395072253e41519297029d168695d864e8afb0484036819725762c14327456f8b3a364c59d8b4f14762f1c1969039100114c624c84951d2914965d783828a27348c61b450f8b3a27c2282c36f1486201428944f5876e1d248ec44e99dd2241c7e044c19e923d3c2838f5688ab11548bf8350851f2f7c6158ac916320a3c5b243498b7249fc1a4893c896f55cc18b960f0ca50d4e5828125086d))))) (q (q (q (ReplayFast.packedGroup 6 0x4ef2050c027276a024c1e785ed0b3a4944a8c409d926e05c438f82bc81332e544d38f448027009c1e7859d00260ffa045c29f0b0e0a72009c027002602a43c84013804e4ed4049807b0706009c1e7859d038202840d1823907da25c49da8093053e0a740098355069e0e9c16b845b026201641a3929680f7009c1e7823926f623ec956807b011656cc8ac928b0f4209b2045c02711f60f3c11c807b255a068c04c407b804e4ab49da809306fd009e01387a9094e295a02ac3c50631012e2bf92d8807f1d241db82d8804f03d488c80550e86022c025803f013a02e4242807b004e06348898def10e604fc56880a70d0e16d48e487970f361e643c587b10f86338c044966104ae1ff405f820707120ca205cc3c51ff1027602a808b07721d0c025803f00f6029ca0187fd277e3fca01fc08b00aa009c0c6807b00961d0c88980f5223202e401f848507c60274439403f80aa02e40458027031a068403d804b0e86444c66187fd018600fc17783b88187022c0258fff00a9029e04580552226029c02587430daa191436980c301a6500c3fe9365111e1d0c0258b2d073a21cc0618aab00f6009c0c68667016e04ec08b86eb060e052424283c30b321e54153414981ea44646c68421249904ee03d887301861d0c02594030ffa081c013818d027e36ec78941178e86500c3fe820710e6589c0f782a704621e8c3cc40d38116012ca0f805481873ffc02540a78116015402580f522321d0c04ec0c300f1015664f8027031a022c025911300aa027424280a7007e01ec6ae87fd07d20f0c60283b910a619b2053c027081621ca04ec0550116012c88980a7013a02e41029115205604ea053c055013a022c07a911900aa444c1a180a72bfe062a053c08b107e1a141bf8faa80ab022c025911301ea446402a80d3090a36342488117014e0ee412383c10292178c39a4149a19a214a08bcd8d01ea4464013916d2cee03a42b6856b022e02dcaa28db50e12239c19340d38116034c889413b8f2e07dc09d94dd10e504ee01388aa81cb33cc36940d3809605540f88a5680ab022c02583c5222603d488c803f06ee5024248914d11820e6c2428d2b10ca1e5ca0781f70d0e49b402a848f0989027604580f52232012c17e806d160a20fc34282f11f75022e045935301160f9c07a911900221ff404e8743017245ecaec8485222621cc4a087892222009c0a8409d804e03d4045818d223200443fe8d5d193d022e6178c9f004e06341f988970096022c0ac81e4811716dc1f99113076e225c3af83d907f625dc3e88687222a1b4c33381ec80ab35743e4404b81a603d488c80e50186075201ec489091a39aa013c0270a6600f407a911902761ea404591130192012c6c684850332015404e83eb221233d4248835b0e861b346b18935027a0584456803713fe09440ad81850f0a1e2c67180890f020a1c3e4409d83320272072caa90702075202ac19900aa012c01380f52232022c248854d1ac624d40b08521115a00dc2a2405595521d7c0c3404b804e14cc01e808b2226039424884850786012c2aa80552212358c1ad813d18f659c4128405581ea446488980e5090a0f0c0648775112e2aa40a48c2e8097022c2488027007a03d488c83230ac1009e07a91190116066404e84a50922358c49a81610182009c01b804b00aa094c29e8fcf1f66468c097c4591f81015607a9119033202740458491126a03046b181611419012e07a911903320274045803d092224d406084a51ac60584013803707d633d43a1804b090a444c064812f09fa1bac891885310c2015464f4199807a022c07a91190646124204ec09d01160e020c3c0e5090a03d444b911901921dd409d87a922261b5c3338815185d027607a91190192022c93680f5223200f4884808b0192246201ec0f52232032401e8187033202743fe82b1185d066601e808701ea446401f844d0e2a14720c3c03d010e03d488c8187007e113438a84bc830f00f4139809d81160fac1bf914e807b021c07a9119019200f426c809d089a1c549798f5f046a0b7204ec0f52232032401e84d901162acc1bc8a27013a061c20c84972911061e07a9119019213640459113010e12142cc82dd04ee2a2c20a81f4807b022c0e380f522324bcc04580c9094a084401e837f1ec1059e0de83ff079e05d2011c02315d9055e3098e6482a7132c49e4147937e277c6aa8baa825b02f49ca806d01aa08947c484e11d210436086812d028e1d740ae864929f649ca0a3c3750eb904b63ad810d817a15542e795d913321a8c09640c78ffe367459540bd817a4f0c02280c7021a2c04093821303a9043605e80c7021a225c0ae80451c7a58e4276410d808a084c17240c7abb202f60ae80c70aa604343af83e7017a018400881670cbd02f605e80c70aa6153c0cb875f1baa446417b84bc821b0dd43af410b8ca64b2c88040c782ba031c296810b021a01140a3806100224ba4939414787ce0114999803f011644648a28ccf02a60bdc05192f305be3d7a086c75f0217057427940c782ba011471e40bd817a16e44e28685021602f605e80c702ba1d7c991801106ea49cc2f48214818f446417b80c7166a04347c540c782a61a141ba815d1c7a153c0ae81990a5902f606383750179031e0a3808b02ae57643428761018e061c0ab814703561a14b07815d036e) (ReplayFast.packedGroup 6 0x9c17b810d069201ac19181ed008a140c0bb8113027203ac78f8f7f1f4a3f3c023831f0295044e0db81cd02b215cc2b8818502260c2c17c823f24b907ee11289de821b01ac0db81cd02b215c40228581021a084c93381fb061610b2013c033004e06dc0e68137044a010e4ef84b518d5009e0db804508f6111403581cd02b215c417a803305ee0c8c0f6824703120c641158717004e53ec021861d043219043424043808607a433240278f9a009c32087d5027108ae0db804505ee08aa123c045036e1604115c349015908962448fda817b06dc0ee80bd044a4b7c141422585ee0734293832b063506560ee81b7009e014c03280bd032a0c6a10cc30d0d0907760f69325039a06dc09b8d6d1eca07740e681b7026e35b40228fa083bb10d40e681b7026e35b41158fc2818f09bc0634149829225320dfcc590952278a0cac52d0c6207342644149a2ce115a098c4bb257a368a097c13108e204ba098c12f0c6604c4329413b84de0b82098c12f036e073402280532ae604dca0b412f839a06dc17b8527025e195c0f681cd036e0bdc29391d10c6204c4097871d0dca011418b831507964cf2098c1b7039a0bdc0c48528825f06dc0ae82f706c9049e0068b92811f29944508a76806706dc0c280d9011e03f40db82f70cce07340198137032a062418c85290c7a014c0938121221e09d410c812f13b6275c0df89c8825f01f41124127836e0bdc0e6808f031214a418c863d032a07c434092ad021a195c9aa871c824306dc0c28743048e161409084a9182e31c456d83d7058a44da090c1cd036e04dc0c287430646268467089ec811f06dc0c280d9024e1844090804503da023ca17924c811f049c0db818503da04840228581048e073409b857306460bec94981570e86199c926899304ca1aa40c383d1000a188404789a113b627b421d89d6824f06dc0f68157039a04dc3338323030a1d0c0f684d314fe316464281dd13c504860db818501b207b402281b70b02055c17b828300d60d249d680ac81b31b342bf86a0814f018403681370aea073422780a7024e151416e81210685029e03680d901ce018409b81cd089e049c1668499014d049e479806d00c204dc0e6844f021f04ec0978fb2814f04dc0e68185021e01b489e8061089e029a087c137039a01b40988061089e2c142a240d980da04dc03380d9029215d495b8347050e049c087414981b204c60368061026e0734227813081b304dc06c806d160a01840e6844f024b19542a240d980da2c140308137039a113c2a28185030e01b40338b0501d203640418061026e073422786cd162e193c5bc9129260e163c3c08b2a81b303a40c2806100da04dc0e6844f031615d4022806701b205240c383790d9a0d4c0928b170c9e2de4089930f096e55cc99e4379826e018403681cd089e15d41a98544824b04941a3414980da0522096c4a716ed009e096802686ef254401343498692009a147c28f004d0d4e1a9802681f703ec01343758a1e009a119c233004d033e067802685570aac0134365927a009a1a3c5c1004d0d0e21b802686834b3c013432f8a7e009a0e5c1cb004d0ca62d28026864f1454013432591f2009a176c2ed004d01060208026864720dc01342eb85d6009a014c029004d08361068026863319240134307a7da009a180c88b004d0bfe5bf802685fb36b401342f79762009a17acb61004d0bc656c802685df4e8401340ff81fe009a173c975004d0b9649f80268213042401342df8c1a009a16ec945004d0b662b4802685831df401342bf91f6009a15ec413004d0ab63bd8026835f06bc01342a98b8e009a153c5bd004d0a264378026850f363c01342799042009a13bd299004d09ce9bd802684b747b401342579afa009a129ccf7004d091ea108026846b4d24013423190ae009a117d369004d084e42a8026840f4e540134205a76a009a0fac6a5004d07c67fd802683df214401341eda562009a0f2c5d1004d07660ec802683ab47fc01341d18e0e009a0e6c5b9004d071e2e18026838b152c01341c18ab2009a0dec557004d06de2a980268357154401341998b36009a0c6c55b004d062e2dd8026830f1d6401341858b9e009a0adc5cd004d05662e4802682ab171401341538b3a009a0a8c4a3182d052659184a318d504de013813700da05247e089c5160a11647d94149826e01b401389c5160a04ee22f84651f6104de96f802700da271458282828263009c160845f07c23f0a08bc02705ce2a8a07ac1d110e903be0138db902a5034e7ca86b71f25030e947917f0541029e7e9845f1f8d0256459802681273d2c24b8e8680f732a43898c0a80b70aec4ef89bf057202544ce4039804e00e42fc80ef0a2a4ac40d7859d01690096013802f0e860092009c11d0ba5002e01393b50126002c1e792f68017009c9da8093014e33ec03d801304160dac1bc805f001617b404e855700ed002e01383cf0b3a0ffc0138013276a024c061800b00be016c67d81370a9624f2061c0270b16009c9da809329c902fe9de8026815335ec14090c88027009c9da8093079e167400980770aae31341ff40a19f463c5c2848fa08027009c1e780a1002601ec9da80930bda0de497b8053015102e602992d081530dac04e40a1804e004c05093b5012616742dc80a7006604dc294852b035e4d82053c027079e)) (q (ReplayFast.packedGroup 6 0x37cc8204107831a06dc08392bb08b212247e24107831a128c0c681b7020e4aec2338548820f0634019819b08b206dc99d807902c63f3207ad0890d8a03d2069c6bd01a5001e299818d037a06ac0d68479032a1a1400386b70d7a422a003c5410d0e0944003836d03ba17c469381e50e86041c33586f318b1041e6548c93190a503c0a081070306219a0f2c6bb01e907761c18da5058e105a0cac47508f211bc0d581bd031a08cc0ca86d70da21d0c0c386870d0a0e0c00981dd000e036c85390c1216218ec24b832d1cc5077600981e503ba32146108c871966260453f808715bd079607d8c93151232546598c2883bb24e461b8ca90762235a0cac233179e0db40de8533031a06ac11981dd05d21a1423a81ad03ca0dfc6358195040a04d44e181ee832b31ac1f382e90d0a2f3c6418107032a45ec09a81ef89123c1a0cac5330e8606520f2c425214d07761c1801303ba3204043894f151d07766408c35179e041c576905b01f6253c5434131891204c20d6c18d037a11e423a81f3035a11bc0ee90dd092e3b420eec68503ca08b40ee82e90dae061c1c181ee83bb1aa40ee41ad88de06b20f9c0e703f61a140f9906f1caa122c003908718b107ee34281f31fb608b411181fb0d860ba20fdc6d10dae21240c38383208907ce06d909121e2434c73986c30c7507be85684971d81079687084971da507761748431035b41e424b8eb8832b32346408ca3194a12fc49c8313179e4d4c604418f84de0d644df4189831e058a0b5c475160905260e38022821f052495d810f09f5054661c81ff159d053e1c18d6f0701043e479810e829b061c0c2414b971e0b1c5b24149821e07b4582413998522574649410f821e0a0a05eca89185202f4572402f8716147c01786d4821f4b7c087403f948600fc54a40ab9f7202ac7d8412383460e5c1d484f104da594a075cf1b08b23c62011c11300f20d6c11781850382094410681bd01d614cc01180fb15ca25646498a890f2e1e2c4a08bc51bf605345ff4023845e06140e081bd01d605ac95d83fd004609440a08f1a804706140de83fd045e0704075816b04a24aec57a8123004604e438f899b15861c4c7a54139822608340c281bd045e07040758aaf1bf60f9c55a82c125e62eb2089c185045e06f40898150824708bc0c281bd257607cc7e6846111e63f8a089c113030a070407592bb1f9a0ff4090cc9511c22b92089c50d030a07041288749030a070407592bb19261d240c281c107fa05ac78d814115e503ae0c5818502b606642af40858322160c28c80f700cd00ce075802f8066044c0aa86670e8600bc44c81210a3204dc8e9800d2869019e19388ad210501861f7815f11d501665f9830f102a01ea019c11301d61b344e6805904a20184019819b0a8a114cb1180ac80c3016412880332576044c02c8251038203ac01989cd0d921b340c3819b032e019c09c82c300c2369418b8cd525b60c5438f82d5029501860308197033600cc3338899038e05540a4871f04b2053c38d82a70bde48840918d61010a0c220a7d4510c7e08143e692db0c4d052603081970336070401986c90d9a071c0aa81490296033cac6820503de0ffc056945101ce10ac0a782148297019c030831728ca33540f5947b25b6190c1cd81ad132249b20a4c0610066488416d8205024635843138085074a58b209cc1c10cce22640e381550c221bfc09b91cc80b3016407587430226055436689cd027215143338899005e04dc28d413981d6048636689cd01374aec2a24059939a03ac36486cd0226071c0aa87430a8a016495d802f0cce22642a281c50a3605dc333802f232a026c44782a1021901663a1802f022605540e380eb0d9a199c44c89cd0242151402c813922de146a09cc0eb0d9a27346d98544824304842a2409b8cba50d46d0809b001a210209bcda109aa50d2052c0a509cd04860d281f503ae01646d983f12326146a089c9cd01d61b3414140eb939a15fc07584510a8904365298ba3144a2e1a075c6cd0ca902f63a18c95059e324a047c4af0569011e0e6815905ee11ec0f286570a4d009e013804708ce06dc32281850e8607340ac858500660c8c022850302ee023c7d1847d1f4e0da42448c6b03e2305c539910d18e5023e0db8645039a05642c28033030a0c8c02281370a0605dc5b78645011e1b0c069408f88ae203c4098839107617fca62822d0baa3e543a184890292277c63586750ce607c4a43808e808f009c0ee80451f3e08b47c6402783ba009c7da80bd006a011a05ed2df036e073417b81dd008a149c294909f202e0d3410e9048804f06dc0e6819503ba00cc17b81ed0a0605dc05e802708e2149c8e88fc11f8a05247e44047825e3612013c1b7006601142818177004e011c075811305124ca47e7810d1fb5044e0db81cd026e035408989df1e863a62089c033044903ae0db8033039a04dc0fd806b021206dc02281f10a0605dc07580fd265204847e7810d82923f7a075c1b7008a07c42c083571f25011e01381b700d607340ac85730ae200cc0c281ed008a04dc023828901d6043430c931523364cf488e9130821b134c0df40eb81aa07ec74c88af0592034a023c027021a06dc0e68033026e140c0bb81892652011c35180eb04b603542a08565115e0b2c75b40eb8aca0d5c840908b02924222023c1b70312) (q (ReplayFast.packedGroup 6 0x2412840fda8a2488438d40e189323afa06fce7f095206ca06bce2f1f4a18ec7cf407d933625ba035c4790309015e1f284dd03fd013679b84971cf90116022846d01c6038415b404588da158c06f858c801301ac022804d0556015c00482df159e30e453583e5186e01f48f78c1680fb01341558045159e015c004878922220c0c8bb407b89522b6a035c04d0556015c00482df00fa58ac035874900f60f5c02280db03c901ae03d8057001201ac05d8a9c80fb015c004807b00fa52d43c4407d809a0aac02b800905be3d7203dc06b008a0134155805700120b7c3548af50b5e0f6452188d515e601ec2cc954703ba2d5412291372a821f3ca39870f0e16180443089630e7d01ee5218af3154616640ee913480d7015c162800880cb0f5c5314045809a0aac02b800905be063406b818b040e0b9c172807d03a21c7c2c28743008a019403581090a8608440028b5721fa01ec2fb8879055e55045ce80fd0dd6135c26984352c51015e06b804d00ae24da004c04d031a029c0044057831a029a004c9ed032e0edc4f7874913be165409781ad222a1cd433387330dd6035c02b878b028e1c941ec81a11a265434026818d1342275c00481b5139202241f68239261e09bcad58d7b25c2274417183da835b1d24a8683d90b5e0edc43287970fa21cf439f81f70516551c1fd89d70e1209fc09e92e11a9227220cdc48716b504be4f78197009a0aac06b812f040e26ba097c74907b216bc1db89df0b2a015c1b3812f27c6219443691150ee21ccc39a882707f2199c4df82b1135e062c0e88d7b03f227220cbc04d0556276a0c8c9df137e19c415289a3136230dc039c59711b10136087802d01ae01cc08a807301ae015c4d081c113c6164c4f384bf03de14cc1bb820713b626bc0c8874313da27bc39189d106e60b440cd8545032e2c5c026419b85a2108c990826709b60e449a687fa832301cc1bb89db0382278c0f78abd033613b40d688bc80e7036c06b893703de01cc0e0819101ea3e3c12c845923ba3e3207ac0f5000907ce0c386d483df2ef406bc0d7036e043a0f2caf3152a31c492d89ec83bb1d2457a41c5878602ec2c8872503420f94680952924b61e5c349868f0f16445468987330dda11a20aec16309520a02097cd9913b5035e0c682f7038a07b40e6806b004e029c21f83650a4e05741a695570cae011c097820101ae3e647b7821b1f0907166ed843f004d06b619989de829f1c7c31b871b0dca0d3a09fc153035d04b60a98187060d010e02184a7095227aa092c90d15bd03d635a8f1481df0e145fe813f15c500f601e8fe681a303ec49b40838d7e1aec07a406d87de01840eb405587d605c201dc03b13dd012e04183c7008203a4018809f0096082430784ef2b0a097402a818508f2120432985e701c901569a992df030e49e496e86550ca201b423c80631882094417b809515ee05c420180ef1769012e04180e911e6027c0188041040a0f1c0a7804b008a09440928743030e1954068848100c628341368d810746015401c812d2afe0a1c09a412da5be0bdc1b288f326a6083c07781ad038a09ec0968b8e838b261c0d941ad93361302077c2f706ca065202ac48105ee23cc1a080ef14d20152077c48111e60bdc1a0804525be55fc1bf80ef1d1606b425c9055043642520d6cd2705d2134c4478b75171629342588b88824b01140c28023081a11e45948b17265a0f9cb13837e81a318240c3812480970f1c0f884070096341a041c08301a2039c06a419586c2201a0c9c1870da5053e317823c81a3020c1e3804107d2034411c8d1f029e465cac4414f84720fa48e591971b85020e1e38083008208e4af4826b19763612041c3c701aa283c6768eff002a020c1388125029a07c423c8b28824b15fc32841238006157a085d6850a8900ee4d0803b13d9000e0e081bd000601da078c60f027501460c5815a809f03a402985fa8067343401a813a800706f40118033004a05240cc810b0006138c8d280370872177c0918d950b05000e0de81c52576000c0de8023030e0492001c10b037a008c0e081c5032613dc073924100ea0bfc0288195227a0a8407880031b1a0e0c027835509462b12001c1c5037a07040858193004600cc920819501e2039c89e807500a20a840298015016600144478b5706aa053c6838b27000611644a1419580ea014c2a241938062042e0de81c1021634320c1c48d19f9042e01b8035004600cc09d40eb866e2caa067c6d5114e1b4a04dc65d0d05013e95c83f3005a0e0c41692df1f3e11647d04003805a000c7dd404d862a0c5c1e5933e80073edc3008fb90cb2026c0278051009a3de4447800300a603aa04dc07526c600c409d402d831a06dc0e0802d0336033c04d91bd2676042c0f881911fd600142fb88bd030644f47df41838306427c24a90a483070d8c5ff88cf20d2144479a410b831a195404dc1c1031a2c140c681b70135033e0c1819b032607c401681c1036e06348de81970322042c30595730c1e065406780bf01e22f9a0cacda52036429c11390708327063432a818383820634582819b036e06340c881930a89041e46c8aec805b06340db92bb08ce11647e18107031a11640db92bb03223c6c0cd819702ee060c3058ee91f9200b47d04183831a066c0c886532596042c31a8bf503060c8418f904c8307) (ReplayFast.packedGroup 6 0x6140de81ab00d2018c299802d004e047c12881ef0d82020c1ba807d031a01b40748195016e018c1ba8185035614cc0168027023e072c0f8812f027107c60898a4283970614299802d004e047c0e5812f159d072e0c281ab0272009a0cacc81151e072c0ca418d80fa06140168381024a009c0f786c108ea11e408f80db01ad01f60418125004e07bc0168251030a11d40d5820d26a633d4074941307d600b40b886c101b601f41118e250c763cc2041c125004e07bc360802d030a11d423c811f01b6020c1c180d681070614041802d08f201e4106837f031a0f9c36a82c10d4d07be0c2847503bf3e342458e2c83bb3d7c665821f092e40d20c6c02d07060dfc1f3840d078e1a02041c125030a11d40de847900c6009c04186d7000e0dd40c686c701b618ec246906e831b00b408f833703ba038c246802d03be0c140c68f0483bf08a480c41dd805a077421782291c8e0c140c68e2283bb399c27f8e69081e08a472041cb93ea124a092c125030a11e423a802700ae07067da848b1c690496073818508f23a640c2846f08f2125c7e14027830a049401380e7092e3a8a013c02708ea11e47f18e3f1f7e038c7ce4125804e11bc7e64027804e07040168521024907060118b0509d9009e0e0802709ca19541a541c189da009e01381c1045e2c120e0c02d0249009e0138076835b00b412840e38d86038c31d41a1801e00c4194412fabe636f208fc743004606b4097814706b61d0c03c83b30272076c009836f05a2308461b8c39005e070408f81b7159d047e2d78591097e01e40d08237179629ac58e83cd1dfa1bac08f41c180f2308461b8c3905a21b5c0db8acf046e2f2c535924d1c0506de034806c835b0d6c3a183ae825f1d0c097835b075d04be09781ab032f128c017416d83be3a52092c023028d02ae21f85450d9611640554113833e0fcc00489fd15ea2b9439385af024a1d0c0898adf2a0a12fc3c98cf115b50496032800913fa045c001836f0249045e09781ad15e6045c0a68acf032e2bd40b68ada835b2bcc0a68acf001227f40328197121a2b7c0cc8af511061f4417b85ca832f0534567800906de27f2036c18b00d906566408a8f1e3a30d20c9c2bb050106362508a3680cf019c17f417786de2f2207dc139032d033e0678003046603ec1b7880502ee2b7c7948caf170105de1b780cf032e3ca454c850482d714e460f4163a0f6125c75d41519d1e03be24b8f8e81270944003854126a6085c0778171012504b60ca8bb482473d0419a90b282330a841f688868217082497e948d1af103ee6108a6b12c21e24614911102a1033e0b28a49186d02ee4e18a3680ab0cec02a8380806b014c01a806a80eb00b4091407188da00dc035c02d00e9015e07d802f805e1d0c0358163019e277c33f874303e61b5c08c810b0c22483c02b923b0dfe1ca418e8c9880af015c0b187430dae07cc08c810b0c22483c06789df00c2095c0178199045e06f449b82ed01723a8456d807101760f9c1bd92f522f10466384805782c607cc34380cf02c6018412b802d04a21d0c6388c7315b60f942db874100ae219408c89370f1629cc1178d2918b1042e067816300c2095c017802d04a21d0c6388c7315b60f942db811914e6042c11781bd126e0bb40a090fb0649046612b812d057e03441398f890282366c73b410b805e316456d8c730b6e0f94638802d04a21d0c0728a7303560bac0819002819f058c0308257005e00b41288743029a072c01181ab08f207cc36b86a7040a0392030c02f02c61d0c067814d0046039c03481ab08f208d40f98687005a094462c8c7318be0394404818b04b601845fa40e598e229cc62c8c7315b608dc62f40cf805e1d0c06781bd0309033e0b1874301ca033c03c40e582c600b4aa1802f0e8657a412d83eb05fa579c67a804a819f4abc0c2404b82c600b412887430dae57a4333825b02d224dc6388c59109a2ee2017c0cf02c600b43a18077005a0534011804b0abe1144225802e819f058c0168743011e05340e580230abe2af418381cd0ada012c70481f302163862025c0e5232e033cacc804a81cb00b40e5819301ca18bc44f40fb98d631cc3a28c70814f4c9408c40a195b629cc60b8b9718e1009e0138009030a07040c6816b014e195405040a7977a0612050c185031a1512013c1b7004e0bbc21f8ed4805b029c01680a0814f029c050c009008501c65fa871318e5012607d8049021e05dc76d80710a060282038c2f7126e010c0e681af0a521aa40a9807108e220c4ad780d681f70124087806305ee03ec0e681af0a520c0496f85710ae6111423680db02ee3b6c7c58fa5026a1b0c06b8b5f2656088c7bb40fb81f6028408740fb830a1d0c02480fb035a062c12d81d707a231dc544890d070d06ce6298a7919ca31e20d6c0fb02ee01240c28edb026a3c5c3a18c7701f601f49a981968093043c0cc81b303aa06140f680a1009203ec0f880bc8093043c0cc81b303da02847c58f1700c6075426881ad00923e8496f80b922fe10441aa80ee80930014024862908861f9c408853a835b460c7d08495224e3ea2050cf170142142c96f8835035906ce78b819903da075449b814100f626ba0d6c9490009065e64a8ae5151230a41f2890c828f157c08740eb84de03aa080d46302021b8a075d4bd01d504be3a181848213)))) (q (q (ReplayFast.packedGroup 6 0x1c05b81850e86003c63586d1022e1a1ca948c728003014400380b7005606143a1800f0046036c71a8fdb091a093425d8c6b0fe61b440c381170ee61a1c42485b52a5200047bf8c1b04421272027c02308ee039c0348063001e04ec464933f261e11ac894402b8046036c7ca804f1f2611dc2388f8d0912180c0778e8f01ce38b401584290fbe1fd425d86a90d5a3e5c07891da809f3e5435b80071f2206143a1800f0046036c031804f1f1e01c47c68489097631ac3f9835f030e1f740e687d906020282027cf950bfa1adc01180db092e188c74780e71c5a123425d87f710725312003c02301b6013c02880071f2611d42378f8d1f1e18ec24b8e2d01ce3a3a003c04f00a2008c06d8053000e11d42378fb51f86122430184bb0fe61f74214802b1c6a039c24b8e98800f014c2fe804f00a2008c003823301b611d423780591f6204c431d84891eca38cc25d80e70fe61f742148427020a3ba4182822d083d0166011800700c60dd4237847500a6013c0288233037a06ac007805901ce1e040724059892e17f401180db1d2604c42448e8b09761fcc3ee8429084e04141168e75060a107a029c04f00a2008c06d8fdb08ea11bc7db8fc50c76125c71b80e71d3501460698432809f11e4011403f952e0dbc0248141007d012607d8c76808f58ac794403d947e05148ea400f801e095c06085f104b6008c0268069030e01b40f38522801f003c01e8155004d00f601e82130d5207d407f8047030a00b4128802305e2036c03480e703b60e040248e5f009e46a436690a10c7642da027ce5f20be137c0c190b8807b00f4023c1b7004500f60c58213001e15b401680870192008c178804702c203146b2803d00d2552c456808d046207641cd8acb25e602b496f804e808f0324016871f007a00145ab81db07ea17da01ec02d0701003e0ea808700460bc40c581a5005a00f40038135026e003c029804704b617c44c9939b23ca02ec1748d150b05003e0ea8023007a001c333802d010e0bc409a80510e8606bc12880c9001e005c0368061030e150c1be836b00ce19e421e871f000a3e7c77290fd00b2040c0d9406780a2075401180070d9a01b40649451040646448ea406183aa008c0d7800f00da00f4003808705e201444c9871f005a008c17881350eba17c405d82e9042e3c3a01ec061001e01b400e81d5004606bc043847908ea019c09b847f0cc21c8401986d10a82039c10b803d18d5019e0438067001e01b4169802305e2062c0d2802d01fe096c1c883a10702160cb2184cd28f5019e0ea8023001e01b4064926d08f2062c0d2808504124752030c023035e00b4034806680a701443ae804783aa014401181af010e1b2401980c1141900d617b8023035e02541b8820f008d0046008875c80630d6c17b8023009a1d0c074808900c6032415091af028a00d404a847b00621b442a0836118d62a1c613807315c500d68bf832f0a5500c60118063054246bc0ab8613005a0e0c1c086fb0231008601980310da203a401084ef23a900862bc80e90da209a401180631ac209843338899029a0bdc0168251065e49b4010847b06723fdc095806102360472018c033005a094407480890046013401880530afe4a1c0ab82f1042601041988743006a31aa029c031005a0944011804d0a8231ac3ae8541004601343a180e90112010412b8035806a2a4c5438a9114a20d7452040358e862bb401a878919c62d6201ad11110c20784afe81ff174100c60168251004601343a180e9011200c4807801d00fe019c340854118d600d49be84c700d6014c576406b968e2d2457e8b3706ba2a82029c3bf0b2e06d46918789191e05e45cf4035951e2f0c2cb8107186900ce074803100460134016847908de00cc00e809f00ce00d40c3868100d500d601181bd00660074074809f010206a402681c702aa11e401a8583099e1d7491086d0806b008c0168033003a03a40188067013e01fc026874301120e8467480ce8067008c02681c702aa11bc0de847901d200c450680b3034e00cc36881f30cf213bc09b8269006a014c2c14035805a03e426680f30dfe213c292803480a7008c23787391a9500ce07480310166008c23c80530afe13bc01980412cce4752029c0e9006202cc0118a0d08de06f423c8533005a094403180070a820f2c6c38053099a03dc07981f528f60d6c0ca806b8046001c016808280a703a401880b300463da423c8a0d034e01340e3815508de00b42c1847f0bde179c38d828f012600ce011875d0099009655381131479008e011865500fa009401386cb0066039c0b680ab1255013e01381870d9600b41c1803580260182019c0230caa009c366802d00fa00ca012d2890047043c0118155004a01d403e8035005a151402780530a2e2394093806a80fb043c0018b04806b043c01681cd0292051a013c035009a065c0134061877603848574023804600b401a804d160a1b542a29335009d00d6026818500061954030820d160a151401a88f523a9018604b8026809b01f403080e7030a11bc1198125035611e4013802d012e01e410682570d46013427780070107024c9a9871e809b1a8c745822903ba058c936833f0966013203ec1850356018407384790dae13bc745812508de08a40a84061810601f4013806101d1020e03e8125004e1afc635407d824a) (ReplayFast.packedGroup 6 0xf9c02a811516ae266c5ec40198002061c00180091d52000408a8dfb026a0a42007c001004206ac0474007800e0004b06802101aa0024128800f011e06ac49b8141003239da010c00101aa061401086cb001e3a7404784710a6100860038001001209440c281870e860bdc06a8021039a044400780531d310086000960d01aa24dc0a081771f12000473b8e911b564bd200cd4e5064d003e0008f88800f0004231400587da46048c18409074621fa000c007001e00047ee8005092a3f0a000c023009a0364000400f801e0002003c001000e003e01180190099001e0108005000e008c034802514b6003c013849504523d94085829700c1009e0118025001e01a40038a5b004208a47b6810b052e088c7c14025800a00462988fc7092e3a72007c0050c8a0084073802b092a3ee40718e38800b004405c8007002245fc1509057000a02dc0618001001e008c016804d08de039c3a180290afe045c0e785b5040a56cc87e81db093a17da010c0070022008c06d8063004220d48bf847125a23e347c98331054218ec0738e2c8043008c0268001003e006632d86c90afe1a72003c0010046008400384710032007e00f8f9680330004011804d000e1b343049279000a00b4128847905ee018c6c0847108ee008400c8011001e00946cd898f02e205bc274834101d2223c16b84ef06a20e441f394b9017e052c25585071dd5009601680010046013400386cd04a211c4304927908f2008400c80110259001e0118019004a009c236800700460094013846d003e12541168fc2804f0004010833101b6009c01880e71f1a3e4c31d8e2c80630004010833100460064031804d0022003c01680db004e039c4c780d7006245fc947918306aa15fc0c381da8063009c0738025092a00ae7198fc301c63ec2013c019000203a42778a3e804b00040108fdd003200040108fa9045a3e5a010c0230042013200cc0010cce22640118019004e061c20180690afe1a84b3391d528ca0bcc9d640218d921a8a00cc35b002200043338899001e008c01680190a6606f4119838107060134031806908de1d0c1ba8021041213bca328cd504be0bcc074833d00aa02dc3ae8049025e03d401282b117910086011806306ea11e40de80110002003c01691d523c6599c2ee85e72c1e1a0c46d8133006500660078213022e008c031802b02b20bdc0c2835b00220004007802d0d9a1b241c18375006200642f384eb0796008425680a5081e0c14192401985ee00440119667250e475430d8019064900c600081850d921b3401180110062055c94340318b4606143a180110002003c01685dd0bce1a0c1288021016e2f2424e803e805706143a1835b002200040078023005a054c0cc815704a2084c02486cd08f645fc08b8e29008e0e1a008c001004600b40d582fd03da0044366818702ae50f4018966700560e048ea9465081e1ba40f5402b8056003c011801105fa061c018802d03da000436681570d521d0c12880db02ee035a018c02b0002008c0f682fd00221b340ab8069030e1aa40d78571005a0944333889901b600c4a328cd504be10743df80d68063000401181ab05fa004436681af23aa00e451f402b8022008c0d5800105fa1b343648187039a0c0407384ef005600c451f402b8002008c0d581ed05fa00440738157287a1b243a1802d04a2073418086672cce223c08640118002008c2bf80110d3e07b40d78157273606ac17b81cd060200b40349667006a0cc40158993007a1c749a982e92b1a0a1201ecd83016a134c6404035835618242389279012900ae0118011000215fcb33869f03da003c0ab81ab039a0c0401680db066231ac8ea84ef01d2077c0e0813302d608b4269840f01ad004601181ab00021a040208212800f12547d040018046001c0c28743001e00b4008847104a200ac0c381170da21a1c000835b006a21ec0be8b6e806b0dbc61c40018046018c008802b06be06bc2c28007039a0c0423886d10d0e07b40078117030a061c0168251000203a40448743006a00f40278a9711b230e2027d0cd0f122584535962b103100f601e90cd10f61e243e7817b0362299c45a8a80807b2a0c46c8c228073051494d8d82806b008c031801100560d7c0d7857308e21b440038185030e0144038802d01b63ecc7148fa31fa204c447a8299052637a41c1402b805600040118063002201c401a847100a231ac24c8987017218e434e86a3057a090412a40359d3610bc74940118056013c01e80350932125c7e38fc50d7a001c0c286a30022148a01ac02d007a0944027800101d2008c034800705ee0d9401a8039092e13a201ec04f000e061424c84971f8e1b2c01e802d04a2001c0c28fc70d963f0c7e0800f022e000401580591e36366c774817f083e0514030c2231ef501660c3800f0282034405e404f800200ac00381850e86003c74d8e951d2e1af40278117092a54a474e86cb1d3200f402c8e770a12048202cc02d1476001c0008e970056003c6cd8e7502fe3a440a2805384463a3201ec02308f60bdc0f68365264a00f2027ce971d2a03a4011806905ee00b4128804f06ca00d401c8e9102fe39d2027ce97092a3a7489385db000900060738023009e0004029878108da016403084951fca123471c40619f8a12347194059805621241118e2b091a3e02029c04f00a2)) (q (ReplayFast.packedGroup 6 0x4240b9806f002a12a402585be801b002c0118005001206140018233001a004c2df81351dca04041cf400d8012008c00582fd001a0004a729082801b00040058009030a008c17e81c9006600740ed841e801700040068009002e53940e4801b2106007c005801d0026107a00fc001002e0024a72801b210624dc00681db0e3e09f478b401d8002001c00483ed26264b94a6b93ff0dba3bd200dc001002e00240e494e5001a00143a18023000e07340d58031035e042417a954b0ae215cc2c295090fb63b6ca8c8db9006e06fc4d6806509a658ac375868503ca44ccaa084010576009c717400d800200341ad8005002e1d0c00f89df137e064400d89a10622144a00dc00100690036000800907060e04003891b004244cc006801d0035007e0008009002e0724000800501624e9200bc001004600140038009031633ac08481d1027a007c01380170702512449b81290051005e0008005000e09e413b80230316074400f80090212009c01280b113be33ac44a8017066e28140534017805e00b41cc8395000e09e413b80230316074400f8109004e00940658ceb07e2069400886c928a2026c910829f27be005c3f4815f2816133c0aa8582805f00040168395000a008c0c581d10012042400f8027112a001c13c8277004a02c44ef80cb19d60fc42f085dd005e0cdc364924d0c2a4f7c0dd8316805b00040028023031607440048109003e009c44a800704f209dc01280b113be33ac01685e10bba00bc19b86c9249a126a017cd79140a587c18b402d80020014011818b03a20024084801f004e2254003827904ee00946758011000e00b41208295286d00b600383f1034a004400487ad03d21bfc368829f2a62005c1a240258002001c06583f1034a00140048239004222546f683cb08361eb437f87828043001c0048381071a0e0a00bc023035605a493f8016803f00041c7800704f2004400495e51ebe20bc0048381000e062c675833f0022475200bc0010022008c004929e8023008c2388009005e00040048017030a1b2c0e48010802f008c326864b0b12001c00481a5002e008436586cd003e0e041c19133267e00f401684a9165600941ac402d800226fc0c78025892a093c0128e7104963922012c24d049240b200fc0210d96008c01681ab046600941c7801e805b000401086cd000e005c06680050012094401e88f32bca1404063826f005a05fc0138401071e388201ec0090c0900b6000800501621b3447980ea804300240178184802f09dc003401580120e0c342802c800b0004002808e8017000400383ed001245fc0058f6701da19f422a400ba2fe001c1f680091216486431e819c800b054c00281af0041001600381530016005400281af22fe460c9688750802b0014005800700120174224805f088e030c01083ed029e242a002c0010016054c003800907020fb4002805f088e0244045400580120e041c183cd000e002c0438153035e0fb400a800480170004004813f007a005c0058383079a4bda00ac00102a63d9c6d5816f242e0cfc14e801d038608e4057400b800204fc01f803d002e021c004800b002a2f9c6d5806e802b000400492f68017001c00a8be5027e00fc12c880d033a162400583cd0a5e516a005c001002a001c09f8be5033a096401f803d002e24dc004800b002607f407e86d30dae010490c829b02ea000407594bd08e601144df40418002021c0a9800700123d9c0b79217069a0f7caba403f800224dc0048251010e0e040ed81710e3e026409181c9092e037a01ec00707da008200bc001000e04fc010820b007a00545f281530346002400b890b029e0e0c04883cd125d005e09f8017010e0024841403d9a22001a010c001126e002412880870702076c0b8899b1e2d0056000813f126e0024128808702a6068c00394e5210600540018091065206840b381750372006c20e845b13361efc78b40158002021c00481c9027e001c01083ed002a1b2c1518d11072a4bda00ac001010e04fc01080090392054c003929d1bea01bc00a83df075a4f72010c0010012008201cc001057600d64df82b913b500ce000846f00ed00be0009234805b000405440218702076c04e40078002001c010802d0501001e01682b3000200843a18185005e00b4003808700121aa40c4847508de11e4a848f8d038211048b28e2c805b00040108743000e021c16c825307d602c40cc8cf50d0a00ec200802b81ba38ec72c4021800e021c01082d904a6061c1f5819919ea000434280b1030e00ec20080dd1c76396a010c00904a2008401580070566021c4d580010fe2067c6f0836f2c561f3c3e882430f1652ec5be83d503c631646398c7119660ab436c89368057001c010808714d6294c54a823b152d00860008007010e00840118027005a000c0d5802b126e04f40a18033134200043aa890d13c500ce000818b13a500b60108027000e021c0164031800206642618d36805b00044ed89a113de27b43aa890d110620542ec89e30fa20664156893713be16bc0cd402b800614cc0038021010e00aa012c0030a66021c012813d0057009c014c00113b6268478e89e2804f00043f640258002062c0eb83ef0229008e000800900ed00860008009132d0066000815c801f071462c40078002001c00781ad0042061c03c80d5001224dc00c83c9081a) (q (ReplayFast.packedGroup 3 0x140ad8573002a004c00080b10326016c71f4017801200341c1838105a2001c1f685790af644c401c800b002700647ce400d8002005c004800d004e265a006c009000e0014011800d07e2002c0c582a9002206940098015002e076c084836f186e29ac58e8c2102ca0a34a818103016e1e340e995390f0e04f41c38180802f000400380230022002c00681a507e2004c00a80170dae51941409067218608a480a4017800200341c780070046004400581a507e2004c00a800500121b5436b94652ab602b414d80a2802b37b45f282630b59004e000800929ca002c011800d03160aa40098011000e09e4675827705fa) (ReplayFast.packedGroup 2 0xc00080428007000c0038005057e0022001c001000e001415f81870006002c16c940301621004342802a8017002c25480568017000c0028007057e1aa4254807b18e631c40078a72800700140c380028013000401d400380060612002c0170046002400683830702001c1f6800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32908 : (runProg 6 (evenMask 217) (s32908,get4 s32908 0) p32908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h60 h68 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R Z7501 u88 88),(R u1 Z4 1)⟩,⟨(R Z933 u84 84),Z4961,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1632 u16 16),(R Z5697 u127 127),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2527 49),Z6600,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4039 u60 60) u124 124),(R Z7667 u88 88),(R u65 Z227 65)⟩,⟨Z1164,(R Z5176 u126 126),Z1164,Z1164⟩,⟨(R u40 Z1928 40),(R (R Z5847 u60 60) u124 124),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7059,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z471,(R (R Z4457 u60 60) u124 124),Z471,Z471⟩,⟨Z1345,(R Z5434 u102 102),Z1345,Z1345⟩,⟨Z2188,Z6164,Z2188,Z2188⟩,⟨(R (R Z2994 u124 124) u126 126),Z7245,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R (R (R Z4722 u60 60) u124 124) u126 126),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5566,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R (R Z7418 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7546,(R u65 Z30 65)⟩,⟨(R u20 Z994 20),(R (R Z5009 u60 60) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5735 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6905 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,(R Z4114 u126 126),Z7690,Z281⟩,⟨(R Z1197 u88 88),Z5218,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2003 39),(R (R Z5868 u126 126) u127 127),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2836 u103 103),(R (R Z7080 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z498,Z4531,Z498,Z498⟩,⟨Z1370,(R (R Z5470 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2224,(R Z6248 u88 88),Z2224,Z2224⟩,⟨(R Z3049 u124 124),(R (R Z7302 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4765 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5583 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6428,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3506,(R (R Z7435 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7579,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5069,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),(R (R Z5760 u102 102) u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),Z6949,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,(R (R Z4179 u60 60) u124 124),Z7720,Z328⟩,⟨Z1216,Z5254,Z1216,Z1216⟩,⟨Z2107,Z6066,Z2107,Z2107⟩,⟨Z2858,Z7123,Z2858,Z2858⟩⟩,⟨⟨Z519,(R Z4595 u102 102),Z519,Z519⟩,⟨Z1395,(R Z5501 u126 126),Z1395,Z1395⟩,⟨Z2257,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2257,Z2257⟩,⟨Z3237,Z7344,Z3237,Z3237⟩⟩,⟨⟨(R Z721 u80 80),(R Z4811 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2458 u16 16),(R Z6474 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3574,(R (R Z7454 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R Z7637 u88 88),(R u68 Z172 68)⟩,⟨Z1131,(R (R Z5135 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u40 Z1824 40),(R (R Z5805 u102 102) u126 126),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2719 113),Z6987,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 Z363 40),Z4318,Z7788,(R u40 Z363 40)⟩,⟨Z1316,(R Z5296 u126 126),Z1316,Z1316⟩,⟨Z2161,Z6120,Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,(R Z4666 u126 126),Z551,Z551⟩,⟨Z1416,(R Z5533 u102 102),Z1416,Z1416⟩,⟨(R Z2294 u124 124),(R (R Z6342 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7400 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4874 u102 102) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5658,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,(R (R Z7477 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7507 u88 88),(R u1 Z18 1)⟩,⟨Z962,Z4974,Z962,Z962⟩,⟨(R Z1654 u88 88),(R (R Z5702 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z4050,(R Z7673 u88 88),Z247⟩,⟨Z1171,(R (R Z5180 u60 60) u124 124),Z1171,Z1171⟩,⟨(R u40 Z1936 40),(R (R Z5854 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u39 Z2795 39),Z7067,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z476,(R Z4467 u127 127),Z476,Z476⟩,⟨Z1349,(R Z5441 u126 126),Z1349,Z1349⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨Z2999,Z7258,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z593 68),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1473 29),(R Z5570 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6392,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R (R Z7422 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7554,(R u1 Z41 1)⟩,⟨(R u20 Z1002 20),Z5036,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1735,(R (R Z5740 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4135,Z7696,Z290⟩,⟨(R u20 Z1202 20),Z5228,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 (R u39 Z2034 39) 40),(R (R (R (R Z5872 u60 60) u124 124) u126 126) u127 127),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2840,(R Z7095 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z502,(R (R Z4543 u60 60) u124 124),Z502,Z502⟩,⟨Z1381,(R Z5477 u102 102),Z1381,Z1381⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7306 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4773,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3530,(R (R Z7440 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,Z7588,(R u1 Z103 1)⟩,⟨Z1107,(R Z5100 u126 126),Z1107,Z1107⟩,⟨Z1801,(R (R Z5780 u60 60) u124 124),Z1801,Z1801⟩,⟨(R Z2649 u60 60),Z6955,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z334,Z4206,Z7731,Z334⟩,⟨(R u20 Z1220 20),Z5262,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2121 109),Z6080,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z7139,Z2868,Z2868⟩⟩,⟨⟨Z531,(R Z4607 u102 102),Z531,Z531⟩,⟨Z1403,(R Z5505 u127 127),Z1403,Z1403⟩,⟨(R Z2267 u60 60),(R (R Z6314 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3268,Z7366,Z3268,Z3268⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4823 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6488 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3593,(R (R Z7458 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3884,(R Z7643 u88 88),(R u68 Z180 68)⟩,⟨Z1141,Z5143,Z1141,Z1141⟩,⟨Z1832,(R (R Z5810 u102 102) u127 127),Z1832,Z1832⟩,⟨Z2743,Z6998,Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4342,Z7828,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1323,(R Z5305 u126 126),Z1323,Z1323⟩,⟨Z2173,Z6130,Z2173,Z2173⟩,⟨Z2942,(R (R Z7193 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z557,(R (R Z4683 u60 60) u124 124),Z557,Z557⟩,⟨(R u20 Z1424 20),(R (R Z5539 u60 60) u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2312 45),(R (R Z6348 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3327,(R (R Z7405 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4895 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,(R (R Z7482 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7516,(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z4980,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5718 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4074,(R Z7679 u88 88),Z263⟩,⟨Z1186,(R Z5188 u126 126),Z1186,Z1186⟩,⟨Z1949,(R Z5859 u127 127),Z1949,Z1949⟩,⟨Z2802,(R (R Z7071 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z486,(R (R Z4502 u60 60) u124 124),Z486,Z486⟩,⟨Z1354,Z5450,Z1354,Z1354⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨Z3017,(R (R Z7293 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R u68 Z600 68),Z4737,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1484 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6408,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3773,Z7565,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 (R Z1013 u4 4) 20),Z5047,(R u20 (R Z1013 u4 4) 20),(R u20 (R Z1013 u4 4) 20)⟩,⟨Z1753,(R Z5745 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4147,Z7702,(R Z297 u102 102)⟩,⟨(R u20 Z1206 20),(R Z5234 u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6046,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R u40 Z2846 40),(R Z7108 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z506,(R Z4552 u127 127),Z506,Z506⟩,⟨Z1385,Z5490,Z1385,Z1385⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨Z3179,Z7322,Z3179,Z3179⟩⟩,⟨⟨(R Z693 u16 16),(R Z4782 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R Z6454 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,(R (R Z7444 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,Z7620,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,Z5111,Z1116,Z1116⟩,⟨(R Z1814 u103 103),(R (R (R Z5787 u60 60) u124 124) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6975 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4226,Z7753,(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),Z5271,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z6088,Z2136,Z2136⟩,⟨(R (R Z2889 u88 88) u104 104),Z7158,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z542,(R (R (R Z4612 u60 60) u102 102) u124 124),Z542,Z542⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨Z2273,(R (R Z6326 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3278,Z7380,Z3278,Z3278⟩⟩,⟨⟨Z750,(R (R Z4835 u60 60) u124 124),Z750,Z750⟩,⟨Z1553,(R Z5648 u126 126),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),Z6508,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3615,(R (R Z7469 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3974,(R Z7649 u88 88),(R u68 Z189 68)⟩,⟨(R Z1145 u88 88),(R Z5160 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u68 Z1854 68),(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2754,Z7027,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R Z4366 u127 127),Z7834,(R u65 Z440 65)⟩,⟨Z1330,(R Z5309 u127 127),Z1330,Z1330⟩,⟨Z2177,Z6142,Z2177,Z2177⟩,⟨Z2964,(R (R Z7199 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z561,(R (R Z4699 u60 60) u124 124),Z561,Z561⟩,⟨Z1440,(R (R Z5548 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z6356 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R (R Z7409 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z894 20),Z4910,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),(R Z5675 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6578,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3684,(R (R Z7487 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7526,(R u65 Z26 65)⟩,⟨Z988,(R (R Z4999 u60 60) u124 124),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5723 u102 102) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z271,Z4096,(R Z7684 u88 88),Z271⟩,⟨Z1192,Z5208,Z1192,Z1192⟩,⟨(R u40 (R u39 Z1987 39) 40),(R Z5864 u126 126),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2817,(R (R Z7076 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z492,(R Z4518 u102 102),Z492,Z492⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨Z2219,(R (R Z6236 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3045,(R (R Z7297 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z607,(R Z4749 u126 126),Z607,Z607⟩,⟨(R u93 Z1488 93),(R Z5579 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6416,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7572 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1761 u102 102),(R (R (R Z5751 u60 60) u124 124) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4162,Z7713,Z308⟩,⟨(R u20 Z1212 20),(R Z5246 u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u40 Z2046 40),(R Z6054 u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2853,(R Z7113 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z510,(R (R Z4580 u60 60) u124 124),Z510,Z510⟩,⟨Z1391,(R (R Z5496 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2249,(R (R Z6300 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3216,(R Z7338 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z714,(R Z4804 u102 102),Z714,Z714⟩,⟨(R u29 Z1505 29),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R Z6466 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,(R (R Z7449 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,Z7630,(R u65 Z127 65)⟩,⟨Z1120,(R (R Z5124 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u40 Z1819 40),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2682 49),(R Z6979 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4243 u60 60) u124 124),Z7779,(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R Z5281 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R (R Z6110 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z7172,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z546,Z4659,Z546,Z546⟩,⟨Z1412,Z5526,Z1412,Z1412⟩,⟨Z2281,(R (R Z6334 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3310,Z7395,Z3310,Z3310⟩⟩,⟨⟨(R Z774 u80 80),Z4852,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),Z5653,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),Z6534,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3620,(R (R Z7473 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R Z4015 u102 102),(R Z7655 u88 88),(R (R u68 Z193 68) u84 84)⟩,⟨Z1149,Z5172,Z1149,Z1149⟩,⟨(R u68 Z1864 68),(R Z5841 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2773,Z7054,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4410 u60 60) u124 124),Z7845,(R u65 Z452 65)⟩,⟨Z1341,(R Z5422 u102 102),Z1341,Z1341⟩,⟨Z2184,Z6152,Z2184,Z2184⟩,⟨(R Z2972 u60 60),(R Z7232 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z568,(R (R Z4711 u60 60) u124 124),Z568,Z568⟩,⟨(R Z1460 u84 84),(R Z5554 u102 102),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,(R (R Z7413 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z929,(R Z4920 u127 127),Z929,Z929⟩,⟨Z1628,Z5688,Z1628,Z1628⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3704,Z7494,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7503 u88 88),(R u1 Z7 1)⟩,⟨Z934,(R (R Z4963 u60 60) u124 124),Z934,Z934⟩,⟨Z1639,(R (R Z5699 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2528 49),Z6630,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4040 u60 60) u124 124),(R Z7668 u88 88),(R u65 Z232 65)⟩,⟨Z1167,(R Z5177 u127 127),Z1167,Z1167⟩,⟨Z1930,(R Z5848 u126 126),Z1930,Z1930⟩,⟨(R (R Z2785 u102 102) u126 126),Z7061,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z472,(R (R Z4458 u60 60) u124 124),Z472,Z472⟩,⟨Z1346,Z5438,Z1346,Z1346⟩,⟨Z2189,(R (R Z6174 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z2995 u124 124) u126 126),Z7250,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5567,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3430,(R (R Z7419 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7547,(R u65 Z31 65)⟩,⟨(R u20 Z996 20),(R (R Z5018 u60 60) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1712,(R Z5737 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6912,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z284,(R Z4118 u127 127),Z7692,Z284⟩,⟨(R Z1198 u88 88),(R (R Z5219 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z2031 39) 40),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7081 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z499,Z4534,Z499,Z499⟩,⟨Z1374,(R Z5474 u102 102),Z1374,Z1374⟩,⟨Z2225,Z6256,Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7303 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4766 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6430,Z2382,Z2382⟩,⟨Z3510,(R (R Z7437 u16 16) u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7582,(R u65 Z71 65)⟩,⟨Z1091,(R (R Z5070 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1789,Z5768,Z1789,Z1789⟩,⟨Z2626,Z6950,Z2626,Z2626⟩⟩,⟨⟨Z329,(R (R Z4180 u60 60) u124 124),Z7722,Z329⟩,⟨Z1217,(R (R Z5255 u60 60) u124 124),Z1217,Z1217⟩,⟨(R u109 Z2110 109),Z6068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2859 40),Z7124,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z522,(R Z4596 u102 102),Z522,Z522⟩,⟨Z1396,(R Z5502 u127 127),Z1396,Z1396⟩,⟨Z2260,(R (R Z6306 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3264,Z7346,Z3264,Z3264⟩⟩,⟨⟨Z722,Z4815,Z722,Z722⟩,⟨(R u29 Z1510 29),Z5638,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2467,(R Z6476 u88 88),Z2467,Z2467⟩,⟨Z3575,(R (R Z7455 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,(R Z7638 u88 88),(R u68 Z174 68)⟩,⟨Z1138,(R Z5136 u126 126),Z1138,Z1138⟩,⟨Z1826,(R Z5807 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2720 113),Z6989,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u40 Z369 40),Z4326,Z7794,(R u40 Z369 40)⟩,⟨Z1317,Z5299,Z1317,Z1317⟩,⟨Z2164,(R Z6122 u88 88),Z2164,Z2164⟩,⟨(R u113 Z2933 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,(R Z4667 u126 126),Z554,Z554⟩,⟨(R u20 Z1418 20),Z5535,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2297 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7401 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4886 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R (R Z7478 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7508 u88 88),(R u65 Z19 65)⟩,⟨Z979,(R (R Z4976 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1655 u80 80),(R (R (R Z5705 u60 60) u124 124) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6662,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z4051,(R Z7675 u88 88),Z256⟩,⟨Z1172,(R (R Z5184 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u40 Z1937 40),(R Z5855 u126 126),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2796,(R (R Z7068 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z478,Z4470,Z478,Z478⟩,⟨Z1350,(R Z5442 u127 127),Z1350,Z1350⟩,⟨Z2199,(R Z6186 u88 88),Z2199,Z2199⟩,⟨Z3011,Z7275,Z3011,Z3011⟩⟩,⟨⟨Z594,(R (R (R Z4728 u60 60) u124 124) u127 127),Z594,Z594⟩,⟨(R u29 Z1474 29),(R Z5571 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6396,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,Z7556,(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),Z5037,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1736,(R Z5742 u127 127),Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z294,Z4138,Z7698,Z294⟩,⟨Z1203,Z5230,Z1203,Z1203⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6030,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2841,Z7101,Z2841,Z2841⟩⟩,⟨⟨Z503,(R (R Z4544 u60 60) u124 124),Z503,Z503⟩,⟨Z1382,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1382,Z1382⟩,⟨Z2238,Z6278,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7315,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,Z4777,Z671,Z671⟩,⟨(R u93 Z1497 93),(R Z5599 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6440,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,(R (R Z7441 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,Z7599,(R u1 Z104 1)⟩,⟨Z1108,(R Z5106 u102 102),Z1108,Z1108⟩,⟨Z1811,(R (R Z5783 u60 60) u124 124),Z1811,Z1811⟩,⟨Z2660,(R Z6971 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z340,Z4210,Z7738,Z340⟩,⟨Z1221,Z5263,Z1221,Z1221⟩,⟨(R u109 Z2122 109),Z6082,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z7143,Z2871,Z2871⟩⟩,⟨⟨Z536,(R (R (R Z4609 u60 60) u102 102) u124 124),Z536,Z536⟩,⟨Z1405,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1405,Z1405⟩,⟨Z2269,(R (R Z6316 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3272,Z7368,Z3272,Z3272⟩⟩,⟨⟨(R Z746 u16 16),(R Z4825 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5645 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R Z6490 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3596,(R (R Z7459 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3885,(R Z7645 u88 88),(R u68 Z182 68)⟩,⟨(R Z1142 u88 88),(R (R Z5145 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1835 40),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2748,Z6999,Z2748,Z2748⟩⟩,⟨⟨Z406,Z4355,Z7830,Z406⟩,⟨Z1327,(R Z5306 u127 127),Z1327,Z1327⟩,⟨Z2174,Z6132,Z2174,Z2174⟩,⟨Z2946,(R (R Z7195 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z558,(R (R Z4684 u60 60) u124 124),Z558,Z558⟩,⟨Z1425,(R Z5541 u127 127),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R (R Z7406 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4898 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3671,(R (R Z7484 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,Z7517,(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z4986,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z265,Z4078,(R Z7681 u88 88),Z265⟩,⟨Z1187,(R Z5189 u127 127),Z1187,Z1187⟩,⟨(R u40 (R u39 Z1978 39) 40),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨(R u39 Z2804 39),(R (R Z7072 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z488,(R (R Z4504 u60 60) u124 124),Z488,Z488⟩,⟨Z1355,(R (R Z5451 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2211,Z6212,Z2211,Z2211⟩,⟨Z3018,(R (R Z7294 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z601,Z4738,Z601,Z601⟩,⟨(R u93 Z1485 93),(R Z5576 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6410,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3774,(R Z7567 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1042,(R (R Z5048 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1758,(R Z5746 u127 127),Z1758,Z1758⟩,⟨(R u113 Z2604 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4152,Z7703,(R Z298 u102 102)⟩,⟨(R u20 Z1207 20),Z5242,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6048,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R u40 Z2850 40),(R Z7109 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z507,(R Z4556 u102 102),Z507,Z507⟩,⟨Z1388,(R (R Z5491 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2242,(R (R Z6294 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3181,Z7328,Z3181,Z3181⟩⟩,⟨⟨(R Z694 u16 16),(R Z4783 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6456 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3542,(R (R Z7446 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,Z7622,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,(R (R Z5112 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1815,(R Z5796 u102 102),Z1815,Z1815⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6976 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4234,Z7760,(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z6092,Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u104 104),Z7164,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z543,(R (R Z4614 u102 102) u126 126),Z543,Z543⟩,⟨Z1409,(R (R Z5518 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2275,(R (R Z6328 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3279,Z7386,Z3279,Z3279⟩⟩,⟨⟨(R Z771 u80 80),Z4838,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3617,(R (R Z7470 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3982,(R Z7651 u88 88),(R (R u68 Z190 68) u84 84)⟩,⟨Z1146,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1146,Z1146⟩,⟨Z1858,(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),Z1858,Z1858⟩,⟨Z2755,Z7028,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),Z4382,Z7836,(R u65 Z441 65)⟩,⟨Z1335,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1335,Z1335⟩,⟨Z2178,Z6146,Z2178,Z2178⟩,⟨Z2965,(R (R Z7200 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z562,(R (R Z4700 u60 60) u124 124),Z562,Z562⟩,⟨Z1442,(R Z5550 u127 127),Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R Z7410 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z898 20),Z4916,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1606,(R Z5676 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6580,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3690,(R (R Z7488 u16 16) u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,Z7528,(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R Z5000 u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5724 u102 102) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6892,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z273,(R (R Z4110 u60 60) u124 124),(R Z7686 u88 88),Z273⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R u39 Z1990 39),(R Z5865 u127 127),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2820,(R (R Z7077 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z495,(R Z4519 u102 102),Z495,Z495⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨Z2220,Z6238,Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7298 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z611 68),Z4755,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1489 93),(R Z5580 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6422,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R Z7575 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R Z5754 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4175,Z7716,(R u39 Z309 39)⟩,⟨(R u20 Z1213 20),Z5248,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u40 Z2056 40),(R Z6056 u88 88),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2854 40),(R Z7114 u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z511,(R Z4584 u126 126),Z511,Z511⟩,⟨Z1392,(R Z5498 u127 127),Z1392,Z1392⟩,⟨Z2251,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2251,Z2251⟩,⟨Z3232,(R Z7339 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R Z718 u80 80),Z4806,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5623 u102 102) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R Z6468 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,(R (R Z7450 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,Z7631,(R u65 Z128 65)⟩,⟨Z1121,Z5127,Z1121,Z1121⟩,⟨Z1820,(R (R Z5800 u102 102) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2708 113),(R Z6981 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,(R Z4246 u126 126),Z7780,Z353⟩,⟨(R u93 Z1299 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,(R (R Z6112 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u49 Z2908 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z547,(R (R Z4662 u60 60) u124 124),Z547,Z547⟩,⟨Z1413,Z5527,Z1413,Z1413⟩,⟨Z2286,(R (R Z6336 u16 16) u80 80),Z2286,Z2286⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7397,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z776,(R (R Z4856 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1564 29),(R Z5654 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,(R (R Z7474 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4016 u102 102),(R Z7656 u88 88),(R u1 Z195 1)⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨(R Z1865 u104 104),(R (R Z5844 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7055,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z455,(R (R Z4411 u60 60) u124 124),Z7851,Z455⟩,⟨Z1342,Z5426,Z1342,Z1342⟩,⟨Z2185,Z6154,Z2185,Z2185⟩,⟨Z2982,(R Z7233 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z569,(R (R Z4712 u60 60) u124 124),Z569,Z569⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5555 u102 102),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R (R Z7414 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z930 u84 84),Z4932,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1629 u16 16),(R (R Z5690 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2522,Z6588,Z2522,Z2522⟩,⟨Z3707,Z7495,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R Z7505 u88 88),(R u1 Z12 1)⟩,⟨Z936,(R Z4964 u126 126),Z936,Z936⟩,⟨Z1645,(R Z5700 u126 126),Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z6632,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u126 126),(R Z7671 u88 88),(R u65 Z233 65)⟩,⟨Z1169,Z5178,Z1169,Z1169⟩,⟨Z1931,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1931,Z1931⟩,⟨(R (R Z2786 u102 102) u126 126),Z7064,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z474,(R (R Z4459 u60 60) u124 124),Z474,Z474⟩,⟨Z1347,Z5439,Z1347,Z1347⟩,⟨Z2191,Z6180,Z2191,Z2191⟩,⟨(R Z2997 u126 126),Z7252,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z590 u4 4) u16 16),(R (R (R Z4724 u60 60) u124 124) u126 126),(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u29 Z1468 29),Z5568,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,⟨Z3433,(R (R Z7420 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7549,(R u65 Z32 65)⟩,⟨(R u20 Z998 20),(R Z5025 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1723,Z5738,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z6919,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z4122,Z7693,Z285⟩,⟨(R Z1199 u88 88),(R Z5220 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z2032 39) 40),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7083 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z500,Z4539,Z500,Z500⟩,⟨Z1376,(R Z5475 u102 102),Z1376,Z1376⟩,⟨Z2235,Z6258,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7304 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4770,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3512,(R (R Z7438 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,Z7583,(R u1 Z99 1)⟩,⟨Z1095,(R Z5093 u102 102),Z1095,Z1095⟩,⟨Z1799,(R (R Z5771 u60 60) u124 124),Z1799,Z1799⟩,⟨Z2628,Z6952,Z2628,Z2628⟩⟩,⟨⟨Z331,(R Z4186 u127 127),Z7723,Z331⟩,⟨(R u20 Z1218 20),(R Z5259 u102 102),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z6076,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2860 40),Z7125,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z524,(R Z4599 u102 102),Z524,Z524⟩,⟨Z1400,(R (R Z5503 u60 60) u124 124),Z1400,Z1400⟩,⟨(R Z2263 u60 60),(R (R Z6310 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3266,Z7351,Z3266,Z3266⟩⟩,⟨⟨Z724,(R Z4817 u102 102),Z724,Z724⟩,⟨(R u93 Z1527 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z6480 u88 88),Z2473,Z2473⟩,⟨Z3589,(R (R Z7456 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3882,(R Z7639 u88 88),(R u68 Z176 68)⟩,⟨Z1139,(R Z5139 u102 102),Z1139,Z1139⟩,⟨(R u40 Z1829 40),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2731,Z6994,Z2731,Z2731⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4334 u102 102),Z7796,(R (R Z374 u4 4) u16 16)⟩,⟨Z1321,(R (R Z5300 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2165,(R Z6124 u88 88),Z2165,Z2165⟩,⟨(R u113 Z2934 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,(R Z4670 u127 127),Z555,Z555⟩,⟨Z1419,Z5536,Z1419,Z1419⟩,⟨(R u45 Z2302 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,(R (R Z7402 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4888 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5661 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R (R Z7479 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7509 u88 88),(R u65 Z20 65)⟩,⟨Z980,(R Z4977 u126 126),Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5706 u60 60) u124 124) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z4054,(R Z7677 u88 88),Z261⟩,⟨Z1173,(R Z5186 u127 127),Z1173,Z1173⟩,⟨(R u40 Z1940 40),(R (R Z5857 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u39 Z2797 39),(R (R Z7069 u16 16) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z483,Z4486,Z483,Z483⟩,⟨Z1352,(R Z5445 u102 102),Z1352,Z1352⟩,⟨Z2204,(R Z6188 u88 88),Z2204,Z2204⟩,⟨Z3012,Z7280,Z3012,Z3012⟩⟩,⟨⟨Z595,(R (R Z4730 u126 126) u127 127),Z595,Z595⟩,⟨(R u29 Z1477 29),Z5572,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R Z6402 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,Z7557,(R u1 Z44 1)⟩,⟨(R u20 Z1007 20),(R (R Z5039 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1737,Z5743,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4139,Z7700,(R Z295 u102 102)⟩,⟨Z1204,Z5231,Z1204,Z1204⟩,⟨(R u40 (R u39 Z2036 39) 40),Z6032,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R u40 Z2843 40),Z7106,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z504,(R Z4550 u127 127),Z504,Z504⟩,⟨Z1383,(R (R Z5480 u102 102) u127 127),Z1383,Z1383⟩,⟨Z2239,Z6280,Z2239,Z2239⟩,⟨Z3169,Z7317,Z3169,Z3169⟩⟩,⟨⟨Z688,Z4780,Z688,Z688⟩,⟨(R u93 Z1499 93),Z5601,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6444,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3536,(R (R Z7442 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,Z7603,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1111,Z5108,Z1111,Z1111⟩,⟨(R Z1812 u103 103),(R Z5785 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2666,(R Z6972 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z343,Z4216,Z7749,Z343⟩,⟨(R u29 Z1255 29),Z5264,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6084,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,Z7152,Z2877,Z2877⟩⟩,⟨⟨Z539,(R (R (R Z4610 u60 60) u102 102) u124 124),Z539,Z539⟩,⟨Z1406,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1406,Z1406⟩,⟨Z2270,(R (R Z6322 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3273,Z7377,Z3273,Z3273⟩⟩,⟨⟨(R Z747 u16 16),Z4831,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5646 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6492 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3613,(R (R Z7460 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3886,(R Z7646 u88 88),(R u68 Z185 68)⟩,⟨(R Z1143 u88 88),(R Z5147 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u68 Z1848 68),(R (R Z5812 u102 102) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2749,Z7004,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4358 u60 60) u124 124),Z7832,(R u1 Z408 1)⟩,⟨Z1328,(R (R Z5307 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2175,Z6134,Z2175,Z2175⟩,⟨Z2952,(R (R Z7196 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z559,(R (R Z4697 u60 60) u124 124),Z559,Z559⟩,⟨(R u20 Z1427 20),(R Z5542 u102 102),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R (R Z7407 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4901 u60 60) u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5673 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6574,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3675,(R (R Z7485 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,Z7521,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R (R Z4988 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6701,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,(R Z4086 u102 102),(R Z7682 u88 88),Z267⟩,⟨Z1190,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1190,Z1190⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2805,(R (R Z7073 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z489,(R Z4510 u127 127),Z489,Z489⟩,⟨Z1356,(R Z5455 u102 102),Z1356,Z1356⟩,⟨Z2212,Z6224,Z2212,Z2212⟩,⟨(R Z3023 u60 60),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u68 Z605 68),Z4744,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1486 93),Z5577,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6412,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3794,(R Z7569 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1044 29),(R Z5050 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1759 u102 102),(R (R Z5747 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4155 u102 102),Z7704,(R Z299 u102 102)⟩,⟨(R u20 Z1208 20),(R (R Z5244 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6050,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨Z2851,(R Z7111 u88 88),Z2851,Z2851⟩⟩,⟨⟨Z508,Z4576,Z508,Z508⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨Z2244,(R (R Z6296 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3182,(R Z7333 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z695 u16 16),Z4799,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5620 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6458 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3559,(R (R Z7447 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,Z7627,(R u65 Z125 65)⟩,⟨Z1118,Z5116,Z1118,Z1118⟩,⟨(R Z1817 u103 103),(R Z5797 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6977 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4241 u60 60) u124 124),Z7768,(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5279 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),Z7169,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z544,(R (R Z4615 u102 102) u126 126),Z544,Z544⟩,⟨Z1410,Z5521,Z1410,Z1410⟩,⟨Z2277,(R (R Z6330 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3280,Z7392,Z3280,Z3280⟩⟩,⟨⟨(R Z772 u80 80),Z4842,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z6520,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,(R (R Z7471 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4006,(R Z7653 u88 88),(R (R u68 Z191 68) u84 84)⟩,⟨(R Z1147 u88 88),(R (R Z5163 u102 102) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u68 Z1859 68),(R (R (R Z5816 u102 102) u126 126) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2757,(R (R Z7038 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4386 u102 102),Z7839,(R u65 Z446 65)⟩,⟨Z1336,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1336,Z1336⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨(R Z2969 u60 60),(R (R Z7201 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z563,(R Z4702 u126 126),Z563,Z563⟩,⟨Z1445,(R Z5552 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6360,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z926,(R (R Z4918 u60 60) u124 124),Z926,Z926⟩,⟨Z1624,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2518 113),Z6582,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3691,(R Z7489 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z7533,(R u65 Z28 65)⟩,⟨(R u20 Z991 20),Z5005,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6894,Z2574,Z2574⟩⟩,⟨⟨Z275,(R (R Z4111 u60 60) u124 124),(R Z7687 u88 88),Z275⟩,⟨(R Z1195 u88 88),(R Z5213 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1993 39),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z496,(R Z4520 u102 102),Z496,Z496⟩,⟨Z1360,(R (R Z5461 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2222,Z6242,Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7300 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4757,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6424,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R Z7576 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5059,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u102 102),(R Z5757 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4176,Z7718,(R u39 Z310 39)⟩,⟨(R u20 Z1214 20),(R Z5249 u102 102),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2083,Z6062,Z2083,Z2083⟩,⟨(R u40 Z2856 40),(R Z7117 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z512,(R Z4588 u127 127),Z512,Z512⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨Z2253,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2253,Z2253⟩,⟨Z3234,(R Z7341 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R Z719 u80 80),Z4808,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5624 u102 102) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R Z6470 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3569,(R (R Z7451 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7634 u88 88),(R u65 Z129 65)⟩,⟨Z1127,(R Z5129 u102 102),Z1127,Z1127⟩,⟨Z1821,(R (R Z5801 u102 102) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z6982,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,(R Z4250 u127 127),Z7782,Z356⟩,⟨Z1304,(R (R Z5283 u102 102) u126 126),Z1304,Z1304⟩,⟨Z2158,Z6114,Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R Z7176 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,(R (R Z4663 u60 60) u124 124),Z548,Z548⟩,⟨Z1414,(R (R Z5529 u60 60) u124 124),Z1414,Z1414⟩,⟨(R Z2291 u124 124),(R (R Z6340 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7398 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z830,(R (R Z4865 u60 60) u124 124),Z830,Z830⟩,⟨(R u29 Z1565 29),Z5656,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,(R (R Z7475 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4035,(R Z7658 u88 88),(R u65 Z221 65)⟩,⟨Z1155,Z5174,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5845 u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2782 u126 126),(R Z7056 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,(R Z4418 u127 127),Z459,Z459⟩,⟨Z1343,Z5427,Z1343,Z1343⟩,⟨Z2186,Z6156,Z2186,Z2186⟩,⟨Z2992,(R Z7235 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z575,(R Z4714 u126 126),Z575,Z575⟩,⟨(R Z1462 u124 124),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3412,(R (R Z7416 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4934 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1630 u16 16),Z5694,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2523 49),Z6594,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,Z7498,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R Z7506 u88 88),(R u1 Z16 1)⟩,⟨(R u20 Z941 20),(R Z4970 u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5701 u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,(R Z4046 u127 127),(R Z7672 u88 88),Z244⟩,⟨Z1170,Z5179,Z1170,Z1170⟩,⟨Z1934,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1934,Z1934⟩,⟨Z2787,Z7066,Z2787,Z2787⟩⟩,⟨⟨Z475,(R Z4466 u127 127),Z475,Z475⟩,⟨Z1348,(R (R Z5440 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2197,Z6182,Z2197,Z2197⟩,⟨(R (R Z2998 u124 124) u126 126),Z7254,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R (R (R Z4726 u60 60) u124 124) u127 127),(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6388,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z7421 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7552,(R u65 Z34 65)⟩,⟨(R u20 Z1000 20),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1733,Z5739,Z1733,Z1733⟩,⟨(R u49 Z2586 49),(R Z6920 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z287,Z4134,Z7694,Z287⟩,⟨Z1200,Z5224,Z1200,Z1200⟩,⟨(R u40 (R u39 Z2033 39) 40),(R (R Z5871 u126 126) u127 127),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7091,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z501,(R (R Z4542 u60 60) u124 124),Z501,Z501⟩,⟨Z1380,(R Z5476 u102 102),Z1380,Z1380⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4772,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5593,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6434,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3527,(R (R Z7439 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3850,Z7585,(R u1 Z102 1)⟩,⟨Z1096,(R (R Z5099 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1800,(R (R Z5776 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u20 Z2647 20),Z6954,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z332,(R Z4187 u127 127),Z7730,Z332⟩,⟨(R u20 Z1219 20),Z5261,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2116 109),Z6078,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z7138,Z2867,Z2867⟩⟩,⟨⟨Z530,(R Z4606 u102 102),Z530,Z530⟩,⟨Z1402,(R Z5504 u126 126),Z1402,Z1402⟩,⟨(R Z2266 u60 60),(R (R Z6312 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3267,Z7364,Z3267,Z3267⟩⟩,⟨⟨Z741,Z4819,Z741,Z741⟩,⟨(R u93 Z1528 93),(R Z5642 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),(R Z6484 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3591,(R (R Z7457 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3883,(R Z7642 u88 88),(R u68 Z178 68)⟩,⟨Z1140,Z5141,Z1140,Z1140⟩,⟨(R u40 Z1830 40),(R (R Z5809 u102 102) u126 126),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2734,Z6996,Z2734,Z2734⟩⟩,⟨⟨(R u68 Z380 68),(R Z4336 u102 102),Z7821,(R u68 Z380 68)⟩,⟨Z1322,(R (R Z5304 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2166,Z6128,Z2166,Z2166⟩,⟨(R u113 Z2939 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,(R (R Z4682 u60 60) u124 124),Z556,Z556⟩,⟨(R u20 Z1421 20),Z5537,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2304 45),(R (R Z6346 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3325,(R (R Z7404 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4891 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5662 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3647,(R (R Z7481 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7511 u88 88),(R u65 Z21 65)⟩,⟨Z981,(R Z4978 u127 127),Z981,Z981⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5714 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6672,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z4070,(R Z7678 u88 88),Z262⟩,⟨Z1174,(R (R Z5187 u60 60) u124 124),Z1174,Z1174⟩,⟨Z1943,(R Z5858 u126 126),Z1943,Z1943⟩,⟨(R u39 Z2801 39),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z484,Z4498,Z484,Z484⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2205,Z6192,Z2205,Z2205⟩,⟨Z3016,Z7290,Z3016,Z3016⟩⟩,⟨⟨(R u68 Z599 68),Z4733,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1483 29),Z5573,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R Z6404 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,Z7564,(R u1 Z45 1)⟩,⟨(R u20 (R Z1010 u4 4) 20),(R (R Z5044 u60 60) u124 124),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1752,(R (R Z5744 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2602 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4146,Z7701,(R Z296 u102 102)⟩,⟨Z1205,(R (R Z5232 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R Z6042 u16 16) u80 80),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨Z2844,(R Z7107 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z505,(R Z4551 u127 127),Z505,Z505⟩,⟨Z1384,Z5489,Z1384,Z1384⟩,⟨Z2240,Z6284,Z2240,Z2240⟩,⟨Z3171,(R Z7320 u88 88),Z3171,Z3171⟩⟩,⟨⟨Z689,(R (R Z4781 u60 60) u124 124),Z689,Z689⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6452 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3538,(R (R Z7443 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,Z7612,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨(R Z1813 u103 103),(R (R (R Z5786 u60 60) u124 124) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2675 u124 124),(R Z6973 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z347,(R Z4218 u102 102),Z7751,Z347⟩,⟨Z1278,(R (R Z5265 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2133,Z6086,Z2133,Z2133⟩,⟨(R Z2888 u88 88),Z7156,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z541,(R (R (R Z4611 u60 60) u102 102) u124 124),Z541,Z541⟩,⟨Z1407,(R (R Z5508 u126 126) u127 127),Z1407,Z1407⟩,⟨Z2272,(R (R Z6324 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3274,Z7379,Z3274,Z3274⟩⟩,⟨⟨(R Z748 u16 16),Z4833,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6500,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3614,(R (R Z7468 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R (R Z3963 u60 60) u124 124),(R Z7647 u88 88),(R (R u68 Z188 68) u84 84)⟩,⟨(R Z1144 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u68 Z1853 68),(R (R Z5813 u102 102) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2750,Z7017,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u126 126),Z7833,(R u65 Z434 65)⟩,⟨Z1329,(R Z5308 u126 126),Z1329,Z1329⟩,⟨Z2176,Z6136,Z2176,Z2176⟩,⟨Z2963,(R (R Z7197 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z560,(R (R Z4698 u60 60) u124 124),Z560,Z560⟩,⟨(R u20 Z1430 20),Z5547,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2315 109),(R Z6354 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R (R Z7408 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z883,(R (R (R Z4902 u60 60) u124 124) u127 127),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5674 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6576,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3682,(R (R Z7486 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7522,(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R Z4989 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6885,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z4094,(R Z7683 u88 88),Z270⟩,⟨Z1191,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1191,Z1191⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z5863 u60 60) u124 124),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R u39 Z2807 39),(R (R Z7075 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z491,(R Z4511 u127 127),Z491,Z491⟩,⟨Z1357,Z5457,Z1357,Z1357⟩,⟨Z2217,(R (R Z6234 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3041,(R (R Z7296 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4748 u60 60) u124 124),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1487 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6414,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3795,(R Z7571 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u29 Z1057 29),(R (R Z5051 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1760 u102 102),(R (R (R Z5750 u60 60) u124 124) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,(R Z4156 u102 102),Z7712,Z300⟩,⟨Z1209,(R Z5245 u126 126),Z1209,Z1209⟩,⟨(R u40 Z2043 40),Z6052,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2852 40),(R Z7112 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z509,(R (R Z4579 u60 60) u124 124),Z509,Z509⟩,⟨Z1390,Z5495,Z1390,Z1390⟩,⟨Z2246,(R (R Z6298 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3183,(R Z7334 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z696,Z4802,Z696,Z696⟩,⟨(R u29 Z1504 29),(R Z5621 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),(R Z6460 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3563,(R (R Z7448 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7629,(R u65 Z126 65)⟩,⟨Z1119,Z5122,Z1119,Z1119⟩,⟨Z1818,(R Z5798 u102 102),Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6978 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4242 u60 60) u124 124),Z7776,(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5280 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z6108,Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u104 104),Z7170,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z545,(R (R Z4618 u102 102) u127 127),Z545,Z545⟩,⟨Z1411,(R Z5523 u102 102),Z1411,Z1411⟩,⟨Z2279,(R (R Z6332 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3284,Z7393,Z3284,Z3284⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4846 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5652 u126 126) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6524,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3619,(R (R Z7472 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),Z4007,(R Z7654 u88 88),(R (R u68 Z192 68) u84 84)⟩,⟨Z1148,(R (R Z5164 u102 102) u127 127),Z1148,Z1148⟩,⟨(R u68 Z1860 68),(R (R Z5840 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2764,(R (R Z7053 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),(R Z4388 u102 102),Z7841,(R u65 Z447 65)⟩,⟨Z1337,Z5420,Z1337,Z1337⟩,⟨Z2183,Z6150,Z2183,Z2183⟩,⟨(R Z2970 u60 60),Z7224,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z565,(R Z4706 u127 127),Z565,Z565⟩,⟨Z1451,(R Z5553 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,(R (R Z7412 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z927,(R Z4919 u126 126),Z927,Z927⟩,⟨(R Z1627 u16 16),(R (R Z5678 u102 102) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2519 113),Z6584,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3694,Z7490,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,Z7534,(R u65 Z29 65)⟩,⟨(R u20 Z993 20),Z5007,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5734,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R (R Z4112 u60 60) u124 124),Z7688,Z276⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2835 u127 127),(R (R Z7079 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z497,Z4527,Z497,Z497⟩,⟨Z1368,(R Z5464 u102 102),Z1368,Z1368⟩,⟨Z2223,(R Z6246 u88 88),Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7301 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4761,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5582 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6426,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,(R (R Z7434 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7577 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4178 u60 60) u124 124),Z7719,(R u39 Z320 39)⟩,⟨Z1215,Z5253,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6064,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2857 40),Z7119,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z518,(R Z4594 u102 102),Z518,Z518⟩,⟨Z1394,(R (R Z5500 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2255,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2255,Z2255⟩,⟨Z3235,(R Z7342 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4810 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5633,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z6472 u88 88),Z2435,Z2435⟩,⟨Z3572,(R (R Z7452 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7636 u88 88),(R u65 Z130 65)⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨(R u40 Z1823 40),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2714 113),Z6985,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4314,Z7785,(R u40 Z357 40)⟩,⟨Z1307,(R (R Z5295 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2159,Z6118,Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,(R (R Z4664 u60 60) u124 124),Z550,Z550⟩,⟨(R u20 Z1415 20),(R Z5531 u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2292 u124 124),(R (R Z6341 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5657,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6544,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,(R (R Z7476 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4038 u60 60) u124 124),(R Z7659 u88 88),(R u65 Z226 65)⟩,⟨Z1158,(R (R Z5175 u60 60) u124 124),Z1158,Z1158⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5846 u127 127),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2783 u102 102),Z7057,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z465,Z4442,Z465,Z465⟩,⟨Z1344,(R (R Z5428 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7237 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z581,(R Z4715 u126 126),Z581,Z581⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5558 u102 102) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R (R Z7417 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z932 u84 84),(R Z4936 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1631 u16 16),(R (R Z5695 u60 60) u124 124),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2525 49),Z6596,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7500,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32908 ok32908)
