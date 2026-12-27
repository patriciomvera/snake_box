import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s37019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 972885281584218132) (lf 57349)) (node (lf 10847144907794593103878) (lf 1080976068271767619) (lf 1071975471858434118) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 864786794288775214) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 1130531062973005892) (lf 15638257865) (lf 15638257865))) (node (node (lf 4899086345) (lf 3441021) (lf 9076861016248450646038) (lf 4899086345)) (node (lf 91276186993368266130636814) (lf 8855220860888101011472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 9371864823832450269238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 8559955857719852957704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 918820090991370268) (lf 1071947978161913894) (lf 1187857)) (node (lf 9002857884217955877012) (lf 774704903452196892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1144026463994871884) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597305) (lf 1098997065461956616) (lf 7852597305) (lf 7852597305))) (node (node (lf 188425) (lf 963869282075697204) (lf 1153029269094957112) (lf 188425)) (node (lf 4362575901) (lf 9371954881531346681884) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 1130538756333289492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391763) (lf 9003056020057410568204) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1044953870738718740) (lf 1335443)) (node (lf 15637733513) (lf 117656066375747) (lf 134154915053648) (lf 15637733513)) (node (lf 44535120453701) (lf 9371954891426951331886) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 138004279394384) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 774698305241579536) (lf 8560172045895129923620) (lf 1155085)) (node (lf 35737416622097) (lf 819734302656217104) (lf 35737416622097) (lf 35737416622097)) (node (lf 13624729743) (lf 8265042170506912530496) (lf 13624729743) (lf 13624729743)) (node (lf 140753663525096) (lf 1153011673687425032) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44533509398541) (lf 1144003926019784732) (lf 1062950674377408560) (lf 44533509398541)) (node (lf 135802102669463) (lf 7084360458003596869660) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163400) (lf 1130494775062216712) (lf 15034163400) (lf 15034163400)) (node (lf 2089087) (lf 666609713886167052) (lf 2089087) (lf 2089087))) (node (node (lf 121508719730829) (lf 100063880175670) (lf 1098997068683182136) (lf 121508719730829)) (node (lf 4362592303) (lf 810742499248603180) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 1044913185855242254) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 1153012774138593302) (lf 13221568645)) (node (lf 15772000427) (lf 6420169578360718196752) (lf 140753998102608) (lf 15772000427)) (node (lf 110514274869385) (lf 900818889842688052) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 1130534363923857512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293082253) (lf 918813493921603600) (lf 8707908128071660404772) (lf 95118293082253)) (node (lf 12148170899) (lf 7896107262643771342864) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 8855401031261475225664) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852433461) (lf 828737103596027912) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14496170032) (lf 14161191059)) (node (lf 4362543157) (lf 9371765730346996776988) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 1130493675819008012) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 828739301008605196) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6509797393) (lf 1008913531800387648) (lf 1153030369411907652) (lf 6509797393)) (node (lf 4362575921) (lf 900814491796176940) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 118756785913870) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3441009) (lf 9002893895968383074326) (lf 2617434119)) (node (lf 846771849111306380) (lf 7379472327789397770256) (lf 1153056760107286632) (lf 846771849111306380)) (node (lf 5167996939) (lf 1144013269855338548) (lf 5167996939) (lf 5167996939)) (node (lf 17114734831) (lf 140754334695542) (lf 17114734831) (lf 17114734831))) (node (node (lf 1215997189231337482) (lf 1144003925214478352) (lf 9002839861568947552294) (lf 1215997189231337482)) (node (lf 101716973740181) (lf 8265105194513416765456) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879316) (lf 8855446071655795523656) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 972886380290555912) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 95668451049518) (lf 1071986461069115440) (lf 810733704834072708)) (node (lf 417835) (lf 7896125283639350624284) (lf 417835) (lf 417835)) (node (lf 123160135041180) (lf 1130512367651176462) (lf 123160135041180) (lf 123160135041180)) (node (lf 3416479) (lf 972885281047347212) (lf 3416479) (lf 3416479))) (node (node (lf 10773348927598900822020) (lf 963880284506996808) (lf 1153049061109858372) (lf 10773348927598900822020)) (node (lf 1630403) (lf 7527082325669036064814) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 17181925424) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 1153011674492731412) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1153029266679037972) (lf 1106053)) (node (lf 15503581351) (lf 112163273277516) (lf 9003056051943247773766) (lf 15503581351)) (node (lf 12027736550504451858498) (lf 900815591307804718) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145161) (lf 1130538759554515012) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731907717) (lf 3359103) (lf 1153056754604359702) (lf 9731907717)) (node (lf 131403384971407) (lf 7084360451406527102992) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1144014369366638646) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 6124994647185017716744) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 107212853379100) (lf 1044953871946678310) (lf 44531361898509)) (node (lf 65424767508519) (lf 774704906136551452) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 131949717749844) (lf 135804116066455) (lf 135804116066455)) (node (lf 206715971502136) (lf 9003056017858387312648) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 466965) (lf 1080962877555081268) (lf 8707755016679445807160) (lf 466965)) (node (lf 8389107765) (lf 7084333445201925619756) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1130504671606538262) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 1153051256375050252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3539287) (lf 9076843000750429503508) (lf 872488965)) (node (lf 15637880969) (lf 1080987068958376032) (lf 1071984262045827152) (lf 15637880969)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 138005219033168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 878297594512916496) (lf 8560181053094384680996) (lf 42334217805837)) (node (lf 62126769446957) (lf 819734305340571664) (lf 62126769446957) (lf 62126769446957)) (node (lf 13557612686) (lf 918839882737614912) (lf 13557612686) (lf 13557612686)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 5436219409) (lf 810742501865848876) (lf 891820483057057840) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 8264952078723155656732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1130511267736879112) (lf 761883) (lf 761883)) (node (lf 14093884496544902529086) (lf 8559955859918876213260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120958896808076) (lf 900827140743299136) (lf 9003074058645175894072) (lf 120958896808076)) (node (lf 8523341871) (lf 819749698503360556) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 1130531060825522212) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 7231952417295469838350) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 118757322522646) (lf 11074183301)) (node (lf 26941055082509) (lf 7379400270195359711248) (lf 140753059381352) (lf 26941055082509)) (node (lf 128107668906181) (lf 8855355988668131672116) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218401956012) (lf 1130534364192292972) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112710479093893) (lf 107212048072720) (lf 1153055656032239652) (lf 112710479093893)) (node (lf 16308920467) (lf 9371846788543219826704) (lf 16308920467) (lf 16308920467)) (node (lf 12396716465226405969936) (lf 1008911877969543232) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443654324) (lf 9002839845076273135624) (lf 16443654324) (lf 16443654324))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 134148203872304) (lf 1220629)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 1130512367516958732) (lf 6510321741) (lf 6510321741)) (node (lf 141304291655872) (lf 1044912086343614476) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6510092305) (lf 105564056027200) (lf 1071964470836330564) (lf 6510092305)) (node (lf 141300197728441) (lf 8855355984270085161004) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 1130538757541249062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 1098956382189256718) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 8560181045397803286550) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 1153056760375722092) (lf 8707709974640019669132)) (node (lf 1925323) (lf 7896071254737473241142) (lf 1925323) (lf 1925323)) (node (lf 140203773485231) (lf 7305541231908302716936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 8560172046994641551398) (lf 9731956871)) (node (lf 103916265447573) (lf 8855446040869469945872) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 9372026963314640552008) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 9002902895471056437256) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044238822162438) (lf 1008913530592428078) (lf 1099009158747635760) (lf 10256777044238822162438)) (node (lf 1548459) (lf 9371864809538799108124) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1130534357884059662) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8707754992490189996044) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 1080973874818842696) (lf 1153052359644790852) (lf 15369347237)) (node (lf 46734412161093) (lf 7084369475098456277038) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 138003206307896) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 81369229557780) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 9002902902068126203924) (lf 1597573)) (node (lf 100617059360903) (lf 123158389325908) (lf 9076861042636729712710) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 918829989817319470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 109412288176133265261412394) (lf 138003206422598) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 3473791) (lf 118758262046756) (lf 1006739467)) (node (lf 1071961176664260774) (lf 7896017190651223769104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 8855446061760190873654) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312604388730732592) (lf 972859992011096072) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473615) (lf 1008892084880957468) (lf 9076843010646034153510) (lf 3288473615)) (node (lf 93694038668630720082395158) (lf 7379481341585722294300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270018969750) (lf 9371954913417183887446) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 864791194952532022) (lf 1044936275599687736) (lf 237595)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 1130533258909286422) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1153003977508569102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1153051256911921172) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1144037459110920259) (lf 1071986461069115472) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 864790090139303988) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 129756868599916) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 1044925280483409956) (lf 86321394720907)) (node (lf 11216124826914795126800) (lf 864770298930003984) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 918839885421969472) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 118756382998536) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 878307491996762156) (lf 1098986069003108400) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 118756382826504) (lf 680011) (lf 680011)) (node (lf 141304358953199) (lf 1153003977374351372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1228942) (lf 105558753935395) (lf 1153056756886061112) (lf 1228942)) (node (lf 17114341567) (lf 7896071249239915102252) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1130538757407031332) (lf 7852564517) (lf 7852564517)) (node (lf 3522861) (lf 8707745986390446866446) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3391851) (lf 7231952421693516349462) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8264843985735028801552) (lf 1108019663248212084) (lf 90673421238059478307651620)) (node (lf 1044953874296258756) (lf 1080962874132299828) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826572574767) (lf 1108015258960576620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7526974222789667537028) (lf 1008885487811190800) (lf 91264834207782) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 8855355968876922372112) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 1144019866925105216) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 972885280778911752) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 1144008874291871788) (lf 129756868476976) (lf 5704687637)) (node (lf 105565532897460) (lf 9371810766343270563868) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 1130533258238197772) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 1144019869408149568) (lf 1044953873959944260) (lf 1351843)) (node (lf 140750441922748) (lf 1080958476085788716) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 138001997414448) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 9076842997451894620174) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 1062931982679932950) (lf 11208351879)) (node (lf 34637904994343) (lf 6641611572038928285712) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921925) (lf 9371810780636921724982) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762366017710) (lf 9076428662987640897544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745239183) (lf 810737553593761820) (lf 891803991053746214) (lf 11745239183)) (node (lf 134702591025301) (lf 9372026932528314974224) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419007622332438) (lf 112158508220492) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1144050111280365750) (lf 1044909887320621064) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282159239) (lf 1144009973803499566) (lf 140753998102576) (lf 12282159239)) (node (lf 2056383) (lf 85770229153820) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 1130494775867523092) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227913) (lf 1071933684510752780) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 1144024264971190339) (lf 1044943972181082182) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 8855256906177794457646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1130537659237564472) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 140747420860436) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1044916484390387732) (lf 1597575)) (node (lf 11208532105) (lf 139646433132611) (lf 1153056757825585222) (lf 11208532105)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 8707691955289546227748) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9371756716550672252944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 1144014369366966326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419347177) (lf 7231862342004387381256) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175837705) (lf 1080971123422527516) (lf 882806686598234160) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 8855220867485170778140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687688) (lf 1144046255204171888) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 1153056753664835592) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1946329101) (lf 963877534855512118) (lf 1107986671322398776) (lf 1946329101)) (node (lf 12685058205) (lf 7379508371979579588652) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 140754333909014) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 7231871352502177021966) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 1153011674626949142) (lf 4630814725)) (node (lf 3154485291) (lf 131954482577520) (lf 1099009158747635792) (lf 3154485291)) (node (lf 99135754491495030974873608) (lf 864790092823658548) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 130307900154029) (lf 138005219836022) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 878307490117713936) (lf 1107975676206120996) (lf 112710479093899)) (node (lf 3691421747) (lf 864770301614358544) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 1080969471202066496) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415221) (lf 1107960283043069960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1204243) (lf 94568939421740) (lf 1062958370958917680) (lf 1204243)) (node (lf 3825655861) (lf 7896026204447548293148) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635)) (node (lf 1153061709118554302) (lf 9002749775282748817420) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 237585) (lf 963875884313002048) (lf 8707755023276515573828) (lf 237585)) (node (lf 1564847) (lf 9371810775139363586092) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 891790796914212878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 882787995705966614) (lf 4764803079)) (node (lf 130303739125901) (lf 6420241635954756255760) (lf 9003074085033454960744) (lf 130303739125901)) (node (lf 1044953874296258696) (lf 8855446060660679245876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503584177088541540398) (lf 1130538762373087342) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7527046286980976582788) (lf 1080971122617221136) (lf 1107976775717486630) (lf 7527046286980976582788)) (node (lf 93091568025198314593337380) (lf 1008885487811330064) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089988771729391762) (lf 1008916274136907848) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8523800679) (lf 9002893888271801679880) (lf 8523800679) (lf 8523800679))) (node (node (lf 810733704834072708) (lf 864786796906020910) (lf 1062977062656868400) (lf 810733704834072708)) (node (lf 499739) (lf 8265042150715703230492) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 140754333827084) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 8707691942095406694412) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 918844280247222339) (lf 1108004268743245892) (lf 1351717)) (node (lf 581699) (lf 9371954890327439704108) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 138004547862576) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 1153003977911222292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 1044953870872936470) (lf 13356032135)) (node (lf 25841409253391) (lf 7527055287578597376016) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 900819989354315830) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946225) (lf 7231790284410349322248) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 864776894858919964) (lf 1153030367398641702) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 6715389547731715719196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 8855446073854818779212) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372058511608756486326) (lf 1107960283043332104) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 918833285130903604) (lf 8560172056890246201400) (lf 963870385950048390)) (node (lf 1126004373065187498) (lf 963856090486456348) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17181712600) (lf 1130531059751780372) (lf 17181712600) (lf 17181712600)) (node (lf 3195149) (lf 1044953870201847820) (lf 3195149) (lf 3195149))) (node (node (lf 30239724199943) (lf 963882476215304259) (lf 1107994367903793222) (lf 30239724199943)) (node (lf 112713432342661) (lf 864786791604420654) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584161893) (lf 1130512371275055172) (lf 7584161893) (lf 7584161893)) (node (lf 3408201) (lf 9002839851673342902292) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 90117) (lf 3440973) (lf 8560172037099036901396) (lf 90117)) (node (lf 10847144912192639614982) (lf 1080976073842098252) (lf 1098997069622706246) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 9371810776238875213870) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388489) (lf 1130533261996294212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9740205138888510980100) (lf 3473789) (lf 1153051257046138902) (lf 9740205138888510980100)) (node (lf 91277957943850287122169894) (lf 783705508321542160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 1008906378532257846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722695729) (lf 8707529810309797806088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9346855575561) (lf 918841536836894748) (lf 1098969576328790054) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 7895981168451274506268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1008923970718318676) (lf 135804116164807) (lf 135804116164807)) (node (lf 206716105818216) (lf 140751984984072) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 466967) (lf 1008905283517022260) (lf 891813886658396216) (lf 466967)) (node (lf 8389140541) (lf 1080949680798302236) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1130493676490096662) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 9076842996352382992396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1098997066267262996) (lf 1597587)) (node (lf 12416491657) (lf 1144031961552699459) (lf 135254426697808) (lf 12416491657)) (node (lf 57729259987013) (lf 1144009971320455214) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 138004547862608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957921293) (lf 878296495001272336) (lf 1153029267752779812) (lf 24740957921293)) (node (lf 62126769446959) (lf 7896026197850478526480) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040681615) (lf 8855337980866691924032) (lf 16040681615) (lf 16040681615)) (node (lf 1990771) (lf 7231871349203642138632) (lf 1990771) (lf 1990771))) (node (node (lf 3288473609) (lf 1144000075715338268) (lf 1098979471933243440) (lf 3288473609)) (node (lf 135801968418967) (lf 7379508363183486566428) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 137997836484616) (lf 778333) (lf 778333)) (node (lf 69826975227999) (lf 7231790286609372577804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103364630315148) (lf 1144021519950659638) (lf 9003056044246666379320) (lf 103364630315148)) (node (lf 8523358271) (lf 7379517379178834346028) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 1098956382188994574) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 828744798566744086) (lf 10000375941)) (node (lf 11745452171) (lf 6641530507245635469328) (lf 1062977069904658536) (lf 11745452171)) (node (lf 128107668906183) (lf 9371846808334429126708) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994218402152652) (lf 1130537662458789992) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112710479126669) (lf 918841536031588368) (lf 9076843009546522525732) (lf 112710479126669)) (node (lf 16308936883) (lf 8265042144118633463824) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 963875881695756352) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329169461) (lf 972878683709046792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 127550328799280) (lf 12013723795)) (node (lf 4362543157) (lf 7379562406379015110684) (lf 4362543157) (lf 4362543157)) (node (lf 137453719142602) (lf 137998104920076) (lf 137453719142602) (lf 137453719142602)) (node (lf 141303419248833) (lf 882782497342357516) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 532497) (lf 1080969474624847936) (lf 118760409792580) (lf 532497)) (node (lf 4362543153) (lf 9371846803936382615596) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 1130533259983028262) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1044913185855504398) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 9076680872263355498518) (lf 4764917767)) (node (lf 1062952877763674276) (lf 7527046280379342618640) (lf 9076870070726705397868) (lf 1062952877763674276)) (node (lf 1679563) (lf 7379562420672666271798) (lf 1679563) (lf 1679563)) (node (lf 140203907735727) (lf 5239505895649074839560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1215997189231337478) (lf 1143993478645571600) (lf 7305793449980110340134) (lf 1215997189231337478)) (node (lf 134702591025331) (lf 8855401004873196158992) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308434414017740820) (lf 1008916276016054344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975031351) (lf 8560181037701221892104) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966516703364) (lf 95663149309998) (lf 1099008059235991600) (lf 98966516703364)) (node (lf 94905178124558540946620442) (lf 8265060165114212745244) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 137998239399950) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 9002893890470824935436) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 1008916274136809539) (lf 9003074065242245660740) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 7896017207143898185774) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1130511270958104632) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 9002758786880050085908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 891794095449096212) (lf 1138821)) (node (lf 12282290311) (lf 1144026463994478659) (lf 9076843028238220197958) (lf 12282290311)) (node (lf 12027664485213765386246) (lf 7896125293534955274286) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461640) (lf 140754334285892) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13490004101) (lf 3383707) (lf 7231871364596804927524) (lf 13490004101)) (node (lf 105015105872015) (lf 7379508356586416799760) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 8265105215404137693238) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577312605488510992432) (lf 7231799291609604079624) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973577) (lf 963859940924637212) (lf 1098997067475222566) (lf 1140973577)) (node (lf 65424767508503) (lf 9371720694350722990108) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108004270019068102) (lf 1144046255204073556) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1024123) (lf 9076842994153359736840) (lf 1024123) (lf 1024123))) (node (node (lf 3825377289) (lf 1080962874132160564) (lf 9002902921859335503928) (lf 3825377289)) (node (lf 4094009373) (lf 7379481350381815316524) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 6124994650483552600078) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1153049057888632852) (lf 1409359877)) (node (lf 101166211170440) (lf 123156242071648) (lf 1099005860212703312) (lf 101166211170440)) (node (lf 57729259986953) (lf 8855256909476329340980) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 17181925456) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000833945388945089052676) (lf 810737552788455440) (lf 8707755005684329529380) (lf 81000833945388945089052676)) (node (lf 62125695672337) (lf 9371765723749927010320) (lf 62125695672337) (lf 62125695672337)) (node (lf 15973564558) (lf 7896125303430559924288) (lf 15973564558) (lf 15973564558)) (node (lf 16577880275) (lf 1153012773199069192) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 819749701120606252) (lf 107757508788272) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 8855247889082935050268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 891787497707888648) (lf 778323) (lf 778323)) (node (lf 14093884496544902398014) (lf 8707529812508821061644) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282651824268) (lf 918839888039215168) (lf 9076861034940148318264) (lf 990895282651824268)) (node (lf 12953575607) (lf 7379562415175108132908) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 1130533259848810532) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 828740402130911246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 1062931982679670806) (lf 13221666949)) (node (lf 59926672416805) (lf 7526974222785304559632) (lf 1099008065946943596) (lf 59926672416805)) (node (lf 119310502109321) (lf 918833288352202804) (lf 119310502109321) (lf 119310502109321)) (node (lf 1067481769849749676) (lf 1099008059705819244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 963859940119330832) (lf 1153056755543883812) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 918813494458548240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755344) (lf 9371954901322555981888) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 134706416615604) (lf 1153022668803866632) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3557007381) (lf 94568939749420) (lf 135247849717808) (lf 3557007381)) (node (lf 12416639157) (lf 8265006121918684200988) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 137998105182220) (lf 8389402717) (lf 8389402717)) (node (lf 1157564758318907584) (lf 1062926485121531916) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 303139) (lf 105561438314560) (lf 1098986069003206724) (lf 303139)) (node (lf 106115624304824) (lf 918828890305691692) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 140754334040102) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 140747018469390) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 1153030366324899862) (lf 11208302727)) (node (lf 1062952877763625100) (lf 8855211853688846254096) (lf 1153056760912593012) (lf 1062952877763625100)) (node (lf 1663115) (lf 8265006136212335362102) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 630578719991365640) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 8707745999584586399782) (lf 9731956871)) (node (lf 134702859493557) (lf 1008885489690476560) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856248672326) (lf 1144024264971616328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323415) (lf 9076689871766028861448) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282159251) (lf 1080959579020197934) (lf 1108016358136594480) (lf 12282159251)) (node (lf 2056381) (lf 963856087936303132) (lf 2056381) (lf 2056381)) (node (lf 6510338129) (lf 1130538755930636302) (lf 6510338129) (lf 6510338129)) (node (lf 3383707) (lf 118756651696140) (lf 3383707) (lf 3383707))) (node (node (lf 12148056197) (lf 109959484866627) (lf 1153055658179723332) (lf 12148056197)) (node (lf 42336097181701) (lf 7379517380278345973806) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 1130531062167699512) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 118757188304916) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 9076689878363098628116) (lf 1138823)) (node (lf 127005875364007) (lf 131948912214083) (lf 1153051260267364422) (lf 127005875364007)) (node (lf 14430052551) (lf 1008901980485746734) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235))) (node (node (lf 80396297311661228071944203) (lf 3506559) (lf 1098968476816900132) (lf 80396297311661228071944203)) (node (lf 1071952929991475342) (lf 8264952072126085890064) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 1008906380411404342) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192107241) (lf 8559964864919107715080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957263) (lf 1008913529384468508) (lf 9076861025044543668262) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 783712102706954268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 1080987064193646688) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435))) (node (node (lf 221203) (lf 864791188510081078) (lf 1062950674377605176) (lf 221203)) (node (lf 12953559213) (lf 8855220876281263800364) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130534358420930582) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 7231862345302922264590) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1153055654958497812) (lf 4630618117)) (node (lf 127555698213000) (lf 1144037463741677664) (lf 1099008059235991632) (lf 127555698213000)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824868412175078228012) (lf 138004548747372) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 95117487743115) (lf 819734301515366416) (lf 1062939679261327396) (lf 95117487743115)) (node (lf 11216124835161333678096) (lf 7896071233846752313360) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 9371864829330008408128) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 1044909887320358920) (lf 2007157) (lf 2007157))) (node (node (lf 9731948684) (lf 900814488306475052) (lf 140750642249776) (lf 9731948684)) (node (lf 1515577) (lf 7379517370382741323804) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 138003205914632) (lf 679963) (lf 679963)) (node (lf 141304358887615) (lf 738667307924226060) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1556630) (lf 105564055699520) (lf 891820483728162884) (lf 1556630)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 140754334023716) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 8781532962685419290638) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 9076626829067826954262) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 8855139796094808195088) (lf 140753864687732) (lf 90673421238059478307651596)) (node (lf 972888033719779464) (lf 98964368687156) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503584177088541573222) (lf 1130538762238869612) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7527046280383705464964) (lf 1008913528579162128) (lf 118758396264486) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 918813497142902800) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8265060189303468556360) (lf 16309215443) (lf 16309215443)) (node (lf 8523800691) (lf 8560172030501967134728) (lf 8523800691) (lf 8523800691))) (node (node (lf 46732801187861) (lf 1144021519279570988) (lf 134154915053616) (lf 46732801187861)) (node (lf 516157) (lf 7527172387765978988572) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1130534357749841932) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 7305739392490930634764) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1144019866924638272) (lf 1062968272469459012) (lf 1368227)) (node (lf 140750441922744) (lf 94566322176044) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 16844980272) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 9076861011850404134926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 1071939182068891670) (lf 13355835527)) (node (lf 26941189316623) (lf 6715398548333900709904) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 900819986669961270) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 639585917098639368) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 972886382303821862) (lf 11745222795)) (node (lf 103915996881045) (lf 1143993478646038544) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 1144026463994544204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144050111280234678) (lf 1062924286098538504) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14429642887) (lf 1144021519413788718) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 1466539) (lf 1144000075715477532) (lf 1466539) (lf 1466539)) (node (lf 15101296856) (lf 1130504671472320532) (lf 15101296856) (lf 15101296856)) (node (lf 3293449) (lf 1098955282677628940) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1144024269602144328) (lf 1062958370958999622) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9371765740242601426990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1130538758749208632) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 828743700665794580) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1062930883168305172) (lf 1204363)) (node (lf 15637733541) (lf 1008923970718318659) (lf 127557845188688) (lf 15637733541)) (node (lf 14430036103) (lf 9371909855430677545006) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 1130538759688732742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 702640711203520528) (lf 7305793448880598712356) (lf 11476787339)) (node (lf 35737416622125) (lf 7084369458605781860368) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 7527172407557188288576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990184) (lf 7305649318299359805448) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361882121) (lf 89620667662364) (lf 101160438923312) (lf 44531361882121)) (node (lf 101717107957911) (lf 783712105391308828) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163414) (lf 1130480481410842632) (lf 15034163414) (lf 15034163414)) (node (lf 14020088513050675216444) (lf 639588116121894924) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127663780156267462668) (lf 1008906378532118582) (lf 140749837041720) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 1130494776941264932) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 747675608838094862) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 747680004737122326) (lf 9463472261)) (node (lf 7181033515) (lf 1144046255204073539) (lf 1108016358136594512) (lf 7181033515)) (node (lf 12101532530700077006856) (lf 9371810779537410097204) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132507057823949) (lf 17181638683) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321394720901) (lf 900799095143686160) (lf 140748494864420) (lf 86321394720901)) (node (lf 3691405331) (lf 9371810759746200797200) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 105561438453824) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 140746615554056) (lf 8389566565) (lf 8389566565))) (node (node (lf 82814444134824463330082835) (lf 94563637682220) (lf 1098987168514752560) (lf 82814444134824463330082835)) (node (lf 4362543159) (lf 8264961085922410414108) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 6789149493632830849036) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 532509) (lf 963875879145463872) (lf 8781541999571487998020) (lf 532509)) (node (lf 17114325167) (lf 7527172396562072010796) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 1130512369261789222) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 972886380693209102) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 972885281718435862) (lf 1543626759)) (node (lf 130304812884133) (lf 6641602564839673528336) (lf 9076861061328427384936) (lf 130304812884133)) (node (lf 1044953874296242312) (lf 1008905280899776564) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192090799) (lf 140754334629998) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 89619862355984) (lf 7231952430489609371686) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1080943082922999824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1080973869248577608) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800663) (lf 9076680864566774104072) (lf 8523800663) (lf 8523800663))) (node (node (lf 85771907383428) (lf 864786790463569966) (lf 1071984262045827120) (lf 85771907383428)) (node (lf 516147) (lf 900805695703154716) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130494775464869902) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 8781478918390379118604) (lf 3293443) (lf 3293443))) (node (node (lf 10773132750418740527108) (lf 918844288233209928) (lf 140751985475652) (lf 10773132750418740527108)) (node (lf 614467) (lf 9372026947921477763116) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 138004682096688) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 738671705970737172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3375485) (lf 8707908120375079010326) (lf 1122313)) (node (lf 61026049810471) (lf 783705505637187600) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913489) (lf 7305577260705321746440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171591) (lf 878307490923020316) (lf 118758396526630) (lf 1171591)) (node (lf 9002857885867424759972) (lf 7084324429206577840156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1008918475039309900) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913385) (lf 140746615816200) (lf 7986913385) (lf 7986913385))) (node (node (lf 188437) (lf 918841538447507508) (lf 8707746009480191049784) (lf 188437)) (node (lf 1548349) (lf 9371909845535072895004) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1130533258775068692) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1062968268711362572) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 1008918477656555596) (lf 140750776565830) (lf 56628540203047)) (node (lf 1026932878649893058) (lf 7896071250339426730030) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161865) (lf 138001863278660) (lf 7584161865) (lf 7584161865)) (node (lf 3424585) (lf 1153022669609173012) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 8707745989688981749780) (lf 90119)) (node (lf 12282355879) (lf 112161125793868) (lf 140751985492038) (lf 12282355879)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 1130534361507938372) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731907719) (lf 3506557) (lf 1153052356557783062) (lf 9731907719)) (node (lf 91277957943850287122169870) (lf 9371729694952907980816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 1080963973643927606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722499121) (lf 9002677715489687502856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1140973581) (lf 89620667334684) (lf 1107976775717748774) (lf 1140973581)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1080987063388209236) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716105818168) (lf 8707908112678497615880) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 3825393673) (lf 1008905279020490804) (lf 972886383511781432) (lf 3825393673)) (node (lf 4094074925) (lf 9372026939125384740892) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1130494776001740822) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 9003074034455920082956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 8707908119275567382548) (lf 7158066364012550996100)) (node (lf 15637880997) (lf 1080987066810892384) (lf 17181638736) (lf 15637880997)) (node (lf 40136939708425) (lf 7084369478396991160372) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722662989) (lf 138004682096720) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143965709) (lf 783715955024183312) (lf 891802891542118436) (lf 42333143965709)) (node (lf 62125695688721) (lf 8264961079325340647440) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040648847) (lf 900825486912454720) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 7305658325498614562824) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957257) (lf 1144021518205829148) (lf 1107986671322202160) (lf 5435957257)) (node (lf 135801968320663) (lf 7527082315773431414812) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 69826975227967) (lf 7305577262904345001996) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120956816359564) (lf 900825489529700416) (lf 9076843020541638803512) (lf 120956816359564)) (node (lf 4228309039) (lf 7527091331768779194412) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 137999715794980) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1107963581577953294) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 882787994900496406) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 6715317483540607893520) (lf 1099005866923688040) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 918833285667848244) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994218402152620) (lf 1130538761970434152) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112711552868493) (lf 89619862028304) (lf 9076861023945032040484) (lf 112711552868493)) (node (lf 12282388627) (lf 8855337954478412857360) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 9371909865326282195008) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443654372) (lf 8560117987306438590472) (lf 16443654372) (lf 16443654372))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 129749620490288) (lf 14161207443)) (node (lf 466997) (lf 7527136358968959959068) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 1130504670935449612) (lf 1810525) (lf 1810525)) (node (lf 141304291786976) (lf 76971183046668) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 794641) (lf 1080969471201927232) (lf 1044942872669454404) (lf 794641)) (node (lf 11806208975238779568176) (lf 918828887621337132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 1062927584633421838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 1153029266813255702) (lf 4765048839)) (node (lf 1062944631225090188) (lf 774698306382430224) (lf 9076897092324469669996) (lf 1062944631225090188)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 16175194287) (lf 630578717843881992) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 1144021517400522768) (lf 882796791798988838) (lf 9731956875)) (node (lf 99517816152213) (lf 963849493416689680) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509764628) (lf 9371954905720602493000) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 65427854778423) (lf 8707754990291166740488) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1108015258624950320) (lf 1237015)) (node (lf 1564861) (lf 8855355975473992138780) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 138003205963790) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 891789697402585100) (lf 3482023) (lf 3482023))) (node (node (lf 12148121765) (lf 1008916280780783688) (lf 9076861041537218084932) (lf 12148121765)) (node (lf 1728707) (lf 8264952088618760306734) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1130512370469748792) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 828743699055116308) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 8560181044298291658772) (lf 1204357)) (node (lf 15503646887) (lf 117653516222531) (lf 1153049061244076102) (lf 15503646887)) (node (lf 12027736542807803314182) (lf 8265060175009817395246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 138001997496390) (lf 1925227) (lf 1925227))) (node (node (lf 13490069641) (lf 3408255) (lf 747687703466000420) (lf 13490069641)) (node (lf 131403384938639) (lf 7527082309176361648144) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 8855401025763917086774) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510795824) (lf 7305586267904576503816) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175854089) (lf 963856087936163868) (lf 1108004266729979942) (lf 26939175854089)) (node (lf 65424633258023) (lf 6715398554930970476572) (lf 65424633258023) (lf 65424633258023)) (node (lf 972895731106496662) (lf 8855446079352376918102) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 1153049057083326472) (lf 1040507) (lf 1040507))) (node (node (lf 466953) (lf 98966986260532) (lf 1153030368606601272) (lf 466953)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 6789077437138304417806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 127555698213028) (lf 123153624596547) (lf 1108013059601662032) (lf 127555698213028)) (node (lf 57729796874309) (lf 7379562419573154644020) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 138004280311912) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 810727102260609040) (lf 1153030367264423972) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 7379562399781945344016) (lf 62126769446929) (lf 62126769446929)) (node (lf 15973531790) (lf 8265060184905422045248) (lf 15973531790) (lf 15973531790)) (node (lf 16577880243) (lf 882780298319101960) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 864785697394393132) (lf 118760409694256) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 810733703155580956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 1130512367248523272) (lf 778315) (lf 778315)) (node (lf 14093884496544365527102) (lf 9002677717688710758412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819030159) (lf 918839882200670272) (lf 9003083065844430651448) (lf 12819030159)) (node (lf 12953575599) (lf 7527136367765052981292) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1130534359360454692) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 9076626824669780443150) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1107967979624464406) (lf 13221798021)) (node (lf 59926672416781) (lf 702640712344371216) (lf 1108015265201700972) (lf 59926672416781)) (node (lf 128106595131529) (lf 9371864822732938641460) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994217999302828) (lf 1130537662727225452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 963849490866397200) (lf 828753594659766310) (lf 112711552966797)) (node (lf 1482805) (lf 7896125277042280857616) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 1080969472007602240) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 134706416615604) (lf 7305793433487435923464) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5704491029) (lf 94566322036780) (lf 17180524592) (lf 5704491029)) (node (lf 12953526455) (lf 8855301932278463594524) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1130531059214909452) (lf 6510321693) (lf 6510321693)) (node (lf 1157564758318907584) (lf 1098955282677366796) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 319523) (lf 107215269625920) (lf 1107993268392165444) (lf 319523)) (node (lf 1153027620231151800) (lf 9371864818334892130348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 138001057775664) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 1044953870336065550) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 118757322784790) (lf 13355786375)) (node (lf 1433647) (lf 774698309066784784) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 8855301946572114755638) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 972854494452875272) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 783712101566103580) (lf 9002893904764476096550) (lf 11745239183)) (node (lf 101716973625493) (lf 9371954874934276915216) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 1008918473160163404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310192311) (lf 1153030365385375752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642899) (lf 95668451377198) (lf 140753461166128) (lf 14429642899)) (node (lf 1564851) (lf 1008892084881096732) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 140754333843470) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 1044912086343876620) (lf 3178761) (lf 3178761))) (node (node (lf 15369412773) (lf 109964250021960) (lf 1153056757691367492) (lf 15369412773)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 1130533261190987832) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1062930883168043028) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1153030366190682132) (lf 1204359)) (node (lf 8486322024707295297670) (lf 10939760724) (lf 1153052359779008582) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 1080959575597416494) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3539327) (lf 7231952429390097743908) (lf 9597722763)) (node (lf 1071961176664260750) (lf 8855247882485865283600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464516) (lf 9371954895824997842998) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419363565) (lf 8707538817509052563464) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44533509398543) (lf 1080953531236483100) (lf 1153051258119880742) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 7895990175650529263644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 9372026976508780085344) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 9076897037348888281096) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 900827140072210486) (lf 1071957873766563896) (lf 221195)) (node (lf 12953559197) (lf 783720901484331052) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1130537656955863062) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 738668409583337486) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 1153056754470141972) (lf 2483200005)) (node (lf 127555698196616) (lf 131952335093872) (lf 1108015258624950352) (lf 127555698196616)) (node (lf 12101532530700077023300) (lf 8265006135112823734324) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507057873101) (lf 138004682965102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787531) (lf 864780748316999696) (lf 1071946878650286116) (lf 112709673787531)) (node (lf 11216124835161333661712) (lf 8265006115321614434320) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 44535388905489) (lf 963875879145603136) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679253) (lf 1062924286098276360) (lf 7852679253) (lf 7852679253))) (node (node (lf 9731948680) (lf 918828892922937388) (lf 108857020432432) (lf 9731948680)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1130531058946473992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310388927) (lf 738667310071709708) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1556622) (lf 105558753960000) (lf 972886384317087812) (lf 1556622)) (node (lf 1564855) (lf 8855301941074556616748) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 137999849750566) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 9002893891570336563214) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1153022669743390742) (lf 1543577607)) (node (lf 95119232770189) (lf 702640715028725776) (lf 140753998905462) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 8265105214304626065460) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110621361578709332567834670) (lf 140754334613612) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7527046286980976582794) (lf 1080953530431176720) (lf 1044926379994775590) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 9371864802941729341456) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 8855355999663247949896) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 8707745983091911983112) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 135254426697776) (lf 99516339626131)) (node (lf 499763) (lf 900805693018800156) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1130537656284774412) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 828739302619283468) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 1144021520621748288) (lf 1071975471724216388) (lf 1400995)) (node (lf 140750441906360) (lf 8855446056262632734764) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 16846094384) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 972859992816402452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 1098960780235767830) (lf 11208417415)) (node (lf 61026184060967) (lf 7084333429808762830864) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 7896107283534492270646) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 639585919246123016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171595) (lf 819740898585133084) (lf 8560181054193896308774) (lf 1171595)) (node (lf 134702859460757) (lf 6420241642551826022428) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 8265105227498765598796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1112522164304265398) (lf 1071931485487497224) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 864790095440904244) (lf 882806687403638840) (lf 14429905047)) (node (lf 2056371) (lf 8265105201110486532124) (lf 2056371) (lf 2056371)) (node (lf 140752589652184) (lf 1130511268542185492) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326217) (lf 1107962482066587660) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 112155823800387) (lf 1071965570347958342) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 140754334187576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 972878684514353172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1098959680724140052) (lf 1335435)) (node (lf 12416508041) (lf 1008923977362178134) (lf 129756868477008) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 8855446057362144362542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 140754334302278) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 878287698908119056) (lf 882795692287361060) (lf 13624270987)) (node (lf 26941189365777) (lf 7379517363785671557136) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097415308) (lf 900825484228100160) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 738665111048454152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288473613) (lf 85770229014556) (lf 118759604289584) (lf 3288473613)) (node (lf 101717107859607) (lf 9371729701549977747484) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376776) (lf 1130485978969063432) (lf 14564376776) (lf 14564376776)) (node (lf 14020088513050138345532) (lf 639588118269378572) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 103914386137229) (lf 1008913531129298998) (lf 1044953873154637880) (lf 103914386137229)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 137999715532836) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 9076545759876487626766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 7305658333195195957270) (lf 10000343173)) (node (lf 11745468587) (lf 139646433460291) (lf 140753461166160) (lf 11745468587)) (node (lf 119310502125765) (lf 900818887158333492) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 17181925592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 1044953871812460580) (lf 95117487743109)) (node (lf 7717969971) (lf 7527172381168909221904) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 1144019866924777536) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 7231952413996934955016) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 963864889196724268) (lf 1107994367903711280) (lf 10134659219)) (node (lf 4362543159) (lf 8855256896282189807644) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 141304358904033) (lf 747674509326467084) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 794653) (lf 1008911880586788928) (lf 9002902928456405270596) (lf 794653)) (node (lf 2089151) (lf 8265042159511796252716) (lf 2089151) (lf 2089151)) (node (lf 16443613413) (lf 137999850012710) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 8707754993589701623822) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 8560172038198548529174) (lf 2617368583)) (node (lf 130303739076749) (lf 6715389541134645952528) (lf 9076897090125446414440) (lf 130303739076749)) (node (lf 1663051) (lf 1080962874937835572) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1130538762775740532) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 79173159247888) (lf 828753596270444582) (lf 9961448974183116652550)) (node (lf 93091568025198314593222676) (lf 79173159387152) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879364) (lf 109959484964936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523800631) (lf 1153029265873731592) (lf 8523800631) (lf 8523800631))) (node (node (lf 98966516703378) (lf 878307492130979886) (lf 1099005860212703280) (lf 98966516703378)) (node (lf 516139) (lf 9371846795140289593372) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 1130504671069667342) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927599370608674) (lf 109956800512067) (lf 8707908145663846449220) (lf 10773348927599370608674)) (node (lf 680003) (lf 1144008871808827436) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 138005084799024) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 738671708118220820) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899020807) (lf 3391869) (lf 9076843001849941131286) (lf 4899020807)) (node (lf 34637770711055) (lf 7895990169053459496976) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913457) (lf 666607517010395144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222791) (lf 900805692213452828) (lf 1044926379995037734) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 7379472334386467536924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 9371954907919625748556) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 1044953869933412360) (lf 7986913337) (lf 7986913337))) (node (node (lf 1543675913) (lf 98966985932852) (lf 8781532985775163473976) (lf 1543675913)) (node (lf 4362575925) (lf 8855446047466539712540) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 1130534358286712852) (lf 827459) (lf 827459)) (node (lf 3162383) (lf 1098997065730392076) (lf 3162383) (lf 3162383))) (node (node (lf 10846928735012479320070) (lf 1008918473160097859) (lf 1044953874094161990) (lf 10846928735012479320070)) (node (lf 918844288368394372) (lf 8265006131814288850990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960349040712) (lf 118760409694235) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457353) (lf 7305793440084505690132) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 9002893894868871446548) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 112158508154947) (lf 8707908146763358076998) (lf 11745419399)) (node (lf 56630687899719) (lf 8855337970971087274030) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 1130537660042870852) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004103) (lf 3539325) (lf 1153055655092715542) (lf 13490004103)) (node (lf 96218744414351) (lf 6715425569931664982032) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 100063880314934) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454063665) (lf 1153002877594271752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 85767544659996) (lf 140748629082150) (lf 26939175854093)) (node (lf 31339772698647) (lf 8855211860285916020764) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 123153624596564) (lf 135804116164759) (lf 135804116164759)) (node (lf 206716105719864) (lf 8781695088973470040072) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 172041) (lf 1008913530995081268) (lf 8560181064089500958776) (lf 172041)) (node (lf 4094074909) (lf 1144000075715805212) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 137998776008726) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 9076861010750892507148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3490135) (lf 9003056024455457079316) (lf 1089541)) (node (lf 15637717129) (lf 1080987063388209219) (lf 1062977062656868432) (lf 15637717129)) (node (lf 57729796874311) (lf 7379517383576880857140) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 138005084799056) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217707533) (lf 783705504496336912) (lf 972886382169604132) (lf 42334217707533)) (node (lf 35737416605713) (lf 8855256889685120040976) (lf 35737416605713) (lf 35737416605713)) (node (lf 15973564614) (lf 9371846814931498893376) (lf 15973564614) (lf 15973564614)) (node (lf 16443662547) (lf 747672310303211528) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 783720904101576748) (lf 140749836845104) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 810733700471226396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 882780298318929928) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 666609716033650700) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120958896808084) (lf 900825483422752832) (lf 1153049060304551992) (lf 120958896808084)) (node (lf 8523341879) (lf 8855256905078282829868) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 138003206144036) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 140747018207246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 82468741185558) (lf 13221601413)) (node (lf 1417261) (lf 7084252365015470014480) (lf 1108013066178445416) (lf 1417261)) (node (lf 128106595147913) (lf 8265060178308352278580) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855504637150434525356) (lf 140754334580840) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 79170474893328) (lf 1153051257985663012) (lf 95118293049477)) (node (lf 16308953267) (lf 900799098633388048) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 8855446067257749012544) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 134706416615604) (lf 8707691939896383438856) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 945853788350218387) (lf 1080958479508570156) (lf 130849266335792) (lf 945853788350218387)) (node (lf 532537) (lf 864776895999770652) (lf 532537) (lf 532537)) (node (lf 6510321749) (lf 1130511268005314572) (lf 6510321749) (lf 6510321749)) (node (lf 141304291786944) (lf 118756651433996) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 794689) (lf 1080971125838446656) (lf 1062957271447371844) (lf 794689)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1130537658029604902) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 1071934784022380558) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 891795194960723990) (lf 9597689991)) (node (lf 1062952877763674252) (lf 7895981161854204739600) (lf 1153055660864077932) (lf 1062952877763674252)) (node (lf 13758980235) (lf 864791189650931766) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 7231754255613330292744) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956875) (lf 774708756574732316) (lf 972885282792177702) (lf 9731956875)) (node (lf 134702322573461) (lf 9371909838938003128336) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1080973870054113352) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 8781541966586139164680) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5838921751) (lf 1008901980485607470) (lf 140753326932016) (lf 5838921751)) (node (lf 1548467) (lf 918820094212669468) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1130531059349127182) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 8560181039900245147660) (lf 3514795) (lf 3514795))) (node (node (lf 11611185285) (lf 1080973869248479299) (lf 1153051260133146692) (lf 11611185285)) (node (lf 1613893) (lf 8855247898978539700270) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 138001057972280) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 882786895388868628) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 8781541973183208931348) (lf 1335429)) (node (lf 15503515783) (lf 123151745450051) (lf 9003074066341757288518) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 8855355985369596788782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 118760543928347) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 3441023) (lf 90165322580004) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 810727103401459728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 9371909859828724056118) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488242360368) (lf 675614716265152520) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361898505) (lf 1008895937198424092) (lf 140751985229862) (lf 44531361898505)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270019068054) (lf 1008923972597448790) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007723) (lf 9003074032256896827400) (lf 1007723) (lf 1007723))) (node (node (lf 1261038683465875464) (lf 98964368547892) (lf 118759604486200) (lf 1261038683465875464)) (node (lf 8389107741) (lf 7895990184446622285868) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1130531059885998102) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9076473702282449567758) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 9076861015148939018260) (lf 4630585349)) (node (lf 127554490237064) (lf 123158389555296) (lf 140753058463824) (lf 127554490237064)) (node (lf 44535120437257) (lf 7527136372163099492404) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016824881924623630630988) (lf 129756868476955) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000834017453136398098436) (lf 878300893047848976) (lf 118758262308900) (lf 81000834017453136398098436)) (node (lf 11215908654132681342992) (lf 7527136352371890192400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130855441318030) (lf 8855355995265201438784) (lf 130855441318030) (lf 130855441318030)) (node (lf 16309182643) (lf 74772159791112) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 864785690951942188) (lf 1062957271447273520) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 9371756723147742019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 137997836746760) (lf 778267) (lf 778267)) (node (lf 115457101795695841518534718) (lf 7231799293808627335180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12751913102) (lf 918841539252813888) (lf 1153055657374416952) (lf 12751913102)) (node (lf 1581247) (lf 864785692092792876) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1130537657895387172) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 972885281181564942) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 140747555078166) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 7895909104260166680592) (lf 140753327816812) (lf 59926403915789)) (node (lf 128107668906121) (lf 1008905279020630068) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 1108015258624950299) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 1008895936393117712) (lf 882796790993518630) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 8265060158517142978576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 9372026958916594040896) (lf 1728595) (lf 1728595)) (node (lf 16443539636) (lf 882780299124572168) (lf 16443539636) (lf 16443539636))) (node (node (lf 3556941829) (lf 107213927448620) (lf 127557845188656) (lf 3556941829)) (node (lf 12953526453) (lf 864776898684125212) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 1062926486128656396) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 140746883989516) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 417827) (lf 1144019866924613667) (lf 140750642348100) (lf 417827)) (node (lf 1153027620231151800) (lf 1008900880974118956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 138001863180336) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 140751985033230) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 1044917583902015510) (lf 10134610055)) (node (lf 26941189349415) (lf 9371720687753653223440) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 864791192335286326) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 8559919828922833928200) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187983) (lf 878297595318222876) (lf 1153029267886997542) (lf 1187983)) (node (lf 134702591025317) (lf 1080943083728535568) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 1080976068271833164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1144050111280365782) (lf 118756383260680) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782145171) (lf 95665833664558) (lf 140753863868464) (lf 118209782145171)) (node (lf 1564843) (lf 1080949679992766492) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 1130493676355878932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 1062926485121794060) (lf 3211529) (lf 3211529))) (node (node (lf 15369281669) (lf 1144024267454660680) (lf 118760544010310) (lf 15369281669)) (node (lf 46734412128261) (lf 8264961095818015064110) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781959) (lf 1130534360702631992) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 1098959680723877908) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 118757188567060) (lf 1335431)) (node (lf 12416508069) (lf 8322187331) (lf 1153055658313941062) (lf 12416508069)) (node (lf 13490512007) (lf 95665833803822) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 702640709056036880) (lf 828752496758816804) (lf 11476770955)) (node (lf 1071961176664227982) (lf 810727106085814288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 1080963974449463350) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363561) (lf 1153003977105915912) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957193) (lf 1080949679992627228) (lf 1153055656166457382) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 8264925057125391384604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687688) (lf 1144037459111149664) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347548) (lf 1153055654153191432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 100061195821110) (lf 1098979471933440056) (lf 1286173)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130538756467507222) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 6789149494732342476814) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 738672807629848598) (lf 4630683653)) (node (lf 1400875) (lf 131949717749827) (lf 140753326932048) (lf 1400875)) (node (lf 12101424440460528091144) (lf 8855301945472603127860) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057873069) (lf 138005085618292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049483) (lf 864770297789153296) (lf 1098968476817162276) (lf 95118293049483)) (node (lf 1466419) (lf 8855301925681393827856) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1008911876090396736) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329415253) (lf 1098953083654111240) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731932296) (lf 918841537910636588) (lf 118760543928368) (lf 9731932296)) (node (lf 3825655861) (lf 819740899725983772) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 1153061709118619838) (lf 972867688861040652) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12751913102) (lf 107215269298240) (lf 8560181070686570725444) (lf 12751913102)) (node (lf 17114325175) (lf 864785694777147436) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1130504672680280102) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 1153029266276384782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 7305793441184017317910) (lf 2617319431)) (node (lf 130303739125925) (lf 9371648630159615164432) (lf 8781713156148537688168) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 8855401024664405458996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503521126143666995246) (lf 1130537662861443182) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980775231620) (lf 1080943082922860560) (lf 1098969576328527910) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 963849490866536464) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 9371864833728054919240) (lf 16309182611) (lf 16309182611)) (node (lf 7986896951) (lf 8781532959386884407304) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516339626117) (lf 878301994572759086) (lf 17181638704) (lf 99516339626117)) (node (lf 499755) (lf 7896107269240841109532) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 1130538755796418572) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 8560117989505461846028) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 918844286085726280) (lf 1098997069488488516) (lf 1466531)) (node (lf 565315) (lf 1008900882853265452) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 138004279394352) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8707538824106122330132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 140747555340310) (lf 13355901063)) (node (lf 61026184060943) (lf 7379481334988652527632) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 8265042165009354391606) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 1152999579059339272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 8707755006783841157158) (lf 11745222795)) (node (lf 134702322458773) (lf 6641602571436743295004) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 9371909871923351961676) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050110474928310) (lf 1098953083654373384) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145159) (lf 864790088998453300) (lf 972885284000137272) (lf 118209782145159)) (node (lf 2056363) (lf 8855401011470265925660) (lf 2056363) (lf 2056363)) (node (lf 17181712604) (lf 1130512368053829652) (lf 17181712604) (lf 17181712604)) (node (lf 3457291) (lf 140746884251660) (lf 3457291) (lf 3457291))) (node (node (lf 1368103) (lf 112163272949836) (lf 1098987168514834502) (lf 1368103)) (node (lf 125907840344261) (lf 7527136368864564609070) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 891820483057057819) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 8707691946493453205524) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 140747421122580) (lf 1597579)) (node (lf 15637880999) (lf 1080981565829988419) (lf 130856380121168) (lf 15637880999)) (node (lf 1646665) (lf 1008901982364893230) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 16846094416) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 909820592747806859) (lf 774708755769425936) (lf 972885282657959972) (lf 909820592747806859)) (node (lf 62125695688749) (lf 7527091316375616405520) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681671) (lf 7896107289032050409536) (lf 16040681671) (lf 16040681671)) (node (lf 140753663541480) (lf 8560027915313891016712) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5435957261) (lf 107212853706780) (lf 1044936275599491120) (lf 5435957261)) (node (lf 135802102669479) (lf 6715425576528734748700) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 1130493675550572552) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852565098911132447113276) (lf 6124985642184786214924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 1080963977066709046) (lf 1062968271664152632) (lf 121506572181645)) (node (lf 4362592311) (lf 8855247897879028072492) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1130504672546062372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 78070694674446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 8560036930209727168534) (lf 11074084997)) (node (lf 11611234443) (lf 6346382602065745772560) (lf 140753863868496) (lf 11611234443)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057627309) (lf 1130533264412213352) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112709673787525) (lf 918823943845543952) (lf 1062968270321975332) (lf 112709673787525)) (node (lf 12282405043) (lf 900799095949033488) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 8265105220901695832128) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566517) (lf 7305739390291907379208) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 963864884029186092) (lf 140750776483888) (lf 12013707411)) (node (lf 466999) (lf 819740902410338332) (lf 466999) (lf 466999)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 141304358904001) (lf 8560036924712169029644) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 4362313745) (lf 1008911876090257472) (lf 9076689904751377694788) (lf 4362313745)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 138003206160422) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 1153030365788028942) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 8707745990788493377558) (lf 4764852231)) (node (lf 130304812884109) (lf 7084324422609508073488) (lf 1153055660595642472) (lf 130304812884109)) (node (lf 7181279307) (lf 9372026952319524274228) (lf 7181279307) (lf 7181279307)) (node (lf 132507192058031) (lf 140754334679156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215980696489771014) (lf 107212048400400) (lf 972878685722312742) (lf 1215980696489771014)) (node (lf 101716973740197) (lf 1143993478645710864) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 8265105225299742343240) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986798647) (lf 891787498379329544) (lf 7986798647) (lf 7986798647))) (node (node (lf 98966046916740) (lf 918841538044854318) (lf 1108013059601662000) (lf 98966046916740)) (node (lf 516123) (lf 918820091528314908) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 1130511268139532302) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 882782498147827724) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 109964249694280) (lf 9076843027138708570180) (lf 10773348923200854310916)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 138005219033136) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 9002749779680795328532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1140924421) (lf 3416479) (lf 1153049058022850582) (lf 1140924421)) (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 918834387863830582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856716849) (lf 972858892499451912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433743) (lf 900827138327379996) (lf 1062940778772955174) (lf 1433743)) (node (lf 9002839869819446395028) (lf 7527046286976412385308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9372026965513663807564) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 1062968268442927112) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825393685) (lf 98961684193332) (lf 9002893914660080746552) (lf 3825393685)) (node (lf 4362575917) (lf 1008892086760243228) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 1130537656821645332) (lf 876647) (lf 876647)) (node (lf 3244303) (lf 1108004264985149452) (lf 3244303) (lf 3244303))) (node (node (lf 10847144912193109418018) (lf 1008918479804039244) (lf 1062968272603676742) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 8855301942174068244526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145191) (lf 138003206406212) (lf 16175145191) (lf 16175145191)) (node (lf 3375437) (lf 882786896194338836) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p37019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c03283bf056a4d1c86bc8770f713ae69b591529d6f19b49b6811f1e9919b6094811d1ee5131e2f585ed0b961234243849124e211bc1f386950c9e04dc336866b0e8e1d142b485732702150c2678eb90df6131c2498eb702523bda263c6fb0bee131c75b8ef70d0e435a263c6fb0bee131c86b85fb0d0e440c7b991f700ae00a4882d3472712020a86bcaf10dba08cc1a68aa6898f1bec9b6913b21ae10cc03284c7268e21dc4054eb9a20a4db475c913d21b210cc09283d900ca131c2069385a6ae202a882c137270e4e142fd86871df244147ba91f900ae00a49c7c3d9271b1034041938b8fde4e2643b876ca70f04a42498ef8a70b2bc45408a5315de2b6c38683a90e52156435e84dd111322244458812a7034e049c1937d0d0e04a45788ac515de145456d8ae30d7a1b6c72e53839bba1bec6ef53819c4e4dfe37d8e28a6fb10cc2138d2ca6f708f41475371891a121c24885bf0d2a4a1c9b853738e221ccc96083790a861abc2cf537187be4c4c388873326e2150c00780210b3a4b041c9874f0ae6136428a8400a6271d1c338839326254dc61ef859f0e26150c26b9373047e4dc40208401004a11049bac06709514dc69b9823f07be167c389854309a6135c39985f726e24dd41fc934b00494de626e93779102205e4378816a6eb0da41e583df080200240d9834d02f14dc61ef859f0e26150c26984d70e9e15cc28e83df26e14dce1ef859f0e26150c26984d704c20e4c3a785730a3a4dc61fc843d09524dbe07d80f500494db68a486fb22954dae1ef844b26d30104200534ba69608ba943c48d090e16fc1ef869503a2096c12b859f0e264a1c3999368a50f1c4c338928726d30de43578542a6cf1cc42f487470ce20e4c11e826103a21aae2cf87130d56150a9a3c3d9039a1e743f782030dc2103a245c5bd0d2a190c245848d090e4d1a9b2c4490c154d1635486c48d4f0cfc1a38c62891716f434a864309161a9c399934483c7072c96e81e2a6c70e841e25361910221b638287638ec621b29afc3830e314d762a58716a6b70f5c1f8440987b210229acc79326af21dc3f75355838a4d4e0dc8b16a6a3072c0ef47198e161c629a7c11d02523db29a6c069011d124e08b812502463d12245c5bd0d2a190c2458493268d1c5e3858716a69701c49a553498e160e2438c46a78d4e1a542de93490c854d2e03c84a8a6931a543a2856f261216f424593478d8a4cf6389933c8d4f1a542de86430d4e1d142ad933e8d4f1ccc38886950b7a191432193470916124c12c825f0ae6150c1bc874f0d4e0f2c17186c6a68f1ccc2de86950c864d16983855b0e9e49d4367534387ae169c21683f0a5df4bbc3cb53418b7a1b1299fc5730e894cf63538542a67704f40ad5339877a1ce206ac0d50016036299bc70d0db61c9a242c38d0c5a1c7223fc47f0a4e1212940c5550c4e4a021eac7110e820ec439c41638372070c5a5415d82ba00340b143d387aa0d941e9475780960ff23aac0070eae1d5299ac01b013205e42838542a66749ec41a533182f202540d7478590de1e12997d11d0dfe4552996c3bb0e754cae2dc83faa65316a40ef532789fa1072992c6a506421bd2991c2c706f1443637f910ca6430afc194531f8096057a98ed18f24361bfc911531b87360de298cc13d02f11cee388873aa62f0f7c0e8804d00494c562df848d08054c4e11e826090af21dc42b53118b8e01341ff47eb90661faa987c8790f294c3635286f4a61704f43cdc04905ee057a3afc75f0f354c262ad930788c6125a982c1e700494c0e38882150bda17c439d530183a6085297fc55d0f1d4bf607f8294a5f7165436352f981fe08f414a52f781fe06d297ac7110cde1ce2979c1d30be60852978c39507a14bbe433877a90ab219c42a52ed8d4a1b12975c55b092d4ba643c87e6903f222c40f47ab90fe1eaa973c81f111621ea413c83d104d4b963b18822a5c7209c41e87cea5c3157c96fc39503514b763f588330f314b6e1c992bea4e3157c93852d98fce21e442452d78d7e0e2438d52d58c261912431c8630d194b4e3e2886f11014b4611e8290a59f178c30552cd8b061bc2965c76711094b262f486f08d1f1a3c431c889111621723b2c76510c54aa61c592a8a58f49ec43d52c587260f2a95dc38725750a66198837305314b0e06481a8a58307540eb8378a57f08f413352a3a5462b141538bbea57b119c2a152918e164a423b5c76b0f920c5295dc70b0ab21afc38d5293873e4a4a3c5c87f0f154ae694f83c4a56f07941cb8260a56b0e0c1bf8bc0a56705140d947c390fe1f0a958c3e307ca150a957c4d109c14ab626884eea4ff49fc34852ab8c52094a954c5590c521c72953c38307022d6a952c23d072e0de2951c2a9055a2982950c70b06861afc1e28719253f49f43ed529d899e150a94dc1bb0386292294cc1a9034a4a5e1cc815ea52b0e841cf8beaa5270ae418a52918ab21c6a947c5c308014a363c9928b90ee1e723f0c895078a1da63b487e0907f1d4c41f8580a5131cb444887b790ca1eda943c3bb075a1d1a942c28510ba1ece44587b2a50704f4012423183d608c2940c68d0e3a49fe42f927d90fe21f293dc88b111149e61e5927786ce0ca293ac34f07220f2a939c39704c549c6066878f873606a23b3c7670f1d49be7b78f450cf23dc2936c469094d) (ReplayFast.packedGroup 6 0x69a9a5c44b0af211041ef808701164c4c0b1839b26964e3401092c10a7e142c0bc81b2a71b0e6c0d480b7034e00949c0c13d03654d2e1de81c50386332c63586dd24a94c4e1c9911f875e0f4260cc44b015e15e4226808b18324c4c1ef808b07260f4c111911ea6270f7c0b1839b1f46447e98a8262983314ec1ef836f047a1cdc0ed911f262a100c2c186a10ce1076e1b4836f07a102be22583df010e022c04680af03b60e4c989836f1e9208f493a83cb04460d349a59271269e4d9c9b68c1926e315742b95251862a320e44787cd90de1f3260cc1b3027a05b4928873f038a30649b886e11922320c6498bef270230a260ccd0d1a06306462a8d0f27031b0c9b9c2a502a23fba928c1c526e6340c6458c551a22343c36186dd24a14dce9b886e10db632529b8d223025245529b6c5e90e621bc29b3c3df0b0e100a9a7c3df0b86100a9a5c39304d60f7c7a4837706de4a1c997c489091e4ace9598542a627076c1c980af25ef098c111913d875e0f2a7d1c5c707be3e06938840283b7112c7c081db0ae619843a44f81815e112c220844d07be021c045808d0a6e447c20185870b06170c2c585c71f024a1c1cb8fa322794a1e131826b047e03428aec3b925ed44f67ba8351076a044c0d9816b004a3d2404a82649f471cc47d1822d1f4b1bc437783250a193e8e1a886ef064214327c0c08b07be447c20185c70b16170c2c1853708961134043839b04c609ac1b98f49047a067c1808147227a0dcc7c081469f4307140e18cb7186a1b0c6644f8182d60d42089cf81022604a47d18fa10df63e9289ec22d042a0c947ba511fa4e2156c0b150f5875a19c286ac57302c707140b150d3822204147a24f83812a0342057c5bf07be022c05784029f033e040888fc09f034db48a14f7f8226047c0948f1a9eeb4c74094932f229d3d260ea823f00493ca602c938e9d6f49d40ac4eb38612080a749c059005a4e3a3b0c76d0ea71d4c3f7840c8ebb005c2cf46af8bbe10361ec840c87f70f7c1fd44c7824a3dd2246c3d900ca103a20bc2bf06f1076e2b9874e815f02bc24885bf09161a5420b81db0bc2182c9b2843f089a454c37e911d226e45047a38eb1043e176c02c811f00523e0c86941db882e131c2df914f26d6105c263848b22ba450c2488f49023e04dc0ed83970ef5076e20b84c71d660f7c2df848b24e245746eb914309223d2408f80af0dfa447c09b86af207e435402b85dd0d2a1d742468487048e4b042cf85eb03b6150a357c48d090e163c943854309ae1abc3bd83971d520c0220bc4c7091a121c248848b0c3a105c75b8e930b1e4a1c389859d0b1e4d3c09b927107ce150c26784d70d5e134c3b08261047e4d2c1ef802500960fe4180841d0ef648247c0922b1e12409c214819914911d869a7813706f60e5c3bd823506661c244358761102a21f438c8add14aa154c26e4ea98096056a749c4c71d6e105c2df83df207e3aa47948e929d530f7c2df903f082e3adc7bf85cb1d5140fe0e985ed0b3d3dfe34a848b0b7e49c42488487091a131c05784171d6e3dfc9a7824703b63ca62f58ea9a50e08ba749ce931dc601947544e9380ae016487a475d8e660f1c3a341db826e0f7c0ed8ee31d520f640e68efd220a3a4c274830f04061e943ae87f50821076e1ef8f2903b6486c0c0910520dd3ca6013802b00523ca43acc14102b5076e1ef81db21ea0f6421480830eda1d4c3f7840f09ce13a426c8145207d076e1ef81cd1f0647f4904875903b61d4c3ce8203061e41a4882c14509f613620edc3df0eda1e4c04181db083e42a402684009eff0f7c7bf85cb0bda17ac2a18d4d1c4237047098d35005204840328f83885244127bfc59f03a24c4c38885429d6f1a542f085bf0c160fe421f93650922123424383df250e4c4c38887330a8615cc3a7839304c24b0411f859f09ae3dfa20bc48d0b7e1a5489e848d0b7e1a549b8849107260f2c20b83771f05105e1c983cb00821234243849107be4b049b940af898e123424384910b7e1a5475b9367015e164c2e585e10bda17ac888920b082e4dc489e9380a70f05042a1513d8e6644f43a253818726010472283df07964dce2a181b3028a01a4012823f1f07088c130441787b2019491681291f063c2c0148429271902be24583df0b7e12442638eb70d2a121c246936724e211bc123928726261c443998543015e4dcc9608373047e167c26b84170c1610fc1fc8f7f895203ec012477b8eb22a5c35e8a8e8eb31afc3608adc882f48b47c1925d218604a401885b1082e01040258137060240a40cc82d71485105e91683df0802009420b920b095201c403391111efe3c2a057c543048e0e5c1c9874f0ae64d949168f8324ba430c09481cb006216c40ef87970eb21dec05781992052012c0a08160a6cf0f7c9b353718e9e44f69b585729eff072c214805703be1e5604187951d7321e43b74eb78d2a0f7c2df8491090e12349b384c722be17849b29154898f123424384910b7e0f7c123848b0d2a4d9c9b885cb0bda17ac2638eb71d724dac8aa4eb99d6e3ae42d28f7f26d6488a7bfc04107be3dfc20f84009eff1a1c9b585731efe1d3c09083bf0bfa0ad442587bd90ce1ef289dc5fd0402442e9458846902320cc4084eb9a6d6494275bc6fb1d6e3ae437d804107be4dac20085732442480c885841f0e9e)) (q (ReplayFast.packedGroup 6 0x8141ec86710b2a102c27386eea79742c49e2d3cf1e514eb602593cc8f7f01649e780830ee620cc3d28215060a195484687750fae216c9e990b90bb63ca232ac1cd0bbe080a10ac059279e020c3ba87d710b61fdc1ec8215206e4e7485c8655055d08563b988330f7e1dd43eb885b0ede21e43f388410eda21dc10a9097278a4f2a157c6af211908561ec93d92172176c9a386fd211a42dc2db908f0786179c0e9908f042a09b415982af0ce618ac30593ad07e242729ecc3d90bc64f4c280908d0cea1bd40e685df0d46160430793d7a16a4f5639890ba8cab179c0e983d9042a09b484790bb0caa175c85a87310cea139c205465587b2103c27386750e421cc485a860f0cf219529e9c5e703a60c9428082150cea09b4390908f21761cc485a860f0cf2175c32a53d181064f3e013802f213a0f7c2dc93cd889210029e5c21f21194f2634b90baa78f09cc10053c58eea4f0e3eb87f70d5d4e869d593a0a7830ef40d9528f80120064947530da61a42da9d5d3ab0f4d4efe178815ea77b20cc3d253a1839a080c9d08201060a42e413685e90e624db49ddc5950ce14ee627d8542a76f4d5c42353b580ea423403b90a50bbe01bc7ca8003000203729d9c27504014ec632293af8b2a1b129d6c449215d4eae3eb87f708194da61f0844126d14ea635285c30b3d4e9e29084130a354e962e1936aa7470f7c94753a1861e0c0a9cfc02d00523cd29cec5db09d2103a9cdc8330ee50cbe2f7806d08390cb6196836d065d4e6601d812b0ded0c0e0e68302a72f05e400680ef011d03760e68273040203743d0939590ce1dfa9c9c4ff08390c0e2e9806104050bfe181836705fd4e46209850aa5eb0eec97a538fa71e30e41c68b96a71f0e0c1be837f17414e3623184a88d9f04f40ac46c98d9e161c364464d803602e494c46498c9a161432453878e16155405384850c5a4d9e129933591061eb643287ac8f631afc3608cba8de7069409e929883431f8c3d840d984720a12057c0d9015e112c043808b011a4d9c37981a0a52f171c0fa4fa1864a0c8411641a182c60e649c8836b06ca0f7c0d981b5252e3e840d08095004a034c24492b29f43058c1ef81a50abe100c2e193352282047c7d08f4ca52f04f494b5335823a4cd2379c365072a06d43799381812a033a9b3c0d9015e112c045808d0de64d9c089c36503690366057844b0116023406c8112a6e705ac0a1830106a14d9e04a92f701a5036697b937101b21bca99ac1291ed54cc61da83b904294cbe1d98326a62b160c2c28670a5130ebc0da50d5850a1c34944484f8fae213a869c753108d077e0e58031049e077a089c44b02261bca7bfc6a526d93dd61d79275036621f609e815e8de71bcc08f81291e8d1bce8a0811d1ed50fde7bf90d31e3a04747cf4113815e112c2268087011602341fb837107be0ebc0b19391076a0ef4089809501a61bcc012411387be21f40d38f75022606c409e933500493dd61ef85c3269e02e4012815506a23dd4365487d87be123c201934f0b0e160c378811287ef02bc2258441089a0f7c043808b011a4d9c1fb46f7812a034a1fbc3df07ee0f440b193910dee14ec0d381b3036a04f404a80248def30641e8939107be1bda1fbc3df07ee4e442868c190def034c99780248a1b1c443a443f7a4ea0f2c1a686f70a1a43541fb80d3269e006c00e8095022619d4388887c87ef49d41ef83f7091e069c0af8021027e0de438887130e2a1d142cf865d0d354356067801b2661143628680cf183302540da450d8a1a057c0d385370a76142c960887d86f21ab4165450d80361354069848f034e04f428646f787be0ddc0ea8097004a034c06786f38912123c9c381a68ceb1bcc2c786f6890f45148a38675228502be2258441089a0f7c043808b015e30641c990d5075e49d41e58223069a21f4243931526e6098c7a48f812701121e0dc81c51652121c9b98263047a05745b68b1702a20a947f5448787be098413583771e9218542df8f81271a121c959538d8ce6190a43ec393075e0f449c7861d26e64c541308237047a4e3439f81b9038a2c5c59d8b2917022dfc15c83a50dba1afc1c493490e1a21f443d887f111622343e9872b0a5e0d8a9c7c3df0d36098c7a48f8127024e360dc81c516f94dce1ef93678b7e12442015315a4e20f7c0d493150806171c135534b8be2085286acc190896022c04690d525ef156c2b95287843a0a427bac6a51ee943561c9857307be15740ed93150b8e4a1a60cc44b183202bc2208fa39f0215ca60cc08b010e110460c80af1f0314e42534c1982c60e6c938939107be06a40d38fa3016e009409e84030b7e06cc39ac36f04c502be22583df011602bc2c2873518323e040b14c1987be076c7c090d483b70f7c0ed4735815e184c30c839325ed076e2ad8402815f112c220844d010e022c0578c190bd21cd41c983d303b60f44111834d0762098c13086f109224d9a39ac57907be058c9c8927107364d3c39a837306de3d2411e938f1f4606cc98a813d06021a840e281c3186a2ff46638cb71f424dca39ac39b24e20f7c39a93150806171c1314735873649c42f483df0352069c9c680b7076a1cd4012813d02824d9c28686f89833112c057857907be021c0458c1926264d2c0b183b5271a4e460e281c313794e3e1b783691e92076c0b19381a702) (q (ReplayFast.packedGroup 6 0x12c091933b004a020c9cf819f01324ee29e8c31d00ea4f429ecc059042a10ac2e883d9063a01d40e993d109ce103c3f788770eda061c7ee813d0246020c013802f213a0f7c1fe80250a424cec2ad864ca7a305e409e93daa78b060474e53938b7a4cb63098642909f1dd442785fca163213c3ba48418cde4cb23cec6830bf910062ad93ce842b0854858941b080242c48578181206e1dfe03b93928ee70f8403b85090839085685790b108021dfc03687bf2172425c9fe8773211a42c4200877f00da4e4c81b80610f7e42e42f28215083e425c2db860b02fe3acc8478fdd0f3a4ffc43b81010f724f649e882731f291dfe1158773a162088474e90b10802425c03c93f48c1b0e441bc4401a162100474e82290c191a8e3d088670efe038a306d0a50ee6100474e806b211a177c034903700a20f648589097281a1e9c3eb87f7215e18342f194008c1b1dcc2008e9d00d240dc84b908f2162183484e93ad281518363b984011d3a01ac8468069206e425c85285df00a20f64a0687a70fae1fdca00877300a242942008e9d00d240dc035908d281a1e9c3eb885b0fee019c7ca82730bbe42c430685b521661a8c85a93d50b0e0f64a0c86ee8d47183c33c86568c1b1dcc2008e9d00a24294034903700d64234a0687a70fae216c3cf88791082019c7ca82730bbe073400b801907b2085420f90b10c16183435186a5216e16bc2c090bb0d2e1a64a0a460d8ce6167c3068657278910063b98215214a109484e90b1083e16e400c80090801214e43c8852a79f118c2a14773a14a1dcc9e790aea83708a474e53fb90ee1df29e7d0b104523a748588215084a42749d693daa1af435c15847738ee642ba9dac5df00ca073413a93b4a79307349e447738ee642929dac60f0402195c3d387d710b54eb62dc93aca64f0f7c02384008ee742c43b985b7216e502484b8215083e4c9c9fd47738ee64ed474e908d211e177c03281cd042a107c9e78f9504e608043d088670efe038c0808107011e00ec79a53cf8ee64ed474e9409211a425c8478215083e42c4a0d813d007a4ffc9e7879d10ee1ee49e8860b0b22164ca0ec0e500494f3e03293cea837425c0c48fdca833139c20854178e7a15daa00d0b909d210429ecc67307860aca9e8c673020204ac79a83c305660ad413a824d280242d29dac07b04551dce85790b1212e1dcc9da90b927a216dc9fe53d1a162425c10a82211d3a109484e818b275a3f723e9c88b0fa60d8a9dac215083e4c9e280851c8ee742c411093b4842b42c410a932700e63e540368e9d00f2423402890af211e110c0e685e5021a09cc9e8877310661e949e381fd0bba176418290b9216a13f433a86f50cc2161c30553b5a7b23a72993c21521624c9c11493b4a8270ec439f83d0a81f4dac84e53b5a162085474e940f211a42942ef9413211e01bc7ca8051021a4f1c3ce88770eda4ed40415415a16a183c85953c7839a4f1aa09ce9d030240daa08c6a50ddd503e10f9327a64e01a4a045327a64e3a729ecd3d9212d102e1ec840aa81b0c1c32a540b82fe3f729ffc03d011d4fce1d89274a78701949e18654842b085474e90b127fe4fcc1149409a06e060c84b53c3a7861e9aa03c39304c14ffe10a8e9d216208a49ff540582f63f72a01c3df08014ffe9ff90a4a8031a4c85953ff844242349ff844f215d4ffe84b8065030640dc0c48fdd215e04f49ff93cf8caa3acc18293cf21714ffe2ef806507b21e9c3eb87f7081e139c28e53fd8dfa42da3f3c39503450abe3f3887900ca0aba9fdc6fd21714f2610082b321af435c3ce53c5a79242d210ad3c504294fe61838202a7d314f428542e987be011c9f442e185d20b841bc53f788c612aa759c1cd1d654fd60c2903727e74e4c85753f18c1e18c29f7c4e70ce94e4e2f283e108864e4a9f6c4a327714fae1ec830f273a19549ded3bd0fe94fa624883fea7cf123c2448542a79f14040bc53c58246423a993c18d212d1efe1f085e308864c9a28bd0b50bae103210ad0b10a2e08522bec0590819145e2d085170afa1efc85746a98d520de23dfc5e508861efa2bed0a5215e15ec9e245178b4242cc2d5909d0a2e42bc21f83df08024cac02384630936156c2904517a14a42cc2d5909d0b4215f42bd90af00b20f7c03d93cf08924eb4041840126563f743ba80470fae3cd43fb840f09ce145c2ad81a5033204dc52453e590f221042c053db830e3f72157c7f10d5d0856858821527b60aba9f1c1cd00ae3ace2ee8eb2a7b74f6c85753e187ae00bc1f953db8bca110c2da87be855f42c415782148f7f1efc30553ad87be4eb2157d0a5055e425c10f908d26ca4f3c85753658bbe3ca2157c059215e4f3c04187750fae1fdc1578059215e4f3c041876f10f21f9c2f393cf07b216d43df9365213a0fc423793db21721bf485b93dfa75e190a9edd3db030a062c81b8fdd27bb140498c53db864a4f660c290368f7f1a6485d4215a16208543df90aea7a703c409a53cd894a04d275cceb90fcd194e33c86528f7f17941f08443083a13fc27e9037217201549e8877310661e943df908d279707342ee830f04051efe2f283e10886107427f9037030a087c84b4215a166429485790b100b24f3c041877310661e9410a83050caa42342f387750fae1fdc1ec87bf206e4e7485c93cb0bae42d485d87310d2e) (ReplayFast.packedGroup 6 0xffa9c3c2c1028d4dce34b860aa68f178ca085339901e1fa299bc5bf28494a46020806d25214cc60369036a657178425653298b72500a988c3b5036d4c0e6d1854285330ecc14c52f388ea4d6a96bc069212d442e96c9296a153442c94b50a1a14242a4216909aa5874a5c2d3803710924ba41f952ab80ba4e7a954c5d304014a5e2d385fca52717ac20e5291883a160ca0152818ba21a1c206938509991a8e02e82730d46080289dd3bd0ca9443623a9342a143109c21090a0a167017c85950afa15e1aba882c5bf07fd430634386852181437e09e9096a17702c401250b984e64f2285bc74307a542d62ae81a4a1671abc2ef8273215f1fdca158200a14b05a42b9509fa14e108484f509d877a06d284bc179211f0ed40da508d8be6107281bc5e508393f76a1985729f4b04f49b94fa18be23e9279ac06f272d222e385928090ff174c89d479d8b461e7243cc38d270d122e309848a90ef443486f486f83a64c0a433c38d25552196029939e90a3015c9e3484587be4ea2421c06527d520f61ec939c90770194a06483383964ca2242c70b090920c62b39336905f157c961471f8e161c7a0eec1cb03b907860e581e0833706440cd43f587ae0fd2416c335252507f60e681fc881f0f642074201839a08020ffc1cd03fd1ca638687288e5f1c34397472b8e1a1caa393c70d0e4d20ae38592a88fc71c2c96b471b8e161c6a208c3d908211c76385871c8e5b1c3439647d18fc61f423c8c7e30f211e1e3f187868eef20f43bb481b907a20ea403c83d10351f5e41e88068eeb1f5c3ba475b90661d6a3fac8330fe9024e4328092900b219440247fd90ca1ff23fdc86f0ff51f1643787c48c2321fc308475190fe1d421b1c87f06c504ee43f813a900321fc400478191161e023e4c88b0f91203e433880e8ef321e43bc400790ee001a308c8510c21160642285808fab210c2c04535905e14d23c0c82b0a691dde41885348ea320b429a43638faa0d8a09dc7810275024e3bb8092800f1d44003475b8eb6001a6d2c5bd27611956032865490b7074c998485983a24a5a0efc5ad03bd1e9e1f291048d5f0194357475787be1d5a3d1c3ad25891e0e1ef932a8d631c4c358424583aa091239bc7110e6d1ce6388873883eb07440fa43fd87be0ff2201c3df0805186e38a861a883b0f8420e42cb83ae0b2a26cc3e509b11df61c7929087ff0f7c1ff47738bde1dca32cc71126710fc603c92f285cf0f7c988426b94ae1b74522413984d642941f88065211a04e43be821d1b4a425a135c13904d6502c857426b8efa1114857426585ce0de209cc13928110856132836904d505a629c84aa82731df410e9037211a3cd4857877d042a01841f8832f21720c3c84783030f4e1f5c42d86590df642dc3d188590f0605ec7ee803d277e04e40b44659842a1df419790b9088a01b41f085d309ce10742f590b50cfa09d436d86589e6b42bc81b908d212e085403083f10efa0cbc9c44517888a01b41f085eb083a13dc24f85430ade4e9a197c44507c213f419743f18efa0854852851700d20fc420f84230bf642bc84e8041274a023c85b87010df6425c85c90bb27ba087428083211fba423484781790cea147c9ea83bd0e7a0f540da90b526e60d4409580ed04ea0e6479a819916310fc6857908f0a2e3e8484b93dd1fba503c10a90a50ba20f643be93a121721bec85b93a5213a00dc9d5908d22764d1c85a88770fca211c1f8879d0bfa11bc859867327254eae7d0941aa743503c7d090970a2e085485285d10efa08742808321211a19d489d93d69f43145c10a90a50ba20cfc6d2908d275619526d2c2151f4242ba28bd037280a423c3be803d214a08546d28517083e108c857909d07be4e9485b942d07f9145e81b8517211a4e84a0790aea743429410a85d107b24f443eb87a70caa059c20787f5106621349d090ba8a2f1df4a148215214a17448578517276e503c10a87010dfe1e7485b93d92171145e85285172837506c84b54338a7212a2174c5bf05d150c63de82b2a85f0b340af542d8a3a14842ad86fb217213e49e753a1842a174489d85fd216a19cc9d0542b8fae1e9a9eec77d007a0854034813d277e42dc37d90b906424f72a14c21d212d145e10a86ff21721c0485b86a5217617441ec840f09ce4fd428b5427827a4cec01280c30abe119c24d540f8efa08542d085a7281d5096231849aa7eb17a49fa513b839a09d433e913aa847442c2fe54218c2649b2a0fc5d12755506e10e877ca61b17448694fa1a71208542fb85011f4217c49865419a76e17f29ecd3d92165505623184a68c9b157c326540b89fe147240ac87f1029500617886c887e70f5c1f94203839a080a9fcc1cd0ba64fe23bec77d211d4ff62e88760a7eb1cc437753db8206020a9a5c07503a60c949a5530d842a1c0498653d98b7a4bb29e8c7f7042a4f162e8840c81ef03dc01253b3839a4eca411c4eb0a6a208c437882ea73f174c9e353898dfe42e27cac5a70b9a19f42fe477d8efa42ba74ec11901051fbe03781b48efb08542fb8235045e3a749e2903700ea0c743f783e10be613fc979841d04da03fc20f843d1f2a4274029810d005e038c04193890ef91fbe10a85f7046a4f1481b822f00ea074c74e8da5214a0f642e8842b00b24f6422a83df27a2139c20787ef10ee1db40c38fdd027a)))) (q (q (ReplayFast.packedGroup 6 0x4f6602d81251e21212e91a800524b6009c02d8f11005a431401791e5005640bc85992650b4a040428b921124c6173433d85fd1096203c264846f27670b9c9cec43d249942ce2e382f7080603140fa45178a2e010c21f45178a2e48d2749c0830246459228bc05b1e220164931800524b6173433d83ff024a10342d085a70fe6479440784c908de100a1ffc5cd27b1001602d8f1122ca048c02d8f11000a48441ff8425249a47949d6843fa05e016c0c38f1087ff498c002921122ca0ffca0d911287ff498c00292110bae016c788821b1d264312198c04b27450a2e0178f28800b016c788800500aa4e72002c005288240ba09fc21f2355001691a805b1e2204fc0028027005a00bc86291e50b7610fca01413f80b63c4421790b2800b45949318005246a19fc03983e100b63c44041876f0eda1dc4974928b0f7a203c0ce911303a60a2c7c38095008604fc012813d21010a2e14580490096431497991e485171324237847523ca16e41ff413f82ca498c8b2819d2226074c00292350cfe01cc2f283e1012a010c09f9301004a086c0a082c5043e0a2c195836506de098c264846f01ad0a2e729819f050f12842a1419d8bb24eca09fc04322ca498c00292350cfe394c13682b10566091c1df8517078646ac09f828b28bd04fe0ce8043012a01cc1f092c1004a04fc0aa8379050e0cc41a8451781e24e02002d16524c6016c7888fd3000a46ac28b928b28da087c8894517800a46aca39805b1e22459408680530eda145c04150b3a8e2479228bc5172422016c788924d0efe42caa39c05b1e2200b411290c4800b016c7888005005e00ac8f2902f28e34eb4926546d8bb221429fdc2d528d900168b2926304ee016c788810d00a651c43b693fb000951c602d8f11010606140c5924d210240bc3bf93ad242210948f2546f8b664d6aa36c5b103c14bce2d992f2a8d3175ca33c02902363ca2a32c4650c35517e88985d9040151568d5945380b606347885449824a020aa20c05b1e2205f49ced0810efe4932859c18121010ffe21f83fe8a2f016c78880dd885248d202dd24d273a42cc908806d0076145c8d58445011e48d4114925b22ca50f410e91130ba651540958fd325564a2c42385fd085a47949d292650f424e543cf930f00ba09cc11190c50202037402d80032102078427f82d721be40ba859c517235642cc2e89448a167145c8d5944922ca5154859806b00ce444c7e992ab2516211ca2050b3a73a00ec28b91ab22ca514c047821d0256444c91a8fd3084e42caa29d455249a459420f844b246a4794a17945328ca211aa20d235285f1a1c21385fca73b3e1c28b91ab22ca088c114821d218a496c88985a90492174ca2e87930f2e4c3c94587bd10924aac7e992350d0e04842fe82b1084e50ba28bd24d22ca517c227923528ce145c7c38121044e4e748628215210209243bf934d14c24844020842123c94e760b29165246a145c7c3812128ce517c19982270442431410a9113065a09241838a5c8a2f519c926945f089e00ec9a690810a2e4e748f24517a8be089c86280390b660884889851728ae1e7c9879440a8cf48d4a2f9165044e0884862911328ce3f4c0958f87042a09241e1946923ca126423a8bad067e0d145cd8ba528d70eac93a5469a8be4e749265467a46a145c9cb9164a8bf496ca2f9234a5b34d6c96c85fca8bf49343809265274a47948b285170d0e10b494b884728be1114908945328cb4f548895453885a459434386151f0e4a5c4239357081a017ca298fd2a8bf517c86294650432444aa32d165249a1c0493293a523ca145c21686870c2a3e1c01d90a91fa6518e03394618256023aa2fc51722ca49343809265274a47942168687252e21249879455007251061a281e08a2f4934729944124b617342e8926924c6145c9085441a46a49348b294410442444c2ef85d92422498c3bf84a521023f4c030830704e607f2a20c7a1272a510492691650bbe176490892630efe12948408fd304e6045402d545d806209249a8545b806e0b4c0f0545989ce1042a2bc061060e080aa2ad24d0b4e16948f293a524c9514ea1b8219218951460628498a89f0eb493a544da61e21242fe544b825606c23f6c7ed0ebe0782a24c22924b5511e03285df27654f5e9eb85fca88b017413985d32791510e01d808ea6e717849b9542f84ea50bc90854418442444aa1fc041011d4ede9db840ea87b1a1c91a543b80820ff2a1cc165036150de01c85a90bfa2124974930f26b64d442378247273150d6033808ea85f1294931542d807250bc0f050a98ba642a2a14c41f087a479491a867b252d507618e849d81fe0fc224cc4990a721272a0dc5df00ca09d485753898ba2109c20687f326ae203c4239388a8330a34a08c5ed2601503e09e941ca21705ac0124615a2164432071c2590c2a5022070c2bf05f10016071800501c14efe9df840ca81b16343215409812e091202dc05b01c550161e190b8a68711cc9a15339a67213229fcc3b706f14faea19857086370c6c0bc53dd80c24fe2854d2ab0d0e42a29ecc40d0cf650629ebc84727ab4d5c35753d18ab612529dfd38509914436019910ca76316bc1f953ab84064ef42075389899217f42379388a7530d9419853a1808216e41ff539f8cca12b29cec5b926d54e5e08a86a2a7270e540d353898b42) (ReplayFast.packedGroup 6 0xe9c36e872a9fa70ae43e94f8781da06d2788c76311013a9641388929d271f5c4424e8991021d8c3844e53910620142404e5187ce11ea727c0c10351219613087798482190a3b8c04b22091d86102828e8a2f157496f44478aba06a213ec27d088e01940318e88888f09f475280611d1909f602a805700b240f209fc5b328b9037e223933080b7010c0af400580de4a0a001c27d027e016c7888003004e00b401790c523ca16eca0140038a2e001400184a52422016c78892350852037ca244517800a000c13e84a52422016c78892350852128c06f813f1ca61dbc3b692e9261e4d5c357840d222615ec0e980710436087c8b290c52356517401693fb26a207847c39265048e0b4c04a902f00864e8c8f2935b08de035c0cf92b10a860504012427d827e09f4224924c887f01bc09e93168517177c100427da2ca016c78891e5005e04fc303841f01be000c00284a5094648d4908812701063ca43b7857b0bbe4ba4987935b222611bc23a821b043e3e1c86291ab012a4d440f093fb28b6091c1669265205e1b2c021933d033e035a06fc0050006016c06f8f10827f000c002805b1e2204fc06fc05901bd04fe001800501be016c788827d004e00bc8f2802b205e00a47c3813f218a171c14582ed087e4e9a145c13f218a000c02d8e53046601c4145443f83ea03340ae428b812a0f7c0e8802502824f9c9d3427d80b63c4492d842b0ba21d8421f427980e2506209fc05b1e22496c13c921108561744016813e84f3000c2528004827f48d40928f2881bf129490840dd89b64ec2055c4e7060a4eaa001c0ab00b63c447e980530006479401790b301061db4945813f222603749e3916481bb5154055805b1e223f4c029800323ca00bc85980830ede4c3c97480dd027e444c2bd85d326b6496c2378225218a4d44123916528ba3e1c0218771003604d406940ab80b63c4400191e5085e48d2001c0dd027e444c02d8f111fa6014c7278e51015649349d6925b0006431401680df0516145a06fc5a9005a174c029876f0eda4c3c945883303c22194954820305720e1413c827d0fa61ea41294003827e444c06e804b249a4eb492d85d300b63c447e980530b8e49a4a019211083e48d4357810f0fe63ca49ca800301bd02ae931925b01ba012c74993a324ca169402d8f111fa6040c048802900a6500c1fe85c708de4314055876f0a2d02ae02d8f1100521de498780ab03c2065c166815c9d27107c09f911300b63c447e9926324b6174c749876d251621448b25263a8e2037606e902ea1670a2c7e940dd81ba496c8b2813f2226016c788802b1fa6014c08692ab0f4a4e6c28bc5170105037602d8f11005604fc8898fd300a6510490885df22ca04349e387a527360374041428b80b6042c788413f8516496ca29813e8ee316cca16428b85164844859805b1e223f4c0299165021a4ecc8f2802f010648d434385a70ede4ba49ad847107e6153c3b8880f24c6393c72884cd277e04d4562841315c54efe2b184d110454ece002828b242201e4859926300b63c447e99165021a394ca1e924d087a4234562849f109604c4247939d808e0ff2934c43d28050a2e02d8f1122ca3f4c086828b23ca50f49d9428b8ba2016c788842b22ca3f4c086828aa4c7016c7888fd322ca0434029867324c649a49ce92112767016c788805310b243142e8842b274e11bc9df9234a73b49a49d98f87008e4e7492693db887a0ff29ced3b31f0e49a4244848f273a01e4729908d109649329d9d0b324d219cc8b2805b1e2200a404193b30ee211bc40784c924694ece02d8f110052020c3b7930f27b24ecc86253d98b5251729d3c5c7009a100a934c67300b63c448f28431005e020c3b8939b101e213494b85d1242248d48f2805b1e2210c49268673099a15a49d35263800a496c34b926890b31744215802d0b52213a17bc14109b10016931800524b60bdc7c393d910b243148b285a90b9a19f4a26945c9d2700a402993da90b3498c002925b10b23a4a840c13d05da057a749d24d1d264e6c42693d905ee3e1c931800524b6173402d8f11252e17f48f285a1246a0134a33942924213a4e749908127b20bdc7c39263000a496c2e6805b1e2251b4028805700b2444c90892350cf618548f2924d09fe10f4846546da7b2016c78882f71f0e00a408b8082a85350a4a01545f8052173408d867b109f213c041541d8b8e0134a0153d9800a496c859c05b0a2e3c42749c05b03023c42425c4f70a850bde002925b00b63c4417b8517886648d217bc00524b60bdc86285a924c6173428b884b273621342fe88598cfa459228bc5172422016c788805500ae014c84091131fa60634a0e91aa9097212c21fc05b1d263c4217bc43f008a0744425851724220f84931800524b6173402d8f1105ee3f4c04a8073004a04f4840805510b2020c9cd884d27b248d433d92970bfa47942d290b324c94f6602d8f11008a145c90883e103a20bdc7e98073012a009409e908100aa212c42c80830ee2203c0a085172422001492d92631ca60a1c91a819f0cf613242378f8290b34f6491a42f7808a212c8b2805b1e22014c931800524b6173433e8277021a020c3b8939b0f7a213415892970bfa091c8f285a510b20bdc932484b8a2e484402d8f11005e479491a884b27b2498c002925b246a19ec34d939d1589)) (q (ReplayFast.packedGroup 6 0x11c62938470ab2f151c27053b18aca4ec21ffc42707fd50be2e8942ea15310b4854464d80161932a8bc5c32a2d52761d4949ca66f118c99b55738ac64ab2a9ec5b12ae5543e150953ca8cf0e24a8753c7872e519a979c03125e50c6e0a1831a8e1f01749e346118e1e184209dc1930275024e0ca8092a1670e9c85955958ab65092a37c03928dd556e2f4955a8517019414540dd806e0372a60c38d2981393e1cd8e4e907b018c41e52a187064a8232bc6790bae09dc3078656aaf71704abd53a1889a4e82846c07921194cbe102932ea167159c8595593876e1cdaa8bc3fb0abe545aac8c3b901fe06da99bd337092d53261de80ef0e765324abe531182ea4c42ac7d27b0e5a1ca4297830d0fa556361b7836504c5562e1519362ab1303bc0da476187661d82ac3c3bd0e6d56163308658a8830dcc1b39440a87b0a4414a80952879498e1cb926305f5560e1c1924cab03012ca47557f8abe06a2abec3bd036d55ee022825d03e90c662de9534862f0c641ad8316aaf3216c0d952a980ae4aa2abbc069263155d627e8674a7bf16f49ef557385ae0782ab8c2cd0d9155be03283feaadb4ba4aae5423a846080296ec5b325b91fb62d980390fd955ae0628642a15f019485752dd80724b723f6c0dd05ae1fb2ab4c0390b664d42ab3c63f01a11d7600c875ca5bb4d6c96e9350a15f177c85755658c86032c322545b8b66516aab1c151029a290aab0c5bf008e1244201555f8d0e2162aaec5a726b5556e30987310d2a19c2aacc5bf07f5555e52d80a9151955562d980390f2b1e549a8555380ae020aaa8c5d90cf618562168614aa9f168c2fe554d8ab20e3c38e47df8f5a1f7a940c4272501552e9ec9549aa5a0ac2a34c42928d1551e33c90d784ea435c0ce413f807216cc09f92dd26b555161f084a8aa870f84253550f82a2543aaa0c67f099154fe1308648a5df4bbca9e8a5f053e2adaa9ec29b054629aa977ca5915020aa453a4f298bae3ca2056d2ef015954ee0548a5890b3016442c553980ca21fa098c4a5026154de02c840eaa6b184c81f5533860a1952a98c58d0c951d7e3af8580aa5f19543d287f508214ce699c935a909f016434185a3085617444274eb9a6b63ae4041552da61e1eeaa95c05703391d4e20f8752aa530234a93c60908a95136046822e8c77513441946358c6a18ec2cf539f882603fc9cf46178e2a185c2a1552583aa074c147552382da05cc012420d841a08baa90c2430529547e1ef83e3092954761da81750365546e2b1856519891b2e2c785830d9554661da8171035d545e2e183312806545606481aaaa274714778842523e15446210842f1d7d543e2a886c30e3e4ddc957550d909612a2729c5551ca65302a84c7db078952ee1bf829b2a114bee2de92fb0c89201e2a48807297511c6298847109bd0a5e3378293852e0dbc149550b81e2199414a44858a924ecc24255098472094aa80c73d0cc65402a83c6d10651309e1a1833d184d541639591ab28ab0d0ca2a55038db64ab2a80c3bb0e7153fe410927d246953f636e8c62a9f702840a490b4834b030c0d254f98e8615e2a7bc0a1034553d62a587e299bb1afc66e487984720a7443c414789aa051aa79c41b271953c6102832ca9df14dc28754ed853e08e431580a904a552c6a588880a9d711ac04f54e9875a0f2a9ddc58f2775539e2aa871ca9cb18ac66b542d853e50b2a71c391079d538636d94dfa6c21df2a6ec70523561caaa6dc7410aed53661d594a6a99f0284a6754d78aba15da965d4c12596066aa6ac55b282d534e240852d0ad953461ca94cf8292068aa66c6510e51532e1ca83cea9931dcc25654c78a8e15b2a62c0c325c11f1e1d5834d079d14ce16d87c10f8e1f4c403853309c1530e11c829f04a5530631685550e3d52fe2aa8484a97b118c24a54bb90361394239856ca9730f14a5bc35b05b552d633280f1095552ce36491aea963205c270549988d65262a57c6c924a518de31e86370b3d51de2b39476a95b0e8c39554ab81e20a3aa54c6bf28fd4cc675284ee90c7218c346852d2662217aa53c34d079552960f282c105f1528e2b2902e9113134436d84e111121caaa4fc397293d526e05e949aa94308f4078866f07760a52a4fc2bf03ca0be2a4ec6510e59526e0598024a933039c04f549783ca08aaa4ac2bf05f9524e3c0881708e21372a48c6c92341523e2df9402a91b4ae438d548b84160c9aa44c2b90d8651c2788c5510e0a3c4438d54878c4e52161e2929f0e39520e749847aa9031cf42bc547f857251c61c49470a8fb15740d35475873651d2a3dd27b0e5951e63328290a8ef1b6c39554758aba393aa39c87b0fc551c616d87c528db220438d527fa4fe1c5aa33c1e505f551563608704a8a710642cf54498182068aa20c1e504c533763608cdca87b01c4012542d8ca2218aa14c4bb1115506635e86bf18794efe2ae92d2a767221440d856ca76340bc35e888d24fa4d729d5c33f0dba40bc35e91e4a72b18fc0628266a67b15443f1486390c61cb2998c80109014b4e3a185769f0f0ee47c35283a5a60b6a934c88d24fa1f8a932c30124c70dcc13147358e6a0f2a92dc3b10e820f42926c5510d7a1c6a91ac6bd0ef948463168b82a3cb1c148d5c763111d459640b84dca2270eb41e850c58aba4e4a859c6e30e5540f60b38314a05f) (q (ReplayFast.packedGroup 6 0x1c7ab6fd16f25f6459a38cc6290e315b761be82daadb718a495055f7870650a213dd27b0e1a57dc13d56d987061c72b6bc3892d5349ecb54852f205d5b56b459442ada712d41f491748d5717bc35556d182a24abab40c395223d1c6635f871886c7160c2e0965685a30cdc16d42518f560d8c1688250acc34b5430996acab8b2ecc6648cc7199659845fe4bd7ab8a33ec5eb862b1a255716b4086272b895a06b408bd4ab9f573cb588bfcac4f1814b1356cf8cc2568ab66c3a517f95b2e1c983d0ad930cdc18a4fd3874a3f4ab63c6c11a0d5b1635e8c4ead87010c0ac4c29ad8630a461a56c386860ce463556c189ae1ac2a92c3b901fe54927e5cfcb229a043477d56bf8036003406856bd80360342b5dc6c30aa20544a3856b98c9e1c9a397c5670e5d5aa615c96a8ad6f05445b656b58712539a35cc6b927c95ace0e881d304595ac6ae782a5198d56a63e495a8ad5f00ec06856ad8b0619c2b55c1672d3d5aa638686dd04f55a9e30486a0ad4b17942cf56a3868e30d2614c33d18515a861d083a919951b2e35286cb0de15926b248bef074e308214cc2050531579629195e48c330a2430c486d91020d144365279840a0ebc93c569f874e1b8c92890b2ad3b4b1ca3b569b8b760852b4cc5b70d8d5a5e2ac94709a23007400780d0992b011402182f8991734446458c949a231b743708d10ab5716ccad55613ad16584c06956958dba4792b49c5a903c15a461bf8252ad1f00240ad568d85fa012417d568b802600240695689803e00440675683867e5a0ab43c04109315a163629664ad070d1c63556818c5a33e2b3fc52509dd59f607f84630cde12aab1bc0ff2c6d5696ad28bb30556331ab29c6292ca521d62de86448fa31f4443a567b83aa074c148472f8dc61cbaad9c171221539ce38995b28213010c02282fe820704247398103021e3d12a8ac55f07325452b3cc4630cc212aab3bc6090d3d59d635292cd0d89578e1de81752bc540f6370903cace73a94275567189aa150aaf9c3992bd7055caf55453a56257ca233c3990abe20bc32684672b3111a625584ad08d2514ab37c9fb13fe0092b36c5670dc642cc2688167266159ae958855f13fd59a636e8f10accf0be42e282fcaccb0e640ab82ff008a068ab30c6512cc24c548b6566380ee05e2b30c6290ca2459c96a916caca70e3412993350e3d522e1da948aab430afcad055bbab76594c5fe565f8aaa189c38f565d871a4932b2dc3e92cb31374298847aacaf08b411a806b260111962328378acab00f40ad565385420a745d9428387521ecc141427b874a49ec3e4827b0fa559161d89644ac0f0afcb03565188e651bab27c3a90ca20a12b26c5fb0d21592e2f786f0ac930e941d48c94ac8f17c437856458e7e1ce2b21c52b102a1382b12c5e12c4956a6ad481b290c712ec15283a90ca2218ab20c6dd0e0953361d294ccac7f053495741f1872e07c4b04563d872e07c4b0a563b8022008c0ad45ed8bda19c2b1cc0b7013d58de33282929f2f4dbc0d84f8b9f2e0c2c7c55635845a1a641e9461b8c36167a645c6db191558ce2118ede8a2312942885631857e0c9ab17c4bb0901559eab382608fdf1fbc0d9562d872e055c06381a2ac5721ec93d90b2ac534dbc0d74f1ba6ee1c5a739ce731e36046c7cf5621872e5882084ce731cca042475756278bfe167ab12c5e30e75588e20984a6ac4307cc2db82faac3f178c37855fd875251da42ec6510c4e12ec445868d06ae21740da87b32bf958761cb81f102ae0be2b0dc06902f158662f493bb0de1585e3e68316ac2b00ec130526383e6498ab09c00d02f158461098290ac1f0ebc93a541180d65042b06c03d05fd522e0b8948aac1708f497e556f8c7a55ba97ec3b925f958260638260ac0f05d4195560582ca06cab01c0cd0abe5092b00c6dd0e5157fe0b386e3062d574e1de95d2abfb036c14255fb87061c6aafcc6610e7557de297872aa5fb199497e55f586da0b04af9d36f0369533636e94cc84f709ec39455f18bd21be2af7c1e5042957b620984528c331864ad355eb83d60be239cc6610e710a0606d828088ff12d41f4847eabd3199407f93f6abcf075cae055bd88f245d2ac7c36d05f10a0eac7828286270334ade427b86c209ec18955e5a4fa1c72952c2c1254903de07c80f6abc71bb419555e18a02146a788c6bd1e2154560ab9514abbf1b1417e55dd82aa055c01255db8d8a0bfaaecc5c50d894b0e26d92c2abaf548c0d955d5872e0dcc1728260aba721bcae8c0710369573e15082ad183957361b9836905f5572e0d992b302f157264a089450b3d571e5128a290b3d57163148bc6ab8715542ac8b628c3711a430d55c185820092adfc6bd0e0956f62af81aa840f081c07c829288cf0554012446588ca119c12255b9834e56e40d455bb85420a9c5c855b5874256d2adcc04301a556de0d481a700861bdaadac39f17dd56ce1618378ab63161c2c186f4ab37566c18055af90aa1e5aaa1c3e32a8556b600d8178ab574a340f055a982ca0c52ad3c09b0489569615682a717a9568e1de873aa8cb18a438e424184825192ad0c3b506f1567e3d694baa9cf189ca73559d83da08d2acdc37304d156661cc81a6aadf0e5c0f9865f847a098a32dc65b0cbe167aa16c3a92859517e219945eaa9f109cab75281822a4a02293c5d32a9d) (ReplayFast.packedGroup 6 0x2b4abaec06309d21042badc6770c1e093c31854238ba6508abacc55b0aed0a161ab828483c716cc0f15757a40a476c2109224aeab030c24c4e9d80523a72246c5df09195d4e16a824b03b95d4616a91ca9fe70b5c7f94cef97a218b4677574fae9e2b142588ad0ae9f12fc25c8cd4ae9b0e44b9083cc83c7078c1fa574b897a130c55e5749827248fc16a919aad1f0054b4755d7875e575aba3c2b92d555d169b095faae870aa41e24873904e21caa58d33d0d8652c2b8cc6db09e549e61a69278a5f30ee497c528180be4a021c0c3812e31570e2a595c2aa7b00d4a9e56c185925b02ba0c02d027150f6b3d943c9113159c444540f80de503a885c06f221554161d19504abcf0e64aee95e706015cfe1d38be8a4c716dc931573d89fe5c92b9dc0ef09595c2e1f081d32e155ce6768842d1df95cde17d833105f15cd61c6871aaa8b0f8caa2571987165c62b99c0130012035ab98c0ef02695cbe93d95fc9213242435e891eae5b44ac757842522695caea5f8a5e820f040c0868107022a39aab94c54109555c9e34b84ac9cc7049c0908e62ae4b01dc20e461b8be6167a161c1d706e60b0c30d559bab360ff2b91c58308395c861b6836505f55c7e00d800d01a55c460e89710ae3b07140e388b8821304247c1571b8a82129ab8cc38f176d5c5e0de889cae2b10c48e15713abba069ab88c1d504c55c3e1f8951d21195c36b868afb05422bd2b86c2a7053a2c3ab85c5f30c695c2612582491edd0b9e17383fb0eae170c17f5707a99215a4b078748a75f16f49d7864aae0b16dc2dd82faae07159424257019cca0ff2b7fd4c90e915bf61a78748ab370134acd4b398dba2ce2b7dc7630e0d27de2a4854713ed5be61c78f10adef39ac77984791d9d5b5e1b781b29ccb0e640ab80470345124eb6b8493023e04a4732454d8a9a151c52656f588e616ac99c56f38732579c17e82fb03a25772abcc55f09294d2e2f8934b2af15b960e896e4ade307ac02756efadde22d44ac829d12595bbeb7788a50536227ab77c2a70542249a64acc9501ad02fe05f8024addb162c2cc864aaa63160ca9856e98972326aad2d5a3077a1dcc0d954c98cc25694b7494c8add70d9439d55bdab7a464ab74d5a52dd2023409a56e981de5692b72c1d304555b8e8f7921b08563bba932c39724c95b7e1b6836506015b1e1608300ad8b0e041bf838316115a8e1f8822ea7f31c4415f93f8ab4b569439f9696ad43169caa756978ad2071c0b181bd148d566e1cb80470096566a281c503050d58c603780712c615a161bf83831295580e2a58549196157061cc92c12b820de22c7c58f0b061b12abfc63f2c054246061957e9e8f3d1c1279090accf152c2a4854719e1593629e84ae8d4b0bf435295deac3b0dfc1c18a6cabef0e0c78855dfacce577aae7c33f153556b600995ac9ca718b41c68e52ab4b071c39f95a5077a06cc33095a30da21f04ae781c51535573e19f81652b9e0d54afb8353062957de3e48869038a2ae4adf8ab0ab9f071455c8f11156156a61c68f10ab4b0ef40d9909d01ea1fbc8ae86612b460e6438892c10f820afc374832102d60de40e395a5048a58749b781c5117156962cb85852d0a442aa65c4b32c991f861d187e128ed316e1da95888f8303bc84e42dbacfe1f8a0a9cc8318b60a24a658aa515260ce4b408a9314a20e1c97a8a7f29962a941d282b907621cdc3688ad902a61b0416d95a90f81532e1a68a9307621cdc36894cb068a2944b508aea98b70f4c199834d1906316aac7d49d26374b1ca7351278d7e5a5a641c3af2b11316e1448aed15262ba455282b90dba0e9c1d781b322ba059453f83151906533242ec3b129c51ab62e286c68cd319a4b638c5a8cd31afcb624323869a0d3c165428990ba0ef40d9909d2b1e5a0432c95870e220c8cae795a50cd20a241cd927125820de435681432c5a51049b785890c850c8e191958f2d02217438886590c9e57dc1de87ef2dda5a0c893835107324b0423396f109764532191c85d077a06ccac796812b0e1c4419196a32b9e569411e931aad47563cb40885d2b0e0ef40d9832302d60c8484e86590c9e1c44afb91272d460e64af992c126dd58260f39608abef59ac5178a292bee2702356c3230d595a8e1a296a2adaf124c735811d1d5d563eac78162ad63244c0df89c0ab1f563c42e83b12d955a8635f94deac93129422846ad82861ab2ae2cb7f037e3322356c6ad0595563e0b196e92dd65b9431482ab10ba0ec4a7196e30d7e5b7a42ec85d2b1e070c665558fad0221740dc8b80a8e75b5ca39542983ca563a9a9c7e1216521769a9885d0386332242ed3532dde2174a1482a522ba5a82a14d35302c6571493896f122ba189c2aa84bb2d425924328942890bb5bbc9a981632b8a49c4b7883b522ba5a84b58885cad43070c5fe485dad422172b78c1c3195957168ae93532b4a070cae256efa6a65bb60e18cc6a53f4a7c9b1542990c650a4346810506ae4a129a9d31326a55b9ea6691aba3561c1a9a9c3af26a6538cb4096e2a9c70d3ca7156e383722ca29a9d6812dce5ba4b7683d306665b8c8ae9352addb0d341e956eb83722c12b74c1b916fd5b8e1c496e903722c14b718718add306e459d56e7ad025b960dc8b7c86270e6c18956e3adae21eab70c3af03651cbe1d3872ead6f052cb5b471f88ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3622bb9cd211b7610946dc484387c20dd41b88327083e182442197711b9614fc1f085130e223984184899993461b6c4cc577186d60dc438883cb0e8d210e6db8d891bca210c6f949e18a7e0f84289837506e20c9c388899513c227cc3718df31b920c1c6cb4e119a6638442128dfeac3f1c4c388961eaedf37fc2168e1ea7bb4f746f2555baab637cc3808e5caab71bfcbb953dd8e023862886c27517d9102620486ae90ef37d437f8e608813102420f822304320dc41ba8069221a1dcc194887709fe5e2c949972890ef088c204841f221a1dcc6ad8876a21b102443b841f283a38e671c8427085a37e271cce0d084637ea6add7711bd121de20482230432089c3888deb1b82375c43b8e1300ca177c6ad8e39060a0c24722910d0bd239040ce87a50fea516433a510d8e261c449ee86f89c7337ac3898711221a38e49648e450dfa57647214e399bae37041bb83710522390413a8e38a21b370470985df00ca00fc1b883750652556c2f48e411bae37ac20f836b06e20f2c1e1910d02024d32aadc7130e221bbc9eec5011c5944363888275279219cc3a38e469ab7089c1118d8f030637aa43bc2271bae08646e082231ab621dc6e08deb1b1e0c1c1ba8371064e0ddc88684a5052238e2886cdc11bd6363c183837506e20c9c1bb93dc9ab7089c10c8dc1044637ac204841f06ee0dc41ba87731c8a0ca41848d5b221a4f761478e399bae37ac1b583711c7144366ad8227043237041118deb0812107c3b98e4506120dd41b883291bae0ddc1b584a5052238e61e583c317d1356e1138dd70432370443bc27510ed10261118219044e0dc41ba9781251610246f58dc11bae356c6c7910d1c2638e419784451c8a0ca4bb7973ca21b1024113978104324f546e04e39844e10247164d5b80c220ec183819d1c2607f443bd77d1c81102620486af86e206ca204c21904465e049ee955b10924ba420485cb0ba6356cbbd44098432088cbc093dd25161c4c388840910ee4aac10183051c721abc2f785090df11abe9ab928b033a080c18287130e22443437c85e90d5e385a886c4e70a02103c7084e39af024a2c0ce82231c7235746f784a527aa379271cd781251606749ab8eb31ad6396425286af1c3521de20482192f024d5c43b840d1b7521de10c82231b6e21dcbba4d5b84320f8401f87150e260744bc1859f1b7217140f68dc701ba21f46b84877865e36fa204c2270432088cbc093dd25161c542a087130a761c440e8887708120f842f7832f0a121dcc35597830df202342e081e9060a36fc95581ff04da09d46b2836b06e2592434d8e25079604a4977440990ee000410c82232f024f74aad884925d24a2c20480652f22356c13a8e170bd25e0c6fc955d1c7211bc9a1910d1c2a352412e93989ab70194bbb81ff060a06247088d770a0255da204c219044621dcbc09357007e07442048dbb00be356c38987112a3a05ac9b785910ddd10266dd84092eed21de10c822310ee5e32bc8d2ab00ca3582bc6d7772f1a5dd2204c1891ae255dc2738408af1b019437f8e1aaeef37940328db69c7336f40328e0c90ef086411197772f1e0dc41ba83292f1621dcbc58e392f1a37ca71cd78b061238e2bc7c37103695dde10c82232f024f74945978f2eee4aac6b586ff1ab95e3e1ba83710432088c194978125165e440ff978eaf230864111978127ba5e446e48275094a3962bc8c37506e2086411183292f165e32bc7d78b1b7d5e3637f8de8a7bb4a2c9ee8db4af17111427f8f34aa671bfc6ef53dd9b9a4f746c387110dfe377c6ea832f0a023744a998674af03088c11397811bae37343808ddd0b8a1bfc9768ddeaf13376c33d8dd2af0b19ec6e885eb1bb55e0642382230432089c1b883752ab637ac6e097811c260194bc286d110863acc1948d8f0f4a1fd424684e72aee5e1e6bc81891bd55e1611382190446211caad97811c265e148578dc0af0b089c72297811c2608646e087130e2209d472093c3060a4b22bc1c7150e2607441ef85c70b3d5e0611397811c8a0cbc7165781844e086411183e11bd61c54389837106ea074436883292ede167c2e286fd1c855df613984a51acd5dbe6e0830906ee0dc42f582911c8209d45f584451c59556e38a85410a760744aad83e12efa171c355976eaefb5df46db8de30ba64a5c3438de6aefb0f8438a85410e2614ec0e8977d0d56167c2f597810dfe3822bc0cf950dfe3962bbec5c10b8a5de42e987011b8d5de63ce976d8e023932aadd76d2ef25decaad826d2efa36ec6dc977f8b4e50bc6de577da15e37e494b86871c19556ebbd955b1bca378c2d3942f1bcd5dee2e885d31b75556e38a87110f3a5dec2f486710ce64a5c701955b1c155dee37f8e091c36169ca178e28aef31c5438981d107be171c2cf85e92edd5dde6db97758dfe3722bb7d76f1bd237cc9d297738df637c2bb7c7012ede5dc637f8e38aedf4e9437f8e5caedb5db46f28e171f2a1c046fc8e19274a3842bb6d76d1bde1c0472b976f1c0a4e9471a576f8b4e50bc712576d8ba219f47ca85fd0b4a5db4a0d8db8aedb506c6e393a51b7d5dae7098e01084a34d2bb4c5a70b4a381abb3c5df0e1e4a34ab4542380ca508abb2c24b26a15d8e0889444aec3017413994229e6f092c79b552daa5a0ad2b86c1b92e195d7ebaf8aef0c5a2b42bafc62b0c52) (ReplayFast.packedGroup 6 0x168c1828321060634722d1c7130e2255d49648d2d288e34e2177c409079a073469180290ba61c542a0853b03a20bbc69483df0b8e168c2938d3b0b4a1bec2fe8d3d0d564df469745a38d0e34ba177c409079a073469180290ba60bbc69d8d330e261c4437d8d3d1a7e168c2118d2d0bb317bc27e86ee8b471c4c38892971f2a19cc69c8747069a4b22177c5270799073601481cd05de10ac02b941e85df073494588470f4a4e6c3cf92e90052174c1e6871305de168c2ec97830b8e0f7c0e8887f0b4a38da2d1c5270c210bbe0e6928b108e1e949cd80290ba60f340e885270f420f7c2e3978310fe015c2d185a505de377470c8e4d08663a7421e82e91aa921fe43f84330bfa1a1cbc2487f8e2a150429d8e0d1c4e1aac9bf47a1879a149c0e6928b108e1e949cd879f25d200a4308d7690c2210cc2188dfa8c23174c2fe86111b9e1a1c6fd46118ba617f402b802f2aba020c25d8dd31c1a21fc08686111c49073602b8029039a10cc215876f9ba64aac0ce86b59c4a3834308c4a51ac50bbe2d28e26839b0f3438985d9079a00a41778c27039a21349cd861100ae0f3401482ef184e211c0ce92ab1c0a357c25293d51bf1184601781232aa50736bb48057033a174c10183050f4217f43438e270df61ad401783d725520a94151826f00ae06742e98203039a554c3b7939b25d2557430893e08d6b1c4c3888e0925923812308c7110d821af435a87d508be184444694cd19a20d3c6304c278ba6015c10183050e261c442938ddd0df6377c6ea86f12aea309c6e845278e261762177c029079a1c542a087130a7607441ef85c70a4e0bbc3558ddf0df617646ee42efaf06015c6e88c2705de3772613c5a50df6377c2f48ddb07fe374a177c5c70e260bbc366452780ae00a42e983cd033a309c7128687024e149c17782ed1cae35f42d2802b17c317f485895528a4f015c0ce92ab1ad2171c1ef85d304060c1438a85410a761c440e88be11cb21aac70b8d571d3a354cabd8e490a4e211c9ab848d02ce364c0378c8e9aaf1db49ab93ef09192f8602b819d0e261bec5f04c8f80ae55ec04a8e49262e149c09e884d1afa4e6c0158082984f00a495597830ba6015c10183cd0e2617a461393fd1d3a323c6ab87a10df635ac6c3957b0d5a35526c3c7130d5a39326b5c5c70e2a0bbc0f28e4d1aaa12443254d5780520f3402b930d184d323e02b8e9d060a35ac7148d570d0e049c041802b1b020bb4abd80030a4e211c9ab848d09ce059c6cb806f2631309ebc185e90bd61c4c70d86fb0bb238625f0c6ad1cad1e8634185268bb30bbc356443f8bd6384a014cc27079a08942048d351b82015c6eb87130e2238840938be10bb239042528e1327864d94182802f005200ac9648e011a9a35e47228095061e10fc6c745d98e22176413a819d0cfe4f243d083bf101e13342b487491c8d2f861e682251bae3704710871506ee150438983710a7607441478d672e5212a4aa282730bd65e0c2cf8e010b8217140f68e3f297a390c2398c110d7e2f82613c3cd044a102469a8c8f1c0227ce2178e2093c3062c6bc43cd879a102411948438812020c207c41f13c10f366db840906d60dc41ba840f0bfe178c300832910865dc41e686a693471b6c7304995984e318c19c8c2c908707442dd96a5283a5dc44cc8e1c881f07442dd96a51b0e36dc42184090e2a1c4cbc1859f081e37e40178995085e38324cacdd10e261c444ca86ef02ea1bc24cacdbb00ae386c9f187a52736020c0938e0c881f0dc41ba840f084a44ec194945906ea0dc4194871113465d7430489f30dba2652baed7711b95268e18489a30db63842a2ccddf1b925164304975d28363962a2cc33f132944ee20784250e261c4437786f109ce14041828dbf1c2344ec246440f8e261c446dc85df081e382437786f109ce14041828e110caa4ef4a9b440f9b72177c1b883750da24f8c18483290f4a1fd438889a300b21b6c20784291bf5361e6c38db7108610240e88d350b765a9469694592f065dec69454599a42177c0328d2306ee0dc438883750bc617841948d3d052234e4759830904ea1e946c487f528b15dee1f396a51a5a348438987112ef634f40558e112efb140437740ab8bbe019438987110dde02ac378577b9a5a348418493c31a5a108469756a58e2a1c4c1f096a4aeef1c0471b57758e02389abb9c5c70e261b12bb5c7011a75443637d858f1be136de6db8de32f06361c6f585ff1bdf5dc46fa4db7881208cc2048d25221a37942128db71b9a5dac2f08deeaed737346db976b1bdf506c6f7576baeba1a5c6fa575d8e2a1c44338826d215d443638a871303a20f846c38deb0b765a926c3c4090bee08ca647c41f283932369ab93c493c35074bb5484386ea0dc419384090a7e08ccb0f88430b9617fc2f085e50a262784bb88e6093c309f41b88375064e2784646837706e20a443888dd11b76385c18482751b1132361bb837105221c446c38d851b8a0c2c2748d89191e19446464d878e223acc18487a50fea5d746c98d8904ea361a6c4cbed0db62fca4f0c37706e20a441ba83271b9a36dc6c48de51bde0c3c274910c9333382c2128d3e908707441ba8371064e102411985bb2c3e1c5438997830b3e08cc29f83e10a260dd41b8832710862784bb989991a7a386c2128e0893331c444cc8309061e)) (q (ReplayFast.packedGroup 6 0x16243058d690842278490e83df1a420f8434c975693c335a463083df1a42088421090fb00ca08a46b882271aae357420f85910b3635ac3c9928b033a1954759921f060a488c4f086610de135c68bb8421231d35ae12595689ad331841f083df236a35ac87982211ad135ae1f083df236a31846b59185045235a26b5cd7107c235ac89b833307c2429c0fb822d1ae604a48f74d7387c20f7c8da85b30072481433986970d3248048ff827504965524bb24d7187c20f7c8da841f0b2216248f7842d0c1647f26b5c3e107be46d463082271ad347f421691ee9abb4504210912c9aaf0f841ef909f027134f61c994129a4b09247bd4d219a42470c211921a9a43109c21091d09a3b487c21091d483c700e40f14c8f8b2e16442c4859b2b8e27fc3138a2e98c30f841ef8c611da23b842108eee98c30f841ef8c61085210bc8da4c6187c20f7c8e1842523dd309eb4a902e97c3156ca8f49f3883e27862c885890c1521fe2189632908b1564a41954c90871d94344483d811a114a3d0c3e107c61e82408c3e107be54a23f9c56f25611fa61f083e301de12a23d0c661094d191e38892b08c63136c1fa458d8b061634323457f8e1e15fc3184795861209d40ff476d87865d8a356c059005a1e52355c5a90bf918be1c686290a961c7209fc475027d186e34d8215177d184612695468b6316c416a83c32a5a07722f7c5ad2ec90abe21082af2ca117662d4942e8b8f184cb56864287e700e41f945c58bde21122d1c8771c8d15f602b81272a8d15ee02b95468a4f174c093868717c1103e2a09374881712940da44099a760ffe37d8d3d009a34ca18fc61d06ee0dac1338d4708ee09345e442ed8df638a40268e1e832b1a5cb8d41938e261c442f8831f0de1001e0c98195000d086e72386fb1cbd07be46f8627118507b602b86790246435a0e6c1632d2e2ad40dd8a5083174df4697842b1c1904367098e0108423882015c67d00ba435a014c4090052086c01582ed0be65e0c086818b13e634d20c5c431085a34ba086cd291c0210cc6fd402b8052043401582171bca06340e6402b8052086c10b802b03a20f342e28e212eea379a06ed7771bd100ae0e68029021a074401585c5079a085c6f281851b1a062c9858d76805707340148217043610240e8802b01ba0bb42f983cd2f0616840f481ef07fe102c34085fd10924ba40f68de3030a362a205cdd71c02363c093802f08e6015475c43ff80f2102c20783ff0a4e37ac6f18df11ae61a0496145278af6049c3428527102221343ce89e08af754cc6eb4527899211cc0c58d74881f01e420585410c3a14ec24a861d06d60dc429d83cb0ae6069c28686a117ae5cc4b4b440b87c204f4012837101ea06d2176c1cd021a00a410b818d1bc907b6017934281bb0434014821703a20bb406e85c708150376176802b039a00a410b840f0b8207bc0f68ded1c063764726977910924ba406e81851af621f46c8440f85da0434014821703a2102e9ee83cd8e2a1c4c1f0861a85db0434014821b0e2a1c4c0e88e131c7e0f842f983cc805707340868029042e086c20487150e2607442e5978300560bb47098e3f07c20f362e0859e85db00a410d8217021a07342e597830812074401582ed0e2a1c4c2e683cd0b82167c1f084551c2e27a434a8e1c879b5db46f642ed821a1c542a0853b03a20bb434385cf1ba2377c6ec83e10b821aaa176c10d0052086c3898dd71c2638fc33f83e10b8254d4720402b80561a143408dd68057150429d861d092a172c38a871305da11cc015959d0b3e0f8422a89da85db378c70087011c0d00ae2a0853b0c3a12542bd857f005e11cc9ad87e910aa203c31782ed0b9e0f3470c8e5d005613f471b43cd8d7a1afc62242ed9bae049c26441cd821a00a410b821b08121c5438981d11a6a349469683e10be607342cf410d821a1024014821b1a6a085c692871305da1c043628d3a85db00a410d8409021a34d410b8d25039b1714bb5410d880a00a410d8409021a103c014821b021a375c38a8713039a0f7c2e3903f1c820bb43f9880f1c424e9c093830388de5502176c1cd2f06172c2be41cd8052086c0868059080a380401781cd0052086c6eb81231085073602c876d26ae073472285db0819073602c802b09ce102a086c029021a5e0c2f881cd0e021bfcbb98e5c839b00a408697830be2085c8868df2821b10ac2e880590052085c17683cd1b9a378c6f8830303d6079408681cd252d04360178849109a4ba49cd955d010611bc0808119021a351437b8d5c879b0bb401483cd1c6e06146ca86ff1cba0ffe280802a879b1c4caec43038e261ab2176c029042e0bb43808de285db00a410b842b0ba2016486982ec80571c4c388802a85db174494b8701039b19cc6f7402b8be21bba014c3cd005207346da802b1b720c0c6dd977f10924ba40e68029081234840158db908620f342938dc701ba35c402482ed02be04f40c08d84860736fc2938dc7009a1bec6e4404d8e261c442ec402b839a0f34014802b1b760f7c0e885c70a761c542a086ab1b92149c37d8dc6805707341e680291b6a10246908dbd0a4e371c2d2842b00b25e0c02683ff285e049c6e28847109a17a49ab939b1b9220f40418d85005642046b842ef8e261c44b2541cd85de211c9458409079a073469180290a4e34ec37d8d3d1a66) (q (ReplayFast.packedGroup 6 0x64388856111a609122b0c66f13d216443a780190dfe1584641868a8ac31c442b046ff835609140d583df28a222f2337c1ab0b221d3c2cb85890c8a190c4ed8c831179164651989e8848b1f044f240238046091493086fd234d091637d87012361008e8d7926b0dfe497a00cc9e9077a191c3378245004600642288011003e28744ef95890ab60344b1d85911ede406c0cc8a2e8cdf008c4f484510c8e15bc3a742458032165c2c486448047320c4f4824500325a2445e81ab0022008c0ad85970b1219142cd86470ab616447b786c5203648cc0cc89088ac315849584591926e28e44a7862b141109164f4801f0b2e006438883b1072a16441bc866f048916464f483b10046166c19189a8803300642c889e90cde114448c89df03561c4495885891a420ec446985970c8635c40d98d8b2602166c3628d870fce0e6c01189452c1e0b2c1bc8255027236440e2877a9b230f841ef9233229247dc8e591031b1b4f543c98d6a9b1705d428d4d87804600440cf815f069e57549e34d71818204dc10a8223135134864f4891913be1d3c519c451143b0ef40d995e12b0d246650e891913d211445198a29145e1c442cb85890fe6191c2ad8643191e06fc0f79236991f06e445c4a33946606f40d54a33913a07140d54a2f913a070c47d4a298726496a50ec7c113d1246648c87e911b306e446c4a038052098a4f6c3e107be473c8fd8423245d27a62cb859112912786014837706d6098a4edc3e307be157c066849688a316442cb845112934574338468b8b2e16241ef96890c8a1262228c68b03561c4422888d311ff1fa445ec1c52e2d114645e8a030c8e0ef434583e107be114c228822911fe26a44a4874f138f0d1c8cd49a9872a0f2a47fc6470d16158245ec68b035622f44e389e113b627a42cb858913da190c4d448bd93c21a2c0d5871111a623fc0e087c11179280e34581ab07c20f7c229808d13cb280c4f24a1181da4272501c4b71a4127fe1c194e6938f1fa44e349e5940612e43f488d8938f271c46c84bf13d1271e26184bd11792706ba784b72e9526762158ece930f0f8c1ef86932af1251620f89c69227070446f4739a9921ce2469c55f256120461db81b32b0e0c841e943e586920f3a0d5ca2f14221af42a883e513822044469873f146606ac489887b110249ec40b92af09c22874295951d205e2672489c3e513820ebc5178a110aa21f8c93a898691a716242cd89130d8a234a489c8110c8e1d12469c3e513822514489839511a6424464785970b12190c0088023003e0064b378a2f03560f7c50886bd205a478c0cf8f8508ea48ca469c3e5138220443a28711145228bc4a289130b2e16242cd88d30c8e157cb358643191e284436284bb0d7a48ca4b4c395294d20461f289c1128a5a0448943e593ca0efc1f296b10f82234a1f2ca2f0706279432385451ae21c6c4408763102e06ac1f083e514224abc50e951d068e26740e195bf073e234c3688d770a1625a4408852093cb27940e188d293cb28cc1d18d7113fe261c1df858900460064008859b07be007c5178749070606ec489839921222844362966f2b0647ac44383e90ed20d1c4f283c5102225a26b8cd71145d25a64ff8987073242442cb85910b12166c514864305520a8cae4896901824afa6c2c165031d35761f4913293ff284451786c30aa206ac1a1958328e2220415c8817133a4abca8e8a1c928b25144ff8987069a267415c8945066627fc4c381ab224e28ba4a2ca2f13fe261c2ac838703561f8c442876703360ebc1e58393128a028c64188d2835736140d588d3130e583c0e189c0835706ac04689e5138f14844f041ab8356271a4ffc1bb2c1e27020d5c1490b2e16242cd83df1b0e234c0c38a1102a2261c1cc81ab13fe068c0608d5d0c963b5426d86c51e1d06ae2af80c30355361e0c38d850b12166c4c38189038627045178a110d8a0d3c35e8ec8938f271c4894d8582a228426b4c3911ad106962af81a49af71af46bb474d8e9a0a226bbc383291935d61c492b9267935cea2093c69ae31af45084d69857e0d2417e4d5d945e18b44a24d218986230a4e3c14d1421268e37789a2929325244e649b7a66615b24a4c9490d1627042af81bd11f525263458949138e165c2c489af0c86189c3a7924e92931a2c2c4859b136e273436286bd0f421d24929468b8ae61a2c4a483e10af21a5c7c0468b929216442c4868b0c1520f648c84bb11391a2e00885730ab6007c41e855d01a2165c2c486430af21514aa183e107be114c4a4859122ba19c43a08227042a357449b921d0d16217c93e954d12121c5a345c5792a8616442cb86710e82193c41e89490bee348446c92ef0d153486aa1864f129217dc69081290d15357646f89cd037e247a41ec9490b2216241f083df107a182a690c9df123206fc4e38d1d8e8215e24efc55d0c8d26a6313921c9293277c4d487e9129126a61f083df08a125264f088bd038626a249bc937140618b44a449378c4e18a449b49df93c2165c2c483e10b360f7c22885790e8627b44f485730ab6277c36289db0c861af4313923322c61a1c92c4c6187261cd24f9c3ad26f515d62ae857493c331841f083df1ad234841108d5d13c2439c4f997570ce6348434b86991a3a4ed48e94d5784520f4a4f9cd6907be27cc69049e187be35a4690841f0b22) (ReplayFast.packedGroup 6 0x20ca3aec2ef1c3a10ac0148db3005a17442d487110eba21dc370879d2a6e4d649a848779c221b6c63d479d848e17dc10d842b005236cc01685d10b520f640e586e10dae54dc3f887f5261e4f9442681e10c461aac1668e550ce64bea3aec71119d61b7463c470197861b745d146f98e264d022d1c2ef1c3a3784008842b0ba200a46d985f70e26168c355821b0cfa1a0c72d83191ca9168e21580291b660164016884d2736020c193c1271c55083e73082ef1c3a17446f085a3064e382c1078e2a864f17dc19345a385de38742fb8423064e382a195c4271c550c9e9d2821a864b562404742ef86e206cca058e3c841f00a46d983710d0e04fc6ac9437036901d603a8df5041e587c73086fd11de397a107cdf50e22391c38088772cea397a03ac20f05de387484680751c8e21dc27e8e3c80eb083c1778e1d0be601d41b883751c7a1efcb9e832a85df004410781d30b4637d40148db30e2a0ddc389836b06ea0bbc72385e70b3e16dc2dc85b52e0a397c4cc8e551bc2098c16a824b17310bbe6fa85a31a7e23ec107832510ed083e1828df5005236cc2d18d3f005a0dc438883751b960ca419387731c3a19543cf930f27f6397c71e879d0a0207849a385a91c8d01d66fa80291b66168c69f802d06e21c441ba820f060a01d41778dcb064e05dc03b8e1d0caa1e7c98793fb1cbe4d1c3ce96931c8d0bbe105820e80eb0dc41ba832900ea0caa107cdf50b4634fc38a87130a7e0bbc03c80751c3a366437c8e610a260c2c2748c75041e2664215875d0b72391a37cc7130e22591a177c8e91cc21be41778e1c8df3372c2ef88e91cc237d40148db30b4634fc01687130e2238f447f8e5f27f61e4c945828b28ae366403785011ada1be413f85e91cb523fe388967491d3372c0288df5005236cc2d18d3f005a0c24759879f261e4fec72f88ff00ee387447493c291ff37d42d18d3f11f706146cc48e9a51e26622d1ce3d0b4623a4110871306e21c441ba8329064e178cbbe48ef8e2623ba474c5a30e2623a4477c5b70d8923a6b0f8e611bea1bf472f45a39bea168c3cec0291b660b3416a86c91cbd168e7238e3d0b460cbc70e85d1005236cc2d48de111d24e947058039084607843cc930f0fd621249ad85fd0f3a11bc33993df1ca923a67238df50e02397a472c03d2699237e66e9419188105060a092b306ca069a46cc55d26e24ee40d948d3aafa142425648c98936560498348c38022099c1318095260922f61d8873a91730e3c05492ca915f0dcc1b482f891530924aa548a38e221d1a05fd0a1027102d600880b5017d227600880bb217520f641e889d1ed611cc7b0489d88ee11e48e1483da43a3dec23a91d28fe71b6ca8247e9902e200a3d0c6bd0aa2222237fc6bd11111a2e1c7819a8cdf1594a4e4647875a4b422cdc0c104c1165e4db94a28b230d143844589a5d251ba228c395227907be1278249228907260148da6835700a409c824b1ba5007e1bb8a0280230044aa14019884e10cc7664011839206ac0f7855d256215dc0e481ab03de15741b581a90fd200a41bb80190022007c34a826317c2034a1f0c55109a20544a5843df876a06ca0f7c1c9035607bc2ad801917c21a542bb41ef83de00640e481ab0e86004400f83df07c24c4c06b43e1803207240d587430b2e16241f0845087bf0f7c46181b912050f7e00c81c9035607bc3a1931307be07bc2cb85890022007c06b864b08a200640e481ab0e8616242cd83d30d4208a4362849311be228c46480a90c5a1af47c24451803207240d58743026e0f4c1f1c2290d410f7e1f18019039206ac0f787430b12166c1ef86c51212499c8f58473247d0f8e00c81c9035607bc3a185970b120f86989864a83df07bc47d87e9191d07be3f481c3037622720e4c7e92e3a07241f0856503de193c1d783e313ee23fc4d4834d0ada20d493d872d07520e9c4ab43e38cca00620e4c7e90c9e0f842b281c9003207bc461866511520ea4396888d24fa15241f188b9075e237ca5f88a307260f2c3f1834f115d0f8e46f9583119107260f784b907c607244d743e3897207bc1f080190cca257c327856507521cb4446927d07c627dc50483af13521f8c1a7897a87c712e40f781c112050f8600c87a10fd207144724245a32245d4211918283df07bc23780190ce60f841f183df048a261cabc869508a109160de82448ac3092c2d84451a39e47ec91789ed0b4e174494b92d9108e000464642858b4e00e496c4245923e152c00c87a1124a15940f782450c3a18fc474838d27661c72122c3df0932091406288bc848b1fa4b4441ef87c60f7c0f784952af21fa400c87a1048a23940e08924848b5c5c2a282450aca006432783e103822424332943311de036c1d4872d111a2244094927d0f6e0a1438d42459226247a0f7c7e90032187431f81bd03de1a54b408451048a237c0e489cc848b152c122871c88a30f7c1f180190c3a18fc0de81ef0abe125c05086952d021e8443d888324f61eb4228895313aa52ecaf4897288a3006432785650e5a0e8c1d4866512b909161c1838d126107be00c87a10c9e249448f88e90aca152c1c686650e3a23bc43d83a928f5006600c89e90e22114412289df0ac22f841de95890fe658ec2c888d9037207bc464814d2061164641e89028ac3165c2c486430ab6191a122c9e90356)))) (q (q (ReplayFast.packedGroup 6 0x23c6de810104ea0ac20e4cdfb005204e438a87110d2a020c69784310656091c324966110ea11bc1368e2728de1f9494592a903910cae2188695005204e401c87150e224b74419846f0f26171c321928b04da16f495483199c4e072637d85aa81070c6401483770a820dac29d832a80570bbc03a802906ee15041b5853b0056020c0e4869506320cae24b953e8633086c1bb8371063210fc18fc03b28c10c66388832b2cc1086e036840e839310b40e4821b063107260e485cd0d0e00a430a8d41043700ec1b89463036907262e6842d0d0e1c5409f82850d5611bc424930f2ad2091c32585bd039250dcb9441c98b4e00e410d408380ea0bbc015842d0b4e1a1c014871506ee15041b5853b0106125c130864b0c9216f434a81c9005e0c642e68f950c2a21246a0821b8436355218cc0291b5a04fc6a941c9839234e2041c01100ea0654177802b085a1a1c38a85410e261c441938083039234e434a83190bda34ec14683ff095107260148d1f0072169c38a85cd1f2a0a14424846f25d24c3c1f9956903c2091c32585bd0d8234ea041c075032a0bbc0158327085a1a1c01485410a7614fc0178127063e125434a8dad1f2a3ca44269303273617cc04181c900aa5cf46c14495885a0dc4ac48ac4863f049c03a8195064e10b434387150e221254562831f0bda0a3409a431f8a820c7a24ac687024e2164017842d0b4e1c5434a84950b9a3e541428849109a11bc974930f27360fccab481e10106091c0a880550c9616f400881d30a8212ac04a849d1afe36540218004893b4ba436083f2892b00440e9854106e2385c1e684ab0b7a025472b87ed1afa010c00281b2864f00a4117431f81de12aa015c687005236842d4802b0492351c18f8db9064e34a4219802d0a4d0c9e6dc80291b4216a401d83272ec2518c6af4327807636e471c806d011e04040958d5f288a0efc45186952e510c7e18f821d1a510c7e0148da10d0e0dc409388591bf242340da951d093900ae0148da10d0e00ac6948433024e00b441987970f7a203c15a81c7099900ae1bb836b00520c7c1308da10b521a1c01d83271c0a08746dc954f1bf201b40478101025600ac6af432786ee0dac01482610d2a0cac10e8326865700ec38a87110ce2171c2f5938d018a50d2193cdb9005236842d4837706e209b414784a51bf238e4a11431f8d0e1c541bb83710e220c7c69483271c7204a419585eb0d2a1294338843f843a0a3a195c21d1c0a00a46d0837706e236e41488275005629644548d5f0256351a193c37706e22efc34a821d1c0a36e4148827517150c7e0148da1086600b45df88330d2a4c3c70288490b9a1aaa177c19500520ddc2a0836b0a761c44131849505de37ec6d08e011c061a1c0e585ad04960c7c5e08bc3177624cc31084771a8e0c9c1178d29032600b470488330b9e1b4c3af4327843a0c9a18fce010052380c6fd86870a76150424a837706d6098c2198e392ede34a40268e090252173c1958d5f094a4e6434d831e86571a8c10e8db8864f4e646dc97611abd0bbe29d8541092a065401482ef065617242be843f0b4604e4713832705da38e22d1c011087e1a0c01487150e2611cc2168cd5064e275c34d8daf0b3e17a437d8db0887f0044014837706d6098c38a87131b52388412584730d0a2eec5e4893508421a6c21f859e8afb004429d8541092a00a41bb836b04c61c5438985cb0b3e15f46d48e21049611cc49a457d83a6173c2e985a31b7a11cc4eb432b832a0bbc29d8541092a00a41bb836b04c615f419585cf0ba6168c2d584731776092c6d881931b3516ae71481931b79168e2168e392ede0134714457d80520ddc1b58263032a0dc46d48e21049611cc3428bbb1792108434d840b1c250cae2d5853b0a821254014837706d6098c341832b084610b42188139035634bc01c88330f261e5c94588550afa11e46a593991ac61c3c10e8dbc8afb06ac9f8821d0d6a1c3c6de432b8d0616ac0148327027211cc01492d9006e50046b743278d0616ac01c824b0c750bbe0148e231b5638fc34380390b6610b41778327252e2124987957103c10c9e2e785d30006064c6e142ef802238fc01487150e26172472682ef0b96174c2cf81d31b850bbe0148dab0b6600e494b884904374ba498783f30d8207820cac21f0329083e1268d40832b01d438a837706e21c440ca820f0bca129434b828f0ce1083e193802906ee0dac1b8853b0e2208a4107829104c6375471a802905de369c6df8d33043638ca177c029027236f4711824b04ea19e45c9892705dd0c9e3bf86ae85df1814b52421b849615f20cac075032a1c542a08711094e17844a4420f8d324cfa055c5df00ca54ba03ac2ef1c3a083c0558e4700ea08a469f84291c55083e0558e4700ea086c00882ef1c3a02ac723820f0e2a1c4c38883271cb617846f0832b0b3e27bc27387130e22268a195c0291b6616e42da8e0b1b1a3952193c2ef1c3a506c6f0421b843e372a107c0ab1c8e0bbc70e8075005236cc10f82291b9634fc6f0848d005a1fdc3ba83272aa502ae71e82ef1c3a0cac03a820f0326372c0148db30b520bbc70e80ab0bd2396ca9c8de0841f0bbc70e820f1a7e10ac0148db3005a39842e885a90bee0f640e587110b46372c10d875d060a1be432a8e111caa1e7ca1586db0daa4c3c2c08ceb0c46) (ReplayFast.packedGroup 6 0x560a02ac07500560374029802906d60dc41ba806b00aa0f2c7c393ff05f201ac01483770e260dac388808f0412081401d86f1132a09846cf8df31b9a3514124870080ab17dc13c810d00825dc402a828d291e1a6a02ac27906e217dc08693a500aa5dc4339802906ee0a5402b869502220c0c2138de70272389c04185b0860700a46f28da31c32158470a42ef8aa252c213cc5f306e20c0a06ec05300561c5417681d304f2356c06e85c5063109e617782ed03a6014c0158dff06320f3413c880d109237547ca8e35094a387c6b28687022a132406e84730b7a38ca13cc0291b4e00e42d4930f2ad2078413c85bd1c66092c6ea43198e261c4429f8fa11ab50bbe015805305da0bbc35980dc85df38dcbb7801103a61c5438985c30b3e17c46ad42ed805600a402985f7045909e66f482d51c6d086e10d82791736189c5cf42798c5a18a4624421b98962e843158c5c832b0044b72962680a701d4015805306e20dac1e585410d5e0654451877f0d2e129a107c5b50c8506ae01e887c832b0dc41b583cb0a7615cc28641938b6a04fe34c864480a700acbc38193031600a4116803d00d6023c0298e011bae37ac1e1837106d60f2c0148da906ee150429d8e212f1e04ac6a68261092e092423a8bac80a7375c6f583c306e20dac1e580291b520dd4029833105f62e5c0ca824b027d064e0148da91bd6062cb59822d00d60b3416981931af106561b5853b03521b3c0c18d8e832700f41b583710a7606cc09e86cf011e22740d4418b805208d209fc2e91c7d04c627f81b2809b01b4a1f402d869e1b22015c02d032a0c9c0988075032a00ac016804d0a8212ac03380ef011e36d46e98ddb008200ec6e795511a8504c60ca802b1bad01366eb8dd302620154219842d1a4637546e7804d274a4e0a098cdd7005236746da85d31ba61c4c0988dd1027e1954708928b09ce211c9fa86ab1bbe1a0437d8dd90916377209fcdd71ba604c46e880291b3a36d43898711060a4b246ef86fb0dc237546ee848d045e1fc424593a525d23764b288dce82630dc4205402d805a0dc40da837104f20c740d9402d8056065401697891bad00b60ca802b2e3600a46ce81cb1bb6375c2e685a91ba604c40e983cd043a1aac6918849261e04fc01681e11b9e170c2df8ddd1bb21a6c3078ce713ce1ae209fc0291b3a1aac424930f0b5200e496c84731bb207842de8cdd1bb9043671c810c8263375c6e98433043a348a02acdd71ba6109c6e8402b80560154098804106e20c92098c21b00a9015e6b38d63084e358202ac02b00a6065403a802900aa015c098813f027243046d48dab1a3e368c0938059109e009c9c4413f80521c4409f818b178608bc0c98849108e4c3c9ab8833000200b49e28d2c8327064c7118e0d0d06174435541938d0e176435586d90326386a09fce211c7e34d470981270b5a10a4356413180a61c542df86450d2a5c6a02bc05300521c5402b85bf05d219143398695026204e468f8da31a8251a46d64131849235346a58d1b1a92049c42c40578052020c09f812700ae36ac71f955f1c29015e09f8127041e011c014824b0d0a36a46d1805927110156015819500ea00a402a8057027e04c46d4824b1c7d04fe0148d1f049634da098c075032a00ac02a805701061a1c219812702625cc4562413186e2102c34d40838356388a02bc4050052020c09881391a5e00b402b8832826304a4041802900a60154343813100e6129434d8a6b045e17cc45180f1069a4c02098c08300a60154098832700225ca438a8713207e170c20441318d0e10cc0938bbf14c24f3434d4083810601540148da91c4238fc69a86850b5a049c01693510f2e1ef440782b5077e4e7423784cb0ad21432041c05500a6150429d849b041e020c7108e3f1a6a35343428477024e2f2453181310d35020e02a820f0a76150424d80530052020c09f8d371a3611dc17689350b860f34117413f8d0e10cc093813e85db1a1c1078029024204fc2198408841f00a4176820f1b550bb612582491aa104fe30d813114c1020e2028029027234bc6a593d900af1e4c94580571b7a074c1e685c30631015e02b876e80ab014c01487150e2616fc322864b2e1608ba029c02906ee0dac13082e9003d00ae008819500521c4c177802b1b52388470085b30106091c09f8d35085e049caaa86ad00a2014c02a80571c26359c6c78dc1094a0c740e985f32602390431b80f10cfe2b1209fc37706d600a413082471b5216cc01c821d1b824d443c982ed027e384a176c42127a904fe01d837100da023c09581b4810706540158e011c420bbc03a83710e2204fc210842f1c2634d4716806d01060724b9482ed06075cf40d942ed8a8214eca98831f092d072634a966081070ddc1b881c9052a1a5404141c986ee0dc42529286827f06540158e011c420bbc03a8e2d0e2204fc339867f1c824574b30413f86e206cc0da8129005236a409f8d4d00721c441818e4103920bb4237858910190c0e34a96611f0e2b12176c303039354c49cc973d1a6a3ca4709402b85de01d40148715005604e46fd80390b66072471285cd0cfa0cac1768f95050a2124237930f0c9607842de8cdd1c4d0bb671c871305da4d04713432b8cfa00a409c8dfb00720ddc1b5824704c220cc3cb930f0f7a21247ca8e39086234bc01d806d043a)) (q (ReplayFast.packedGroup 6 0x64c49682a3128d064e14d829f138505860b081930ac2410a0c9c30f061643320b0d12506164132057c24b0e39020e1d7858b0b3a02bc388836b24ea1b1c0b0808307a21d14339866b0056107c2cc81d303a236bc6e38ddd0492092c6aa8e4d2dda064c23784911c86381c2e98284810702bc1b583d102c249d42c5859d015e1b1c2cc87430c8a0f8c0e08a3501061a143358ddc87c7162c2ce86c70cd639320e0c58b0b3a1b1c0e8862910ea36bc1258ddc82c349d42c5859d015e1b1c2cc86b51bba397c0b087430c8a251c72686851c4d058693a858b0b3a02bc36386b512961c444a88e5f005624a44a087450a96159430487e32d6621ec1a6927b205e24aa057c58b0b3a02bc0e0816107c64b041c8839507921b1c26d866b0452187435090330d5a052c37c891487c707540eb860d02c2070405781d503ae0de430e83c907c6113226dc00f00420562226c3c9128e162c2ce86c70d6a45bc341822924bd05860e080af0c3a164c2c5800f003a0f2c1ca816112965acc26d89470c4e113449a44db872224a44a5839511ce5acc0e981d503ae0f4c85b873f0d2e250495d8951052221ec2b2892724f60ea4a51872b2a0e24aa0b0c3cb038202bc1c8839509b618a42ce96b32d3205842c9858b001e074400e88750c160b5c04680ce82c31674b5996990bee42dc0b088f1121e228c2a5973511021d8c2c841618d5e05844c146af801e00840ac81bd109e0d140a58ff889b7246cb5984db216e06f451544db8c3a164c2c5800f003a28d43158a05089b182c046844d019e126216bc2d7049e093484942d79e72092c7a641c1815e070426d83950722162c00780210b3a074475b86c705ae1ad43578fe104963fc2357c6af0496061c75046af830e3aea16bc1d122de432416b903289b707041e842d784961aba0e0c1d503ae0de41e496e482c306f447840afa5820e441ca80af1906162c00780210b3a074400e80cf113222ac44f8eb70d8e21340a58f2d1fbe09247f7413fa13244841248f58815f4b041ca800f003a040406781c111524b041ca800f003a040406785990b16005c32296ed02c2047c249813f225602bc047413fadda11bc2cc858b0c8a19cc16b813f1aad0b5e0e881390b6600c40e990d10202003c00b91430ba6240c96c416183a23ccc96083950722162c00780210b3a124c474941526d23d0c0b086cd1e423d3426d82d712f923a634a8f4e83834b041ca88e9001e007408080cf0b32162c08e812911fe1914b76867308de124c0e0869311f63db2481c41f011d23ee09481d3023a3cf42e981d1027204040078017011e107c05782851ebd070609481d3023a3cf40ea82911ee209d44b281c111d523a6007801d0202033c47d88e911ff04740948f6e91f716642c586452dda23be3a1975891d3003c00e8101019e22a67a5811f2289228e35f891a911328ac314894090ef07540eb839306f121d64c486bf1469213e4c186bf1455213646d86bf11551fc63f881c7037a23da3f8c90f037626f23f6c7ed1d86062473f47ed831a061c7fa47e58fca06040c38fd48fcb39fc0bd8e908f3b0e4c00781d503a20074ab397108f2b052c482435d9106221c3d687692d220d741e247758736034a3b7c1c3037223da3afc97513865ad44d5475d82ca5a7a38ac5990b1649c41cd86432e211c0615382ad128d1be648d862911cd1b5637181188d9f05340a888f08d731ae4367900b085e3ff2367c42508523ffa35cce7b1cf2108473e46ad931a18a44c4466b8d5a19ac4c646ad8d7e1ab235ac9290d7e252a357c9290296239a356c6c1142919ae35e897c82330ae4b644107840a4c82081c103020e398c73a81191e39199e05380a51615196e57686dd154918ee037807728650ddebaf8a6314d6189c5364319852a59ec07b401f80520ddc00f82610d2a0c6231bc01300120342309c70b0aa21d422e6c613192217340e38c6c8c6b03bc0d84623877a427418f84632565186e1dc859e8c2b153cb2d46138b9a31b430981c3154d184e2e68c6d28ea2e9c64b8c85068e0dfcac188871f0e1da45f885f185364d8a2f6c1492b3117663a385768bab1b0444445cd933e173c2e68c908b9f0e542ae84470b52069a2e6c1c519062a9a2e2c6c109c116c637586e700e916aeb0d800d269916a6b70850d2511168e3a083b10e6d167e0da80050365162635f83432e89096e335866700e9095e12b825b06f115f62ef95372716554a185c30b060e43622b0d04d061240ea29fc427098a4e149e2450d812a010c00244cd836a0d940d444c980ce04ac9ff449d8c2617ac03a44978e220ef4959449587f2032424b448d89a2158c27640118baa1e52002c011000911a600895d688cf0044b89443f80225bca207c0112bcd0b0e00882c288170044ae04409802257721ffc0112b650fce0088f9686630044233432b802211a2193c0112c510c9600895f4863f00449b740f7802203da18cc01128790c0e008863685f7004432d42ed8022548a146c0110c6909e6008949a84130044a07418b8022442a086c011284d03760088f4880eb00442cf402580220092015c02b05d9015694d8aad03722d0a029c03b28c500ae02a802b01ba00a41b5837106ea014c17d858f2ba24c04a8e851c80a700ac02980550d920dc43f7934b2ab5015602a80530bee00ac0c54057ad3a) (q (ReplayFast.packedGroup 6 0x3fe462d8350913f24c41d1889f0ac22382498c8b513a20ea42b08958925b5324ac2492b854e007a494c1d503a2501c0414925838e2492493c92d139218b44d549259456250431689fa92430e64848491f91f653ec1ae40918472593a018c0910061246e061855f123303bc26649158f821d2a489c00f0042057a485c0ef121522264448a24921f256449689c9135608e41c6862d26ce52fa485c635002e0084256870109fe425a3cac39b25811b162c5800f002e167400e86c5087e1e52377c54b27664cf235ac55d282e27442c9858b001e075400b859d003a242c45486c5136626e437785510d7a0f8436d89751cba0e64205839d0d69242e4e885930b16003c00b859d011e2694040890b2a3a1b144d989910de21af436e8f14921726944e88593002e16744dc841d0dde1b6c77c8f0b084e3baa484d17f234610b48cb47758aba003c00e81a70eea42d2482c64f2c45240e0e189c891ff220444387c50ed252e247dc34307064a849a4835b2505197e0f4865e91e31b6c8d5947691d708cc01f822c91d3108497948e7858a051a46ac5ef04965522462c54b0d7e4d843f148bf868a1afc7448590917300340048178915711dc2d681df2b5e5d6a0f7c1ef1e8922962b3971884af00a412b44958abe1252318c557117100de01b863090ff10b443f47f1866e5d1a31cc5cd16790f360e983cc848318e41204251870a09423afc33923c91c663f795ca85071c3414146ffab5a584a323d5592b35119e1cc84668b230e1438c43c185525b6a1b1c5b506c50c9619f903c859f16d4931427183ae0c92137c1b30412427200fc26f0782074c0ea82cf003e0d941c9839b28f209c200fc00f03aa00840e882610b220304323801f114a07149df89648c8f07540e882610b220304323895903862292356c6ad11d222d2323c1d525f91646b88863f03aa0744130800f003a03442c8856104e1164600780210b22007e88983ad003e239a2c8c8eb037a25941e8c74326250b3e13783c10e2a0f4405682cf0b2223ac0dc88a48b231c5432343d18e2a0e4c167d52504e109de35f923284e31b344ac426f8782074c0ea81d107a209dc37f859b0fe21b344e188f7032202b44e4837b072e1c2c2ac85911156085405080c513561d7c313887b110a4454863876704de09c40cd82cf0fa522ae4e481d103aa166c47b89c30b32162c30e86432a9a21ec93d9759137a1f0433789d08fe307440ea83c10dfe166c1e887f1078209dc37f81d103aa166c36686730b16003c2bb81db07820f444d981d103aa1bfc2cd88f7020209dc0078021056a1eec987814d02b63f84ab490088dff09dc1e8858b0b3a1bfc45a8129139226cc36286bd247d1bfe13b86ad29ae1b3213bc3d104ee1bfc45582a10d9a074c007801703a20e6c9389711089a22fc30e869911c2236c2aa96d9045e21ec93d874926e2023cafe8515119522ae1e882770dfe074c0e889c90ede0e6c9389711089a26ac34c89d10aaa08bc1d48749089a27444e4800f002e1ad4047476f8ede22d237fc26d0dfe270c45588b484ef09dc45880ac84ef09dc458c3652b1109de0e881d50b360f442c981d30b3a5c44130844d0c3a1a64458839d076a1b3447b89d113922644378954d0dba21ec93d872904ea09dc0778f9c9163074c0e881b5113304ac11743d183aa07441c9971104c2226431f83d126261a640ea81d7116223541bc48b183a60744a26802a87a3187447f800f003a0344a6c83d111b6238445896810e86233c9d888c487a304a41d783d091ab0f1cb5943d183a621dc1e886951c4a09d46de489987265c4430e88ff015a1c5447d88992a9a21ec93d81b929b2235447888e091ff07540eb871107620de247dc79d11b60a9451a489991321e7415289148dff0a8415188d48d6b15742b981a70a2a26cc0a486ff1371191e13681d3001e07540e8864711ce0e4c4f989e1005609847c1841f08de124425281d303a21ad48578d9b25ba36e235acda325ba37e22cdc39b0b350f06041892d11f60f048ae81930d6a071c306855d282e25444a588ff127a1b6cafb893891ff54744959669127123ee04183c3125923ce1d890f4815b16642c581d503a20984ab59710806300c4056935090ef21dc04148f1a99a22c2474c1c5137909ee36e827a8777074c0ea83ba91cf0eb443b48ab855a0a944ac48a98a2a15ca178c2f106a1228e05394ba913f0e8c1d0897090eb1e9c2a143298dde0ca22c8c6cd12e90eee1dd85908a231444ad147958b16003c010859d03a2056caed471da9de15c2366c1bb0d99041e1a581068e0303bc85246cd877e074c0ea801703ae074448d8383068e1b3449083a30e02242ca3b87e10db6223c3b187050e0e1acc45185f70ede23c444c8f8711d60a6c4738397256e4f1c1178301069604ac98c81b08e031b34490891b068e0e0c4828f110dba547447946cd877e0ef43b786cc8df31cf4ac246cf81de425a366d58911311ad60dd88e68d5f14542bc46ad8386071c46746a185725aea331c6e10e0918364a0829b12c91646331829084ff09fc13b90d08ac3074c0ea83b92955136e2c9858b03a6003c00b81d1011e182c117444d8e220ef496043e39fb63c841278fec86171b3c3ca897c850b140428f41c183821c0444f82a911a9070645a89c3055624b20c9c193124e2564154896a8327) (ReplayFast.packedGroup 6 0x136e26d87c10b51136e26d86b50b5203bc362851508263f72362c4db074616a431a81650d8a2884363c50d14191b162b394771d4a13d235aca3d0d5b143450c466b8aba0e6c97f864b8776069a311c3830aaa188a2d8c3a30c8916a62d485b111b919161ee83d90db651dc2b396728c470f5c1ed84bb0c4e520ca7345a98b6216a230dc2a126c516c60e184da8b53231c28684db89b616a446e85b10a5e231a2d4cc830b51119e233882109d918364fc94c1127d173ea5f862d1106201424145b18b52136c18183af2b12226a2d4c4db07ae0f7445b89b50b2623e4a3a892f139615441c686bd26f249322c9c9cb0a5e26d226dc4db0b26167c26d85930aba272c454909d278226ec4da83e112ee0e64acc83bb088d164e1eb83dd07b21d042d186d10372536c2bc85450aba241c28a890d2dc20594278881f123a1af440984dc89d7208440a84de89b713ac26d83030372247226dc1b909b514be2ac83d707ba48d435e937889b7136c181892289b7136c29783590b5221ec93d881f06065b840b284f5205e24340ba88f489b70f6418196e1120e1af426d8567121a164c28a88a902ea15e49018f810a6e3dfc9c845a98606493448344eb93a616a44dd86db0ace0f741ec915d09d6256c972888f2bf916a628a93710b3f06e447c459d903e204a27ac3dd07b21b6c27a459b88264fa4b114599ac461cc49c84593882624322c5c5590aaa24022b0c6272a9914d647c87411245149631388448a1b0f5c1ee86bd0aa24de4ac144db8aa2136a271c6bd0aa2137226dc3d707ba0f6c38586bd22ca14d220bc391082d1276271852509c911a615f834b2be6522c01042c5847a0d9c1628263257e0114010446787b60f743a8444d80e640da0f7d70903dd103e02196bd02b510260ea81b287ff0dfcba143f38a9649a4a51429187564cbca78820506e61b44b5c8290878f118c2af819302820dc41b581b3000a069a0a0c1410a8509be421888283fb07f40a5815116a907f6591814d18790176139805d03f9003e007826e8777003c2864331801e127212dc00f04b50cae00785b08653003c3114327801e186a18fc00f0b3d0c2e00785a88607003c2e742fb801e230a176c00f113902d600780b4800b003c002428d801e11a2142c00f2d4909e600784668413003c20741d7801e10220eac00f07fd074e00783f283a3003c19841c9801e0caa0e0c00f064d06ae00794528327003c18f40f7801e03da0c5c00f0605056600782fa821b003c17640d3801e0a32057c00f04f102b600782088107003c0c54075801e0432012c00f00e900860078024803f01849e5401d86ca06ca007c0ad001e008400e87c10106158400f830b0ad21d2400f89c918b60e342a589d10b2616740e886f11322528c36e888d219649f4057401d8042003c0568569010607540e8859b0b32162c00e80d3073242443259167124a249a069c58b0b3a1b1c069916e803b15a4041858b0b3a1d243a7844d278200741cc86c701a60564b5983512a3a147c8a941598ad21a5cad1828522a5034e0e38159139100860078569015a020c356401787524352007c0ad010606ac00789bd002e24ac467401783aa07442cd85610775003e056800f010607540e8859b0ac2064c2ae8577282e005a00ec1d303a21824a264017803e15840c98c5b12161a5cb598333002e0a6cb42897112da2584b348954802f27241c68328801f02b4041855d0aee007c12381c10b16074c00780170042074400e81c911524a64a01808f01a608bc34c94bc839302b4041801f048e07049b881c90c1214720e4c0ad010615742bb801f048e075c0e0937103a6003c00b802103a20074117808f0896111494c80d303a658dca5e81c9282906ae056808303a6003c00b81d1078e157426d81ab0c8a11340d393710aee1834199866b045e023c45486b5116a236c47088cb07061f8235ac90303861ad2335c0ad034e00749d686992e2252f4adc4645815a0e6432289130b1616741cc86c70cd63fba322c0ad035605243ba84630aba0dac1b280210b3a150c46c84d8835722c4056855d03a2074c0d481a70c8a08ac36281ab28951916056808309b61574a0b8101113e07540e8859b0ac206a40509091121e5a1419983c50fba1e140d381492e6201ec0958d85036118360e9801703a208b4115860927fd136e05680830aba15dc3a387c10b3a02b4041855d0aee1d1c22683990e22008426d88a9122613649e78774878f020c2cc858b078e1c54322888909231d3c8b343c78106074c0e883c70c1208bc04686ac878f14848ab86ad0f821d22185c29b06150eee30689bc8617071c4ac41d783820eecb7741598d7e25d2041c58b0106167438a8159069e1b1c123801f03ae19ac8b741d78b16167436381d503a2020c2cd8743078e1e546ee884f038a21320acc08307265c440e981d12c6902b636681d503a202b43b7808312520e4c3ce824704c63444237849103ae0d3c26d841f0b161674363800f004205640e8830b0cd63f7c96e900683af1b34056876f01060e4c89e40ad83a607440eb808312520ebc43b83932626278405692890d3222620ebc6cd139223dc1c7893103ae0ca64c8833f13921f044e886dd1e2226ca0ebc59303a616740eb87c1076a54741a583289263272447b858b001e00842ce89750d8e05641a286bf0296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7439f87e72726157c21b898b096e25e221bc09500de35a445c834f087d10d63e088d086bf068428689be834310e426d851d0af210dc21c852f0e3e06842978435086e149448e855106bd14960d0852f086a10dc2a9835e886b14943a0843709b627c451e89230eea48d431184348a5f0c0c29241a18a4a10dc0d085530aa20c0c48e41a18a4a10dc0d084db0b621d0429789f10eea28f426084b309c61af44718a0b102e5314440877d0a6914be292843708720d7c510852f0b250d7e2c5835f0c8916c62d8857709b610dc2ae89eb0a5e23f22d8c577086e10e42ae85b10e3f24342978a208b63156c38f81a10aba16c42c5471f8ab614943ee8a0b2c8a1c7c64188c08fbb12cc25a85250fba320c47147dd8a4a0ec4b22958911ad16c60c88901096a16c2292c1a1087226ec29288f9032210dc2a9814d07ae0f7426f88130f02274c0dc879d8f8222da3c0c3dd07b61c342b387808a4b10dc0d083d707ba1e742928821102a137c2a889ca8a4b10e40d089bb0fba274c2b383dd07b213b40b281670a491f763ce8437087206844dd83d707ba0f641de93c1213a059433589cb125e15441c684df1026205c40f888109e21b44afc946513891e762ae8437034205240a8959912ed188e93e87f8886f06844da843714321d0426d843909eb14742bc4437886e1e7431184392dc20c0c0b2890d09ea4b94447915d2bfa23b23cec1a113691bc61a287048c4710e42b3859386062432292c3df132510de0d089b50b26159c0c884db2dc2059429284f50a8a156441292e50ffa223c4f5862311ba10dc26092d3146d188e7c395fd12dd167e64188cc8b2710e4506458b8e1a0f741ec83db0ace1b6c41145258e1a159c23344398b16320c21c8525118e164c0a681970b160f5c1ec96e12a3a13fc280816d1166168c47186dd237e3aa480945938b16320c292858b0606226a21ac3d707b210d2292c5930c4614942cf89f5086e1fe440a84e3140d167e29286230b160f5c1ed859f086e1fe440086f1120e145c050847d0aaa285a378c3d707b602942ab847c8b3f162c1eb83dd0a9e1bc440c84df029243142cf864c8de3149431187fd086d149631185930b16136c1eb83db13b227742a789eb0372138c47e88190a4a145a311c5930202136c378871f13b2188c4f3471f896a130450046f189b6162c37881b9277e23f2378c5930b1612d40dc93bf1201164e2c9858b03720c0c48345938372164a2cfc55307ae0f740a684de8b27164c26d88fd0b3e10dc3fc88150c9b2474271c3d707ba138a2cfc4db0b2623f42ad858b09824b4c48b45938606162e0d084db07ae0f744d389b50b16272c2a886bd09ba205c4408593138a167c45b84b5037226b447c957f2e6a24ba2cfc1a1136a272c2a883dd07ae1af426e8817110220743c8858b0b3e26b4a60892f28ea23e40a6838f0e3e066a2cfc1a1136a272c2a883dd07ae1af426e88171102167c29788f88b3f42441bd924c8b271af42a881a109b6269c25984c1135a22dc91a871b11f20dec848458b834210e4a8e89930b1613fc280859313a61c44ac3909d2b4615bc9f6459387b21b748fc458b834226d426d89a707ae06c40d9863501f603d41b288b7037210dc47c87f90aba069c40a827902921274360897688734dc421c4525900a028423e4439834214942cf85250372149497b858b09b623f448094f9122e10e4313891c887317ec25a83d707b20f6c23d880310021fec42f84390246532a292d2f70342136c2c9864d0de2149447c46f1a5ee164c3268d1d1416248c51e84db0de227c2326c64d0af21dd63a18741147519360d089c52902274a2c9c64d0b2653e448b8a370af21d0c2978a128b2706842c988f88c9b4bdc0d084db0c9a1dd4292c9a7135a12cc29289ca8eeb320c26d88bb2a3a457445988a70bf6533436e833f235519360d085a88b6306442d4c89b190623e22c5c58b123a155c50341a1834216a42d8446787ba0f6423341a18c9a14340d089f50386246c463464d8eea19343ce81c311ba42440618365026e00f418f479d834a070c46e47758342281a3b7d6250c151d4684e84a52b491ad608681b08bdb12d421b45b18376241a193c39b25fe02dc0d380c7064d09ee1eb83dd267a1b0c9bc41a184f61ad42d8958503421cf43ba443787ae0f6404084368b6306843ba427b874616c413d83470376070c48388c71f0e51d450b896312760e0c3ce427b84f6070c28688dc84f716a4080855d0a9e0e8c1eb83dd0a1a1d44a8e8f87068e0dfc4d0896f05360f143ec87db04f6205415c84df0bda263a2d4c50d0b5116c62d8876f0a1a28823cec29b257252fa3cac3fd07f60024b9147759426143451b47518b521d444a6476f8b6228323a8d47511b91a3e34794cc8c4712cc25d88ba8343188c0dd891d03421d442a78a168343188c0dd891d0aba1ffc404927b03421dbc4a6862b06fe1dd4266915d01de25bc45188dc8eeb253405094c322ba25ba3b7c55d07364bfc05b81a7018e0c9c18f896f077a0ed451e94cd13411d4626d89eb09660f5c1ed847b08fa18ac05092ff1299188e0dd84db07ae0f6c31385550706539c3118883100a11ec24184b3014223f445d855d12311c563709198886b17ec21a452587ae0f6c29246f18c4e0f5c1ed84b310891b3628a86c58e8e15e22d4c1bb1239) (ReplayFast.packedGroup 6 0xd3409f92fb224514be52783af07260f2c199852f1522052c89382b9069a2a8a297ca4f075e0e4c1e5833315ce0e3ca358aa30dba3c4456b44ed95c214bc27683b115ca167c52783951352504c5718333072a0ec43888ae1213a4f043f78ad70a360c6c1bc85b114ce18641c695a30da23c422d8c6bd0a9649c45668627096e1c5c4408883110a205c3b1880510361c24adf8615298e17dc3688ac10a5a568c72896488b3f06f4570459b83160b12276cae109da14be0e38ab289db13b457345258dba4552276cae1037a293c2768a6715ca14bc2928a908a5f49c456683950aca51ac5518ad729461af49d88893184e201c199814928520f2a276c4ed15222b940de8a4f0a4b0fcc5518511875625a2276cae5071a51ac5518ad7249a13ae96394a289c70e5492d448d82a21712241d15d14f911f63a092f488731b745514435ab461294abe427b876e1bb42c541a184f606f413d81a1086a06ec4df44378486075221ac1a104f6320c0dc88d087bb1d3c14441b7821a06da1ebc5112af902e605c80c90041003e1de800e878f1cac39686d10c9e166a1afc0f5078d09ee21a843906be09ec1eb843687b70e6ca2443d981d206c427184cc87af0f6c1ee8565038a320c1d792890366231c0b6848d115a0f5c0ab819287af0ebc3f788c7091a22b40e888c12512152c1eb83d90fce14bc04a84b709620a3446b88bb008e104cb8391c087bb0f6c326848d038e07144bb88b7073214d484889ad07ba06a40d1853902ae19121eec54b01420304276892e87b7159427589f9141a152c1eb83db090614942b688371002205423e850d07b9149625c859e89d713aca62848289d707144664483838e26ea21bc483086e09ea241c5b104f70d7c21c84350342286c0d083d707b628b42e789bf072a09ec4a19289075e06cc50785511906234424181a70fce157c05084eb13f9120e2a881a107ae0f6c0a483bb07ba4b8440c89fd100a18b4053848284f706842e789bf145a068494483af0366283c0b692710a4a068413d85a91309173e0d08a2d0386173c4688f8712ce18344a1839b0182393c50781a30a7212344c281552c5a19160748519036a04341b7809e8c1b0e0c1d181a105360f143ed927d297e246c4fe45cf83420ceca8e899a87bb0f5c1ee855109bd0d7e21c843503420d7c516843508720d7c21b85b1838e272a286c0a129a110de0e2843689c702c4086435f83420d7c50d8a230a961b1c4dd83b10fde283427186bd04f6205c4c0888103a24d7430689f90c4e34f450f435f86be14342d881c511c516c664186ad13a514361af85b10f82152c1eb83db2782427428680a1012a043406480c71182173c450450da13a4f040b6951d0326152c32287e703460e64286864d838e26d2286c50d04f625da322c3d707b2052402581570d92191435e91d709fe46f2322c99712fe188e1a294a88bdb0ec439f92f08b6307141af45a9ac5a064a2c9c3bd0dda581a2c5c7370e7619843a7435f834228c41af81a10b165914513458b8342162c2a88a0e8b17068450781a109c61af440b88812e6a1c5c4a1862724e227f22a3d4bf05364a7a29ac4d502da05549c34439887206840e389108873068421c89108a5f0f5c1ed856d090a20dc4508801073653dc23e435f86be283a292c1a10a9615544fe451981d206c2276c3d707b6173a275c62d0906200c40b84e281d303a4072802089b70ee407b81ae891b154413d446781d2546221cc1c50b5110d621a8439038a071c4da8c83118d10fe36d86f0887310d40d08a0e886b06841ee83d9086a1c342b3843f122210e4516855109d627f428c88d1091a070c4df83af036605942768467104a136c3fe85ed13c514660d084eb13fa28b42a885190a76149413d89848a4b4e9c1eb83dd07323994b80934f0a4a204c26f81490602068c1b6837301621fbc20545258ace0f741ec881f0f0213b40c084da8a3315440d083d707ba0f6c72789430c5a519c4c283992b3206a40a480a109be1fa424144eb834228b42af84eb11a242441cc83e1130913ae0d08a2d0aa2159c1eb83dd07b2070c4df9393075e052426f8813103e58142764439834210fc21a84e709d6146429285670e1a0f5c1ee878108ce204c21c451983420f5c1ec8dfd1bee349c222851889d7068421f843509d614962a88a2c89d7159c246c3d707ba0f640c0818709d613b221fc43509ce06841eb83d9087e14946fe8df70a3211142468d268a4b10d421f84e703420f6429285191c1e4a442468d308a4b10d421f83d909b612362a383d707ba0f640c0818709d6123226dc4db1c1e112c69544db887a1104698443f8a8e162a21bcc8311b910d60d08435086e28c40e281c7087d10de0d0843709b624440e388f889b74f040b283d907ba561c36884f1104249f440a81a107ae136cac289bf145a0a2451385510706234426f94e713fa05240d244db838a071c3ce4437a78205941ec83dd2b0e1b442788821102a136c0e296810f82226a21ac1a1086e28c448893c1213a01bc21a873f09b628b451388170aa209ec35e8881130a1c5c0e8862713f910d60d089bf038610d226dc1a109c628b221bc1c5038e10dc21fc8e31906274a21cc17b09bd10de2a381c70ac6071427383d707ba0f649e0909d02ca123441092e5102a20e426f84dd0ada05240a886b30c9a)) (q (ReplayFast.packedGroup 6 0x10d627e8434821f45347d3810f1d75207628093c09033181434d4813808a3e0a404d51d1661201e0209104893f127c42548038a6e5092189d563149a052c54740cd819a0c4a3ffc3472b9d1fee1cd81a6819b157c066846311911ec63ab939d03450b261648146891b205424646ef868e1bba3cec17702de00823bcc1e524e51bbe19f834518491b7e3d88c390d7a30c2261c4c3097232ba309c6952b450d661ac86128daf1af427046b1aa2621fc4ce91b28d430e8c1d4973e8c4702dc3114617a63e00f422b42418c2e0902311c0c7021912fe25f96e88b9f14e404f45a989a61ac2188c0c703ce08520fcc0b70f3903761b787ef01b903de1dc81b5036605b407b414f87e62912079c4b70a921af4313935d1102220c4428817100a206c2b6852d0a561204a679596800f001c1cd814f077208f40da81b301e65824086414f800e0c440e283af036605b4944951d029e07e457995d31a7a49c41cd8193018e1f9c024803d045e153613082150b6a1de20fcc14f075e06cc0b692712cce4a24a8e81f924e2064c06387e70292153469e85cf0b5217e22e7caa10c462a3a2d4c5a9096e189c35e87171102221440b881b2b2e14aca6345a9954e0b6454a454d95be2aac16c8a98829f0ebc0d98165251254740a78aa9074e07e454b83370b51053e1d781b302da49c4b3392892a3a15340a781932d96031c0f392df0fce085401e86950d325a8c7c0414f829e29ec5658a8f15b60e2498d866e829f15942fc85cf029e29c22fcca9f05b22a320a7c5650b9e053c54a45cf85b21bbc25b8aa68b530ae43fc454d83f24a22188c1c5000e071ca8e8a9b06222ae455882d903f22a22188d51d153606d40d8836f1562173c086962d15722a2416cc3370d4108ee29a962d03a6064c0b9810d01ba173a0fcc5350b51053e33784b7136d001e8ae951d2d2e0e4c1d781b324ea0f2c0b28333038a091c2a681bd1482225c5228a43074a0ae43fc8a571a7a294c52a870b0fc61afc1c488c510f62204a3886df0dae1f243e28763029e0c4416c870903f217e44198793000e1aa411d87d28ff31b7492894a28fd31b4493c47dd8c9e59323eac0d51eed1ed600a841c8f3b031c010478fa2ba2fea3c0c51b22ad1dd636081512db91d7e66286dd18d11d6eb0b888e852b0e8c14a475590564cd4433473781724b82194c55f0e220ca238fc3bd0d5b1b442c546458c8a1ab2378cb3916f51b1e60d86dd1b1117a6363813f0bd21b1c294813f03720c0c5bc46c78122070c09f43278e264c8a0d0c55d064d001e0d080068d5b06843ea458183421602354c1a1107d19160d0875a8c1b06843aa45b181b650e2064c39b0811024606480910c191056aca948f2611024609f81b90121038e313962e812314a404888ef027e14a40488b610e860ebcb658b0310f216c2048c5290c8a14a409f8b770d5a2dec94480db22ba2c54152865101c62c0c1c686290472024400b95e50f69038e5bb8b7b22ba2c5432892f708c65b841d7855b072614745b586bd01c64eec3d385430c2e19c42c78ddc81c7156ca0a8241082a10f4a5e93090c82038c0128ddb0d5245a2356c7412eb119165bb813f16c24a2406d864516f616c4326c6510c29191694480db07aa1d04327861525ea2c5230ac62709760a94445868d06ae0d4c942460d819204fc0dc8b488b134e743ab90b4819345742948303027e2fec06483030b122ec41c688791956535497b8cc5060618342318cb50a3a3c4424a86dd06be423c634460d86060cfc1a28c69186617161cc84088b130c0c2ae839b24e2069c2048cab02921be46348555198a1b7465a833f0d7a56fc613964310d50326294830317f604fc1818cc10aba16245d8887919565d642318747092e1c441de81ab0192545485a931f26111626181855d073649c43c781a71956028405b80c70aaa189c18f8863077a3312294c4ed0b1214a409f4251a4fa1c2cb6c825126bd14a60e18cbe84a314a412843198a56137a14ac3a1183504661d2811883e308f41cd83b92ade39cc0f88159052a0c6407c80f30b8a4a922f4c1c31985173e23596388b8b14ec13c45b1a2ba2c522cfc151204516262768d0f075e04fc0d981b51a06146c35e927518aa1b240a89153204604741dd8f7c8a5f0d1446244ed838a04fa21cc6bd1d1248d20f1c6bd03c50b5e35e927e827f2b9409f8ab309da06ec527855d05ae0ef49e0909d0fde19ac533843915461be4ad6839f06762b8c13c82a9152235d456b443989da04fc55981bb149e0b5c84e93c10cd6299c2ae83830812505c1cc8ae3068e2a4415486290b221afc48f42d7827e2acc0dd8a4f070613b4573834705ae2a4435f843915461b74241c75f205e148c2c4443989da04fc55983830376293c573834705ae2a441da81b503661fbc335816b14ce120c35f813f15660e8c276829b1aee4a842aa861d159a02e4aca44098aba111c0d3804303e90b5e2ae83992b32111c56b81571e2210e40fac3b51832102209fc4ed027e496c1c88a910e820f4c5148a6709c6293c57283d50b4617a41d8814b0d7e4a24b7087ef0c624c941908acd2b6222e498c88ef25aa07d49c082d7205904fe2768303149e2b941c7855909da14bc533960f1522052c1a292bb0d7e449c44088850c620ae43e28767159a2a8c16e819b11de0764050824f0492) (q (ReplayFast.packedGroup 6 0x115c1ca9645038a11ec1bb83b1036605b4944838d297e220c3b2850d096e0a7c44584eb299603cc348864f01422afc2fb873b0fce104c427850102ae185a286d4bf110620144408763102e4a24a8e8adb0b9a0b6435e850d067e213c54a87091382230c73285f7082600ec22a447b94da29ac0798a6488af17e40de81c5000e28fc94483b10366152452a862d297e220c40287652c8a213c52984b7053e222ca6584850d22193c524852d0bee1cec045841308f614041f384568c331afc72945339c9614ca275c4b70c8e1ebca61401789d6005c0de81c516d22b5428c951d1a02313464082d919e513ae00b88d72a3a15940e28a9f15a64eac56540178c320cac27580170daa4a24a8e83af038a320c0038af30dce1fe41bb8adf1556221432382d901422a64461884e8dab0ea42b292892a3a0ebc0e283951906001c1bb95b70a721b5425b942d24ea165a36ac0070aca2bbc4538a6b10f649ec242872d120a2702323c54910361f5ca69401789d60cac0de81c52512036c641800714a628fc52b865104720a7c2b2801689d713ac30cc8d7000e07145428a59150654743168a73276229ea2fcc1bd038a29022cbca6d14ba296c16c8a6489d70caca8e859711b606f40e28c832d0213aa2cbc32b11c20e5446d81c52a3a0ebc94481b302ca238cadb85390a76165c56f8af315560b64b838a988b2f15241d4864715520cfc2cb86d50c320adc20985f906f1191e2b288e7297e121443d927b0e5a193cb1194a30c8d239e53293ab14b9238e1d781b302da1fbc94480e905da022409b450d8d7a18b42a484850a5a14ac240850d2b2d238646d832b037a0714a8e8c8309d7295c5228a3f09d6295246ec565136e1c9a46dc00711af320c19548c78c564842433c62d1a31186625884b9158d17e630c926d2b4d12f625e8ad115aa08e414f83b115a612f431788830f5a219c05092891596547442787e702ae17e245bc0a104720a7cb2948a795de52fc53546e795e652fc537427f8dce09fc7cf82751f35227e0428134908b189c3158ba890334c549b947f98972229a3bac775014a029c57a4775aa762902333c66714ae02a453746e7a28e44041398fc680b3016444f46d5874e1fe2331c3470ee9038e2aa80e286c71b9c080836286634eec19846458d0a21122d7c63d103110d627f843485a30e1c168456b872e529220bc3ab082d149e1d3852688831104948404d888201321d9c23d0ec1041e1d98106806f16bc01b435d86fe0d72293c1670da9130e19f8662897f10cc293432b838e0caa25ec00714c50cae45b832b097e130c5578c9b097a32bc4678cb3196203bc9888c6507e606f461785191689130e45b832b097e12c425b8ca519462ab446780ef194e4c4463183f30c8a1464616432b916e0cac0e281bd09862d141ec8aae89870714a8e856b09860f640038ab914be2aec54d84eb89d652fa1ecc0ef0c6a225c266816d01760f62261c1bd2a3a2d3c5a88b31067e309c35e8b46865722dc2b4827b0f82231c003832b098619241bb92ef22cd231e2b4827b119e0cacac24645837a2d0a1f7c8c72d2d0fb61f783ed0c89234e0b6817305d9234619d8546919f0ef4077866111a657e2466c14d186122de0e388b6919704340d945f186fe17c22a3c3830a8d222e1c6829f1115232605781328a3314d428c80bb016203a435a48bb8e161b0c19b82b902a214ca28cc5351186146408680e90b9d22dea8e88b7117606f446388c918e2334407795890c6a0d940b6817305da068c2e781d7197a0b6461d48c98f8222da463c7c116a1230e1cc8157034522ee45b96030e4215a43a481bd117603bcac4863506ca0dbc0b6817305da53ac0d181d70dde1b7c1a894b29177165c59848b78656001c0e28a9b155e15242cb8abb2b0a22da2cbc5650b2d1bae5ed862717b91b9e3738bff05562e22373c2a5053a2ed2301c1c7155e2ae455d970314bd173e0da836f0b9e13321b1c2ad2a1e0a9c5c9432b86565c1c461432b86a21b9c2b488c30e92104c33095a324da0cac30183630d351b9e373856927821d22373c8c30ad25bfc46381ad02e6230c2b487490b161984ae987510dd61b9c45d926d1025231e4618569118e1d2232ec3f12602197425648c78cc20ef4469873a918715a43a748bb86a222ea198d3150661230611185c8917708b4119803f011d22de32492ef06ee4512108c23d042122d636e8a728a17179428548b1874e22c2459c03f007a22bcb1e43e587560f92458c3a914e522b61c994d8914f2bc425b8ad491473bec83b817d203d22867d982751f31227e2eb8411277a54aa409c605004916f62de83008b370ebc42741158bbe1042087cfcb021e049c08a8e7684270b547f942118422084c1bc42c7847a0e4c4094213858e084c2cd489d830a41b244dc5b52d3522662c392cc90bf079cb0a482587e2217a133c267104a190a44bc4132865222633c921e90ef05bc4734865a602208a42fc8230bca08ca411c233104608aa427c1b302da064a409d2db1026098a426c5832819121e2438845244e19f491848458cf21a0c914484390ca085241fcfeb223a05fc824483389fe50ca412c2670b82098240ec5412c4600aa168c2b902960b42165c16d0595096e40e958683e707cc12d4647953a12c454f45c387f6170c3234147821a051a411c5bb0c15) (ReplayFast.packedGroup 6 0x5b40b988c88c7b03ac44f41058aaa189c326810510c5180e07788968bab0d3485b45bd873256640aa82ed035115b6b5487d88ad71b6c2b3850d2bf9158e050854981de04ca294c5152bd912f642183730b790c9e2b48017097a14a42b1832707de01440e293c1153e2b4c56581650dc20cfc95688732b7d14ce00b84bd0bd20c9c02881c5153e2a3456984ed867e1b8446244bd8f820fba193c3ef0e22014425e81c7038a42742998399057e5684276809b155e0c9c1a495ea8a67071402880170ad2316c2948511951a2b4c1f08aca89db4f04233909d02d60bb446180e888e311c4592815116bd11c60a5814d18890fbeb3383ee88bf42cc0b3845e87df071c25e8051002e11c467b8cb31a020e542768c4d038a2b5467983af07de51ac1e58bcd19020ccc36a44ed802e014467b83e119e511c625e84ed08e1143644792e5255913b60e2856500a2583c6588aaf19524eac62d8c6488e3071402884ed08e230bc6258a8d075e191c36d89a917360ccc1c68f11188911c60e280510fe2143423885a518fd11c602884710b4a304467883a902a21752286c5a515a513b600b85e9190632aa25ec1c70979137e54f80a3174912f602881bd0a1a320c5a244b782ce1b8c956447181da423a230d2e3255910de077816887df0e6c06081591186068c0aa80e90e5903e61da839b047a03e21f6cc5b18dd0c5e19d831683e70d8c977418b8736030421b4051838e014208cc167023101460e281f307de01441de801707da158c230818b157257e439c86d10a5e2a221f7c0510a92005c2b483ef0ac65914324851b19060ddc7188e2f243a12dc4538aef15b61af443d888109a2524a1f7c017190604fa1f6c7c1027d07ce0288549002e0fb423883ef2c5a12f42f48ab10ac60ef484e93c10fde059455c892d156e12dc313856d106a20dc40f927d2ae61c5c36886b3032603d4ad196c103e6082225ec05107de58b41cb80c1001e068a238c3ed002e11842f48a8915720f8455844618f8201421f7c1bd0e420fba1f6c051002e12f41f683b1213a4f043f795ad117205e4002834f0ad50fb669e854908e21f5c09f856307da15b441c876308c21dec26144719a7a06f42a48470897b51ac28880511a7a06f42a4801708e3320c09f8a4314a6158c25b856d106e20541628a4c886f4f0484e88b9015a068a195c34515110c9e0ea93c0858b1b04b68420b86aa1f24192415981820d2c0f292b7115e08fc0eb80850416525a028c1c700a104ee21b95a080a3014409d81590423071455d418b94be2adc1958ab882b3071409d80511562005c2b4851b002e014409d85e90db6134426f8a5f0e1a546c2a485690e922ae425e86031c760e347888881110a1ddc0c4881708e103e607c83270c7a062c0ac961081f308f41da839b257e278405b821106f20a3c07c82c489bf071426f8549002e014409d85e92a361b6c2768ab7096e2374327865125f229d2276c6db09da2a240f88a75156257f444792e5255a05940b381b3076a2a6a276c6db0a5e2ae226fc0512d2e04ee028813b038a0ebc00b85e915e612e493a8a9889730f8456f41fb838a06f452b413b80a207ec09d4485a8d605e2230ca8715520f84550445f8dc64cc20fdc1c503f50fb625b8aef06b32a541f08ada83f70ebc93a80170bd20ebc4d4833322ba0fb40fd888f0ec60d621f6c6db0a5e0d64538972f10d10d6636d877b0e0904ee0288359097204ec1d781bd14aa1b6c297927514850d6609d85650a9215b441a883724f649f485981bd038a291452a946b29ea290a0fdd5fd150504ee00b84ec80a3005c0fd85330f1e320ca8d8ccf096e01445dc848519a10146a8d8cc50c6a0594ac4836518b631c40778549096e15b441b927d102a20d440f89cf01820d6466881a3197a14c422f84610c4e539c38b814921be55cc26f83550d6e0144372813b07d90d6693e8cd1197a539c26883588f1f14cc0fd8549002e15946418c5b0ff212dc3c7856d106a49ec33790b30f5d1e3e3c784b70aca15244db866e8ff3173466090b30dc6059c44792e5255a32e23ebc3af01821f9c3f786e7a63206ca299c533190606f45a845338dce158c0fd8549190606f45a684b70ada20d493d90b30a651ebe8ae8be88dcf005c64181bd169107ee00b8c8303f603bc62d915d2b1218d41b286e68e5b06c4abb812c8dcf15a409a957700d2069c32e87492866146c3c0910f01be11047e79225249242a48ed45a58db614ba0fdc0171906546c0de8b51002e06f45a4867303f612c68ae8b0e83f715241d495fd111e224c3e692e50ec6206c2b684b118b618d45988165067e130caff88a511e216940fd93d68dab1b84ad44647875e03043f39289036603940028617807a04da299cc5b166114360de81c5149513ae10e8134802f457400b4291869a0a4225ed72b157111ee52280a715f1115e07886650526087c34f432b896e1212079c133026a00ec06b40178656005c07988d70e4206f40e28a791496591425e42319d121f8a079c0170656235c22b83952c8a08c40e28a83150203cc53d42318656005c46b8457000e591432492892a3a0ec43f7886f072a15240e2837708f608e42758aa9074a213c07a850d03ae230c1a781eb00760be4b3282310b6e4d12286c33f15ba2a5c364877b070a0ae40a8853289d70cac00b88d7000e)))) (q (q (ReplayFast.packedGroup 6 0x4ddc36b4289ac561c6a138c00715b108460038cb683f7001c62741c799de18a43138bc4838b0ce4b5441bd800e0f720a9c5670fe5053e36d862e825f001c64540fd8c52189c5d640ed89a20bba00bc00702a5003e00382891569001e0e381bd01fa003c00b915d1906001c47e81fb025e07140a7951d0b4a17a200bc00f096203f4007969710122c840038b51002e03b45a4951d07e62cc200bc0fd001e2024590800716a215942a58b4d24d25272007d15d04e2242c00b80fd038a08442f4951d001d084610885a501f908460038210829f290c003814f14ad03f60e280fc84e3001c1384327887e21a4435927b0f8652dc39540fd81fa29546418b4e81fb001c138890b1571034e33293f701fa50542af8463103a59c420c85430172134c06940d98f3a143a003c0070f01003e55882d91535001e00780070ad21c7c297400f838a06f40e38327000e2d3c0078ab8800f457464181c50de2152c00b88fd064e59140de909d01b6070447b852f102221ec36885e90f66568c003951d0c9e0362408c3e114991bc619381bd03822952356c5e70659137e45786f088f7137c23d45ed835e2332276c6db0dc231c20d7c14b02a22d1a076c32711c20c9c276909106ca06bc2f680ed0ad21ab429744ed864e06bc07683e1037a20e440884ed166d20e60de81c709da14bc59886d1113d06be48580ed190606f40e385a516a103b64528327037a20e443994c5170e1fc407681af167d21ce1938873037a071c1938b5101da1fc40d78b309073320c0e382cd180233441a286df107121ce07688729217246c19348a5914a0c9a350c6a118060e9463849078706521a272c55109c91d6e371875a89bf040426f463f8e4218fa1c2c34307091b5e2a886d688bf159c22f49058aa2522247dc6bf11f5240e2a9963e9203159ca81481b86fa206a075c0eb29e523fe00b8be491fb0b3400b47f981661fe245dc389117523e61be88fe91ef1f8c52148f583de04e223dc47b166923be4778f47049a3cda477d0bf1a4a4542476c6291a011396361933d26ee1392473c0a914b92186b7d88608c27184cac3433585720cd4b4f48e1abd2005a46ed15d1481199e3338ad491b7464c125911a91af0e841d18b1c91932d448598b30915f1b6c3708b40914f54742f440d994a628fc5208a45053e0e9406c414f829e29523adc75b216520261668781a2ba005a3afc6bd0dd74d84b9a46a58dd62f3217ac6bd166d099617a826489bf029426f466fa16632f2300d33b292917e621491fc8b0307acb0643ef8c02181c01243e587220f92069c0d32849095614e80d880a3031410a4017838e005c12a805119062f7a028c3ef190601421f7cc8307dd14ce1c987c684ab095400b8327038217e2028c05117ed0fbe49081bd161d095600b81c7038a29d200bc0170f82095200bc2551906005c0e383ef04aa246c0de8b2089df02940518b9a865350ac2c04255802e04bc12a8017038e07145448533072a20bc1944255802e0954097440b8d7a2c9a12ac017038e0954138c1c107dd09560e28a8883830e54453412f837a07145214017825e1f0409783bd24ea005a041c1670dc213ba00bc12f0ad2005c0039697213a03d41de87ef27820e5c388962d03ae162c13881930816020c0d195b10d4a09549768fa4802f24b40f980170ad21d3c3c04017ad2e0ef43888569002e14d4a8a84630abe07042a185070b1518fe36d875e8c5f1b84555412f838e06f44578c8307de24845a88b4f0c7e2d34337888d24fa18bc57d80c501de0cc40d2938d025e514498a93688c7f24845a8863f15f60e344048b492bfa223493e924d168d20265a3856527562022457c1c7115d231619f9640915f583c45796970aca23140e28ab92a3a2ac49d58a9a918b0c9c2af83a90bd2071455c9599156205243d048afac1e0842453c55f27260c2c0d444658a82119244bc6e11931185e0a68ade834b03bc9fb40c3867a225a007c0c3034a185c00748a581de59e244fc3bd0fde4f040b580b5213a03940ea95872b461a54b4381368c7f031431f95ee8b270d2c2c948978dc257da44ac03b2701224e56f90b31541222e231871890e7030c09942db8d7e1c14434886b103e49f416d48118e7e2042038c07109590d9e1b393a890df3b1c0c38ff690c75ce4777476b8cd246ba397c13d1d5112de25b8ea50e5d15b62f284ac8a4f1b6ca3b834723c912de2b384b688cf59c405a44618ace149c371816708c10e161c2856d0be106be1da8467035e1dac0994843871653b23b5c16b01690d561aa876a866303bc9fb8331271906de23581b68d6f0dfc35b48398db64794afe425187060cd41289508906f0e8c9a94835815e04b240dc3432b151fe611f94988fbf5b843ebc5a30e8214042bc47b7867251ca3d7d6e102ca1e8e2b386db255a4b9c926478f8ace1b6ca7f92ac8eef3c6c957473988263e0445444eb8f4603c427589f28daf134436b40578746015a31dc63501de18ec0b4929328651c36316870d297d02c62ae95890c6a03bc62d8365099a069c05d80b1027a0434b0d97308e1b567c44145b1871e159cac74357867a533444a876911221edc44787cd0dba562c1ab83552c9e16c418a46e582aa074a23fc5550d7a11fc74987168b3322a428a85370a7216642bc46d5a9f60d7235bd4c30fbe17c2326c63501de) (ReplayFast.packedGroup 6 0x1b2401e8f01031a4682373c6e7034500161d79289000a06ca063c0b7075e031c4658451075e146c93a8569805a19a42b44981875e0e5494481b3028600141bc853b2725038e0718e932d6920564c08347130e23340c18189042254744a689011042205436b8946930f26041a3834512720ccc4c587c1130d262e38882bf02c657cc1cc93c1213a07544c4c09b2b41261e1a3896a926f3b5477984211dc9191632284870cfe1a1c92b46ab805659c2204c42f2de90a9e9db86aa817331744c48c57126e261c5958303186e0e0c1a38c510aa2030c35e924d00ae30ac4408c5f076a102440b93c10fde0e6c957816b173e052485a82ed017231241538a94931331444c4898b165605740a686c90d7a40ca4c5d51d131224dc18186c90dde0d4435e91ae931324dc4c48741186e0e0c1a38c51249a221c3b481bb165642744168b9f038617c454a8f8717cd262649b898716560c0c3a3498783722a540dd8c83186d001e00396b68a7f001c29f465b800e196a3a6c0070e9919a60038668930b001c5eb4983800e30a24c0c0072d0525fe00395b492fb001c940497b800e2a924bcc00714fd25de0038b9092eb001c60f4973800e2ba24b8c0071a2525be0038cfa92db001c5bf496b800e2ad24b4c007159d259e0038bee92cb001c59d4963800e31f24b0c00718ed257e0038c6a92bb001c649495b800e33624acc00719d9255e0038c1292ab001c6834953800e337a4a8c00716e9253e0038cf4929b001c65f494b800e34324a4c0071a1d251e0038cc8928b001c6564943800e32824a0c007198d24fe0038b9c927b001c623493b800e2a4a49cc007186924de0038c58926b001c5344933800e2f1a498c007176524be0038bd4925b001c5e7492b800e2c12494c0071695249e0038b80924b001c5ac4923800e2d8a48fc007165124760038b6c9233001c52844cb800e132a262c0070989245e0038aea9227001c6064911800e2c5a487c007183924360038bfc9217001c67c48fd800e2df247cc0071a0923de0038c9091c3001c67148cd800e332a461c0071a2922be0038cfc914b001c68b489f800e2bb2439c0071841218e0038bd89067001c670478b800e33923c4c00719a51b960038ac28d43001c61f465d800e30122a9c00717790ece00387110e962bac56c8a930d86397a1c0c0ff07650c7e3bd815d062640ca18cc747218a1d120d2c09502565aba0ccc65d1976002c5a7814d0aa60e040cc888d0f16158c0cd4199863e32940cc8cc319761f04668865d176e3e1ca8e86a118de1b740058b4f029a0e0418c8cb10e52193c0d243198aa60fa4054819b0f121e3493d881706321caa32ec1990c9a330a21bc6dd0bf65b9a1fec63501de20cc2bb42798c7610da0ccc4e703320c7c28e4199800e0c7c66481990c7615ca06cc6ed01b10666003831f194a33242b98199290233441fe865c8333001c664831f194a4bdc6588cbb07d209e45a78ccd09660662301c51525ed0c7e0038cc9063e180c45444378aee0fb63e08746863f330c3e08cd1063e33347c38c011976194425b83ec863f001c664831f1976180c6618c5b0df210dc6378cd10c9e12da18fc007199222a4a0b8cc319a232ec268845f07d909e60039371199102ee8bf9511232d002e0038cc90aba1b9466180771976134400580bb04f2069c1b2836b07365624b8f81aa84f3001c66480bb03ea1b9413c801300364c640e94279800e332405d81f518de1b94661831f077a117c66840bb8aba133485a844701ea0d9418f400b800e32ec664855d0016002413c86df0d9202ec26690b501de00f42498ab88177001c664855d0016002413c8c390176010c01d8ab902a23a14092901c80ef4dc428e84630aba12541af81b102264e3403b90df034d1b960038cc90aba22a437292f708c600ac46c8141828254341b2882f03251b960038cb119925474637855d1152329465d858907d215cc19f887319a21b740588ab9096a218c0409175239a3b3c1a885012daa230c372959890e71574454802b0ae642741de93c111b21404251873a90c7001c664839b081231bc19f9271196215740d38515047632943ab8cbb06a25b4a416c66b27810ff60038cc90ab64e9c1f3855d169e32c420f83fd273a1e0caac8041042a2edc0548f791cda10cc41648398b6a4cb20ccd1c3105a1d5c0cc90168cbb001c65d8cc90ae615745a7814d25ee32c41f490012d1e54747c380ef0c6a3f7432e8c6f18023ebc28490e70dba09cc8aa482da3864e747b5447b820211ea309c00705724f0430981650da220b4b668314906f001c59d81bf18d5207600395c49023001c5c081bf1995202684684a18942212a25fc02f0b4e12fa3f9c55d2b310d761a182a90b2218a447d819906b91f0e7c281171e1d1e7636486490ef60ddc8b14781a9ca2f0a3b5d1970252448a1b3c367034d1d760038bb3199232b443c8bfc8e3f218c38f921b085e474238fc4332e291c6e00386c90ed51bc637880072b751bc60038ab514d20a6c53f407187e201c4980462f825204447e445a58aaa51fa2b4d153025248822b2c007152629fc5758aed28e62a922a5c00715262bac552890515b114be1ee965c8a1f1d740d944d38c520d74a7d88f8854f0a9c31680a706ba52fa007c74f001d0d5e151835689630a6c41b43f39896314c1f48c4087bb)) (q (ReplayFast.packedGroup 6 0x205c1a896d1079d0d661908adb05b62adcac188810ec61af41c18973068e06ec7888a530da21714ac38aa72c822bc2190c321154e0d6405c82d915b50d6616d8ab706422a9c3a38adb01861b1c09f4321aa3a04fc4b9832114a617141ac432185b606ec55b42db92e65b84002816514a615643c080b902960d1435f83210e8251fc5788aa705b60f3ea8e813e86431e0405c86bf068a0014529814b0ab20c84a3f8aa686431e0405c86bf068a0014529814b075e25ccb70951d027e538457885a306420f3c1c98a6b0c621d7a3c0cadb0dce2bc4b70816528d615a4553475faeb22b4237fc34505b5057e26a815e8dcf25cc3a0885c8d8f25cc36387df156d1b1e4b981bb14a61abe1cc84470fe642741dd93c0815f02bc44d4315862a24c415189768d4b251c15189748cbb18a415491668c8f06ec498463f928e06ec4b644ed854613360dd8910862b0a7c154890c84f318fc2768cc484cb1f041328c830ce61d1c18a827884a31334132825128ea191a128c4cd04a2191e0dd8b5c84a3191c13283fd178608e462d8c7b099a0e84151892119d6310c31482508c8f2f0c64186730f02191c5ae874729ae0992323ccd718b631ec266826507fa02a419e86b6899b316c1328c830c6a3e1c339827902da05cc266855b066202d4a1244cd84ca320c3398ca707fa0a5463194cd111a49f4266459f867606ec599426584ca457432e45538c520e341cf82a90c8d09964708c5b12c20e942cf892504ca250c15186a50aa608e431482510d42248446887888d4b23842cf892504ca250c1c182a318b625841d28e4f24e215143c486270c8f0ceca42459f990606ec4a144cd994a326c2b08b4287ff45ac342923a87fb320c129c7c104a63e1c5fc82531f0e19cc14a81bb1625094e2cf86470f82094c3398747062b0ff42bc42958e8e535a129cf87052a06ec58a855d28ea2e3c154837f0d4a0ffc3ec87db18b603bc31a891b0f921eac5f684cd02ca302c050862b04a60d8436383148d4b0cec1a08bed0b8a2f8a323c7c10b3e1a947c38c5b0c8e030c5f946478c8e167a352c59f1f0e308c323c4d108be139c7c38c5b0c6a36240b2850c8c4714742b9459f98b618d47c38be902ca06643e08c030ad30cfc3574451837229aa16dc5670db60b6a1abc0ed1612188c35f82cd16020574364859e86730e9c1ab40ed9602191c3118451161624ac0a880ed160e1d0c57d8b090682241402b8af92a3a2c0a076c6230c8e1144585892b01da547428a8af915fa0ce421b86a515ea2bec7c385688c8f188c166845116162c04076951d15f2057436e86c102a240d4365903281db2c0431181511606188c0768b088c470f9457d845116162c24b628b0100ae2c0ca8e8af9067a59a2286c5670a1a52b21f2c92b15ee188c2288b0b1606159cb7081650db61bfc57c83e50e862c1c37384511616527432346ff95ee188c2288b0b16061b6c2b396e102ca42cc373c88f25ca4ab458046239602188c57e951d15f25b840b28391075e114458586a5079e0ccc58486af8dba0e9c35e88c506ab3c441aa88688d4b1144585892b0e862c1c19f84370c8f457457a46239256547457c84511616145458492f715fe188c3a18b070c921b74313800322ba586439c46238d5e24aa228c92b0c461d04228892b0c462c0458485a30da20e241a28f108c472bec3e08569838628fa228c85d15ed0c2e75289008607071c5e9428d8ab652f20ebc1d7172618b460741d78c52189c5c641c197920a945c641a38d4a068c31588ec8347219c67f40c78bf642ba002c303000a54740e080c70346075cb22826512d2245c13889350aaa25ec32d833f0ebd0996471800483af0ebcac48005034607043248303130a031c1d787ef251254741ca897b122e09c4adb853b067e1af416c81d712761f9c1a7939910dd075e0a4854b0ad2075c8d4809b04c908de744871683470e541d780050366188c0d18149018e5474181927508a20ccc323854a818f0ebc00281b3072a031c31181a3051a08dc7ba428d800a1b9c063c1c1018e0c0c14688632c8a261432486ff000a0ebc3f79289060603d442782370b360c2c0eb87c290c722bc431887911491f0e33486c90f851bfe152829d125d166e7f681871d690a36063800503824a24a8e8303117603d414682370b3603fc489897512ee21cc37b862d2c8a19241a7886e8b370014181928901ea22ec1d787ef2a3a075c8ae86f6818f001494480c7046e166a37bc97512ce0b6447f40c7818e0c2c249456983ae026c17040c7800a4a240e086ff02021f9c37b8047075e06cc2b484ff0e42031c18195270a4115a62288303069e15a245dc30322ba255a063c0c72d011bfe00286e7875e06cc3118492846f00f401d87e6818f0c0c3a240059906232cb7095ad018e262c1ca81c10dfe00140d140c791960ebc4c483af072a0f2c1d781b3072a0ebc46586e7016e320c8ae830325120eec0379393018e245c0fc854512f625e44c08271074a08dc45d834f1275262e46583af131322e40d946e78fde1b9a3f8c97b12761fc444f48cb875e232c0d949879dea060483948cb82d605c484b816b02e21cdc18188cb0fce07e49cc898690df21bc0c681891d05261e28d87ed069219a43648f01030e408a465c17106060e541dd81a90a760d34465898903ad232e28d887d0cd2) (q (ReplayFast.packedGroup 6 0x7843c9879926ae1fac01b83e587ca115c916842123bd115e213842323990f968fc91bf085a482a01bc3e508ae00dc37d900c87cb176c1f2403788ae1bec8f88f67236e11d401b4457a41247dc21691bc87cb104403283e5084e1bec88143e59e7e43f447490e887b74c0410f821d0b060fec00c43d99f0215da18fc6c9063d0ece189877b20650dc6364815d06261dec7fc4315a9fa329a186c1b916610bbe53a81bb14810b2e0dd8a44854f45d48c184251d810a8625a84c105290a0e1a3833f08f62a6a13dcf531e763d447aa8f5b2d423d5a05ec0d502ba1bbc1a88fe51e820c4c0538470816705d416540638182001440a80bd0166018c13d81bd0cd21b241a88661042e4e7cae983d905dd085e29091a080c702f406080050e9a205405987490cd21b2418a8351060a05d484380630a42067a031c67309ce107c2098609242e497c0318e110ba20a9c88b82172191067e3a48669295d0306a8e80c1033e02f415082d905050bbe37b8956854306e448e42818d820d141d386dd118a5374435852309190306060896c84ab2514150891283f705340fd40a7814a029c1ab419f8166247c060c1b9017b030464180bd033e18fa05ec0c1033e030464180bd01de4c4405982550376259416c891c84ab06ec48f419f81de18d4469813281a723dc16c88f8818302cc49d8917018225ac06982db033e25a44ff88870ed2457440d8978833f034c059893b018225ac48b81bb1232118c2af82710d92054417783b32539034e059893b018225ac48b81bb12320d040cf896901a655fc4bc82710de20e846ba419f816624ec060896b122e06ec48c83410aaa1f8c43d87c922ba54744bc856512f6151c1de909d0c2624d4188884e8183245c0028919016624ec0a5951d12f60ae419b9126816703040598593059a0dc4002819f05060da4944915d01b64d540dc83a507ca24741c6833f249a3c4443d86d10f6622f43278254833f02cc1b88c83000a067c06085930dce24644bd8917126a06441c7870b067e20ac43d888111061ecc3b187ad07b625a4b3e897904e20e9411c829f2b7e1f4c186828125110f6e421915d12f10dc60cf80c10166164c06281c30f8225ec16d8917126a154c2a88270833f030405996cf2c8a233c36880c50386205448b961d033d030611d80c101660ef493a81cc86d306e44b640c18f8202ce06080b306e203046418101017a146404f836907b657a426643698182320c08080bd0a32027c1b483db837623f21b4c0c101de04cc06083711906040405e851901de13341dc950b0cca54841b98369192a5bf422b4371818203bc9888c83020202f428c863f0c6a05b40b981bb12ca0d5c19d8133016a151c49140c1ac1e0302141c1b912c9067e78882708183457440a83db0182227c4bc896b039a547429a8157047625ec0e98193021a1bc449a81b508d6173c1bf82390be20dc40cf87d90a860a0c28287dc81830f6c0b1951d018214d40ab86f103a6064c08681b508d6173c1b8819f03864ee42a188cd12be141c29243dbaa3a0f6c1cc81cc87b70f6c0b181a70182157c0e1875c87b709c432d896b102a57dc48b43d9a1c246b413a9122866332a40528b46862b1d2438d40bd92d603bc988895f03320c5428c80bc862b25ac40a819912520e3c06288cd01de4c444af86dd1e220842062c7c112d654744af8947077a4f048ae81bd0b16198428494150eba030405ec0bd1271030611d8162817b0b64108409f817a1f04641915d013e0c541ec86730e96246c19891670c52191c1ab40bd813e320c339915d062a26143248490813f45741ec8c83018a1f04060809f017a1eac1ed40bd813e03141ec80c12b86320c8ae87ab128a24e449485610712052c4428767033618d405080ef0ff21cb204fc09f01671fe407795890c6a0dbc0b68173021a58f441a409f99060f648ae80c50f8203041ed809f016602f431a81d512fe13b40dd86b10fbd0f6e4868945119a25342d88928813f19cc0628635013e0794096c397042a12f4130409f872e04f404f80090d9d027e074809f025a01a401040c187b6030407787f90c6a1cb6096808902190f6e06083db18b603bc39647dfab860e0ca4286270f8706ec49147ab83760e0cae189111246247c15183a10c4e0d04a4240c5818a1522358c33b12c91a961a5949e87b345743c48c830ce61a94390874b12ea19448b69315277603bc84787ab0c7e246c1ec895507f625bc6ae86b08f57257439089492be21b8c8b8426f84de55323c4c7c111491e0683f8f0d02fa40aa3afc4271df917e621985f88d630994419446d9152500a00cc46d0d6221fc00c46c79cf239f42168e808b3b45ec8c984751eb112de4af88cd096e084229cce6f08523d9a236c6b108da10bc2108ee288db3b4c21491b684cf14e42bb423f8a7215ca04fc23f0166027c236826689632dbc5c1856917090a5614a8caf079e0a54657800503722d921e7cc8305b50d662ce92ac852b0a540e182da852b0a543e08cfe852b0d644858721077e0a521acc1bb16c90c2e1859476868702e40a88b6e86430b6c62d82db06860c8431c8b6f06760b6c3e08f8728ea30546858bd106fe12c21a1c8f90643316c190863901861f0468c43218db61434b36816507be18e216dcaef06b202e435f82db156e0d0c1908adb0d921544ac191af1102) (ReplayFast.packedGroup 6 0x151c49741c58172058c4a081bb11fa026c16d8519129623e406288f72cda230a0b1c09b079d031662d82db013706e40e188fd000a250202cc3b52b4206cc0b580dc801f25ac0b1896b001e233403182110abe14ec4a3894d2cda0f844af8939073201641da95a12c5a06d404d81b2801f08442af800f128e25ac062894d07c224e41cc80592782427440a962d03e224340e2895f27f2026e04d81d4838b1af437084c3074a3c44105886883835b8c2fc875f1dc106de36d8896835f0ffc33c8677229506b63608b7083270604741414781e204ca08dc6bf0d82342207ac64f04dd03b68ac867722b5038e0e1891680b345743ae4033806611d4217811b267100962568025076a0ef41d7836500c603bc0d6873900b23e0425381a70a7a144c02a941511320fec7c081a701de038c0dc81c3168e0a745a283e902f612d47ff40e38da21ffc0718ab9148e5be455840e383762934afb8a548167061c0c08fd8814b3a1c0bd8e9680b3018c0128365014a010c223804b007a1ce40d680ef00120ed41de83af0772139c253853d0a264d2c02c40a5804a0db407180b30149038e25780bb88d61ad2059c025076a0ef41d783b9073a018ca0a80ef01f606b40c9873909aa023c28987570da202cc29a86cb06a21bbc07180bb0dbe070c3bd40e381c6070c5458abf159229dc54e837d28aa071443440e3993a329c6318c2d05021b0429594dc816700940d6819309aa144c1de83b500c603ec1dc934b0e7250543ab80ef011e0ebc2738f8300b309f4368941507b21d1c02a80190d32124c13d80b32e5a261c02c83e9017f2ac40dd8a4c80b343948d980591d9d02ce05980bf085224dc7568ea31dae184473340bfa2523b348718f5d237246ec126857a816710bc2398936804b00944278025036e12ba052c0f5028e064a01bc5ed035e2c82012c02500c650548ae951d2b1206cc39c82e102ca3e042bb8fa3006e1d0c17183990b121b241a886ef014a02cc131876a81671b240ca877b231610848bf40a58d9202943bd9196814b1b241319196806f05943a3800507220e4c1e4864901aa02cc01b80bf01c6124c01f813903de0d5c22881c1014a49ba071c15d06260ddc80d40bf8542091416d4037806e0652059c0d50c9205740b2879d092600fc05f82a1016607f41f18b8a817f446c0c48fe8809302e40a58342808b0d3c17c403783722c440dc8b5b055e2d4c0828b5c804b018c02281b302ea05b493684ad05c2129c22e823f0e723e0428080ed01fe569c123941501de03d4024819302ca0dcc0f382df05860b9c93a802d02ba16a4012819503fa038c08f811d1fd1009603184ad094e08fc280816d0326009c39c80ff01de49b40b98175282a139c1ed85f5045e0094a2180410b4202fc1f293510f261e649ab87eb006d0916259824485cf05d425682e100c6505407780f500920b8e0b282e30506070c14e42e3837606e455c8abb156215a454d42c383ce0f2c11a804111660b0c02a42df83ce0ccc1e5823511661bba076d415095a03bc07a804901fe569c0c98f8102ca079c3c180ed038606e4071829d01424b4c2a640ed8bee065414181bb01da1ffc55c8439156103b61e592750452057418986b881c7070c0dc80ed053a4b4c1e5927506660abc0718b5b167e2c6c21b8b8681c7038c3138b2308fe2c9a157c4b10c710a765a38b51166215a45a7428394aa295c5268569148909ee3ff8ad3155e57dc56540bd854a0ab45fc4045ae36018ca0a83792b1206d40d987ef01ea213c0b68049008a02f41e8926d0796079c17d832304c2161cab240bd9f02018ca0a9589036a06cc07a804901aa011417081650e7254741e592d30c9209ec14a80bd282a091426084930452121a13dc063282a56240da81b301ea012402292d30c92035417081650e7254748ae827b05b60ddc0ca84b324de48c433386510ee909ee0319589036a06cc07a804925a603548ae81b906ae029c32488c71e960a741558b18848b2b4c54f8ad5039715a456540ed96ce2d7c59a856916d102ce32480d5016602f40ca84bb014e06e47b788c701d906565638a9d157e15a456440bd957a06e45a940b385b60a546738879177d01262ae866b2b71011603181b503660b8442787390fde5624a8e915d06f2505416f8f8124da3e8c2bb85010092011402a404987f60b9c2c380b2808b02f40248045007e1ae424996f1062502f63a3819511ca510c13080bd28861bbc1418581268a163c9d785b7260202fc0c48f2b1e4e3c9479182af1e3d02f63a38673004e02f412283e5017e072c16182cd0b024d142c793af0b424c040f0827b0f261e5c08f8667101e1b7436c86d309962aa435486210b390b0e36483711212098e0e186de817b1a642ff860505860dc4b8680bc832b006434c826301aa013c0ae8e7303290b8603182e12b450b7e03181b305be0b862808fa285bf018ca0a915d2a3a06d43f787392b120de402a83db109e139c7c0926d0aee0d443a382cd1ce60b7c17082e308ae17fc4094457804e17d401285a10b5e035422b80412ab211c423d848d030e10a42159018891b03542468ef10df63bda246c4271e0a3a7c29c88ab1e0d11ee23d8edf1dca3b9c74d88ab1cd111ee0c3807d201a402c807945f1e4911c62389013030e3baa238c4710856109c77c4471a45a10a47854457817e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d442398f548033115400c802281c30fa401140c581c625ac0e880c5113e09c448b8057114d03160e8810506960314082839903a20afc0fe80e101c6578c0f2851b03d604ec99786f1107d07ae0f58104827704140e880c507321c44071881502761bc488e41fd922e0414138814903a2038c4b585510d7a560c4408817255e164c2f441d183a209c20ecc4f30a5613c20e8c0e312d6245c4bd80c302c5041649d80e312d609c40a88341122e152c02ac3e1114d009e2b386db29b9008e082802304c6250c0138ca703a21cf4651826500a907461318023128615e4131802312860744bac8c9a83a3008c1318027194e561c9e085010cb2193c4a1909d01b632942bb92f50c7656145fa8aad0c2a328a0cac3450db6159c1934169874e07f2013c023004e041402a40278046098c64e810503b2008c1318ca50ab20e3c0138c9f18b60744060c6bd0511009e62d81d1074e1c841318023128604140ec8ca5062a327491a887b24f61ca4327863501de05a42b984ff0049008e011810503b206e464186e48047320c011802705420942013c10503b206e4563838f004617a4b7081650f462afa011c10501820ebc0d981652a3a074408281d903720abc28085a3032a09940118cdb19ce15a46744023875e06cc0b69289020a07640dc81652a3a0abc28085a3032a03a401384ff09ce1d0ca7183d30d9209f40ae88df0112008c8088e85043e15f47f142afa9f254740e8810503b20abc1328f8719b6339c6038d1d029a1af41d281fd19d10abe08281d903720ebc0d981652a3a34740ca42a18e8213d2140d6bf2d85057e1d58395105e43142af8463080259c4a86815f0e6e0d24b184105800a0412126c5910d7e21b2082c263128609bc1318105049a15740028c9b19461be4653915d0ae6002c5fa855501622ab443c8bab019207443db8c2d047708ec28e424d84c60932082c263020a09360028942820b00141318c9b194a098c14082630ce609340828879194e2eac148c82d21390a068ae8bf484df00ac0a042638502098c13786f9052109be13183bf04de015414086af03862a2c35f8ac6852309bc1df82910bd2098c84e828100aa20b495186af068e065c0e1832115162b1c53084d30b210a461378263213a0a041df8055105a4a8c35783472a3a0d4436488df224509be3e0826384c606ec0ec4263850202c4137826315910a061408c5b03a20a443e0878a84df0a440e8951d04de23844a9805712b50a4614886dd067a070c56395f7157d0a4615082911f0e06ec0ec9475055e30241c28bc0855f1b7435f848285431b7419e88e107063c444ad42918dba0cf40dd81d90aba0a4428c8622852351d495a8c411e2230f2140c1c30dc907f619f86dd118a537443585232c85008e14888df054209f40fe802306a20c74182911724a60a0427f84e71c22485a150c6a102a2256a0fec29103fa237c011908706a2494c290855d06ce008c10e817d1e2d0a4681990350df640aa140c51d24a505069b8855d0502118c0a080768503118c46c807684fb052486281fc84a31e2c13e81d9037606e46538ac904a233a43a184f484fb1e2c137c55d0c45098e0e18005194d093665182651559091652180a71649082e277955683f71b1c0fd8fff0866400a0fdc431085e4062003c00703f6247a0eccb5b03b22d0c1d7820b24ea2c8a105c20b16ae0f845aa423fa83a5cda11ac6d10b4508ce19f86bd06aa1c12105c92503b22d0cb70820b0fae2d72105d51d03a22d540ec8b432dc205942b441d9877e01540ec8c5b03a107663e08b5d060a167c95386dd1e222d520e8c1d11f0e2fac0ec8c6318f2082c63d8233252a51dc63a864d18e62e8c3538551053635ea119c1d918c631e4446927d2b0631ca105c7c103a1076664181d1953a0744631800503722cca0e8c1c3153905d604f81cc81c70014062c1cd041624640ec893b03a2245c2ac87e30d7e21ec440927b0ec60f4c39f889f01c640bc4bd80c512f2038c1488175087e04fa105c1d91276246448b85590fc61afc44087c5069a0b444bd41d984160762062d5fd0189082e105889f01c60d244bd80d3275609c2105d64503a307441a781d103b30e4489e41d19232074449d838702960d1448b855925761afc440947f0f0a1f143b193c112f60b740b281d90e12063c2fb807b069a08d20e8c27103a225ec44f80e30136082c446886b293a25e4119946b127508ce1a286c10fd21c12105c91924fa48d448b41d1818a227c07183a70dba1cac44787630f9a0c14273867509ce227c1d386dd060a1fc419f83252bfe130c0b3839111e20adc0fb86b30bee0d3c11990532aee0bf208dc55d216a069ca2180670225024608d80b8802b00544b5897b073e0cec1c183c50fb649f4ac18270802b07341cc80150386257c0078211035256640ab815503a207e40f788cd00c659b404841efa78201bc84e41d1801e06a4adb968b03a6018c86f4015839a0744a8a801508c6074c031835f2cc612a20f3c91d037e08420eac30f1f19062e0df892281c7159c06240d381a6251c0c580e2838b0234b98418b81a61e244ae894700c625240b386e30a1a2552069c00506d2320c48b40c580c604fa04dc97101360314069416380c617a204dc0c511ee02e404d82db12e2058c4a0833b037623f44908519052a0714508818b121e) (ReplayFast.packedGroup 6 0xd3c0ba44a18c521a1449686bd0a42454a17cc5b50b720a34061c28f0c0e09942da860509420be44a280c30e9e197217cc4a107da0a3c30382650b7216d425884af016209942fb88bf05f20aa41a3912f22420da41148eb485f330bc31e8471168a0be42b1829e895f0fb42dd85b5095d12c625083ed051e181c13285bb0b6a18a405884afab1a5622058c0b11759128664183ec88535c8493a43ed851e181c13283710b7216d42fb83ed0852001452584a10bd22b2c253c38f07b512860628acb0d7a48d444087630e061b442d18ad50dba547454f442984ca0dc406284a115961af4ac188810ec60abc38443ed8c0e0dc406285b9060f16d4146428f8c0e09941b885b90b6a0fb425380c4812f18142c28583011208a4110830701ae0f4c04b80990e8212ac33888f3051d0fb6641860706e210a4303826506e216e42da83ed094f0a3456944a1851a2aba1f6c5b50b720a34303826506e20fb4a6b82fb03762d9a1f6c60507d9127624e832b06923b5224ed1b906d23b92248c4110bbe3a9c1a090e4891b537429186ea890f41dc0c08efa8907121c241836906ce3b12243d1751d820df48c844839d7a0c848bc447f81c2471223dc34106d247d2238c55d0b7911b61f08c3b271e1e8a22dc34120cd116622c832b06923b7222cceed06d247020f8c1f123ee3bdc1a091ca88af489c1b48f0488ab0d9c1be8ef2835b06b459644518b9a211463f8629174910ee1b491d284c704e4ba080391d9d07c60f891bd06923b620f8c36903e100de01b815d0dbe3fe2071c59d04c6038a0c9c193030e05ec74a419383263f5a1bcc73306f1052e5b8814b086f314c0a68b2c886748748f9973d20e110be9248321244910363c19000878b476c91283691e050cee9ce943b026d0b4609582d08573416c0c1917685131e343c88817110e1df4afd840d093a2d1a121d12d22820da4758411998b60312082cc5b0399034e15c896501a60d5c1218119125225b41c181750f82562431a809b00c6249c1b2836f02ca5cc49ca8951020a55dcae181e505121accb6f42b998b6090e08c81cc81a704640e680d318b62592069c30501a60464494833b023224a48ae891105360e7c1bf83c50fb649f421741198572247c4b6915d122205c44b286bf0232090a15cd3f302e2259419f83af124e05c44b29275123e0ae4031850f12a110c664180c48487018c4a841198dc204643e884c2840b1bfc0bd819482e3018c4a8834d0862244407f9591040a49e4a27876102e205ac14b82930da2247c1218021124e193c47585670bee1c9c44783452df510c61a683ab086210cc96280632c8a25b404d83570c52247428d86bd234236948cf443387560d1493a891e8863249c1a683ab12da4b140318951075251dc446927d06ae10beb2e891c885b0574811442b9df60d048fd4429813e0312213c07305850a7e11c829f0ea91096983933726d604da061c0c31289049e06281c3039a003cacc402f824e1a1401744238b2a502473944218252407220fc1b302ca1bfa206cb4701c22d12204c111025239d2156d72727d509ee76d832b1dd509568e691f906823be20f8cee906563bda0dfd28d28b5062e04882ad0dbd056613c81bf09bd03e636e827a818702c41df896f01f2258c1cf833d02b206ec491895901861af42a8894f1aee146406281bd03e209520acc93d05b2256207cc0b112de1f0c07c80c502b254744ac893d07c2253a07cc383077e205407c89130c361f6c93e924d12b103e61df81bd01f2062a203c1c3018902c605881c314c502c649980b103760d5a1ffd47705ba22340a4927d218a0e1492643fd9e1248ac1a4920887b705341ed43eb88ea11e477943e98dfe29c21f2c41d00310f8e9fc834b2b990f7603684ac81b3135406c43db87ba49321ecc26501821a421c2c38f071a0d5a100c2010f4a1fd41c243cf8d7a0bea1e4c0c105b50f1e2aa89068773480c910832b23ad0e9620f85fc870b107c20640238876008a1bec43100450dce25a802286e313040114369885e008a1b3c42d00450d7e1f5802280fb01f401143558856008a1a4c42900450d0e21380228683109401143358846008a195c42100450c9e2038022864310cc01140c18bf6008a000c427000102ce2a880c0814b02cc052431d800a06f218ac697103101161c88044805f00bc204430b87460c2a005c00500150c1e095889484a7094c04f42fd8d2620e217dc19915710be61fe809e85cf14541e342e38aba42d401e929885430a848c741d585c607547c783071f59075618481d485c73e2c7ce42e1817235cc5da42b1849616b413982b10f761ee4429928b0afd08f611e8393075a0de2040c08100450b5e314855105ad0b763d086d70d7a15441a9881728d903b6322848705ba03b216fc1db08d90b76243867b0d024582168c3bb0fd90b0e2f2824589421072105c20b04890ade1a3832a855f0d1c55742a78112021401042a1913a3bba13ec5f30bce00620e0c1c1004509c638f845b00450996259802284c711dcade4251894214720fed3730ada182a0fdc02303f640dc35c4001898a14fc40680012ad907ae7fc81871d91053e0a7813e83a31b24b6040cfab5a22e406740078a421b240ae8669000e408a0e0c2a72a223af42149172827711640e08022820b247c494892712ca0cd44a840e38b3a)) (q (ReplayFast.packedGroup 6 0x3bbc1a091ee80b7016c2dd8007027203d411485b904c6181c2da80c30bde1e4c9ab928b0a4201f428e40c38186471a03ec4e7043e08a400385b90c0e01f476f8ea700ca124203ec4e70c0e001c01582290b7203d410f807d020654ac056849123f615bc0c090670a024ee412a84a30bba21447dc4103a1ca0d0487840ad88f6472202dc229000e181c3bf80ad0b7216d4a5e86070056016a056c5210ade121a02dc77f000e08a42dc80f5043e16d43028607084e02b413f8293026a018411e805b05b619e48e4405b8452001c3038135047a031402d8a7881eb08a400385b90c0e44ac8a08eaf04621dfc0c09046815b127c28e405b82ea181c070835f08de08a400385bb0b7216d42db86050b4204e4056805b01ea00ac3cf930f2ad2078412388f5059a028406a968b0aba40dc1a8827702060a041214103843e1dfc3df849f10960a6413f845d0c32305a07ac0ad02ea181c07080070b7616e42da85b70c0a016c13680f50206067484e86c4833b1dfc0d841038272087c11484a502061dfc2b780611df648f48a69107049607b2081c0e10486040c0c5828700fa487c0ce90fa850f04e42378ef307d639ac125828f0605040e8818ef72a5648e207ac60701c205d4056805b0c0a09dc3038605000e087c0ba80ad01c2016c136846f0b6a0a1c3bf80f5228a43448238479003e3d148a586370f7d03d610f8229000e16ec2da85b70c0a17dc14b889b11ea040c0f9837714da0d5c16d80f505250a5e3bf822901aa0a3c0c5840f203a3bdc0be9074850f181c070817500b611bc10f8229000e16ec2dc85b50b6e181412185710e8e0a5c0f9889b051e0a060c5922084ef00ac22682870a06109c282871d07ae1d1a136c55d005609b403982c30ae509b62ae8577041342743a3405b84520ccc00385b50b6e1814303834f069a016c44d8005041108f604084091d5d08262378281041202047798ef71cfa0244313814a84132b743bd8aa1151e0c4c2d2405b88de16ec2dc85b50b6e016c06a88f52dee02041bb8a6d04ee296a02dc517218a5c7c02d40ad8b76001c09c860701c211bc11485b50c0a030c11880ad04960c0a056c607000e08a411885b5018611e405685b70b7207c42dd817501c211bc30282090aba50cc147877b0122062c1528627058e305a104c607000e08a410f85bb0272091cab48793251608c413681750b6a11bc0618479015a16e42db86050b0a160c10486370736197c33884e30d5e08c40c581f08413181c0038229043e16ec09c82472ad21e4c945823104da16d40618479015a16dc2dc81f102ea18142c28583047a0e6c18880b70cbe082433884e3031508f630380070452087c2dd8139048e55a43c9928b046209b42da89e102ea11bc0618479015a16dc2dc81f10c0a16142c185872d7e0a3c0c58323047a536c338428f881e49920c5c18b0ef509b61368edf1d4e511c77a426d868211eca9590f084633abc1a0913482eb08a4b9840c3a3e60d0477940ad9cd60d047b24061a0e2060477940518d7e08c2003c5bb0b7216d42db86050c0e160c01580070136014414a837305b601842398369065611d41af80ad018608a477f8f130ade04d431e82c28187026c1b982db08e60cac23a835f015a03840ba8221018646a4925833f0efe0cbc1968c848187030c84c90bf0dfa061e197800282eb0da40158eff1e26208c2b788090269030e06f817503061bf4061904b0a12000a0bad19f01c61dfca2540c387860b541368cb8815b44e4855849d241e3da411482210256462487b8fbd07864fec13994310f2d018630385b50b72001c3028051052a0dcc16d8061005616ec2c380ad0452087c24e8459026a04dc0618349030e06047fe83bb20ad030e14a837301363a647668ead1d46092c03290d71da23b5c2b784a30a863b3476880650bbe14743d384e709f23a2c208827b0fee50ac00f40ad80c2001c302860700a20a542dc80ad02ea026c1b982db018604ac7ee41758b7216d441e40c386e60b6c09a813705a20ae2056c6070b6e16d42dc80070c0a014414a837305b6018406185bb015a088424e8175069206348b941759d323ab41478ebc815b001c302860700a20a541b982db0b7608ac04485b70b6a16e403080c30b4202b409582b302ea0f4c8f3913321460d141e1824b05c105d604d856f02e902b62dc85b50266038c0c481830b7216d417684771e5e02b479142eda00a02b482f417585b608ac09582b302ea46e47d8912f21d6177c0329404856745cc88c90db1f52177c9cb417582ea433c845828f8786092c16a82e104db10a405c417585b608ac09580850312060c0ba90451fce04f4176965482eb0f0c0ba82b30f761ee4987928b05165d4c84d4175813609b41398f931142092c16a831529b60b82061c37323c644c40f891bd08ee08a41108f6322fe43b409583c30bbe019485c8fb480c3001c302860700a20a541b9809b005616ec2dc85b50b6e030c114822102ea037c030917705721bf428491d880c31dfc27e828f22f644648c090db212a41442b7824b00c2127c86b917c851f060c37e906282eb45fc0c191d70efe4182061c605000e181c028829506e65cc416d40518b72181400383070135001e30385bb0b7216d42db828f07da030c24c975500a2028417c80d30ab21284aa688850ece1a2c0a4800705fe) (q (ReplayFast.packedGroup 6 0x15744e386df012e0b3c08a87d4802f16ec003805d00b616dc302919b102a5d3400b407180ba001c8a6405d80ba1f04038409783320b8431380fd1ae630ba038c5bb000e02bc09c805d0e42181c02d85b90b6a16dc2c1807101b21014071809703c207c43c98857046203d405687310dfa095207ac60f0bae194a04bc0e301b210142c186070b6e16d42dc800700b6025c05785bb027201c402e87410c0a168411081110f264a2c9ab88570486042408184e70e621bb407a823d0ffd04460f681dd049644aa084c22101b2101404b805d0e8216dc02d80070b761814303824302061cc4ad884ad060a019c32a93ff22060bfc0c541038442038c2da809700ba1d0402d85b70c0a181c42081f31ae6226c01d934d065a1bba071c0d9080a160c30385b70b6a16e4003805b015e16ec09c80710b0e45d40ba911b044235ac86e87930bbe019494593570822080c27383050dea1c5206cc607000e016c02e80d90ea2460a06cc607000e00ac04b80af0ade0364213818d03123b7c805803d2869036684e805c80e3464c9198071030610ca038d1c700724fec3c9935725161014061822121fe01c441d865509ce41c418285aa815f017404b85b70b6a016c00385bb0b72181430385a101c602bc14687c106ee4872057c5a10c0e18142db85b50b7216ec003805b00ba025c0718741059e02bc3bd82b7232d02be02d80af059e040c2d086070c0a16dc2da85b90b76001c02e809701c61d049b8808502ba04448c740af8206017402d80070b721814303807d083604243fc94a1015e209400680d88213181c2db85b9000e48842dd85a1020601f420d805b0c0a16d402e809701c60a343bd95cd2e420e5cb1082c104d207e408481b482231bbc15b8877015d040e30385b9000e016c2c1810300fa5c9415041038b6e16d402e80970b42181c30285b90b76001c02d80e302060bfc08880df1fb9044600385b90b6e181c226807d07721dec095889a820716d42dc828d000e181c081844d00fa15cc2ae81a51135040e30385731fba1574b47903681c70a343a080e3238648848c78103052a0244070839707c632e419e8c84820704e412395690f321fac3cb8855231e488416a8039243a040c1fa86fd0d7a488c31987310c1e487a081c62701c232ec629833d072e0f8c64340e3851a1d040808139010248748e18eef022a5b547b54097812e031402d85bb0b6a18140718c610379038e30280970c0e0314081809b00ba016c2db81bd076249d43349153055624fc1a28216812f1814641891480e303d437e818723e501762da800700ba160c303809700b6464c2dc91c70b7604e42db923300724fec8a2879326ae4a2c038836502223bcc1a080e28223088487f8111107603d4193865520e2139c38783051e6a3f12088d21d23e604c406f40e3830a10ca038c05b000e16d48c985bb027216dc91985b9238e00e49fd8793251618142c28583079653648a283ad11e6226491880710006004487f40978c0a1d1a02ec6050e8e068c2da85b90c0e18142db8123000e0174146856f0b7604e4015805b072a0e4c1c88111012e078c47a81df0f264a2c07183770926029c1fb82211796109c35f866d0485038e04b86050b6a16ec02d81230c0e001c02e85b90b6e0a340d18391022215bc09c80e3005604dc09981470442109c18a82630cf209da04bc6050b6a16ec02d81230c0e001c02e85b90b6e0a340d1839102220e4c1ca856f0272038c01580d5012e4f4c09a8315084e09dc33c8230834716d42dd805b0246181c302805d0e8e1cd40eb85b9051a068c07185850b060f2ca6c88f31132114436e81ae83af18142da85b70c0e001c091805d0e8e16e4146805b0b76160c0eb81e301aa025cb9994e929b221920ebc5b50b6e181c3028007024601742dc828d03461d1c2dd813901c6016c2c28583049e09b41e58111075a23cc13b865103ae2e5213bd23905aa46520f1c74702723dcc7aa82d508520442091c5bb000e04e409185b70c0e16e407182770b6a0a34302805b24420b548e187470056078c37e922311320fccae6841683c718a431381e284ff22248a042778c0a1d12109c1b901a5048e02d8007231d045623c824f016104463a38c610435038e02d85bb0b6e181409182770c0a026c303802b00b6001c2dd85b90b6a16dc13f856f02720a348cb9175052a084c1af80e3022205d4213811482230884264911b21ba3eac088827311a909fe16686050136016c00385bb0b6e4dc409c919702ba084a091c6070c0a16dc2da85b90b76001c02d809b02720a3414a826d01720b5416991cb229240740f6847904960f0c3cb8f730f7a010c15a81010c5e048ca1a8ef684ef02e4136d72124ea1d1a056c0ad1de9098e2dd80070272016c2dc85b50b6e098c3cf930f03da44aa131c05b000e090e88d90d1226a019441d865522823acc823830522961404ad8423d8202440c878910105aa195c33c8f9b01721604a1a41dd83da0774ba89174846308c489542098856473a0f6c0392ad2236c9fd9149049648ca0f0c13904c607c49fd8175a2ea460c1a08ec0822b4a2410441038c0e148207ac06502290176031851e80b7016c2dd8007045216e4131813901ea087c2da86070b0e3bbc03e90fb243a17bc3c9928b2a56487c2528fc100ba1c3c18285dd24464db41e2407da386) (ReplayFast.packedGroup 6 0x11c400742ad855a003a064c0c9001d057e0af800e84df09bc00742d18c06003a167c2e3001d0b1e9e8800e85871004007411b8236003a160c5c5001d0ae616f800e84cf099c00742b78d8a003a159c6af001d0abe3f9800e854b13d400742a18bb2003a14fc5d5001d0a66294800e852f1664007429385ce003a147c589001d0a1e271800e85030f44007427788fa003a136c6cd001d09a6454800e84c71c0400742538b46003a127d759001d090e2ba800e847b28a4007423ba18a003a11ad0b7001d08c6a6d800e842f505c0074213888e003a108d481001d082685a800e83b7076c007420787aa003a101d309001d07e628a800e83e71cf400741ed8e86003a0f3c741001d078e2bc800e83c315cc00741df8ae2003a0eec56f001d075e2ae800e839b156c00740b5801e118c05a8108835f003c97b81af261206f4095929327ed0426007855b11524bac24d8109291d072e97b800e837b003c2ad930702564e320d7c00f0ab611049c6812b084906a6007855b016a4c1a0d1c00f0ab6068c9fb938d0bd60134036841d26d202d499b41a3801e0104a1a812b082906860d081a31df20d9c78541a386fa0da491641a1a3be3b6c19091cc833f0d0c1aa8ef8832f042400c418bab2a003a0c3d47d001d06162bb800e82eb535c0074147a0b2419c19a906e825f4dc40074017802e051c07c40c5a5fe003a031c1a1001d0056003860a801f018c00a81850cea04bc0ba8749001e147c92a400f801e07140624109808204220c2c00f0f8203120bac00f0861034e1958e8c801f084c00280d30202003a069c1b9063a034a075ce9703063b2a04ec15102d1025604e809525d502d62ad846301d622a435580b480ef156c13788a900ed058e65d80a102c6091c654862d01de2d1caa6887b24f603cc04c84ab296a193c3308bf9197a0ea439486dd18b6319a0b1cb4719720a7c129414182c632e4b05814082c72ac48ae80c106e208445fc80bd02e203246338163197a1944347414184221be40a08cbc82e306e45a3414195622fe410881b9168e15740a080c924e2319c65d8ca90aaa1edc2b9823b186105065588211175e32ec0158879028232a20b1c211018206e45a386af213a30c465d882d117e2eba0a3c265002e0b6a058c8ef107a02c2098c007024e1ab43054127800e4b3a091c4590411030e09181270262048c0938115028e2aac56f833f120a030c54c414794520312098c19701860c4a093c2db01f2158444287670c4e04541c78557032e031408180d50c9202a47c4819b0e82185a091c19701f203143a183af07a2538c08183130ef618c208ac11105b603143a18197075e538c18f4111871e03e4a73887b24f6044408a951d01f2155c1c794e71102205c43d927b0246563c29594cd15421af40a684e0824704641d39600823345745394115906204fa088c1110ca25b848ae816514e622c445a823314f50446328951d022101461a28050822304fca3596e122ba05941f440f982222a7ca8e813f01f21442088c0f902322a3207cc0c501f22abc569800514960e3ca358a9f067e044456a85a30da23c44565411181f22abca358a9f15a65b840b281ca81f32b4c09185e901f22a340888ad5022a2a7c1da841e824703e4546951d02322a7a07cc11115aa0efc06281bb1496171407c8a9e82332b4c08ac2d9159504460dd80c514961be49e086af05b642743358a8d14c604441df80c5074229e4a8082af05b60aa4062975f15a60d742c888fb0daa292a088c3c115a504260238136820b06340c481831dda4054472906a80270d1435f80c500262abc2aa87e311021d8c26181050e09004e1a286bf02122aec01380130dfd0426a6a80c4820b10fc3688a9b15761cf4ac9410381fa297c05b813f020629bc0dd8357018a1abca8e8596820703f452f8347016e04fca8e8a5d0dba2994afb8a6c81fb29b405b813f14ca0314002951d2dc20e1452e8165067e15a4788823514dd02de05b8a5f14ca03f453780c514da0ffc1a987ae81fb0314271835714da0e141ed40f5800e1dba05bc0f5016e296c536961d018a1abc1ab83db14c903d65368a6f00ae299205bca6d07c22992059c8e71489027e5698a55015229b204dd43b1181025e896914f06ce450200ac0970136027c062831d020a025c04d809f002a031204bc1190202003c00ac005037205c2009c39d2c09003e0078013018a070c49c40138026003c04b951d0a36067a009c407012e0844466895f08c2058a007c00f020a031400780d3103a0e3c04b881103ce20dc03180b30bd1003e1cc8407001e049c0d48155002602dc234816312be025c466966d0421004e203812702aa055c4a380970026005437884db01ee05e42f482070c9e12da009c12702aa0e6400781a9076a11a4a8e8013012a437c0d940e381c2596204bc0e32a3a1f04b2280c5012e070c4a340978f82025cb2280c50bd2070c10883e11271038eb2287c1012e018c4c183510a3619a4a484097ac8a03140e683990386025a06cc00726e5030e1c8834f24ea0794b9093df0e6902be2b4817b02d102b624e80c2812f001400781a9000a42749e0800f0c9501c60dc81c31689017690e91d3065647fa02dc48f08cd005e1b883730529001e2da85b9002e0a3402e85b700e216ec003813900b618141e99237239e48fcba4824b0aee)))) (q (q (ReplayFast.packedGroup 6 0x477c9d2925d0082000c034934d22be1a1403a8035205101d603a8756806b457c0808003029206248d2821d04464444861824b006a54f446a879704e61ef47e882b5025606ec104821506ad01768f6921906823c6201dc25504f60da41a491be806348341908eec8037006c0e5833a803701ec01880b903c600c403d801b0256072c004883d052a00ec16a805d0d0a026c13f401b8062006c03d811301d902e6089807c807701ec0898031812a09c400d807b006245047e0921b025612940f181cb243e002433e811c806309c400d807b017200c409581e3039600ea018cfcd06ce3eba00dc1e301b600c400d813280770024173811c803703bc079803f044600ec0f080d703ae07340ad815d05ca006c0f282f3192900c601881f701e600ec05c807b0396002411682e7064e0d3c016809105bd03ce03d80f30029047641e829481e7036c08e403b81b603cc01d811d8bca4caa01dc03b01e700c48a081012436174c35140ef81b604d201dc07b002900c606d80ef006243ec09a85f300f60054846821d231e060c8368509263900c606d810101e60d9c09a811d221202e410c812f217a08748ce80311ef200ec06b8183267641e208ec07b01de044e2f28014806316cc124803081e703bc873908d22ba54741f840ef80f6025407980ef21cd03ce079809500f60cac07790f281e7025403d90fb01df179c00a40ed9f5e3eec1958fc08173453c1b3912c80f702e40f081d703c607b4138809500da08443398545039a002434d84a50bd64a4c33280ed026600ec07781bb0c6a1934ac481f5022601ec284933b06ae0db4b2b831d06a20c0435980f3170e2c6c59f829b0a4903ce46b95fb1aee220414d8763163a231458640ef84e2025403681e3039a002434d84a5026600ec0f692930cca03bc33980ed0bd6151410881990266028431a864d2b1207d4089816526760e141b6965706a20a74180814d0d660a240cd40ef814219340778163175d03be0dd8b5f16262dc4386835681db04cc01d812f0432088c31a933b01ae43ec09c91411f821db48c740d785c606248108367200102e60f1869704c5026e2f08014812f002410a407b90b606d2027d065065641da00ec07b11460c843c0400d81de04d409984ad00764f6c006800703f900360778135095604cc04c803b0012003406b84ad026a01b42558133013200ec010801d009e07a428e84ff05920722027d58d0369007609a84ad065e0074ac6873b0e8e49d40ae401d83ca0572006c00901da03bc256813500da12ac09980990076008419782d3001a1b2405c813d2d82147404881c90b92026c10c832d0b9a058419b81d522fe43848cb90a9234500360ee83192dd6069a004c02b012e077400e832300124414006884d06225cf400c806901d211ac0108143027a013c18f846b094603cc099812904b2097c1bc874681d3150c9dc814501d1003600e80972816002400e934d0646441400640098646007404b811d00122134188973d032d002608e8323003a025c0048771281600361838018801304740048323003a025c0ee8311009e0034aac8019090613fc0c481fa809f1fec324400d801a08340278009001a4e9c00c973d09fe598c2c6831b076a095a027d559009d083617480d504ba0064b9e84ff041a598a08ec323060e0c8c00e8097023a2134b9e4139a03206248c8411d8646007404b81dd005600ec01f88070a3a4ee42a480252a3a457400b84a32822047409c8f6d048a09248a143238d2a0c7e18f8025064503a607492d686632d4437f8b208647147404b431f812e502c00e401385f6004c544401d8c6a007218ac31f203105661a1905c803b556400e869503e61a640f6809703ba00ac0ac83150032068428e4315807a4ffca1a83dc82b3056401281a183621064039415982b208243fd968b2a625b541f24159836206cc1b2836f076a19d40ac81a1286a217ca98807306610076aac8635003904a60f384eb0b8d007632481b10252508400e85c10c85007600e8097062a019c0ee93ff0ff606941914331804a1472191d6d704c10c56094820fa842083c00c411d862a0cd489a811d1ec90c567af912b023b04741e442b7a3f248b419a91cc848b47148f8914321fa5d9c7e14129812e04a420c851c8253025c0ee802b036201ce0398244812f025cb7081290ee6025c0f682b7002e213400a955927be0c5215bcc83012d04a604b81ed2ab2213400a8094812f025c183809702521d4415b4129aab2025204bc3332ab21a6434a8323012a01b40479443001a0b3c04a809722ba0bbcb87835f06ba02fc09481c306623daa1aec0e106b90d7e03880f886bb439c13a91d486670c9c34a8262864f1f0415b43238d320c8a177c2ef0372070c5874323aab209c218fd00b066a3ffa018c47500610c76199822c862b0b7c91186fb24350c4634c8307909a0052181c0e123850bb60f692ce80fb01f41768ed106563b8217fc0df089a04d20acc159029d0be63e383ab24ed0bb603e834906d246d2008d45b251a0042173c6870d0a490a058c21501610b8e8bb836723390ae62dc82b885c3073495e4127802a049c28542dfa44249141b391d685ab44dc8a0832b2259025604a91c3236a0d0c8e84095812a47bc19a921a812b0cac1b391fc801f0254007407780ee003a148c291001d0a36146800e85a7) (q (ReplayFast.packedGroup 6 0xc2405540318062007c8e74031800200cc8fd8335245e00c400081750112062499d901e806713fc0cd402f80021474133802b2772075c019836706564834017818901124cec80a40338002014c28e8267021250ec01593b903ae00cc0c4808926764022019d1c1068600cc8f0402f87ce078c2278229003b46341959180800318d400e802f000205ec0c1804b0452013c03693ff0071013e01a818503ae067a025cffb2302466c9ff832b00da041201cd009203e0d9c815403384524602018c229233500be00e801f849e50ea00ec02f003e17dc018801d1df60d9c76e80330eae0292019c5f7006500762fb802b06fa0c848e7801d01ae147200fc00100963c34027802f0a3a012c786824f1df600bc0358eed0f063b74015800109fa3c6403c807303ae03ac052821f044a05747558ea1059a007c01c95aa80f3012c786801500f21a4c0b0407980963c341278efb00d63bb43c18edd00c211cc03c84a5021e04d407c407980963c3434e801480d710143c18458809f179c2f285e31d563bb40ac830f09d202aa025c181000100763ab801c80671474018802b01ad00be1e2802f085e3c0a017c1df039a1e0a000d077049e078c000802f1d2e0c841b4907f0f064192017c001005e0cbc035908920ca04e40788227209e40e4019810100963cc409582211f2241042ee9396809716cc23a84cb101a4c3ca2e4033805e01ac8328139209e0cbc844806d288608a41108f3120aa0cb4820812108ea0c2454f402fa0d6013c1a193a120fd00060259065005e113c222907f20d601e400084751e62413c4be8f9102ea0692017c04b20ca00bc221907f006601e6343904e8067169c74b80331e6201e4052402f8096413c00c8e9720ca00bc8418609041d03c682786850cfe420c17e90848097112c224907f087a41ac83b8e97024a0294025824f274e100c81c85bf10b21a04841407983c63a5c83b8321087a051c820827d00f2093c0c281d7031a05742079055026a0d2c0789300828f41dc190843d20ca41dc25f904e81df05d4002803d01de1d1a07ac4ff034103be1de80f5086a4f04159801901de05b498f413b839a02ce52280c3155102c61ac8902814f029c05940958a3a0252033c1470276066c20281bd0a3a025411382ad00ce510c0f08f810d2e1a4c6ab80b0837b04eca1d81478276066c202938d00ce50d4020c041028d04ee202813b02b610140de851d00f906f63c1813b880a147409d41b1832e06be0f982a482ff1b6c3d182dd02fe3c420d6c149055d069e0028b2d0372320c54b41a3823606e4641877a80fb114c03e419fad1e4ffa08fc413023d046e0d686bf0815028e35f8389040900f608d803d11ca50d40d8409f813e067c05380a316cd067e04f80a71795067626a851c8337147400d4199a46e484c19591e680b7147427f801900b64e720cbc1f30cc259da01bc6ef006d064e5bd8b8716e6519c597418b8aaa153c56e4117822e131c738417d83e24ca41fe816382c60d541a18ef682c73ba419091f6823f04ec229804b0571045e08f81171df1058613384aa82b7093c06c941482b3486492083491e3105360eb81ed030903ce8fd920d06ce470201ac0f302f600d2082c1052319052e1958e78828f06f4a218202827341dc1b3907e81e7051c09c80f320ad050e66881c315e5034e069905908b63a3a069c0d306920da482b404f809e41aa09cc367065641a2094c437059a05440a5411d9ffe39f41a0900a81e705640a340db81b603cc8c18321230d03ce1aa8349232103be0eb802b051e082402384892806161c43a40ed95ba053452a405b891204d4015806f00b500d601a831481a7034c74540df8db6295a018c0ed0062037c1a48f0c81db48bc8fd83551df5037e1a1803081b73b0475f83431d8902e68e0834323c102d634d800c80d301a494980b500121a6a05ac0df25261a7a056c0b50a390246036849f2525023e36480911d0901ee032875280eb07ac0c48e8480873ad40c0859b2096010c43e406180ea018405c80ac80eb018403a8ee51de60d0c782407580ea0c841a4920680eb489c1aa91f280c301d4030845508ad01d6030807b00ea023c77f81dd1e25023e030807b00ea0da490e81dd246d01ee69b83691c4501d60f0842703390186030807b00ea062c1468047011e4ca4921408f851a118c0e6884b011d01ee71f8e030b720a1203ac0db00f6471c21d806123ba1dfc03a40db8f2a01ec030841901b65cf43ab8783204a05f483d40db8f06490a05cc5b907f616e4993818a80c3018403dced51dfe01ec27f80ed00f613dc69b82c280f734dc047879480c30c8403d80db00c202e43ca4061864213fc03040ed8eae064a06dc3212439035e27b82c28173388c047c18b0586011ca0185870b061ed426c407b8642471a03ad05f03023b52035c04127b501a603681ae806b00d41a183671ff900d6806832b2005000e0018035056e0d9c1a191be806b00d40d1943a806b000c0cf8eeb064247e2001d20b00063c2c1a4922c8007000c905803523be0cac15b40358082523a001d20b245a0cac8ef80410006023ca1a806b1fa244442ef939722bd000e905803520fa48b419591df0006491c080915f0d0a01a48148757283a11bc8618183234a087488882b11fa204ac40185130a3901a601a817b20f900d6923922d0656) (ReplayFast.packedGroup 6 0x5243528384805b006c0098027005a078c0f081ed03ae5474186402daa3a00b436481f90036009c017814d18de309463386df0dde0d440a884e50aa2465c1b38050805f1b24009802702ba06e459f8b3705ea00e458f402d8036004c013951d005a583c186402d801a54740fc802b0036009c0eb814d07320abc6378c670426055c0aa86bd01ea00f40be82f10f36545c2c781c1030600bc06981b5045605cc42d401b8386004e0068027005a004c00d87ff153600ec52281d703c2085c5558aa100ae560c35e85e9110207e43b1802b0e1203d401e85f702c6006406d86c905d6545a01dc00d004e004c00d81bb1535006e0068027002607b40c281d70275004e006802d2a3a17a40d8801300360b0425c8a9880370034a8e85e90362004c14f8abb068e0ed40d981650035004e006829f2a3a0ed40d981650bd200b401d80130582291c3c78ab08077003414f951d076a06cc0b285e900760c2c02d403b801a0e8ca8e85e905821dec293402d801a009c554829f05f600b452a81d7042e2bcc160951d152e17a40a98adc805b00340138aa9053e06ec17d4027801a009c0f68235030a00b40eb834f02ba0ecc0dc802703da061411a802d03ae0d3c08d916f001a009c0f68185046a0d3c0e681d7005a046c336828101a900e60a884211fdd009e03281c3001a019419e80390bd2059c37081b100760784013851c8077075c00d403980e60034032803b15e62b7436e81bb14aa00e43bd809d152d00ee032833d060a00ec02f95f70376013a01dc00d00ca0c140338adf00a601fc3bd803987320abc29a8157001a075c134803d03c200ac07a826f03a6009401d803880ff0cf4ba28523184d019e00681d704d200ac0f08065067a0c14afb86bd05b2560c36e8a9911020abc3b180f5007a055c384817d0bee0bc406d4065801a0c1403287ff05f62ac435e806715761b740b48f1129be05241bd8187148d019e033807383e6096c0f14067801a01942f481670dc201cc03381d925ca223c85981af157501ce032819700e50196043806480f7133c1614065801a0cfc339808900f602342f48167012232f465d89b100be19bc1d385670dfe223c44894dd18625aac22f88f10eb61e1497286bb07320abc1b082bb0a62174c0ec821302920e9403280a1031e2124085807f01261832048c00d011a17a40b3808903720cfc18280670102076441492e5103e1e1c4478869031e052485988c919a20abc61d86bf09850236044807b067e32f465d805f03ae09a404686df055e055c07b8bf901222ebc43c8077195102460068140811b00341d3848d02822eba044c6dd060a09e46688cbd0d7a0cfc16c8c3b001a022401581b916a2075c157803d025e03d40ab817d27460bc40e0408984d2075c0dc8b50810f07ccac2407b801a01ec2f481b9010e002c5a740878d7a02bc35e8551067e2d440eb817504d20b643758c3b17720abc0ab815524e20374004877880f7003419f81672cda050c03cc23306a63c42039c00d15762ac42b482fa804f00340b38197073e070c01382330616050a013c00d032e0cfc0b3839f060a19cc56f8add1126009c478875b111e1aec2e992e5074a076403d884680770594304877f26521474069850100750156166815d0d92015409481b916ce046c03c8b8280ab06e402a8b5f059a046c1c48b6f2cbe22043b18627068a1b240428b37118a1c140398b72810b0d3445686492351015600680550d86054416686c902ba06e416c8b350c7201e625d901c80e71b44129406b801a029a034c51d0395017e00680bf038605c202dc00d017d014e0068aa10dba2b7a027c00d04d5012e0068abb14ea15ac558401b801a06ec06f801b149900e60fc849f0f62006201ac00d017a29ec1518ab08067075c94c40318116021c010401f83f203ba00ec71309ae0b0a00dc30b2bee2e1a006c1c5001900462ef80650401003600d801d003e004404281dd005600c4153819d01220b0c01982ff00d20032019c01f0062007400d80110056077412880890d6900c600f80110056006c0ee801d01ce11ac04884aa803f007409a802b0036007c0e68250803f007c00e8135094a006c0188185001202d2018c01f026e006c0ee805b0001007e00e81350056006c21381dd003a006c3bf8000803b007c00e809b2e75007600e80950c6a0064044801b00220774015810d0112006c07480e5013204ca00fc01f003a025400c80310256022405d84a88063007c00e80190022025401881a9001100c600e801f0032006c00881330056077404480950d36128c07496710a8600d41678758805f06340c1818901a60eec73d814b0239007e00f86972e75007e0088123003b0cec056801a8023078c046819b000200cc00f83e700620cac0798011044243e2008c0010a0202240198031003e0cac1f380f3044e42b40ba9219007219cc89f810100224854349819908e60ac40178fbe80230cac0008227215a0f9c114933b003a004480a4039865644fc1f380f300020054114809b0b96179c00e8089242a43e499d8275061207fc0df9014803f00c400080330072007c05c4039803e00040198031007200bc08091c122663edc02f804b0996202c9ab819b09ce140420885db23d9012e339867f013647a201cc001006200cc23793a123821474273850123da08a400e822121de))) (q (ReplayFast.packedGroup 6 0x3e42a78ab08067003400880210e422ac4b36803d15350086006803300422bcc0018035000a51ac0618a56806b0034009803300422bcc00180f905b6189c56f86bd15321b241a282d9010a2aaa019c02103ce00cc2998013001a000c010825300661b4414381e705b603f41bb864901aa00d41268f8928d6082a01ac00d0026000c06a864906ee027c7c44033801a004c01082530da20a1c1d881e7000603e416d803301fa0ddc32480d504ee00d452a8a831552027c0c8838b108608e46a787a91fa6538c0d34035801a000c06a80f9297e3e24440806b01521d8c19f95bf149900ce11e8020805700340764021801a004455d8013001a004417d82db000603e40108a470ac2220c4028881102e00ac5588011079e007a015c00d00220a5c09f84a715610086009800d000603e400882fb0aaa0b6c31381d715620f3c38b88811106205c402801f04d204fcb6892af035a2a2200fc013001a000c07c855505b6189c00b80e28023004c006800301f20b6c00880210056007c4ff804b11020d6c1d187c515be2aac0dd866314ae0b0454c402b8026003416d83bf0552040c01a803303760084008802b00a100d6009800d05b60a8c00881188043004c006801105b600841548103006a06ec1488a44806b004c00682db00420aa408182a303760e041488a408067004c00682db070200d2010c013001a000c1a382db077e03e400f8627070627fc025888111060e741d088170eca0f640068021001a000c07c818b001a000c0198f11058a1b4442082ef14e206d40eb8399052256da019c00d006501460068aab0192295a008c013001a0efc00885e905b6014400180f90316007c2a981030376018c1a386bd046e03040fc839f00960a8c02d88dc80c70034526801d00b7004c148874704850146009800d000603e416d8627003d0046009800d073e0b6c00882a3003e012e006801300060d1c16d83c701f10046006801300060e7c1a382db01f200441e3801e80230034009800305b603e4008852d0a62012c0414011801a004c16d800300b60aa408181670dc20d1c07c80110cfa19fc383886910d606ec40f880124fa27fc028405b801a004c16d800302ce1b841cf834701f2189430f86830e0e21a43e4881f064a0c5c0ec81cf057a177c194828a8023003400982db00060aa408181670dc20d1c07c8011062e06ec3e587cf0f92200493e882710d227fc383868700a3014424085232cfd014600680a1018a2952008c00d0026000c0b386e105b603e400881d90097208493e89ff003d004600680130dc20d1c16d8011018e21843444011801a004c00180f905b600441324033a2ba29ea010c2970bd1007e0068021003d00ae00683b5036654740b2830b027d0086006802102060a4403180c90026003416d8af315060ce4554402180260034001834701f20b6c12382a906fe18ac010864900560acc364877b22c500ae009800d03ae0efc57987470fc2077c00e85e88043003400fc1bb14a9000e00181ca803b0034009801e8007003400183bf00ee02fc009846300060efc0e6801d005614749dc93c10e8e000200ec00d00ee07e409f8003003a05940b383df05950076006807703f204fc2318003039a00740dd830b14ae1c441de849703550076006915d00ee000c1fc8203051a0284065861d016e004c00682db068e06ec35b8a40800700340018021003a00cc09f803d876a0f7c0da816501fe012a019d51d0005007600e82d1002600340018021003a0bec16d80c1156215440288593151100760e5800d0006008417d801d027e1c4455884a707c2291c5448399057e0d2c16182f72bbd00760068003004204fc1db86e905f6118c420801d1562147425383e1148e2a24938849500660e64211402180a60034010813f007a22b4006810300b651ac3bd405b801a1b6c2b3805b15ba0f7c00281650162295202dc013001a1b6c16d838d049a05fca358a8e80af063403a40218026003416d81cb03f200ac060802102be004c0fc834d026251ac022c00d06260112010c1f902de05dc27f850109f61cdc1708021001a22b402b831302b6011202bc013069a0eac1c882bf020e5a3411f84651b4a0b1a022c00d0ef61b240ae9026807b54740068af3001a04fc56f84a714ae08ec93881490a5e040a001c00d00060114029800515e6295c01e813f094e2b7a01ec03d2dc1014e0f3824e808b0034022800315760ef438881cd1115013e19f8078808b0b44009800d0ffe0b6c0608ab1079e0bec2a88439046e291c31480cd14bd00f6168802b039a118c9dc81ca8007000c00696e1251201bc00283af0e42073423181cb007a0dd4014802b04d219d40a793191b020114189403da7721c62001c00d153600f401581cd009e17a423181cb0586212c27c815b0dba000a027c03d005601ec22f403d801a0734134813f2cda2ac201dc00d008e4f9c068403786a200da01cc1d70de500be1a682f8805b004c1504027802609b2003c00705d9006e006806d2885004e0068013004e00b42f4801b046a07b414f834f030a0a94b5381b903ae187459f8b1f28ce2cda00dc00d005a06c42f4801b004e00bc005803918e2319c05182dd035a309201cc0c905820f7c0b2846d197a028c618402f801a009c009801b061a0f7c0b2802d036217a40dc8b4f16a20cc45a382dd0f46) (q (ReplayFast.packedGroup 6 0x4002823b0022073400980030029001e005800f03f20004b708009000a08ec00b853b00220034003956113c1001e004800b001e07e400096e1000a08ec00b853b002200343888015005215040038019058e19041e6822e802f0004b708009075e1fbc005800f03f205e40a29289000e005c00c84a5040e0b0c00ac00b001e07e4004867500020ebc3f796e102f2001411d8007008a005200bc0012dc200241d787ef0016003c0fc8179028a22e4ad680050476001c01d801103b656c4129801580da005426f40118002002c00781f9007a0024002823b000e08c433a806d09be06dc37086db094e3222007c00b0a3a016c0028007001e005c0088066802f003c000800504760044024400f80025b8400584ff00b6001c060805d004a3bc406c8efa8017072c00083af0fde4a2400380050fca002411d802b008a0084023817900fa09c414c806a801300243648005000e002c00b80570002001411d800e802f1b2400080050476001c0f5800f802a046a005c34d00010026a358000800b0004002815d00025b8409e928900de1214004800703f2047a004c0012dc204f4944806f000a001c004872f0016010400c84ff04e1002e2428000801305740028000800f002400080050026006c004800700020ebc3f796e1000a005c168800b02f2051416182cd001d005e000800500260026004801b0012002c0e6800700020ebc3f796e1000a072c0c282d1088a112c98c961b028a0b0ca0a828d06d600a424596c7001f1b2433a8001002a068c26f8e5c80170004b70928902d6006c0e580310896003a004c001251200140d2800b00c200fc00880090726025c88f4011ac1e0002005c001075e022c93a8001251200140d28007075e00241c988ad079600545938b1f044600041c996e1000a0854130861d01ba05b401e966d0325002600086c9000a005c019804d03463e12003c001251200140f38185039a06940098003847a4fcc0f3800500a6005c019804d1f11000600380010022002a000c00700ee001c0ba8003213a0acc9e0812f003a00f40048001002e007c8ae804b0056010c01783e10065007e04593990071002600e851c800f004400a800106ae008c0048b47169e0e14b2e86bd0aa2220440b8007003e2d14168803d09a205fc26e8b5107ce59f410188b7161d001e00a8357169e597444187651102205c43d927b0aa21af431480070d1a009c375833f16620624957951d0079009e32786d12b462d4436d87230e4a0a4c01e40238012001c00a805d018200445a382d7169d002600a8011001100060088001039a00b4011803d009e00dc1cb8069030a015401a8058804700b400a8b47169e1af42a8800900020b44a8e805b00ba0304598833f046e1c2430e88710ffa008c1f3828c8003005401680010022017c031951d00122d3c2a8862716621af419f8237004e0302027c015168e2d3c59886e102ce013a000c03d0002014435986c90d4a00b40a480150022017c0318009169e1544313877680a30f7c0168051072e0d2c15f968d0c0101460168037802a004402f8b2107c22d3a000c02d000242749e088b900424cec0f78179006e1b240f28050806f00dc1cb81e52d8d00de0088036805b075c148802c800300f400a801100be0004b368b50808301ac0328024804f0a5c013403581960fe4101401b808200d400d4041a71a03ec020806080ab1c44001401b8036080a000c30d0001004e0098055000101b608b800080d7004c08940678026023a032c0130135018e0388000801b00340674061801a50d202ec3710001016e040800080a3004c096404d801a082a024c0130091012e00983630001011600696be807b00342f44035801a0132019c013043500be00981c68057124c0004021801a3e0a00fc4bb0001005e0098648802b06e4000401183860002004c0131699001e15580008007004c3a340018026003400880010006008407c82db0316001c3138111005e293435e871711021d8c46280b328d61b24189801505ba07e409f400780220014006801115ba000c010802b000e002435986c902d200f2003c00d002229540158001004207e4003813f28d61dec0d38387032900260158009002b00343bd842c8013583c0084007801a00040fc813f0006004401087212dc200140b280b3050659b408a8adc8003004c00680030022008416d80350026003416d8001027e030428e80030022008407c966d01c200bc059946b008a0c4c0ae840c8003004c00684e70006005c008802101f20b6c0608001001200bc00f8033000e00543c185e70096038456e81111499012e01091cd2366439436e80aa8067004c0068003002e03e416d92270c4e0ddc56e803308fd007e00f801109fe5b82017c0050021000600f8011000213fc28080050026003416d80c100420044001804b002a1e0c2f3802f01660cfc36e91b104520172025c00d004200440019261008a1b7401ed46b0165007e006801305b6007c0ef8537024e0304924401f80260034010801100060b6c00f803595ba04440028a4c803f003400980030012005c07c82db003e0ddc06083030067000c14787830b86011200fc00d000603e407080612876474a008c013001a00445588035006617a400180210e4203e416d82fb0c4e1af438b88811106205c4028027003d00d600680110006) (ReplayFast.packedGroup 1 0x90002001411d800b25125b841d787ef001e07e40bc88b9028a001c0018021001a073412082310cea49d40e883ee8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37019 : (runProg 6 (evenMask 217) (s37019,get4 s37019 0) p37019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h44 h60 h64 h76 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R Z7250 u44 44),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4607,(R Z7778 u44 44),(R Z959 u20 20)⟩,⟨(R Z1762 u106 106),(R Z5540 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2664 84),Z6548,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u12 Z159 12),Z3876,Z7390,(R u12 Z159 12)⟩,⟨Z1169,Z4822,Z1169,Z1169⟩,⟨Z1948,Z5679,Z1948,Z1948⟩,⟨Z2852,Z6758,Z2852,Z2852⟩⟩,⟨⟨Z353,Z4155,(R Z7608 u104 104),Z353⟩,⟨Z1358,(R Z5095 u106 106),Z1358,Z1358⟩,⟨Z2225,(R Z5816 u126 126),Z2225,Z2225⟩,⟨(R u60 Z3067 60),(R Z6866 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4447,(R Z7696 u64 64),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1503 29),Z5186,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),Z6228,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3403,Z7024,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7272 u44 44),(R u65 Z31 65)⟩,⟨(R u84 Z1025 84),(R Z4687 u126 126),(R (R Z7800 u44 44) u104 104),(R u84 Z1025 84)⟩,⟨Z1819,Z5580,Z1819,Z1819⟩,⟨Z2742,(R Z6608 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z247,Z3991,Z7525,Z247⟩,⟨Z1209,(R Z4842 u106 106),Z1209,Z1209⟩,⟨(R u103 Z2016 103),Z5712,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6805 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z369,Z4186,(R Z7638 u88 88),Z369⟩,⟨Z1396,Z5116,Z1396,Z1396⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5980,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3211,(R Z6905 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z717,(R Z4507 u126 126),(R Z7715 u44 44),Z717⟩,⟨(R u29 Z1555 29),(R Z5441 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6364,Z2522,Z2522⟩,⟨Z3501,(R Z7112 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7331 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4754,(R (R Z7817 u64 64) u104 104),(R u93 Z1077 93)⟩,⟨Z1848,(R Z5615 u126 126),Z1848,Z1848⟩,⟨Z2779,Z6660,Z2779,Z2779⟩⟩,⟨⟨Z287,Z4015,Z7552,Z287⟩,⟨(R u93 Z1286 93),Z4862,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z5739,Z2049,Z2049⟩,⟨(R u60 Z2962 60),(R Z6831 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u65 Z441 65)⟩,⟨(R u12 Z1425 12),Z5137,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2325 109),Z6048,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,(R Z6971 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z792 16),Z4536,(R Z7740 u64 64),(R u16 Z792 16)⟩,⟨(R u16 Z1620 16),(R Z5471 u126 126),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,(R (R Z7145 u44 44) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,Z7359,(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),Z4803,(R Z7842 u64 64),(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5652 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2821 103),(R Z6712 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4046,Z7585,(R (R Z324 u15 15) u39 39)⟩,⟨Z1336,Z4889,Z1336,Z1336⟩,⟨(R Z2159 u44 44),Z5779,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3009 60),(R Z6849 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4394 u106 106),(R Z7678 u88 88),(R Z510 u106 106)⟩,⟨(R u29 Z1477 29),Z5159,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6136,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3331,(R Z6994 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R Z907 u20 20),Z4568,(R Z7758 u64 64),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5512,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R Z7214 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R Z7256 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R Z4616 u126 126),Z7784,(R u84 Z969 84)⟩,⟨(R Z1786 u39 39),(R Z5549 u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u84 Z2673 84),Z6564,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z179 84),Z3880,(R Z7397 u64 64),(R u84 Z179 84)⟩,⟨Z1190,Z4827,Z1190,Z1190⟩,⟨Z1957,(R Z5692 u106 106),Z1957,Z1957⟩,⟨(R Z2861 u64 64),Z6766,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z357,(R Z4164 u106 106),(R Z7612 u44 44),Z357⟩,⟨Z1369,(R Z5100 u126 126),Z1369,Z1369⟩,⟨Z2235,(R (R Z5848 u106 106) u126 126),Z2235,Z2235⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6871,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4454,Z7700,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1507 29),Z5420,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6252,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R Z7030 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,Z7281,(R u1 Z36 1)⟩,⟨(R u84 Z1035 84),Z4696,(R Z7804 u104 104),(R u84 Z1035 84)⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨Z2749,(R Z6624 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z267,Z3996,Z7533,Z267⟩,⟨Z1216,(R Z4847 u126 126),Z1216,Z1216⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5718 u106 106),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u113 Z2928 113),Z6812,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4318,(R Z7643 u88 88),(R u16 Z373 16)⟩,⟨Z1408,Z5122,Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z5992,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3233 u64 64),Z6911,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4516,Z7724,(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),(R Z5452 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6380,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,Z7118,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R (R Z7336 u44 44) u88 88),(R u65 Z69 65)⟩,⟨Z1107,Z4758,(R (R Z7822 u44 44) u64 64),Z1107⟩,⟨Z1858,Z5621,Z1858,Z1858⟩,⟨(R Z2784 u126 126),Z6676,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z291,(R Z4024 u106 106),(R Z7565 u64 64),Z291⟩,⟨(R u93 Z1299 93),Z4867,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2053 u39 39),(R Z5745 u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6836,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z459,Z4356,(R (R Z7664 u88 88) u104 104),Z459⟩,⟨Z1440,Z5142,Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z6068,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z6976 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4546 u126 126),(R Z7744 u104 104),(R u16 Z797 16)⟩,⟨Z1645,Z5477,Z1645,Z1645⟩,⟨Z2574,Z6444,Z2574,Z2574⟩,⟨Z3572,(R Z7149 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,Z7364,(R u65 Z116 65)⟩,⟨Z1146,Z4808,(R Z7848 u64 64),Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5657,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2828,Z6722,Z2828,Z2828⟩⟩,⟨⟨(R u79 Z331 79),Z4132,Z7591,(R u79 Z331 79)⟩,⟨Z1345,Z4894,Z1345,Z1345⟩,⟨Z2209,Z5785,Z2209,Z2209⟩,⟨Z3038,Z6853,Z3038,Z3038⟩⟩,⟨⟨(R Z538 u15 15),Z4404,(R Z7682 u88 88),(R Z538 u15 15)⟩,⟨(R u93 Z1486 93),Z5164,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6156,Z2435,Z2435⟩,⟨Z3339,Z7004,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z922 84),Z4576,(R Z7765 u64 64),(R u84 Z922 84)⟩,⟨Z1723,Z5521,Z1723,Z1723⟩,⟨(R u113 Z2612 113),(R Z6508 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R (R Z7230 u88 88) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,Z7262,(R u65 Z23 65)⟩,⟨Z979,(R Z4656 u106 106),Z7789,Z979⟩,⟨(R Z1791 u39 39),(R Z5557 u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2705,(R Z6576 u44 44),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R (R Z7505 u44 44) u88 88),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),Z4832,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z5698,Z1969,Z1969⟩,⟨(R Z2866 u64 64),(R Z6772 u44 44),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z361 16),Z4171,Z7621,(R u16 Z361 16)⟩,⟨Z1381,Z5105,Z1381,Z1381⟩,⟨(R Z2240 u111 111),Z5856,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4470,(R Z7706 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6276,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R Z7067 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7286 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z4707,(R Z7808 u104 104),(R u84 Z1039 84)⟩,⟨Z1834,(R Z5601 u106 106),Z1834,Z1834⟩,⟨Z2757,(R Z6635 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z275,Z4002,(R Z7540 u104 104),Z275⟩,⟨(R Z1224 u20 20),(R Z4852 u106 106),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2041,(R Z5723 u126 126),Z2041,Z2041⟩,⟨Z2942,(R (R Z6822 u44 44) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4328,(R Z7649 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z6001 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3242,(R Z6931 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4525 u106 106),(R Z7732 u64 64),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1583 93),Z5458,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),Z6396,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3534,Z7132,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3803,Z7343,Z88⟩,⟨Z1117,Z4763,(R Z7830 u44 44),Z1117⟩,⟨(R Z1865 u104 104),(R Z5634 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2796,Z6683,Z2796,Z2796⟩⟩,⟨⟨Z295,Z4031,(R (R Z7570 u88 88) u104 104),Z295⟩,⟨Z1316,Z4872,Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R Z5752 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R Z6841 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z475 12),Z4366,(R (R Z7668 u44 44) u88 88),(R u12 Z475 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5147,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z6084,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z6982,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4550,(R Z7748 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5490 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z6460 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3579,Z7161,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R Z7372 u104 104),(R u65 Z126 65)⟩,⟨Z1153,Z4813,Z1153,Z1153⟩,⟨Z1925,Z5662,Z1925,Z1925⟩,⟨Z2835,Z6729,Z2835,Z2835⟩⟩,⟨⟨(R u103 Z336 103),Z4138,(R Z7597 u104 104),(R u103 Z336 103)⟩,⟨Z1349,Z4900,Z1349,Z1349⟩,⟨(R Z2213 u44 44),(R (R Z5800 u106 106) u126 126),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3047 u124 124),(R Z6857 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4418,(R (R Z7687 u64 64) u88 88),(R u79 Z555 79)⟩,⟨(R u93 Z1492 93),(R (R Z5176 u106 106) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6184,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3353,(R Z7012 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z926,Z4587,(R Z7770 u104 104),Z926⟩,⟨Z1735,Z5528,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z6524,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,(R (R Z7237 u64 64) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R Z7266 u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),(R Z4671 u106 106),(R Z7796 u64 64),(R u84 Z1018 84)⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3978,Z7517,(R u65 Z227 65)⟩,⟨Z1200,Z4837,Z1200,Z1200⟩,⟨(R Z1973 u104 104),(R Z5707 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2877,Z6796,Z2877,Z2877⟩⟩,⟨⟨Z365,Z4176,(R Z7633 u88 88),Z365⟩,⟨Z1385,Z5111,Z1385,Z1385⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5871 u126 126),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3180 u64 64),(R Z6883 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4492,(R Z7710 u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1532 93),Z5433,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6292 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7097,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R Z7319 u64 64),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R Z4716 u126 126),(R Z7812 u104 104),(R u29 Z1044 29)⟩,⟨Z1841,(R Z5606 u126 126),Z1841,Z1841⟩,⟨Z2770,(R Z6648 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z282,Z4008,(R Z7544 u104 104),Z282⟩,⟨(R u29 Z1255 29),(R Z4857 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R Z5734 u106 106),Z2045,Z2045⟩,⟨Z2953,(R Z6827 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z406,(R Z4342 u106 106),(R Z7655 u88 88),Z406⟩,⟨(R u60 Z1417 60),Z5132,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u111 111),Z6956,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4530,Z7736,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5463,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R Z7137 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R Z7354 u104 104),(R u1 Z92 1)⟩,⟨Z1131,Z4799,Z7834,Z1131⟩,⟨(R Z1869 u104 104),Z5643,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2812 u39 39),Z6696,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z299,Z4036,(R Z7576 u88 88),Z299⟩,⟨Z1329,(R Z4884 u106 106),Z1329,Z1329⟩,⟨(R Z2133 u106 106),(R Z5769 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3004 60),Z6845,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4378,(R Z7673 u88 88),(R Z506 u76 76)⟩,⟨(R u29 Z1471 29),Z5152,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R Z6100 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3322,Z6987,Z3322,Z3322⟩⟩,⟨⟨Z883,Z4555,(R Z7752 u44 44),Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5502,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6476 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R Z7187 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R Z7377 u44 44),(R u65 Z130 65)⟩,⟨Z1160,Z4817,Z1160,Z1160⟩,⟨Z1943,(R Z5670 u126 126),Z1943,Z1943⟩,⟨Z2844,Z6754,Z2844,Z2844⟩⟩,⟨⟨(R u79 Z343 79),Z4147,(R Z7604 u64 64),(R u79 Z343 79)⟩,⟨Z1354,Z5090,Z1354,Z1354⟩,⟨Z2218,Z5807,Z2218,Z2218⟩,⟨Z3051,(R Z6861 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z562 u76 76),Z4435,Z7691,(R Z562 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5181 u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6212,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3373,(R Z7016 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z953,Z4599,(R Z7774 u104 104),Z953⟩,⟨Z1751,(R Z5535 u106 106),Z1751,Z1751⟩,⟨(R u60 Z2639 60),Z6536,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3653,Z7245,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,Z7251,(R u1 Z4 1)⟩,⟨(R Z960 u20 20),Z4608,(R Z7779 u44 44),(R Z960 u20 20)⟩,⟨(R Z1763 u106 106),Z5541,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6552,Z2666,Z2666⟩⟩,⟨⟨(R Z164 u20 20),Z3877,(R Z7391 u64 64),(R Z164 u20 20)⟩,⟨Z1170,(R Z4824 u126 126),Z1170,Z1170⟩,⟨Z1949,(R Z5688 u106 106),Z1949,Z1949⟩,⟨Z2853,Z6759,Z2853,Z2853⟩⟩,⟨⟨Z354,Z4156,(R Z7609 u104 104),Z354⟩,⟨Z1359,Z5096,Z1359,Z1359⟩,⟨Z2229,(R Z5838 u106 106),Z2229,Z2229⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6868 u44 44) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4450,(R Z7697 u104 104),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1504 29),(R Z5188 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6240,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z7025,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7275 u44 44),(R u65 Z32 65)⟩,⟨(R u84 Z1029 84),Z4691,(R (R Z7801 u44 44) u104 104),(R u84 Z1029 84)⟩,⟨Z1821,(R Z5586 u126 126),Z1821,Z1821⟩,⟨Z2743,(R Z6612 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z261,Z3992,(R Z7530 u64 64),Z261⟩,⟨Z1210,Z4843,Z1210,Z1210⟩,⟨(R u103 Z2019 103),Z5713,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2893,Z6808,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z370 16),Z4187,(R Z7640 u88 88),(R u16 Z370 16)⟩,⟨Z1402,Z5117,Z1402,Z1402⟩,⟨(R u45 Z2297 45),(R Z5984 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3228,Z6907,Z3228,Z3228⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4512,Z7720,(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),Z5444,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,(R Z7115 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7332 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4755,(R Z7818 u44 44),(R u93 Z1082 93)⟩,⟨Z1852,Z5616,Z1852,Z1852⟩,⟨(R Z2781 u126 126),Z6664,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z288,Z4016,Z7555,Z288⟩,⟨(R u93 Z1287 93),Z4863,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,(R Z5741 u126 126),Z2050,Z2050⟩,⟨Z2965,(R Z6832 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4351,(R (R Z7661 u88 88) u104 104),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),Z5138,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6056 u88 88),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3310,(R Z6972 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4538,(R (R Z7741 u44 44) u104 104),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u16 Z1623 16),Z5472,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7146 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,Z7360,(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),Z4804,Z7844,(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5653,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2822,Z6713,Z2822,Z2822⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4047,Z7588,(R (R Z325 u15 15) u39 39)⟩,⟨Z1337,Z4890,Z1337,Z1337⟩,⟨(R Z2160 u44 44),(R Z5781 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3018,Z6850,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4395 u106 106),(R Z7679 u88 88),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z5160,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z6140 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z6998,Z3333,Z3333⟩⟩,⟨⟨Z908,Z4571,Z7760,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5515,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,Z7224,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7257 u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),Z4619,Z7785,(R u84 Z970 84)⟩,⟨(R Z1787 u39 39),Z5553,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2675 u124 124),(R Z6568 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,Z7491,(R u84 Z183 84)⟩,⟨Z1191,Z4828,Z1191,Z1191⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨(R Z2862 u64 64),Z6769,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z358 16),Z4166,(R Z7615 u44 44),(R u16 Z358 16)⟩,⟨Z1370,Z5101,Z1370,Z1370⟩,⟨(R Z2236 u111 111),(R Z5849 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6872,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z579 12),Z4455,Z7702,(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),Z5421,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7282 u64 64),(R u1 Z37 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4702 u126 126),(R Z7805 u104 104),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1828,Z5594,Z1828,Z1828⟩,⟨Z2750,(R (R Z6628 u64 64) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z269,Z3998,Z7534,Z269⟩,⟨Z1217,Z4848,Z1217,Z1217⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5719,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u113 Z2933 113),(R Z6817 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4322,(R (R Z7644 u88 88) u104 104),Z380⟩,⟨Z1409,Z5123,Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z5993,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3234 u64 64),Z6912,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4518,Z7725,(R Z722 u77 77)⟩,⟨(R u93 Z1580 93),Z5454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R Z7120 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R Z7338 u88 88),(R u65 Z70 65)⟩,⟨Z1108,Z4759,(R Z7824 u44 44),Z1108⟩,⟨Z1859,(R Z5623 u126 126),Z1859,Z1859⟩,⟨(R Z2785 u126 126),Z6679,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z292,Z4026,(R Z7566 u64 64),Z292⟩,⟨Z1304,(R Z4869 u106 106),Z1304,Z1304⟩,⟨(R Z2054 u39 39),Z5746,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6838 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4362 u126 126),(R (R Z7665 u88 88) u104 104),(R u12 Z471 12)⟩,⟨(R u84 Z1441 84),Z5143,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2332 45),(R Z6072 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u126 126),(R Z6977 u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4547 u126 126),(R Z7745 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5479 u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,(R Z6448 u64 64),Z2575,Z2575⟩,⟨Z3574,(R (R Z7151 u64 64) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R Z7369 u64 64),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z4809,(R Z7852 u64 64),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5658,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),(R Z6723 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4134,Z7592,(R u103 Z333 103)⟩,⟨Z1346,(R Z4896 u126 126),Z1346,Z1346⟩,⟨(R Z2210 u44 44),(R Z5788 u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3042,Z6854,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z550 79),Z4406,(R Z7683 u88 88),(R u79 Z550 79)⟩,⟨(R u93 Z1488 93),(R Z5172 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2444 16),Z6164,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3341,(R (R Z7009 u44 44) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z923 84),(R Z4583 u126 126),(R Z7767 u64 64),(R u84 Z923 84)⟩,⟨Z1725,Z5522,Z1725,Z1725⟩,⟨(R u113 Z2613 113),Z6512,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3639,(R (R Z7231 u44 44) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7263,(R u65 Z24 65)⟩,⟨Z980,(R Z4659 u106 106),(R Z7790 u64 64),Z980⟩,⟨(R u103 Z1796 103),(R Z5567 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z218,Z3885,(R Z7509 u88 88),Z218⟩,⟨(R Z1197 u88 88),Z4833,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,(R Z5700 u126 126),Z1970,Z1970⟩,⟨Z2867,Z6773,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z362 16),Z4172,Z7625,(R u16 Z362 16)⟩,⟨Z1382,(R Z5108 u106 106),Z1382,Z1382⟩,⟨(R Z2241 u111 111),(R Z5864 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4471,(R Z7707 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),Z5427,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6280,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z7085,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7291 u64 64),(R u1 Z42 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4708,(R Z7809 u104 104),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨Z2759,(R Z6636 u44 44),Z2759,Z2759⟩⟩,⟨⟨Z276,Z4003,(R Z7541 u104 104),Z276⟩,⟨(R Z1226 u20 20),Z4853,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2042,Z5724,Z2042,Z2042⟩,⟨Z2946,(R Z6823 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4331,(R (R Z7651 u64 64) u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z5128,Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z6004 u44 44),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3246,(R Z6947 u88 88),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4526 u106 106),(R Z7733 u104 104),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6400 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,Z7351,(R u1 Z89 1)⟩,⟨Z1119,Z4764,(R (R Z7831 u44 44) u64 64),Z1119⟩,⟨(R Z1866 u104 104),(R (R Z5636 u106 106) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2808 u39 39),Z6684,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z296,Z4032,(R (R Z7571 u44 44) u88 88),Z296⟩,⟨Z1321,(R Z4874 u126 126),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5756,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3000 60),Z6842,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z478,Z4368,(R (R Z7670 u44 44) u88 88),Z478⟩,⟨(R u29 Z1468 29),Z5148,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z6088,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z6983,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4551,(R Z7749 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5492 u106 106) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,Z7165,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R Z7373 u104 104),(R u65 Z127 65)⟩,⟨Z1154,Z4814,Z1154,Z1154⟩,⟨Z1936,(R Z5665 u106 106),Z1936,Z1936⟩,⟨Z2840,(R Z6736 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R Z7598 u44 44),(R u79 Z340 79)⟩,⟨Z1350,(R Z4903 u126 126),Z1350,Z1350⟩,⟨(R Z2214 u44 44),(R Z5801 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3048 u124 124),(R Z6858 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4420,Z7688,(R u79 Z556 79)⟩,⟨(R u93 Z1493 93),(R Z5177 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6192,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3357,(R Z7013 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z927,Z4588,(R Z7771 u104 104),Z927⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6528,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,(R Z7240 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7267 u104 104),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z4675,(R (R Z7797 u44 44) u104 104),(R u84 Z1019 84)⟩,⟨(R u103 Z1809 103),Z5576,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2731,Z6596,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z3979,Z7522,(R u65 Z232 65)⟩,⟨Z1203,Z4838,Z1203,Z1203⟩,⟨(R Z1974 u104 104),Z5708,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6797,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z366,(R Z4182 u126 126),(R (R Z7635 u88 88) u104 104),Z366⟩,⟨Z1389,(R Z5113 u126 126),Z1389,Z1389⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5956,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3181 u64 64),(R Z6889 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z696,Z4495,(R (R Z7711 u64 64) u104 104),Z696⟩,⟨(R u93 Z1534 93),Z5434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z6352,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R Z7099 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7320 u88 88),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4719,(R Z7813 u104 104),(R u29 Z1057 29)⟩,⟨(R Z1844 u44 44),Z5607,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2772,(R (R Z6649 u44 44) u64 64),Z2772,Z2772⟩⟩,⟨⟨Z284,Z4011,(R (R Z7545 u64 64) u104 104),Z284⟩,⟨(R u29 Z1266 29),Z4858,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2046,(R (R Z5736 u106 106) u126 126),Z2046,Z2046⟩,⟨(R u60 Z2957 60),(R (R Z6828 u64 64) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z429,(R Z4343 u106 106),(R Z7657 u88 88),Z429⟩,⟨(R u12 Z1419 12),Z5133,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3263 u111 111),Z6960,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4531,Z7737,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1594 93),Z5464,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,(R Z7138 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R Z7355 u44 44),(R u1 Z99 1)⟩,⟨Z1139,Z4800,Z7835,Z1139⟩,⟨(R Z1870 u104 104),(R Z5645 u126 126),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2817,(R Z6700 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z300,(R Z4042 u126 126),Z7578,Z300⟩,⟨Z1330,(R Z4885 u106 106),Z1330,Z1330⟩,⟨Z2156,(R Z5770 u106 106),Z2156,Z2156⟩,⟨(R u60 Z3005 60),Z6846,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4379,(R Z7674 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),(R Z5155 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6120,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z6988,Z3325,Z3325⟩⟩,⟨⟨(R Z904 u20 20),Z4556,(R (R Z7753 u44 44) u64 64),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5505,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6480 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,(R Z7203 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z7383,Z141⟩,⟨Z1161,(R Z4819 u106 106),Z1161,Z1161⟩,⟨Z1945,Z5671,Z1945,Z1945⟩,⟨Z2846,Z6755,Z2846,Z2846⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4148,(R (R Z7605 u44 44) u104 104),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1355,Z5091,Z1355,Z1355⟩,⟨Z2219,(R Z5809 u126 126),Z2219,Z2219⟩,⟨(R u60 Z3054 60),(R (R Z6862 u64 64) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4436,Z7692,(R u16 (R u12 Z566 12) 16)⟩,⟨Z1500,Z5182,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6216,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z7017 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z954,Z4602,(R (R Z7775 u64 64) u104 104),Z954⟩,⟨(R Z1759 u106 106),Z5536,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u60 Z2645 60),(R Z6540 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3654,(R Z7247 u64 64),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7252,(R u1 Z8 1)⟩,⟨(R u84 Z967 84),(R Z4614 u126 126),(R (R Z7781 u44 44) u64 64),(R u84 Z967 84)⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨(R u84 Z2667 84),Z6556,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z173 84),Z3878,(R Z7394 u64 64),(R u84 Z173 84)⟩,⟨Z1172,Z4825,Z1172,Z1172⟩,⟨Z1950,(R Z5689 u106 106),Z1950,Z1950⟩,⟨Z2856,Z6761,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z355 16),(R Z4162 u106 106),(R Z7610 u104 104),(R u16 Z355 16)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2230,(R Z5843 u106 106),Z2230,Z2230⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6869,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4451,(R Z7698 u44 44),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),Z5189,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6244,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,Z7028,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,Z7278,(R u65 Z34 65)⟩,⟨(R u84 Z1030 84),Z4694,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u84 Z1030 84)⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨Z2746,(R Z6616 u104 104),Z2746,Z2746⟩⟩,⟨⟨Z262,Z3994,(R Z7531 u104 104),Z262⟩,⟨Z1211,Z4844,Z1211,Z1211⟩,⟨(R u103 Z2022 103),(R Z5715 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),Z6809,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4188,(R Z7641 u88 88),(R u16 Z371 16)⟩,⟨Z1406,Z5118,Z1406,Z1406⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3229,Z6908,Z3229,Z3229⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4514,Z7721,(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),Z5445,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R Z6372 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7116 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R Z7333 u88 88),(R u65 Z67 65)⟩,⟨Z1091,Z4756,(R Z7820 u44 44),Z1091⟩,⟨Z1853,(R Z5618 u106 106),Z1853,Z1853⟩,⟨(R Z2782 u126 126),Z6668,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z289,(R Z4022 u106 106),Z7559,Z289⟩,⟨(R u93 Z1292 93),Z4864,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2051 u39 39),Z5742,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6833,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R (R Z7662 u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5139,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2329,Z6060,Z2329,Z2329⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z6974 u88 88) u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4539,(R Z7742 u104 104),(R u16 (R u12 Z795 12) 16)⟩,⟨(R Z1628 u64 64),(R Z5474 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7147 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7361 u64 64),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R Z4806 u106 106),Z7846,(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2823 103),(R Z6719 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R Z7589 u104 104),(R u79 Z328 79)⟩,⟨Z1341,(R Z4892 u126 126),Z1341,Z1341⟩,⟨(R Z2162 u44 44),Z5782,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3019,Z6851,Z3019,Z3019⟩⟩,⟨⟨Z512,Z4402,(R Z7680 u88 88),Z512⟩,⟨(R u93 Z1484 93),Z5161,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z6144 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,(R Z7001 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z920 84),Z4572,Z7761,(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6500,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,(R Z7227 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7259,(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R Z4651 u106 106),(R Z7786 u64 64),(R u84 Z971 84)⟩,⟨(R Z1788 u39 39),Z5554,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2681,(R Z6572 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z186 84),Z3882,(R Z7493 u104 104),(R u84 Z186 84)⟩,⟨Z1193,Z4829,Z1193,Z1193⟩,⟨Z1967,Z5694,Z1967,Z1967⟩,⟨(R Z2864 u64 64),Z6770,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z359,Z4167,(R Z7616 u44 44),Z359⟩,⟨Z1375,Z5103,Z1375,Z1375⟩,⟨(R Z2237 u111 111),Z5853,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6873 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4462 u126 126),(R Z7704 u64 64),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1509 29),Z5422,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z7057,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7284,(R u1 Z38 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4703 u126 126),(R Z7806 u104 104),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1830,Z5598,Z1830,Z1830⟩,⟨Z2754,(R Z6632 u44 44),Z2754,Z2754⟩⟩,⟨⟨Z270,Z3999,(R Z7538 u64 64),Z270⟩,⟨Z1221,Z4849,Z1221,Z1221⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5720,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u113 Z2934 113),(R Z6819 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4326,(R (R Z7645 u44 44) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,(R Z5125 u126 126),Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z5996,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3235 u64 64),Z6914,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z767 79),Z4519,Z7727,(R u79 Z767 79)⟩,⟨(R u93 Z1581 93),Z5455,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6388,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7126,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7341 u88 88),(R u65 Z71 65)⟩,⟨Z1111,(R Z4761 u106 106),(R Z7825 u44 44),Z1111⟩,⟨Z1860,Z5624,Z1860,Z1860⟩,⟨(R Z2786 u126 126),Z6680,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z293,Z4027,(R Z7567 u88 88),Z293⟩,⟨Z1307,Z4870,Z1307,Z1307⟩,⟨(R Z2055 u39 39),(R Z5748 u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2997 u106 106) u126 126),Z6839,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4363 u126 126),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u12 Z472 12)⟩,⟨(R u84 Z1444 84),Z5144,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),Z6080,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3315 u124 124),(R Z6979 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4548 u126 126),(R Z7746 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5480,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R Z6452 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,(R Z7152 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R Z7370 u44 44) u104 104),(R u65 Z118 65)⟩,⟨Z1148,(R Z4811 u126 126),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5659,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2832 103),(R Z6724 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u79 Z334 79),Z4135,Z7594,(R u79 Z334 79)⟩,⟨Z1347,Z4897,Z1347,Z1347⟩,⟨(R Z2211 u44 44),(R Z5797 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3044,(R Z6855 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u79 Z551 79),(R Z4414 u126 126),(R (R Z7684 u64 64) u88 88),(R u79 Z551 79)⟩,⟨(R u93 Z1489 93),(R Z5173 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6168 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3351,(R Z7010 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z924 84),(R Z4584 u126 126),(R Z7768 u64 64),(R u84 Z924 84)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u113 Z2614 113),Z6516,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7233 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7264 u64 64),(R u65 Z25 65)⟩,⟨Z988,(R (R Z4666 u106 106) u126 126),(R Z7793 u64 64),Z988⟩,⟨(R u103 Z1797 103),(R Z5568 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,Z7512,(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z4834,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u104 104),Z5701,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2868,Z6774,Z2868,Z2868⟩⟩,⟨⟨Z363,Z4174,(R Z7626 u64 64),Z363⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨Z2273,Z5865,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6881,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4476,(R Z7708 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5429 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7087 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7292 u64 64),(R u1 Z43 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4714 u126 126),(R Z7810 u104 104),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1839 u44 44),Z5603,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2763,(R Z6640 u44 44),Z2763,Z2763⟩⟩,⟨⟨Z277,Z4006,(R Z7542 u104 104),Z277⟩,⟨(R Z1227 u20 20),Z4854,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2043,(R Z5732 u106 106),Z2043,Z2043⟩,⟨(R u60 Z2949 60),(R Z6824 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4334,(R (R Z7652 u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6008,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3255,(R Z6951 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4527 u106 106),(R Z7734 u44 44),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5460,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2549 113),(R Z6404 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3538,Z7134,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R Z7352 u64 64),(R u1 Z90 1)⟩,⟨Z1127,(R Z4766 u126 126),(R (R Z7832 u44 44) u64 64),Z1127⟩,⟨(R Z1867 u104 104),Z5638,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2809,(R Z6688 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z297,Z4034,(R Z7572 u88 88),Z297⟩,⟨Z1322,Z4875,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5757,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3002 60),Z6843,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z491,Z4374,(R (R Z7671 u44 44) u88 88),Z491⟩,⟨(R u29 Z1469 29),(R Z5150 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z6092,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R Z6984 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4552,(R Z7750 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5499,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z6468 u44 44) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,(R Z7181 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R Z7374 u104 104),(R u65 Z128 65)⟩,⟨Z1155,Z4815,Z1155,Z1155⟩,⟨Z1937,Z5666,Z1937,Z1937⟩,⟨Z2841,(R Z6740 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4143,Z7599,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1352,Z5088,Z1352,Z1352⟩,⟨Z2215,Z5802,Z2215,Z2215⟩,⟨(R Z3049 u124 124),(R Z6859 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4426,(R Z7689 u104 104),(R u79 Z557 79)⟩,⟨(R u93 Z1495 93),Z5178,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6196,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3359,(R Z7014 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z934,(R Z4595 u106 106),(R Z7772 u104 104),Z934⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨Z2626,(R Z6532 u64 64),Z2626,Z2626⟩,⟨Z3649,(R Z7241 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7269 u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z1023 84),Z4676,(R (R Z7798 u44 44) u104 104),(R u84 Z1023 84)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨Z2734,(R Z6600 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3980,(R Z7523 u104 104),(R u65 Z233 65)⟩,⟨Z1204,Z4839,Z1204,Z1204⟩,⟨(R Z1976 u104 104),(R Z5710 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6798 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4183 u126 126),(R (R Z7636 u44 44) u88 88),(R u16 Z367 16)⟩,⟨Z1394,Z5114,Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5968,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3182 u64 64),(R Z6893 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z714,Z4496,(R Z7712 u44 44),Z714⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z6356 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,Z7105,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7323,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z4731 u126 126),(R (R Z7814 u64 64) u104 104),(R u93 Z1070 93)⟩,⟨Z1846,(R Z5610 u106 106),Z1846,Z1846⟩,⟨Z2773,(R (R Z6652 u44 44) u64 64),Z2773,Z2773⟩⟩,⟨⟨Z285,Z4012,(R Z7546 u44 44),Z285⟩,⟨(R u29 Z1267 29),Z4859,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,(R Z5737 u106 106),Z2047,Z2047⟩,⟨(R u60 Z2958 60),Z6829,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4346,(R Z7658 u88 88),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),Z5134,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3298,(R Z6963 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4534,Z7738,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5468,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2553 113),(R Z6420 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,Z7140,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,Z7356,(R u1 Z100 1)⟩,⟨Z1140,Z4801,Z7840,Z1140⟩,⟨Z1871,(R Z5648 u126 126),Z1871,Z1871⟩,⟨(R u103 Z2819 103),Z6704,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4043 u126 126),(R Z7580 u104 104),(R Z321 u15 15)⟩,⟨Z1333,(R (R Z4887 u106 106) u126 126),Z1333,Z1333⟩,⟨(R Z2157 u44 44),(R (R Z5772 u106 106) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3006 60),(R Z6847 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4380,(R Z7675 u88 88),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1474 29),Z5156,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z6128,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩,⟨⟨(R Z905 u20 20),(R Z4563 u106 106),Z7754,(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6484 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3616,(R Z7207 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3874,Z7386,(R u12 Z150 12)⟩,⟨Z1165,Z4820,Z1165,Z1165⟩,⟨Z1946,Z5675,Z1946,Z1946⟩,⟨Z2847,(R Z6756 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u103 Z345 103),Z4151,(R Z7606 u104 104),(R u103 Z345 103)⟩,⟨Z1356,Z5092,Z1356,Z1356⟩,⟨Z2223,Z5810,Z2223,Z2223⟩,⟨(R u60 Z3056 60),(R Z6863 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4442 u106 106),Z7693,(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),Z5183,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),Z6220,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3382,(R Z7019 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R Z957 u20 20),Z4603,(R Z7776 u44 44),(R Z957 u20 20)⟩,⟨(R Z1760 u106 106),Z5537,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2651 u20 20),(R Z6541 u44 44),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3656,Z7248,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7254,(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R Z4615 u126 126),Z7782,(R u84 Z968 84)⟩,⟨Z1773,Z5547,Z1773,Z1773⟩,⟨(R u84 Z2670 84),Z6560,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3879,(R Z7396 u64 64),(R u84 Z177 84)⟩,⟨Z1186,Z4826,Z1186,Z1186⟩,⟨Z1956,(R (R Z5691 u106 106) u126 126),Z1956,Z1956⟩,⟨Z2859,(R Z6763 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z356,(R Z4163 u106 106),(R (R Z7611 u64 64) u104 104),Z356⟩,⟨Z1368,Z5098,Z1368,Z1368⟩,⟨Z2231,(R (R Z5845 u106 106) u126 126),Z2231,Z2231⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6870,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4452,Z7699,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1506 29),(R Z5192 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z6248 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3439,Z7029,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7280,Z35⟩,⟨(R u84 Z1031 84),Z4695,(R Z7803 u104 104),(R u84 Z1031 84)⟩,⟨Z1824,Z5588,Z1824,Z1824⟩,⟨Z2748,(R Z6620 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z263,Z3995,(R Z7532 u44 44),Z263⟩,⟨Z1215,Z4845,Z1215,Z1215⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5716,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u113 Z2927 113),(R Z6810 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z372,Z4314,(R (R Z7642 u64 64) u88 88),Z372⟩,⟨Z1407,(R Z5120 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z5989,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R Z6909 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4515,(R Z7722 u64 64),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),Z5450,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),(R Z6376 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R (R Z7117 u64 64) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R (R Z7335 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z1095,Z4757,(R Z7821 u44 44),Z1095⟩,⟨Z1854,Z5620,Z1854,Z1854⟩,⟨Z2783,(R Z6672 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z290,(R Z4023 u106 106),(R Z7560 u64 64),Z290⟩,⟨(R u93 Z1293 93),(R Z4866 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2052 u39 39),Z5743,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6834,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),Z4354,(R (R Z7663 u88 88) u104 104),(R Z455 u77 77)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5141 u106 106),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2330 45),Z6064,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z6975 u44 44) u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4540,(R Z7743 u104 104),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1639,Z5476,Z1639,Z1639⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,(R Z7148 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7362 u104 104),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z4807,(R Z7847 u64 64),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5656 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2827 103),Z6721,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4130,(R Z7590 u44 44),(R u103 Z330 103)⟩,⟨Z1343,Z4893,Z1343,Z1343⟩,⟨Z2189,(R Z5784 u126 126),Z2189,Z2189⟩,⟨Z3037,Z6852,Z3037,Z3037⟩⟩,⟨⟨(R u12 Z522 12),Z4403,(R (R Z7681 u64 64) u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),(R Z5163 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6148,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z921 84),Z4575,(R Z7762 u64 64),(R u84 Z921 84)⟩,⟨Z1712,Z5517,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R Z6504 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,(R Z7228 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7261,(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R Z4655 u106 106),Z7788,(R u84 Z972 84)⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z6573 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3883,(R (R Z7504 u88 88) u104 104),(R Z189 u76 76)⟩,⟨(R Z1195 u88 88),(R Z4831 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z5697,Z1968,Z1968⟩,⟨(R Z2865 u64 64),(R Z6771 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z360,Z4170,(R (R Z7617 u44 44) u64 64),Z360⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨(R Z2238 u111 111),(R Z5855 u126 126),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6875,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z4463 u126 126),(R (R Z7705 u44 44) u104 104),(R (R u12 Z589 12) u44 44)⟩,⟨(R u29 Z1510 29),Z5425,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6272,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7066,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7285,(R u1 Z39 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4704 u126 126),(R (R Z7807 u64 64) u104 104),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1831,Z5599,Z1831,Z1831⟩,⟨Z2755,(R Z6633 u44 44),Z2755,Z2755⟩⟩,⟨⟨Z273,Z4000,(R (R Z7539 u44 44) u104 104),Z273⟩,⟨(R Z1222 u20 20),Z4850,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5721,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2939 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4327,(R Z7647 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1411,Z5126,Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R Z6000 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3237,Z6922,Z3237,Z3237⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4520,(R Z7731 u64 64),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5457 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2530 49),Z6392,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3533,(R Z7130 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z87,Z3800,(R (R Z7342 u64 64) u88 88),Z87⟩,⟨Z1114,Z4762,(R (R Z7826 u44 44) u64 64),Z1114⟩,⟨Z1864,(R Z5633 u106 106),Z1864,Z1864⟩,⟨Z2787,Z6681,Z2787,Z2787⟩⟩,⟨⟨Z294,Z4030,(R Z7568 u88 88),Z294⟩,⟨Z1315,Z4871,Z1315,Z1315⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6840 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4364 u126 126),(R (R Z7667 u44 44) u88 88),(R u12 Z473 12)⟩,⟨(R u84 Z1450 84),(R Z5146 u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2334 45),Z6083,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z6981 u64 64) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4549,(R (R Z7747 u64 64) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5489 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R Z6456 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,(R (R Z7157 u44 44) u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R Z7371 u104 104),(R u65 Z125 65)⟩,⟨Z1149,Z4812,Z1149,Z1149⟩,⟨Z1924,(R Z5661 u126 126),Z1924,Z1924⟩,⟨(R u103 Z2833 103),Z6725,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4136,(R Z7596 u64 64),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1348,(R Z4899 u126 126),Z1348,Z1348⟩,⟨(R Z2212 u44 44),(R Z5798 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3046 u124 124),(R (R Z6856 u44 44) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z554,(R Z4415 u126 126),(R (R Z7686 u64 64) u88 88),Z554⟩,⟨(R u93 Z1490 93),(R Z5174 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6180,Z2473,Z2473⟩,⟨Z3352,(R Z7011 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z925 84),Z4586,(R (R Z7769 u44 44) u104 104),(R u84 Z925 84)⟩,⟨Z1730,Z5527,Z1730,Z1730⟩,⟨(R u113 Z2615 113),Z6520,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,(R Z7235 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7265 u44 44) u104 104),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R (R Z4667 u106 106) u126 126),(R Z7795 u64 64),(R u84 Z1017 84)⟩,⟨(R u103 Z1798 103),(R (R Z5570 u106 106) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3977,(R Z7514 u104 104),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z4836 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5703 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2871,(R Z6778 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z364 16),Z4175,(R Z7631 u64 64),(R u16 Z364 16)⟩,⟨Z1384,Z5110,Z1384,Z1384⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5868 u126 126),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3179 u64 64),(R Z6882 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,(R Z4487 u106 106),(R Z7709 u104 104),Z671⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6288,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,Z7096,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7312 u104 104),(R u1 Z44 1)⟩,⟨Z1042,(R Z4715 u126 126),(R (R Z7811 u64 64) u104 104),Z1042⟩,⟨(R Z1840 u44 44),Z5604,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2764,(R Z6644 u44 44),Z2764,Z2764⟩⟩,⟨⟨Z281,Z4007,(R Z7543 u104 104),Z281⟩,⟨Z1254,Z4855,Z1254,Z1254⟩,⟨Z2044,(R Z5733 u106 106),Z2044,Z2044⟩,⟨Z2952,(R Z6826 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4336,(R (R Z7653 u44 44) u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1416 12),(R Z5131 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u111 111),(R Z6952 u44 44),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4528 u106 106),Z7735,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1592 93),(R Z5462 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),Z6408,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,(R Z7136 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,Z7353,(R u1 Z91 1)⟩,⟨Z1128,Z4767,Z7833,Z1128⟩,⟨Z1868,Z5639,Z1868,Z1868⟩,⟨(R Z2810 u39 39),Z6692,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z298,Z4035,(R Z7575 u88 88),Z298⟩,⟨Z1327,(R Z4883 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5760,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3003 60),Z6844,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z502,Z4376,(R (R (R Z7672 u44 44) u64 64) u88 88),Z502⟩,⟨(R u29 Z1470 29),Z5151,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z6096,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4554,(R Z7751 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5501 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6472 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7183,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R (R Z7376 u64 64) u104 104),(R u65 Z129 65)⟩,⟨Z1158,Z4816,Z1158,Z1158⟩,⟨Z1940,Z5667,Z1940,Z1940⟩,⟨Z2843,(R Z6747 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z342 103),Z4146,Z7600,(R u103 Z342 103)⟩,⟨Z1353,Z5089,Z1353,Z1353⟩,⟨Z2217,Z5806,Z2217,Z2217⟩,⟨(R Z3050 u124 124),(R Z6860 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z558,Z4427,(R Z7690 u44 44),Z558⟩,⟨(R u93 Z1497 93),Z5179,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6200,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3366,(R (R Z7015 u64 64) u104 104),Z3366,Z3366⟩⟩,⟨⟨Z936,(R Z4596 u106 106),(R Z7773 u104 104),Z936⟩,⟨Z1750,Z5533,Z1750,Z1750⟩,⟨Z2628,Z6533,Z2628,Z2628⟩,⟨Z3651,Z7243,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7271 u64 64) u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z1024 84),Z4679,(R (R Z7799 u44 44) u104 104),(R u84 Z1024 84)⟩,⟨Z1818,(R Z5579 u126 126),Z1818,Z1818⟩,⟨Z2737,(R (R Z6604 u44 44) u104 104),Z2737,Z2737⟩⟩,⟨⟨(R Z244 u77 77),Z3990,(R Z7524 u44 44),(R Z244 u77 77)⟩,⟨Z1205,Z4840,Z1205,Z1205⟩,⟨(R u103 Z2015 103),Z5711,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6800,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4184 u126 126),(R Z7637 u88 88),(R u16 Z368 16)⟩,⟨Z1395,Z5115,Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u124 124),Z5976,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3183,Z6904,Z3183,Z3183⟩⟩,⟨⟨Z715,Z4498,(R Z7713 u44 44),Z715⟩,⟨(R u29 Z1554 29),Z5439,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z6360,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,(R (R Z7110 u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,Z7326,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4753,(R (R Z7816 u64 64) u104 104),(R u93 Z1076 93)⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨Z2776,Z6656,Z2776,Z2776⟩⟩,⟨⟨Z286,Z4014,(R Z7547 u44 44),Z286⟩,⟨(R u93 Z1281 93),(R Z4861 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨(R u60 Z2959 60),Z6830,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4347,(R (R Z7659 u64 64) u88 88),(R u65 Z440 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5136 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3299,Z6965,Z3299,Z3299⟩⟩,⟨⟨(R u16 Z791 16),Z4535,Z7739,(R u16 Z791 16)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z6424 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3550,(R Z7144 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,Z7357,(R u1 Z101 1)⟩,⟨Z1141,Z4802,(R Z7841 u64 64),Z1141⟩,⟨(R u45 Z1879 45),Z5649,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2820,(R Z6708 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4044 u126 126),(R Z7581 u44 44),(R (R Z322 u15 15) u39 39)⟩,⟨Z1335,(R Z4888 u106 106),Z1335,Z1335⟩,⟨(R Z2158 u44 44),Z5774,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3008 60),(R Z6848 u104 104),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4388,(R Z7676 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1475 29),(R Z5158 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),Z6132,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,(R Z6993 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z906 u20 20),(R Z4564 u106 106),Z7757,(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6488 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3617,Z7212,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3875,(R Z7387 u64 64),(R u12 Z152 12)⟩,⟨Z1167,Z4821,Z1167,Z1167⟩,⟨Z1947,(R Z5678 u126 126),Z1947,Z1947⟩,⟨Z2850,(R Z6757 u44 44),Z2850,Z2850⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4152,(R Z7607 u104 104),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨Z2224,Z5813,Z2224,Z2224⟩,⟨(R u60 Z3061 60),(R Z6864 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4443 u106 106),Z7694,(R u12 Z568 12)⟩,⟨(R u29 Z1502 29),(R Z5185 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6224,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3385,(R Z7020 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z958 u20 20),Z4604,(R Z7777 u44 44),(R Z958 u20 20)⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R u84 Z2661 84),(R Z6544 u44 44),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3671,(R Z7249 u104 104),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37019 ok37019)
