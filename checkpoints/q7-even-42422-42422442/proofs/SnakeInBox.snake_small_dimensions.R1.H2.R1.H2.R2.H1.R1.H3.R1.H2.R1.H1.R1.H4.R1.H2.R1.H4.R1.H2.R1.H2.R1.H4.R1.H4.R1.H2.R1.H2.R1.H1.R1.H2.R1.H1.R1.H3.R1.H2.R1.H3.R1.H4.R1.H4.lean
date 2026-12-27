import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s35086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 7231871364596804927524) (lf 57349)) (node (lf 8412526040113556504708) (lf 1135019267223158860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1071947981182058534) (lf 15638241477) (lf 15638241477))) (node (node (lf 1646745) (lf 918823943845543952) (lf 882806686598234160) (lf 1646745)) (node (lf 61026049810471) (lf 783705505234534416) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 8265006135112823734324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167116) (lf 1130533263338471512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 878307491057238046) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 774702704026288152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 8855392028460266979400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1153052355886694412) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 918833290969448500) (lf 1153055660595642472) (lf 10268893333)) (node (lf 1564827) (lf 8264916051025648255006) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 1098963530759962638) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 882786895388868628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3211625) (lf 9076626836764408348708) (lf 1597587)) (node (lf 15637733541) (lf 1135023667417153620) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 1135001672419491884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 129752774836272) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 711652308504789016) (lf 972886377069330480) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 819734302253563920) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583948817) (lf 9298167918430513791028) (lf 7583948817) (lf 7583948817)) (node (lf 1080995317913796782) (lf 140754334613612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235091) (lf 1080971123556745246) (lf 8781623064364780814404) (lf 117108257235091)) (node (lf 105015777091751) (lf 7084360455804573614104) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004269683425430) (lf 9298167936022699835476) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693418338862694456) (lf 747675606690611214) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1279072875734794252) (lf 1008906383028650038) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107765) (lf 8264952079822667284510) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 140747891441684) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 9002893894868871446548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 15772000427) (lf 7526956208386795044880) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 7527136368864564609070) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161865) (lf 1130537659237564472) (lf 7584161865) (lf 7584161865))) (node (node (lf 43433863553039) (lf 918823944382414872) (lf 1099008059235991600) (lf 43433863553039)) (node (lf 3691421747) (lf 9298059812248247402512) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8855355989767643299894) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 1153002877862707212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30238650327047) (lf 954857684640227372) (lf 8560262136579375169606) (lf 30238650327047)) (node (lf 35737953558553) (lf 7379562404179991855128) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 891797947766325260) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345000124) (lf 7969876223440722624526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509813785) (lf 954870336271843392) (lf 6509813785) (lf 6509813785)) (node (lf 4228309039) (lf 900806792127774750) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652184) (lf 140754333909014) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506485) (lf 9003083046053221351444) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 734173610343907344) (lf 8560172046994641551398) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 8855148803294062952464) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167947789) (lf 954858784151945262) (lf 5167947789) (lf 5167947789)) (node (lf 68726792233005) (lf 140750642962500) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908614) (lf 1134996726496591896) (lf 7969885253729721565240) (lf 783713206245908614)) (node (lf 93089501971846011145191444) (lf 6420178589958019465240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 9298077853035035983936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679221) (lf 7305793435686459179020) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488007) (lf 918829992434565166) (lf 1153055658313941062) (lf 100615985488007)) (node (lf 12416622745) (lf 8855355973274968883224) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 738675560569667598) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 1153052356020912142) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 9298113863140357341214) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1098968479434702884) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 8560172038198548529174) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 891802890870849572) (lf 1138821)) (node (lf 10847144912193109418018) (lf 123151745400899) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1130538757541249062) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 107212048023568) (lf 1062950674377408560) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 6715425569931664982032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449731087) (lf 7822320306140008218676) (lf 7449731087) (lf 7449731087)) (node (lf 9298226494919463764140) (lf 140754334449752) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 918821190502998046) (lf 9076897063737167347768) (lf 12013723795)) (node (lf 31339772796951) (lf 9297933715856727310360) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564352199) (lf 9298239987019668127816) (lf 14564352199) (lf 14564352199)) (node (lf 135805928259766) (lf 7231790287708884205582) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007063) (lf 954870335466537012) (lf 9076897092324469669996) (lf 119309428007063)) (node (lf 2056371) (lf 6715398556030482104350) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 85222083657748) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 1098959680723877908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1153029267752779812) (lf 4630618117)) (node (lf 1515685) (lf 1135030259721961539) (lf 1515685) (lf 1515685)) (node (lf 1035937878814244998) (lf 7084360467899201519662) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 134150821412912) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 783715955561054232) (lf 1098987168514752560) (lf 112709673787525)) (node (lf 35737416622097) (lf 7379562399781945344016) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096333) (lf 864791189248278582) (lf 7584096333) (lf 7584096333)) (node (lf 1974385) (lf 1130538762775740532) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 783720904101576748) (lf 8707908145663846449220) (lf 117110136316053)) (node (lf 100617327796375) (lf 7822230218754297856024) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 698139315498287116) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 891790796242944014) (lf 2056435) (lf 2056435))) (node (node (lf 105014031999119) (lf 1135007172595253302) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 7379517371482252951582) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 85222217875478) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 9002902902068126203924) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 882796790993518630) (lf 2617368583)) (node (lf 26941055131685) (lf 8855121781696298680336) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 9298023799943902789678) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 891820488761327684) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590043142) (lf 83568118751256) (lf 1108016358136594480) (lf 81605370723245044590043142)) (node (lf 16308936883) (lf 9298077826646756917264) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 8855446061760190873654) (lf 1990867) (lf 1990867)) (node (lf 132507124990184) (lf 7305649320498383061004) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87421443301523) (lf 1080958479508570156) (lf 1153040265150922822) (lf 87421443301523)) (node (lf 4362543157) (lf 8265006119719660945432) (lf 4362543157) (lf 4362543157)) (node (lf 119311307448473) (lf 1044920335097200652) (lf 119311307448473) (lf 119311307448473)) (node (lf 210014640652350) (lf 9002893891570336563214) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 204817) (lf 1080969474624847936) (lf 204817) (lf 204817)) (node (lf 516143) (lf 9298059819944828796958) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 137999715532836) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 747680004737122326) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 878296495001272336) (lf 7969885243834116915238) (lf 1187975)) (node (lf 846771849111306380) (lf 6715389541134645952528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 8855392014166615818286) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1044943975603830854) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 878296495940796446) (lf 1153030368606601272) (lf 26939175854093)) (node (lf 101716973740181) (lf 7379409281792660979736) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 1135012667535769664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 8781532961585907662860) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 954858789453594670) (lf 9003056061838852423768) (lf 6715326495144419672198)) (node (lf 499755) (lf 1080947480969461784) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 85221681004558) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 7969669061156398088212) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 1135017065582231619) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922748) (lf 7084333445201925619756) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 91269867372582) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 8560181045397803286550) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1071946878650023972) (lf 1138823)) (node (lf 12282355879) (lf 138549404860494) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 8265042159511796252716) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 107762541953072) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 1008885487811190800) (lf 140749836845104) (lf 13624270987)) (node (lf 131403384971407) (lf 810727102998806544) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510207053) (lf 7822338320538517733428) (lf 6510207053) (lf 6510207053)) (node (lf 7584210991) (lf 1099005862830047336) (lf 7584210991) (lf 7584210991))) (node (node (lf 3556941843) (lf 107212987547678) (lf 8560181070686570725444) (lf 3556941843)) (node (lf 30239992635415) (lf 7379481339386699038744) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577667271) (lf 8265096220299510841420) (lf 16577667271) (lf 16577667271)) (node (lf 7986815065) (lf 8707538820807587446798) (lf 7986815065) (lf 7986815065))) (node (node (lf 14564139161) (lf 1080962877555081268) (lf 1153055660998295662) (lf 14564139161)) (node (lf 9224227824150015983770) (lf 7822203200455068467230) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1130511268542185492) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 8707691946493453205524) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3375481) (lf 8781541981979301953572) (lf 1155205)) (node (lf 127555698213028) (lf 1135039060579942512) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259987013) (lf 8855247898978539700270) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 17181138992) (lf 16577847527) (lf 16577847527))) (node (node (lf 918813498284261508) (lf 819744752580083736) (lf 1071975465952673840) (lf 918813498284261508)) (node (lf 62126769446957) (lf 8265006115321614434320) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510157841) (lf 9298023804341949300790) (lf 6510157841) (lf 6510157841)) (node (lf 7584211049) (lf 140754334695542) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087250813074) (lf 864785697394393132) (lf 1153049061109858372) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 7084369463003828371480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 747682759690207244) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 1107963581577953294) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 999903581552459918) (lf 918839888039215168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 7379562407478526738462) (lf 16980091061) (lf 16980091061)) (node (lf 794713) (lf 1130512368188047382) (lf 794713) (lf 794713)) (node (lf 3408175) (lf 8781623037976501747732) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 1107976775717486630) (lf 4765048839)) (node (lf 59926672416805) (lf 6641539514444890226704) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258756) (lf 8265042160611307880494) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 954870333587488792) (lf 140753998102576) (lf 96216999387271)) (node (lf 1482805) (lf 1134986279256702992) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 7822320312737077985344) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 891789696731316236) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 810743601377476654) (lf 9076843028238220197958) (lf 100615985504407)) (node (lf 106115288719541) (lf 900803493592891416) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1071941932861472780) (lf 761939) (lf 761939)) (node (lf 141304224686305) (lf 8707754993589701623822) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 794641) (lf 1135014321366990912) (lf 794641) (lf 794641)) (node (lf 12953575583) (lf 8855355976573503766558) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 828744798566744086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10268844165) (lf 878300893047848976) (lf 1153030367398641702) (lf 10268844165)) (node (lf 8707709974640019669132) (lf 774698305979777040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 9298239972726016966702) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1071965573368102982) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473615) (lf 810737553727979550) (lf 9076770962947600744504) (lf 3288473615)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 8855446067257749012544) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 8707754992490189996044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 9076897081329353392216) (lf 48929945346069)) (node (lf 1414164371881738282) (lf 9298113859841822457880) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728667) (lf 891797947900542990) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927598900822020) (lf 112163272900684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130511269750145062) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 9003056025554968707094) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 7231952429390097743908) (lf 1204363)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 8265060173910305767468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 118757658394672) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020038157) (lf 1134996725959720976) (lf 1062957271447273520) (lf 3020038157)) (node (lf 1071961176664260774) (lf 9297969740255699828752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583948873) (lf 1080962874132250676) (lf 7583948873) (lf 7583948873)) (node (lf 132507192090799) (lf 1071986464089030764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941829) (lf 1008893184392585246) (lf 9076689904751377694788) (lf 3556941829)) (node (lf 93696104730989123407855638) (lf 8264925054926368129048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577519767) (lf 9298239989218691383372) (lf 16577519767) (lf 16577519767)) (node (lf 7852597305) (lf 738668407435853838) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269899) (lf 100066497511478) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 7084360459103108497438) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 1130531059751780372) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 1153022669609173012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 8707908128071660404772) (lf 10000375941)) (node (lf 7181017131) (lf 6641512492847125954576) (lf 7181017131) (lf 7181017131)) (node (lf 5973286981) (lf 819750794927980590) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 1130512370469748792) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 878307490654584856) (lf 1099005860212703280) (lf 918828891648401540)) (node (lf 11216124826914795126800) (lf 900799095546380304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716463577138528272) (lf 8265042165009354391606) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 62129722695729) (lf 7231790286609372577804) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 918841537910636588) (lf 9003083072441500418116) (lf 1237015)) (node (lf 1515577) (lf 7822239225953552613400) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 828747552983023628) (lf 15101272277) (lf 15101272277)) (node (lf 141304224719085) (lf 8560117990604973473806) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 532511) (lf 105558351306816) (lf 532511) (lf 532511)) (node (lf 4362592311) (lf 8265006123018195828766) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 1130533258909286422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244337) (lf 1153049057888632852) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3539327) (lf 9076626837863919976486) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 7526983229984559317008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 7822338317239982850094) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1071964473856475204) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 1008913529116033048) (lf 8707746009480191049784) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 8855446040869469945872) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 918839882334961728) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1107962482066325516) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 864786790463569966) (lf 9076861042636729712710) (lf 12282175639)) (node (lf 106115288719513) (lf 9298059816646293913624) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154291384394) (lf 1130538755796418572) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304157569248) (lf 9002983963562884136974) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 303139) (lf 109956397858883) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1080950779504345118) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1130531060825522212) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 1107967979624464406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 864770297789153296) (lf 9076861025044543668262) (lf 1646725)) (node (lf 26941189316623) (lf 6715398548333900709904) (lf 26941189316623) (lf 26941189316623)) (node (lf 990904631520952460) (lf 8855256909476329340980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 140754334302278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 401425) (lf 819741998096760862) (lf 9076843020541638803512) (lf 401425)) (node (lf 6936804533563976614036) (lf 6715389545532692463640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 8855355999663247949896) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 8707836057283482812428) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825410069) (lf 819754099167117364) (lf 1153051262549065832) (lf 3825410069)) (node (lf 1548443) (lf 6420241643651337650206) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1062934733740933134) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 6789149498030877360148) (lf 3244301) (lf 3244301))) (node (node (lf 12148056197) (lf 1008918479804039244) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1044926383417786406) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 1153052356557783062) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 7305658340891777351716) (lf 90119)) (node (lf 1368103) (lf 1135019264605519939) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 7379562415175108132908) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022584452) (lf 918841536031588368) (lf 891813885987192880) (lf 900803498022584452)) (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214727) (lf 8855301945472603127860) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007368016167084) (lf 1130534362850115672) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 900806791724818462) (lf 9003083065844430651448) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7822194189957278826520) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 9298113886230101524552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 1153055654421626892) (lf 974903) (lf 974903))) (node (node (lf 119307280507029) (lf 98966985883700) (lf 9003083094431732973676) (lf 119307280507029)) (node (lf 2056383) (lf 8855211861385427648542) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 738675560972320788) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 891794094777827348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7305793448880598712356) (lf 7158066364012550996100)) (node (lf 1515687) (lf 1080987066810892384) (lf 1515687) (lf 1515687)) (node (lf 12027736542807803314182) (lf 8265096202707324796972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 138004547862576) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 878288798956634136) (lf 1044943972181000240) (lf 112709673787531)) (node (lf 35737416622125) (lf 8264961079325340647440) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510190665) (lf 9298239976024551850036) (lf 6510190665) (lf 6510190665)) (node (lf 131957436268718) (lf 1130537662861443182) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136283283) (lf 1134996726899245086) (lf 9002983993249698086980) (lf 117110136283283)) (node (lf 101717107859607) (lf 7379508360984463310872) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568620961942) (lf 9298239993616737894484) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693418338057388088) (lf 7231871352502177021966) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302559) (lf 1008906378532118582) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 8855247890182446678046) (lf 499757) (lf 499757)) (node (lf 6375989279) (lf 140754333892628) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 1153029266679037972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 1153052357497307172) (lf 13221798021)) (node (lf 11745452171) (lf 684626313432203280) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 864786791201767470) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960349040712) (lf 1130538758749208632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43433863667727) (lf 918817891968114712) (lf 1108015258624950320) (lf 43433863667727)) (node (lf 7717953587) (lf 918813494055895056) (lf 7717953587) (lf 7717953587)) (node (lf 1745107) (lf 1008906378532208694) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 1153003977374351372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256524826167014998022) (lf 954870334929666092) (lf 8707836089169320017990) (lf 10256524826167014998022)) (node (lf 4362543159) (lf 7527136356769936703512) (lf 4362543159) (lf 4362543159)) (node (lf 14564270233) (lf 1130512367516958732) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 8560172033800502018062) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362330129) (lf 1008911880586788928) (lf 4362330129) (lf 4362330129)) (node (lf 4228309023) (lf 7822320294045380313118) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 1153052356423565332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 711647910458277904) (lf 8707745999584586399782) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 9297870661063897497616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7315496973) (lf 1008901980485697582) (lf 7315496973) (lf 7315496973)) (node (lf 110016382146554406048989228) (lf 140754334285892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 1134990677303123992) (lf 8560181064089500958776) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 6641539518842936737816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 954868679756595264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 7969876222341210996748) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 918841538044854318) (lf 1153056757825585222) (lf 10671546503)) (node (lf 12953526425) (lf 9298077831044803428376) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1130493675953225742) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 675621311187435540) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 1080973872671359048) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 8855446048566051340318) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 1130537657895387172) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 9002893895968383074326) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 972867685371478052) (lf 1204357)) (node (lf 10847144907794593103878) (lf 123158389325902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 8855301941074556616748) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 140754334040102) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 954842291477438480) (lf 1071957873766367280) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 7084360451406527102992) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 8265042163909842763828) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 1062977065811017832) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161207443) (lf 918841536971112478) (lf 1153055657374416952) (lf 14161207443)) (node (lf 31339772698647) (lf 6641611576436974796824) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352151) (lf 1008918473160114252) (lf 14564352151) (lf 14564352151)) (node (lf 7986913385) (lf 7305577264003856629774) (lf 7986913385) (lf 7986913385))) (node (node (lf 12416393365) (lf 1008905283517022260) (lf 1153055660864077932) (lf 12416393365)) (node (lf 1400987) (lf 7084333437505344225310) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 137998641790996) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 1107966880112836628) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 7969885242734605287460) (lf 2483200005)) (node (lf 15637880997) (lf 1135030264486920288) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 7527082325669036064814) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 138005084799024) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 878297595049787416) (lf 140750776483888) (lf 112711552868493)) (node (lf 62126769446959) (lf 7527136352371890192400) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510190609) (lf 7822284278442500816950) (lf 6510190609) (lf 6510190609)) (node (lf 62129856946281) (lf 140753864188020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 878297596391964716) (lf 8781695121958818873412) (lf 117110136283269)) (node (lf 135801968320663) (lf 8264952076524132401176) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1130484879725854732) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 972855590743572494) (lf 2056427) (lf 2056427))) (node (node (lf 855771350710796430) (lf 1135007169977540662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 819741998834958366) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 137998776008726) (lf 1826975) (lf 1826975)) (node (lf 3391789) (lf 1153030366190682132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 891803990382477350) (lf 4764852231)) (node (lf 26941055131661) (lf 9297843639466133225488) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 7527172397661583638574) (lf 14564270277) (lf 14564270277)) (node (lf 16175145161) (lf 1130512371275055172) (lf 16175145161) (lf 16175145161))) (node (node (lf 87420906365067) (lf 107212584894488) (lf 140753461166128) (lf 87420906365067)) (node (lf 12282388627) (lf 954842291477528592) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 9298167919530025418806) (lf 1728659) (lf 1728659)) (node (lf 140753663541484) (lf 7969732107153134878732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 100615582834835) (lf 1080971124496269356) (lf 8707908146763358076998) (lf 100615582834835)) (node (lf 3825639449) (lf 8855301930079440338968) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 1130531059214909452) (lf 123709622395033) (lf 123709622395033)) (node (lf 210014640521278) (lf 1153029266276384782) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 532505) (lf 1080969471201927232) (lf 532505) (lf 532505)) (node (lf 516127) (lf 918821190637289502) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 1130504672546062372) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 8707610882799672016918) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13490069639) (lf 783715955024183312) (lf 8560181054193896308774) (lf 13490069639)) (node (lf 1062952877763674276) (lf 7084324422609508073488) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 9298113871936450363438) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1130531063107223622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 783715955963707422) (lf 8560262128882793775160) (lf 1140973581)) (node (lf 134702591025331) (lf 7526983234382605828120) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 8265096213702441074752) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 9002893890470824935436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 954858784151855150) (lf 9076843038133824847960) (lf 1253401)) (node (lf 516147) (lf 1134990677303214104) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 137998239137806) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 8559964871516177481748) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 1135017070347386952) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922744) (lf 7379481350381815316524) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 137999849750566) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 1153030366324899862) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1098968476816900132) (lf 1204359)) (node (lf 15503581351) (lf 138546787237955) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 8855337969871575646252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 138001863180336) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 891820483057057840) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7822230214356251344912) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583948877) (lf 8265060178308352278580) (lf 7583948877) (lf 7583948877)) (node (lf 62129856700463) (lf 1130537662458789992) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3556974613) (lf 954849988058832926) (lf 8707755023276515573828) (lf 3556974613)) (node (lf 65424633258023) (lf 7527055291976643887128) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564253847) (lf 8855392030659290234956) (lf 14564253847) (lf 14564253847)) (node (lf 7986815033) (lf 8781325797102559870990) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684850667668) (lf 1135006073083625524) (lf 1153056760509939822) (lf 972878684850667668)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 891797948303196180) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 8781478922788425629716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3408249) (lf 9002902910864219226148) (lf 1220741)) (node (lf 1400875) (lf 5829855753602429288464) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 7084369475098456277038) (lf 5973286983) (lf 5973286983)) (node (lf 16040911047) (lf 17181925424) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 819738699561877528) (lf 1108004263508508720) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 8855301925681393827856) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583899665) (lf 7527172402059630149686) (lf 7583899665) (lf 7583899665)) (node (lf 62129856913457) (lf 639588116121894924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 900814494413422636) (lf 9003074065242245660740) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 7379517368183718068248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 1130494775330652172) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585662906428) (lf 7231952417295469838350) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 7527136360068471586846) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490649) (lf 1130522263792844822) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457327) (lf 9002983966861419020308) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3441023) (lf 7231952430489609371686) (lf 1171591)) (node (lf 33538393350157) (lf 6715326490739862650896) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 8855337970971087274030) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1130531062973005892) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 1008889885857439768) (lf 7305793459875714990136) (lf 96217938927759)) (node (lf 31339638579237) (lf 8265096187314162008080) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 8265042170506912530496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 972854491231944716) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671562903) (lf 819750800632234030) (lf 1153049061244076102) (lf 10671562903)) (node (lf 12416639157) (lf 7822320290746845429784) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 1130534357749841932) (lf 778323) (lf 778323)) (node (lf 141304224686273) (lf 1153030365788028942) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 794689) (lf 918844286085726280) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 9298077834343338311710) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130512369127571492) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 882787994900496406) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187973) (lf 819744752043212816) (lf 8560262118987189125158) (lf 1187973)) (node (lf 1062952877763625100) (lf 8264916043329066860560) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 7084369478396991160372) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1130534361642156102) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288473613) (lf 810734798842003486) (lf 1153040264211398712) (lf 3288473613)) (node (lf 134702591025317) (lf 8855148807692109463576) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 9298167925027583557696) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 9002902897670079692812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410071) (lf 1080959579020197934) (lf 8781713156148537688168) (lf 3825410071)) (node (lf 1564861) (lf 8855446045267516456984) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1130512367651176462) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 12148121765) (lf 954875276826345539) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 8855220876281263800364) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 891803996086911014) (lf 7315693637) (lf 7315693637)) (node (lf 3227975) (lf 1153049058022850582) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 7305739405685070168100) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1080980466318344259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 8855355984270085161004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 138003205521456) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 1134986279256612880) (lf 1071964470836232240) (lf 5167521805)) (node (lf 1071952929991475342) (lf 7084369458605781860368) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302198289) (lf 8265096207105371308084) (lf 5302198289) (lf 5302198289)) (node (lf 132507192058031) (lf 1130534364192292972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704687637) (lf 1008913529518686238) (lf 1153030369411907652) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 8855220865286147522584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568621060294) (lf 1080980466318344270) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7852466233) (lf 7231862345302922264590) (lf 7852466233) (lf 7852466233))) (node (node (lf 172045) (lf 100060793167926) (lf 172045) (lf 172045)) (node (lf 8389140541) (lf 7379508364282998194206) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232471756) (lf 1062934734143586324) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326245) (lf 7305793440084505690132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 8781695104366632828964) (lf 11074117765)) (node (lf 3154468875) (lf 6715299469142098378768) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 8264961095818015064110) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1130522266074546232) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 900809545872900120) (lf 1108013059601662000) (lf 1171471)) (node (lf 11216124835161333678096) (lf 7822320286348798918672) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473472877428752) (lf 8855337975369133785142) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7584194609) (lf 7305577262904345001996) (lf 7584194609) (lf 7584194609))) (node (node (lf 17044108140563) (lf 94568939372588) (lf 1153052359644790852) (lf 17044108140563)) (node (lf 35737953558581) (lf 8264961083723387158552) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368585) (lf 1130504670935449612) (lf 14564368585) (lf 14564368585)) (node (lf 141304224653533) (lf 8781478919489890746382) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 794655) (lf 107215269249088) (lf 794655) (lf 794655)) (node (lf 4362592303) (lf 8855301933377975222302) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 1130534358420930582) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375413) (lf 9003074038853966594068) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 109962102112323) (lf 1153022670817132582) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 711647911196475408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1053954476615417994) (lf 8265060175009817395246) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 1130534361507938372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 711647915559436422) (lf 1080953530968047640) (lf 8781532985775163473976) (lf 711647915559436422)) (node (lf 64325255864357) (lf 9298167898639304491024) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 7822338327135587500096) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 140746883989516) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 878307492130979886) (lf 1153051260267364422) (lf 100615985488019)) (node (lf 12416639129) (lf 918817892102406168) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 140747891376140) (lf 1827037) (lf 1827037)) (node (lf 141304157569216) (lf 9003056021156922195982) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 319523) (lf 109964249645128) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 1134993975838097438) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 1062939682415673380) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 140747555078166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 878307490117713936) (lf 9076870032243798425638) (lf 1253521)) (node (lf 61026184060967) (lf 7084333429808762830864) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062962225558880396) (lf 7379562419573154644020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 1044953871208480856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956877) (lf 878301993499017246) (lf 1153049060304551992) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 7084324427007554584600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1008916274136858696) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 9003056020057410568204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972893717) (lf 864790095440904244) (lf 9076870068527682142312) (lf 5972893717)) (node (lf 2056381) (lf 7379472335485979164702) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130533258372415502) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7231871355800711905300) (lf 3244303) (lf 3244303))) (node (node (lf 15369412773) (lf 1080976071694614604) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130531060959739942) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 1153055655092715542) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 828752495148138532) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1135019269370642508) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943860034904130) (lf 7527136367765052981292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 1098969578946330662) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 89619861979152) (lf 972878680487821360) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 8855220860888101011472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449731143) (lf 9298023803242437673012) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 1130538760896692312) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 900809546275553310) (lf 9076870042139403075640) (lf 12013707411)) (node (lf 1499191) (lf 8264916047727113371672) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8855446071655795523656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1153056753933271052) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393367) (lf 107214463942708) (lf 9076870070726705397868) (lf 12416393367)) (node (lf 1466539) (lf 9297933719155262193694) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130493676355878932) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 1044916484390125588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3309929) (lf 8560172045895129923620) (lf 1089541)) (node (lf 15637880999) (lf 1080987068958376032) (lf 15637880999) (lf 15637880999)) (node (lf 12027736546106338197510) (lf 8855446056262632734764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798631) (lf 130852286480432) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835723) (lf 774708756306296856) (lf 1062958370958917680) (lf 112711552835723)) (node (lf 26941189365777) (lf 8855256889685120040976) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583932489) (lf 7379562420672666271798) (lf 7583932489) (lf 7583932489)) (node (lf 131957436235950) (lf 1130538762373087342) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516071190661) (lf 1134993975838007326) (lf 9076770969544670511172) (lf 99516071190661)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568218308758) (lf 9298240000213807661152) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1693417238545760312) (lf 7969741115451901263886) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080563215) (lf 1008913531129298998) (lf 2080563215) (lf 2080563215)) (node (lf 8389107757) (lf 9297969747952281223198) (lf 8389107757) (lf 8389107757)) (node (lf 778271) (lf 738675561106538518) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 8560181044298291658772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1153055656032239652) (lf 1105927)) (node (lf 8633859947400709554314) (lf 7822104113566684741648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270279) (lf 8265006131814288850990) (lf 14564270279) (lf 14564270279)) (node (lf 16175145191) (lf 140749837656120) (lf 16175145191) (lf 16175145191))) (node (node (lf 81604190059559036492267526) (lf 918841536568459288) (lf 140753326932016) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 7822338300747308433424) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1080963973643878454) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347177) (lf 738667307924226060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256632912558071889926) (lf 1008900885470511148) (lf 8781623065464292442182) (lf 10256632912558071889926)) (node (lf 3825655833) (lf 864774696573861912) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493385) (lf 972862741059141644) (lf 123709622493385) (lf 123709622493385)) (node (lf 9335178535360133824700) (lf 8707745986390446866446) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509813777) (lf 1008911876090257472) (lf 6509813777) (lf 6509813777)) (node (lf 516151) (lf 8265042151815214858270) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1130494776941264932) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 1153055654958497812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 878288798419763216) (lf 9002893904764476096550) (lf 13356032135)) (node (lf 130303739125901) (lf 6420241635954756255760) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1080959575597367342) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 972886381565771846) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 1135014318682636312) (lf 8707755016679445807160) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 6715326495137909162008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 1008911876090347584) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566517) (lf 8560172032700990390284) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282224791) (lf 95668451000366) (lf 8707908156658962727000) (lf 12282224791)) (node (lf 864792845495992472) (lf 954846689524039704) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 7231799298206673846292) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 1080973869248479299) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9298167906335885885470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1130538757407031332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 1153029266813255702) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1044925280483147812) (lf 1335429)) (node (lf 10847144912192639614982) (lf 131952334995534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 9298023798844391161900) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 101165472088112) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 954870333050617872) (lf 1098979471933243440) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 7379508356586416799760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644899552838074382) (lf 8855337974269622157364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1130533264412213352) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 89620801503262) (lf 1153056756886061112) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 6715398552731947221016) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967054535) (lf 1080976068271784012) (lf 14967054535) (lf 14967054535)) (node (lf 7986913369) (lf 6124994650483552600078) (lf 7986913369) (lf 7986913369))) (node (node (lf 14563877013) (lf 1008905279020490804) (lf 1153056760375722092) (lf 14563877013)) (node (lf 2056363) (lf 7379481342685233922078) (lf 2056363) (lf 2056363)) (node (lf 1024093) (lf 1130504671472320532) (lf 1024093) (lf 1024093)) (node (lf 3490079) (lf 140747420860436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 8560181053094384680996) (lf 4630683653)) (node (lf 1908901) (lf 1135039058432458864) (lf 1908901) (lf 1908901)) (node (lf 4899528773) (lf 810743595673223214) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 135250333057072) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 810737553325326360) (lf 1044953867785797680) (lf 112711552835717)) (node (lf 62125695688721) (lf 864770298527350800) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583932433) (lf 8265006136212335362102) (lf 7583932433) (lf 7583932433)) (node (lf 7584211053) (lf 140754334679156) (lf 7584211053) (lf 7584211053))) (node (node (lf 810731505810817156) (lf 810742501865848876) (lf 9003056050843736145988) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 8855247886883911794712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 738675560435449868) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072701) (lf 1071934784022118414) (lf 2072701) (lf 2072701))) (node (node (lf 999886538786652302) (lf 900825483422752832) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980123837) (lf 7822239229252087496734) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8560262109091584475156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 972868784883105830) (lf 2617434119)) (node (lf 24741897609229) (lf 6346391609265000529936) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 900815588220796974) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 972885282054144068) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 954852741401444376) (lf 1108019656671526960) (lf 96216999387275)) (node (lf 16308953267) (lf 1008885487811280912) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 7527172407557188288576) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 9002749775282748817420) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893331) (lf 1135001675037114412) (lf 8781695123058330501190) (lf 10268893331)) (node (lf 4362543129) (lf 9298023787849274884120) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627771322520) (lf 1062934733606715404) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 210014103650366) (lf 7969885230639977381902) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 794649) (lf 1135012670153392192) (lf 794649) (lf 794649)) (node (lf 12953575607) (lf 7822338308443889827870) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 882795697320525860) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 8781397859094644441110) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253511) (lf 878297594512916496) (lf 8707755006783841157158) (lf 1253511)) (node (lf 1062944631225090188) (lf 7379472327789397770256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 8855446057362144362542) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1062958374113345606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288473615) (lf 783713201077731358) (lf 8781623057767711047736) (lf 3288473615)) (node (lf 134702322573477) (lf 711652309242986520) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 8855392024062220468288) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 1153029266142167052) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910037) (lf 1008901984982138926) (lf 8781713147352444665944) (lf 1677910037)) (node (lf 516139) (lf 8265096191712208519192) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 1153003977911222292) (lf 3449251) (lf 3449251))) (node (node (lf 10773348927599370608674) (lf 112161125417036) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441906360) (lf 7527055302971760164908) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 1130504672680280102) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 8560262110191096102934) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1107975676205858852) (lf 1335431)) (node (lf 12282290311) (lf 138551552344142) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 918828887218683948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 108862053597232) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 972885277557686320) (lf 1155085)) (node (lf 131404458745999) (lf 8264952072126085890064) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302231057) (lf 8855355988668131672116) (lf 5302231057) (lf 5302231057)) (node (lf 7449731119) (lf 1130538761970434152) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704458261) (lf 954870333990141982) (lf 8781541999571487998020) (lf 5704458261)) (node (lf 65424633159703) (lf 783709903281045528) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577667223) (lf 8855446073854818779212) (lf 16577667223) (lf 16577667223)) (node (lf 7986683961) (lf 1153003977508569102) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302683) (lf 864791194952532022) (lf 1153056760912593012) (lf 1302683)) (node (lf 4362575925) (lf 8855220868584682405918) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130512368053829652) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 9002839851673342902292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3424633) (lf 1153030367264423972) (lf 1351813)) (node (lf 3154485291) (lf 6346364587667236257808) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 7379517380278345973806) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 882806692436803640) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 864780748853870616) (lf 1062977062656868400) (lf 918828891648401546)) (node (lf 62126769446929) (lf 9298023783451228373008) (lf 62126769446929) (lf 62126769446929)) (node (lf 7584096273) (lf 900819986267308086) (lf 7584096273) (lf 7584096273)) (node (lf 7584210993) (lf 5534689831825006821388) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087049461892) (lf 900827139401121836) (lf 9076861041537218084932) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 7527091320773662916632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 85221546786828) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585126035516) (lf 7305739393590442262542) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 253977) (lf 918841539252813888) (lf 253977) (lf 253977)) (node (lf 1135012671898681516) (lf 864777995108745246) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 141302345474265) (lf 1130531059885998102) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178801) (lf 9076770943156391444500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3473791) (lf 7969822193439333613606) (lf 1237127)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 9298059828740921819182) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1062957274601717828) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 1008895936929988632) (lf 7969876246530466807864) (lf 96217938911371)) (node (lf 29140480991253) (lf 8855391997673941401616) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 8855337980866691924032) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1062926485121531916) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834823) (lf 819750794189783086) (lf 8781713137456840015942) (lf 100615582834823)) (node (lf 101717107974297) (lf 8265042148516679974936) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 1098963530625744908) (lf 778315) (lf 778315)) (node (lf 141304224555201) (lf 8560262105793049591822) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6510092305) (lf 918844280247222339) (lf 6510092305) (lf 6510092305)) (node (lf 12819292319) (lf 954849988058923038) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130522264732368932) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 891795194289455126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490069637) (lf 878301992559493136) (lf 8781623047872106397734) (lf 13490069637)) (node (lf 1433647) (lf 8855211853688846254096) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 7379517383576880857140) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 1130537660177088582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 139277) (lf 878300893987373086) (lf 8781695115361749106744) (lf 139277)) (node (lf 134702591025301) (lf 9297870665461944008728) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 9298239982621621616704) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 9076689873965052117004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893719) (lf 1135002774548742190) (lf 9003074085033454960744) (lf 5972893719)) (node (lf 1548467) (lf 9298167903037351002136) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1044920335231418382) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 8707601874500905631764) (lf 3383707) (lf 3383707))) (node (node (lf 11611185285) (lf 954875284275494988) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1130512369261789222) (lf 7315693605) (lf 7315693605)) (node (lf 3260743) (lf 8781713111068560949270) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 8707691955289546227748) (lf 1597579)) (node (lf 12416508069) (lf 1135023665269669972) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 1008900880974069804) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 127553751547952) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167751181) (lf 1135014318145765392) (lf 1098986069003108400) (lf 5167751181)) (node (lf 1071961176664260750) (lf 7379517363785671557136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096335) (lf 8855392017465150701620) (lf 7584096335) (lf 7584096335)) (node (lf 131957436268774) (lf 1099008061853302892) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 83418980840614172431630340) (lf 1080953531370700830) (lf 8560262135479863541828) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 9297942723055982067736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878626533526) (lf 1080987063388209230) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7047159865) (lf 7305649321597894688782) (lf 7047159865) (lf 7047159865))) (node (node (lf 761877) (lf 954863187500105782) (lf 761877) (lf 761877)) (node (lf 4094074925) (lf 810734799580200990) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1098963531162615828) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560172037099036901396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 9003056033251550101540) (lf 13221601413)) (node (lf 11745468587) (lf 7084234350616960499728) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 9297978763947629002798) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130531062167699512) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 900803493190197272) (lf 140753058463792) (lf 25840603766799)) (node (lf 11216124835161333661712) (lf 8265042144118633463824) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716473472877395984) (lf 9298059833138968330294) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584161841) (lf 8707529812508821061644) (lf 7584161841) (lf 7584161841))) (node (node (lf 30238650343447) (lf 107213927071788) (lf 1153055658179723332) (lf 30238650343447)) (node (lf 31339772813337) (lf 8855256894083166552088) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 882790748511567884) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131228) (lf 9002839848374808018958) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2080579601) (lf 954868685058244672) (lf 2080579601) (lf 2080579601)) (node (lf 4362592287) (lf 9298023791147809767454) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 1130537656955863062) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391797) (lf 9076861015148939018260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 734170311808974864) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 7822131135164449013776) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 8855355985369596788782) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130537660042870852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783705509597364358) (lf 1080947480969371672) (lf 9002893914660080746552) (lf 783705509597364358)) (node (lf 64325255864341) (lf 9298239956233342550032) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 8265060184905422045248) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 8707691942095406694412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 900815593925050414) (lf 9003083073541012045894) (lf 10671546515)) (node (lf 12953526453) (lf 7822338305145354944536) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 140754333827084) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 9076861011850404134926) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1351843) (lf 954873077803057219) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 8265096195010743402526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1130533259848810532) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1153022669743390742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490135185) (lf 900827137522073616) (lf 9076897053841562697766) (lf 13490135185)) (node (lf 61026184060943) (lf 7379481334988652527632) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 864790089736650804) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 1130531064315183192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731948684) (lf 864780749256523806) (lf 8781713129760258621496) (lf 9731948684)) (node (lf 9002857885867424759956) (lf 7379472332187444281368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 1080973869248528456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 9076861010750892507148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5973155865) (lf 878307492533633076) (lf 1153052362060709992) (lf 5973155865)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 7305658332095684329492) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 1080976068271767619) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 7379517379178834346028) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 1153056754604359702) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 882795691481890852) (lf 1106053)) (node (lf 10846928735012479320070) (lf 116553870327875) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 864785691690139692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1130537658029604902) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 79170072240144) (lf 1044936275599491120) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 9297942718657935556624) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302181903) (lf 7527172400960118521908) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368015970476) (lf 140751985139800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 900806791725080606) (lf 1153052358839484472) (lf 14161191059)) (node (lf 31339772796967) (lf 8855211858086892765208) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 9298167929425630068808) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 5534689832924518449166) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877015) (lf 954862087988478004) (lf 1153052362329145452) (lf 14563877015)) (node (lf 1466523) (lf 6641611579735509680158) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 1130494775867523092) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 1071938082557001748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 8707745998485074772004) (lf 2483134469)) (node (lf 1908903) (lf 1135030262339436640) (lf 1908903) (lf 1908903)) (node (lf 15503794375) (lf 9298167914032467279916) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 138004682096688) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 878296495538143256) (lf 1071965570347876400) (lf 95117487743109)) (node (lf 62125695688749) (lf 9297978747454954586128) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167980561) (lf 7527136373262611120182) (lf 5167980561) (lf 5167980561)) (node (lf 131407344877742) (lf 140754334629998) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 1135014319085289502) (lf 1153040265016705092) (lf 117108257235077)) (node (lf 135802102669463) (lf 810731501045317656) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 698136016963354636) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 882783596853985294) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777367054) (lf 1080963977066709046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1024061) (lf 7084369466302363254814) (lf 1024061) (lf 1024061)) (node (lf 1843423) (lf 1130494776001740822) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 8707754996888236507156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 828753594659766310) (lf 1543626759)) (node (lf 1417261) (lf 8264825971336519286800) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 8855301942174068244526) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 140754334187576) (lf 16175145189) (lf 16175145189))) (node (node (lf 81605370723237347941498886) (lf 89620398850072) (lf 1099009158747635760) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 8265060158517142978576) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 8265096208204882935862) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837160) (lf 7231862344203410636812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256632915856673923078) (lf 1008913530458210348) (lf 9002983994349209714758) (lf 10256632915856673923078)) (node (lf 35737953542169) (lf 7822284261949826400280) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 1130522263121756172) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640652382) (lf 8781532962685419290638) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6510092319) (lf 1008913531800387648) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 8855337962174994251806) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 90170355744804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 738672805482364950) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10268844167) (lf 774708755769425936) (lf 1153029267886997542) (lf 10268844167)) (node (lf 130303739076749) (lf 6641602564839673528336) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1135002771931119662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 1130522267014070342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140973581) (lf 774708756708950046) (lf 8781541992974418231352) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 7084261376612771282968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 1080969471202017344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564533) (lf 8707745985290935238668) (lf 7852564533) (lf 7852564533))) (node (node (lf 12282159239) (lf 107214061289518) (lf 8781695132953935151192) (lf 12282159239)) (node (lf 499763) (lf 1008889885857792024) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 7305586274501646270484) (lf 3293443) (lf 3293443))) (node (node (lf 29140078338053) (lf 1080973874818842696) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151800) (lf 9298239963929923944478) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 140754334023716) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7969885235038023893014) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1062939679261065252) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 131954482479182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 138001057775664) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 1107986671322202160) (lf 11476787339)) (node (lf 96218744414351) (lf 7527082309176361648144) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231113) (lf 9298059832039456702516) (lf 5302231113) (lf 5302231113)) (node (lf 7584211023) (lf 1130534363923857512) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 86866653634590) (lf 7969885260326791331908) (lf 1220629)) (node (lf 65424767508503) (lf 7084333434206809341976) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967054487) (lf 1135019264605536332) (lf 14967054487) (lf 14967054487)) (node (lf 7986913337) (lf 675618012652552206) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 1008913530995081268) (lf 9076897093423981297774) (lf 119309428007061)) (node (lf 2056347) (lf 783713201815928862) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 882790749048438804) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7305739396888977145876) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8707755005684329529380) (lf 4630814725)) (node (lf 1908921) (lf 1135039055815114819) (lf 1908921) (lf 1908921)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 138005219033136) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 878300893584719896) (lf 1062968266563715120) (lf 774698310208405636)) (node (lf 35737416605713) (lf 7822284257551779889168) (lf 35737416605713) (lf 35737416605713)) (node (lf 7584096329) (lf 8855301946572114755638) (lf 7584096329) (lf 7584096329)) (node (lf 62129856946225) (lf 140753998405750) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954846693886673028) (lf 819749701120606252) (lf 9076843027138708570180) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 9297969744653746339864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1130493675819008012) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037532) (lf 1098956382188994574) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 999903581552459926) (lf 900827140743299136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 8264961087021922041886) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1130511268676403222) (lf 794719) (lf 794719)) (node (lf 3359023) (lf 8707836061681529323540) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 1098969576328527910) (lf 4764917767)) (node (lf 26941055082509) (lf 6420178585559972954128) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 7822320302841473335342) (lf 15638143177) (lf 15638143177)) (node (lf 7449976939) (lf 1130522266879852612) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 954846689523949592) (lf 140753863868464) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 1080943082922950672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 900825483825446976) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663525096) (lf 882782497342357516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 87421443301511) (lf 1135014320024813612) (lf 9003056051943247773766) (lf 87421443301511)) (node (lf 11511056563710617616408) (lf 7527172385566955733016) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778333) (lf 1130533258238197772) (lf 778333) (lf 778333)) (node (lf 1720439936224313406) (lf 8560181040999756775438) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 532497) (lf 1135012667535679552) (lf 532497) (lf 532497)) (node (lf 12953575599) (lf 8265060166213724373022) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1130511269615927332) (lf 1876163) (lf 1876163)) (node (lf 3277113) (lf 1153012774138593302) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 810737552788455440) (lf 8781541983078813581350) (lf 1646727)) (node (lf 1062952877763674252) (lf 7527046280379342618640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 9298167915131978907694) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1130533262130511942) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 139279) (lf 878297595452440606) (lf 9002983986652628320312) (lf 139279)) (node (lf 103916265447573) (lf 7822131139562495524888) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 9298113881832055013440) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 8560181039900245147660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301653) (lf 1008901980485607470) (lf 9076861052532334362712) (lf 31337759301653)) (node (lf 417835) (lf 8855392002071987912728) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 738671705970737172) (lf 3482023) (lf 3482023))) (node (node (lf 10773348923200854310916) (lf 112155421147203) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 783720898397323308) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 882796796832153638) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 1153040261929697302) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 140748494602276) (lf 1597575)) (node (lf 100617059360903) (lf 1008922871206674499) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 7822338316140471222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 138001997414448) (lf 7986815079) (lf 7986815079))) (node (node (lf 3020005387) (lf 1080971122617221136) (lf 1044942872669356080) (lf 3020005387)) (node (lf 855780147877691534) (lf 8855247882485865283600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510207049) (lf 1008905279020580916) (lf 6510207049) (lf 6510207049)) (node (lf 110620845065368920025317422) (lf 140754334580840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074117) (lf 1008895937332641822) (lf 9002902928456405270596) (lf 46730922074117)) (node (lf 93696104730989123407855654) (lf 7822203197156533583896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577618071) (lf 9298167931624653324364) (lf 16577618071) (lf 16577618071)) (node (lf 7852597337) (lf 6125057700878335901710) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269907) (lf 900819985864613942) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 9297942726354516951070) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1044920335634071572) (lf 16980353237) (lf 16980353237)) (node (lf 3260709) (lf 9076626827968315326484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1613957) (lf 3449251) (lf 8707836070477622345764) (lf 1613957)) (node (lf 3020251147) (lf 6420151563962208682000) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745223) (lf 7527091332868290822190) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1130511270958104632) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 864774695835664408) (lf 1071984262045827120) (lf 918828891447050372)) (node (lf 11216124835161333678124) (lf 7527172381168909221904) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716473472877428808) (lf 7822320307239519846454) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 7584194665) (lf 6124985642184786214924) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087250813060) (lf 918828892922937388) (lf 1153051260133146692) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 819738700300075032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 137998104920076) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020088509751603462204) (lf 7969822180245194080270) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 253969) (lf 105564055650368) (lf 253969) (lf 253969)) (node (lf 1564735) (lf 7822284265248361283614) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1062934734277804054) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211569) (lf 9003056024455457079316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3506559) (lf 9002839861568947552294) (lf 1368199)) (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 918829986730311726) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1130533261996294212) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 1008889885857701912) (lf 8560172056890246201400) (lf 96217938911367)) (node (lf 64324987412517) (lf 9298113855443775946768) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076821) (lf 9298059838636526469184) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880275) (lf 1098955282677366796) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893319) (lf 864786796906020910) (lf 9003074066341757288518) (lf 10268893319)) (node (lf 12953526455) (lf 8855337958876459368472) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1130537656284774412) (lf 680011) (lf 680011)) (node (lf 141303419248833) (lf 8781623034677966864398) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10625756967207314849808) (lf 918844288233209928) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12819226783) (lf 1008893184392675358) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 1071939182068629526) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 864780748316999696) (lf 9076770953051996094502) (lf 1253509)) (node (lf 26941189349415) (lf 6641611572038928285712) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 8264961099116549947444) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 1130538759688732742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288473613) (lf 819744752982736926) (lf 9003056044246666379320) (lf 3288473613)) (node (lf 134702322458773) (lf 6420241640352802766872) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 918844280381472840) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980596) (lf 8560262104693537964044) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846103) (lf 1135002771931029550) (lf 9076861061328427384936) (lf 48932092846103)) (node (lf 1548459) (lf 9298239960631389061144) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130531059349127182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 9002749779680795328532) (lf 3195149) (lf 3195149))) (node (node (lf 15369347237) (lf 1008918473160097859) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130522264866586662) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 9076861016248450646038) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 9002839860469435924516) (lf 1335443)) (node (lf 1368229) (lf 1135023662652096579) (lf 1368229) (lf 1368229)) (node (lf 12027736546106405347394) (lf 1080958476085739564) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7449927751) (lf 138004279394352) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 734173610880778264) (lf 140750642249776) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 7527091316375616405520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510206993) (lf 8855446060660679245876) (lf 6510206993) (lf 6510206993)) (node (lf 1080995317913796782) (lf 1130537662727225452) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516071190675) (lf 1080950779504255006) (lf 8707836088069808390212) (lf 99516071190675)) (node (lf 101717107957927) (lf 6715425574329711493144) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621060246) (lf 1135030259721961550) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693418338862825528) (lf 8781388847497343172622) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 761869) (lf 954863182198366262) (lf 761869) (lf 761869)) (node (lf 499765) (lf 7822230222052832739358) (lf 499765) (lf 499765)) (node (lf 794719) (lf 1130537656821645332) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 8707745989688981749780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 11611234443) (lf 7379382255796850196496) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 7379562416274619760686) (lf 7047159881) (lf 7047159881)) (node (lf 7584161893) (lf 1130534360702631992) (lf 7584161893) (lf 7584161893))) (node (node (lf 43432789811215) (lf 900827138058944536) (lf 1071986461069115440) (lf 43432789811215)) (node (lf 1466419) (lf 8855337954478412857360) (lf 1466419) (lf 1466419)) (node (lf 12396716473472743178256) (lf 8265060179407863906358) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192107241) (lf 9002677717688710758412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650327059) (lf 954857689941966892) (lf 1153056757691367492) (lf 30238650327059)) (node (lf 3825655861) (lf 9297978751853001097240) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 1130511268005314572) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345131196) (lf 7305793436785970806798) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362330137) (lf 954868679756505152) (lf 4362330137) (lf 4362330137)) (node (lf 532543) (lf 7527172388865490616350) (lf 532543) (lf 532543)) (node (lf 140752589668568) (lf 1130538756467507222) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424565) (lf 1153051256911921172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 7969876236634862157862) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 8264852992934283558928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315497029) (lf 9298077843139431333934) (lf 7315497029) (lf 7315497029)) (node (lf 62129722466349) (lf 1130538759554515012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 1080971123154092056) (lf 1153029269094957112) (lf 783713206245908618)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 8855355995265201438784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 9002839847275296391180) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 900827139535339566) (lf 1153052359779008582) (lf 12282159251)) (node (lf 106115288703129) (lf 8265060162915189489688) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1130485979371716622) (lf 1810635) (lf 1810635)) (node (lf 1157563658807279808) (lf 9076870019049658892302) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1368227) (lf 954873085252239432) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 8855392005370522796062) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 1130534359360454692) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 7305793441184017317910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646737) (lf 918813493921341456) (lf 1153055656166457382) (lf 1646737)) (node (lf 25841409253391) (lf 7527055287578597376016) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 7822284277342989189172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1062968269717995608) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 864777994370547742) (lf 9003074058645175894072) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7527046284777389129752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 8265096218100487585864) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 1153051256375050252) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10330573028832560988180) (lf 900818892459933748) (lf 9076897090125446414440) (lf 10330573028832560988180)) (node (lf 1564843) (lf 7822194193255813709854) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1130534357884059662) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 828743699055116308) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565637) (lf 1080976073842098252) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130533259983028262) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 747687701318516772) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p35086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfa975c58f24f14ba60a985ab0a3d4b9e081812c8dff163c37cc5450b711a2e37f85cd0df11a1e34585cb0d0d4b962c987510b794b8e42387ad905a1eb2970c6e50dd233ba96fd2df16d212545b052df895a12845ad52dd8eb616fa96dc60f04012106144884110861ec296cc6510d3d4b5e04480aea5ab1b4437b52d38da2182c37b52d18d4e1b220d8c37906e616a40d852c18b261d6a7adc0890166164495190b29eb31c2428d421b87aa0f5c10d4f3d87a60cb279bc0ef1eb23cda79cc5c90b961a7a79bcf371e721c5c79e4f599eb61c7438c8f589eb73d5438d8f5a8f574b043d552cf8da247c2966c10302654b2e04480dca593022406c52c7811202ca962c7270eb94b0e07c8f2ea583210c42852bf839207445b9410b832a042c2bb52bd83be4aee31c821aa57307240db8af2a56f0f3c90d52b586fe09aa959c3f70b1e164420d52ab87d20f442e0c1d1255516fe2e0855b0b7d4ac642c87d986e21f8c3ec52af86324ab642987c9906e1f22955c1c9036e2bc2954c5c90d3d4a9e384832b0a394a961e7869e8e8707443a152a38b5216e2950c1cf039206dc573529f811202c294ec199016142ce04480da9d6703bc07a80f91d65421684290b2a537078411f8022a533467c94bc36302594a56186820ca5270f3c1f15291802a17928b8c62708430fc421050f1a2e21c6438b90f0a2e3442438e9170a51f18cc34e528d8e1e1c34875528b808204ba3f7c1df0c6a17923b2c7650fdd4a26226864ca50f014c07e528584f22a02941c22904d14a069408a990dc62a4a940c6e50dd22b5a3dcc82f0f7149fe321820b24fb1a8c40f527b90761ed293cc5a70b7149de92d8800a4eb004c00c80daa4e738ac3858e2ea4e308f414b526f9c820b646cf526d89be49ae422880b906e202a934c3f70896499e01b8418a4cb2acc928c1b914c11b5e2f287290dae15da3f7c7ef0845099630286c10e721a04132847324a21a0a931cad9036e2f8a930c34d068a32ba92fc343167d49761dd83dc906b2114390876d8eda20d2203c3ef080d3ae6013802f1d71107e1f8841ea4b720ec3f752598ac615d423c41ef83b207ba92bc1cf03922d2a92ac1cb156546be02a80828da728cc0dc8a3c89db0a5c35042eb8c521932132c2650d82181439c86830d021d6c175838123f2467c37b42eb8e721b043ac85b50b661d6c1d5860509da11e42b980e123f246bc8f3823d05d513b6302846d0da61bd437b84ed0aee0e0c8cf46d38e521b4a132c6c10c0a1ce434186810eb61d641d5859124a216e413285690ad603848fc91af23ce0bae37b82eb0721494e1f785ed0876101a928c75b075603848fc91af23ce08f437b82f304d11b4e3698576a49f0b642f7802b03e11f2e3ce883b0f9549363798740a497040c0975249835e0f5c07040b982a616ac0d940b5816a002405c51c587aa4712923c595081611e2922c3a50cc21cd20d7c195035d1d0e0e481cf16910fb62cc8742826f1c9c3a087430da218142f241318262002c09b43eb87da0dcc1f5524380821052920c019002616ac06d50bb8caa116a3c0c8370f0142ce85690870e2a42ea842d241210a1c4c85952418e3a1c44847523f8c02104a91ec5ef03dd48ee198851f058a130c09a5059859a0e4282ad0550e22416283bc71d0e2641da91cc2c5065d1f3e41487cea46f0fdc0ee8043004548d6303846f083548ce11e82689afb35fc6be8576a463183c02184168fd720643f54793907a1e4a917c62d24591e6e081803f05ee04ca3b5c76b0f35024e0cc8092901f20a4407522d87f210a2912c3f9244948ae0fa8022a45316342c08c26a44f194434e52258c7610a2911c1df043548860848168a43f040c0b441278242049c011521d8bb61bda90dc23d053948662ca84fea42f077c31d821a8ef320bc3bc5215875a0fa23bec8290ef9484e36886f48f87164423c47738ee61f0a3ffc7270e851f9e41e87e68edf1dbc3ff521190861eaa907c7eb10321e62906c59908fd482e1d591de901b1f9c41e880ca4131f9c41e8820a40f06540cc80daa40b1b941d08732a407194434152018f7e20dc422484d909a213c3dd51ff847a0a628fec62b0c9947ee2e48708a3f317542ed869ca3ef17242e5869ca3eb16848d851f38ee221228f8c6310e11473e1d191cea3df2ae40db8bc0a3db1d2c8f5d1a3107d47a62d0868f0e8d479e1d583e2a3b30e7c8ec51e58756478e1b183e2a33b0d7c8ce51e183c2078c1c851df847a09ba8eec4590aed476e39383b30cfe1d123bac7750f8a0c628ecc58d0dca1cca3c2c8430f09475e3ef83dca3ab07cc1d782688217042c0d747bd90861ef28e9c3fb07fa15da8e8c2c105c9473e2c6865d0e691f7e8d387dea39b2ae40618a56a397073c0dc8a56a393072c0e78a3ea38f163439951c5832a05440d751c38bfe19328e0c60b08311a963c886a390761e72070c6a30ba61a9206fc0df002203823f0c7730fc146fe34887030e9146f634785a10e061d1a8ddc74d23730a248dbc8550f6720b43d951b58d2246ce2d2874ca3631a3c3a651af879e1d6a3d7c84f0f5d46b60818022a35706540d851a9898614028d3c84310811e2e427878aa34b215c3c6c81b0f19468e427884ca3430dd4197519f86ba46761d483e2a3370ebc1355199909a213c3ee47718ee21e1a8cbc45708ed) (ReplayFast.packedGroup 6 0x12029dbc62700a24ed692d8422909f189c028827b090a213a9d9c62700a21a8c9bbd32b041513ce9bb92ba89df13cc27753b1809e108a9d7c35907c54eb61e683e4a6f300a423084b9100620043f3925b26f14eae35e86b120214ea6086802289f713ec20d53a78ba61a02064c04701914e961e883e8a74713f409953a187b6499a064c1a50191050e0808142a73f117c929473d8b261cf2985c04d26154e7617a84fca7370f3c1f3528d80924a3293ed3510d7a49f29ccc59108ed048e091810ca57700a495d53978bee10229cacb5527022ba29c9c0370c02105a9c8c5670b794bbe07892eea71f06ec645538d87a206aa9c5c6c30c994e2667d938117814e1e2c88479270b159c2dc5383900a1fa29c0c5a90359470627d91c0a6ff1164049537d9ba2374c2bb537b841a1d9e3b387a4a6f3101c2e18420a6ef48249ad527da4fa4d6a953d2a7205a10ec8115375a6b617b401688210fce10229b9c61908414d460249350a6b717b4321534d8c321af4210933fa4ee12f2977c04904f2082c97780c8a0771af435a903aa61f4c2498a52f58bfa193295dc46124a54a9e21a842d2049213e4279170a073181c20b50318d7a1aec81c4f1d9e323c742449030a51b4dc43138279109d49fe8fb82eaa4cf09e4415524d8eae0faa91ec851234e473a83bc5a92355415631492269e3f2d440e58cce9e33121c2428f1e818f031c977820a909f1fe43d3820a90872d240dc8af0907b03bc07c8f18907706049ad483780a24c3a417c639254d031602480c4905b186c93f481d8bd24d3240dc61f25752066028926684cb19441324817a0ee415240ac051267d204e385928c83b3076491e47e38e4e49320f6c1d903d907ae0ec81ea83e307640f8440587de1012107c1db041d081e0ed82068417076c105420983b60822212c3f108491f6e21e92f48f131f8c3c447d590361f523b4c7db0ed11d9e40c87668fef20643fb47fb905a1fea3dfc8370f7d1f4e42187d28ec7210c3b14811909e20423e2c84f0f89201641788048eef20f43bb4005907600122e3c81d0b8d156640a8558902320442ac47d5902e15623e9c8130ab10dc63ea83708ec71f4c1b840058ec600123b3c76700091da63b48004a5fb1ce430292fca6e3189c028848708414bae29c92eaa62b014498a430387f20c0a10dc1df04354b6e0ee92daa2e301448b84eb980563ae205cc195017142ee1fd90ba87db1c9c1f6524387ee490a9b7c3cf23cd48d61fb9234a47f0fdc91f410d832e043236ec7290db909160f0824488b70fec22d420183ba080220ac3f70829106e1fb841a8e831c9c3a0473f8e4e1cfa39ec7270e790b3e0f182ce835b06540d641b3832a06ca0d5c19503551d163938744a6db0e9c8e3441787ee105a209c3f70825485e0329216a4630fdc91851db8b32476a78bc04b00a23c5a9b5c38506fe0cba9b4c149004509ce354869c84db09b41bb8272a6cf110c91653658c6e48b297ac02d25e94d8e222936180b24d7e319922ca653181c99447d78f720aea3c3c78706e2206c3eb535d85a204ca3d3c7db0f4d4d6e019924aa6b30c7c1c853578c624c0c8f8527f83b609ec359927ea6ab49f43215353812203723b2c3f10ec94d0600480dca6034c0432147658eca207a404c84310114bd61f785ed25e94cce083857688130fbc204420d83b60832985c1db0c364cca95dc1db26820a0c985432b80c2077c19592baa633181498c52ff83b64bfa9a8c61b26214d3e2f686150d66190a991c6d10c164c8a9a6c6b90c854d2e27c8b570a9a1d4434544ef89de15da414c04d10514d262ca8500a68f18b4214c3f900b210a2413c83d104d49ee3ce82b89057076c93d46978d2e1e9c3ed882a8893180427b84488fa3213c3e88370a68b0ebc180531183b64c429a1c5fd0ca21afc34253418c3e122c210526787e2499a99fc30b26294cf60c6933b8066020a283c3f90c5a111c21445038a0615742835339875609a220cc3f708311fce21080c70ef61fca933c1db0c4e0c2c933820ca4f7082c15d879da4f61e7298ec62700a24c7299bc377052d4cd61e6832d06ea0f8a999c30b04194ca61fb803d26510ba617782e907210cd619a9309252b076c94a53318c9e198a997c5d7265b1764011532b84ea0372984d3090fed4ca62398416a64f11c42358576a64b0fc4182926726294c8e27d82f50df54a563129294a6431afc31486a088930fdc224531f8d7e1a8298ec3f124cd4c6e97d8680a6331b4439c86f4a62f0f6c1a744498082112298ac1db0c4e0832211c3f1084511262248418a62713dc925531184f2082a987c3f10c4e108a986c27501c54c2e3fb930904150cd61f88334a61320643d253078ace11da982c63123e2176c34f53038bb61a9a287c50f0a1615da980d25b103d499e93387a6a5ff09ec10552fd8d064bee2ed86f4a5f30fbc2fb84d90811499e3ed87f90845148e1fc844324cd148629085650a4548960329224a5ef14f4261851ea5eb136c20452f38c1613d493451c187ee4702976c31525d90cd6311842286670ccc1be8334a58f00c407d92c68287011c0d28142a49f076492752f18dea0b2434552ed83b64bb2062c1db04f2082c06292ef8f421dee417877aa5db186c026820c9053076c080816f061608340a287a30eff20a43bf430380be10a217fc30306ea)) (q (ReplayFast.packedGroup 6 0x1540808049009641e48ac863b26cd040602a80c501ca170c080848709124f348ac4101818a03942e1805522de430c25e9177245e4564219928d020112f606280e522de430c21f86bd097a200435193510ef9011e7ae8147018a03948b780470b62170c3c791770f4e1f3421993c88f9b16c40d2813927111e9e24393c88f1f031407281471eba011c8b785b10b86069409c90c3087e15948ac805927121d9624493cc8b87430c2158443089a45648bb8565890e4d32184c1390a41075e9e58afc828f031403d814682eb15942dc4147828e3fdc8b78175226a45bc21c81471fee03140bb80fb1eba06942d8807f272905de89a81e521863bf4136847b049e118457f4147a26a0314072916f218601540a381771dfa03ec7ae84390b620c2488083db02fa170c3c787cd03ae068c3d38fbd03021d923d3c02f0bf64d7416c877f8fda1dac0f84765a5ce487c1688305069d170e01785fb0fce1e4c9ae840903e23ef426682d10eca4b32184d13522de10e4184822320f10c26861848103d708bc8bb4177a186051c01785fb22de093c0f787990fd605dc9ae84091f7a13340c0924a82ef10e48b7414780e603168b790c3028e456408e9041018a009401b8033006244d47de8efd085e136c12793d6818b45bc0a39159086645bc062814722b204740bb91772082015486183090b8617ec2fc9135231211343bf91c1044e3ef483c802b00a21e9c0f587910d464c447ae819b2766022477e47a7a2de091c1278efd251a03e42d88f5d1eb62af2184c17722ee410499587f90f4e44d4081802f1f7a4d743f6876b03e20b64184532b82ee45dc82090c305a24cac0c081851f7a0bfc01585ff03e21e443cc86a30fd646349ae9135089a089c1259079230a014431392fea6bb136c204532b80aa020c113844d20f244d40288627005e07c49da87908f4f1e9c3f88227106e41e23b2c181030a1d923fcd0c3089a1dfc07c8a8c8f4f01543f387930f4e44d4226877f010607c40c0802b1f791e9e0178409099a136c7de818102651dfe02a844d010608bc0c08765a2020b647de4177a0824d742f784370c32430c111907900a21af43b28642823b04748b74147818a01548b790c3028e009401b8035006600c489a90411f7a3bf426d824f02ee093c3d3843d27ad05de21593d6828f03148b781771eba0fe402a90c30efe41e40a3842b0886111c89a91770bda186c35e864309e6208477e87e701124efc3ed90411f7a07748d647a7a45e45da3bfc0550c7648b41119101088e4f020bbc0c522de02ec0a3844722ee1fe43be414780aa020c0c2910101fe4f020a1c04904f2186c41540ff80aa48ba062d0c31fee031477e803101fe3d74023817722b201640a19177088e089c041907902d608bc13c91010616081c3d1877f034a051a0a1d16f0286186c3bec77d20f1050e0bb915900b23fdc07f8f5d008e031477e803122de430c3d3907904f2082c3cf87a30fce1dfc3fc808302d64cac89a814303164704878532b8fb64ef23fcc42b27711e9e3be916e8f2f1244521417782ee45ba0a1c1431f791df6111935c82ef4f0c7fb40ff818a3bf47fb916f01fe05dc83c8223044e4f120bbc42b023a41040bb91590886111c89a91772776186c9df4177809a0224029862708461fe43d3937681ff45bc7fb80c51dfa04748208053218603fc8808223045e41e48bb804d0bde148421f882d279903fe0298031010605ac0448ff70e3a1c6c8bb9189231a089c2ff9079009a0c2c0bb87a30f4a1dfc3fb824b230a188407f8145245a45620a2c433084503fe2eb85d9004603fc0a2424b8c524e2a0bbd32b040d04061139078818b3fdc8b780c51eba05dc080811d845208b49e241018496014c04a90c3208209b4013824f14da10e489a803701060404880818b279d04060b580370202470438d918882030ce48208fbd02020b6453381eb05fe1e5c305877d0832133408e53d78bf607bc9078408849703cc8614177a2de430c079808108563fdc861824b20f205dc8808229045e41048bb93d1804e093c2f7861b03b21e4c410887f8d7a190a0bbc33902ee0c2c1998a3a849702549e890c2818b02547fb916f2186021c074824b10fe068c04080c520f24f46111821f220241041368177049e28d2062d0c3018a189c30d9159088e45da43fc24b010221fa9e7c19b1f7921fe12590c301d2021c7fb80470a4202542218447226a45dc23d83ef0052118495d887f14b229043f2813b0009092e86180e9012a3fdc8b7824b0a4201640418035006641041368fbd049e05c451a4309845e4402125d0c301d202ec04a8ff722de066c7de8033031644041ed81a527a6295c52a824b04a70eac1f1837f04dd092e86180e91fee06941ed8a5527a2410405d93cf04a6092c184919d25b608b489a843d22ed0c261db83cf079a293c529827d06124f569588748a7a716ac0d653d181d202ec04a81e5049e09b49e7ca6b271a29329dcc44327714f369af9184a79710fc219917727934d1c8ac53c7886a10b48bb844922694f169ae91768a0f016428353c38272149c20e8520a77b4ef47de53c18e3a45da9dfc02f0bde190c41087e70f26101c0f7845d048e4b1a9dec71d031644029ddc6bd21854ee689a8f5d0902430a9aec71d220149f6017840903e213349ae44818c3649f223dc47b0abe) (q (ReplayFast.packedGroup 6 0x4f5aa03c677280b02ac13754038b0a4812a00c70306314ffe17a868aa7f74fec9fec1cb03722ba29fdcb41036a2ec29fcc5a923894fde0dd81b919a54fd65e3865b177d4fce3d98284a7e30f241e58b8ca7df0eb49e453b587ae4ed23e0c2c10f814fb60f282688f830e84375811b05ca1f043df8771108a068439b80950cb209ba9f5c6950e994fa6372811b1f894f9e16083a10dca48140899201a4020b929f2c851234e48129f1c301070a09aa95ad2b507c54f8604a81a0a7bf1c0c37185a1078a1d2c8f5936ca7bb16143718732a7b71b8c9b653d98e06464a9ebc721279f1db442953cd8faa215a9e5c80b09bd4f261e783e8a78f468c9e153c58b424f0e1e293c18e061d2a173c24d05cd4ef616087d0a717169c9c553bb873a160c04e93b9823606829dac0d320ed4e5e2c785baa72b0d8c1f5538b8a7216ea9c4c0d305394dde3b68844a6c706d45e8534d8c6e10a29a5c8450eda1c927f6cf55034a3fb297fc45b0aed176e2ed8680a59b13e434552cb8796069c3a581390e020cc293ec211052d47063308efea35f0f341ac83e6a35b17ec8b7518d80b646b28c4c6270415139e40384e6a30b0e4408282cea2ef16ac0d7487f8c3617bc43f515980be4d7a89ac4dd272d440635480e0a1871f443dd82e48efb183c3be50bb8bf649f283cc5ab2355410601c81349fef2da42488b729f7b00f420a4f5d8bde45ba7adc60f0086106a77ec3cd233929a604690ba8caf195c12247f98bb6172c37d47cd8bde1854359830922dd1df602184188a1b143428485768ef713dc92144218c2a1ac424284208ecb01048e0434f8c424bfa0bbc2db02ed07ae2fd840682ef17e40f840c9858a0cc2023c34f0062011c0bb9101032207ac8ac8059088a020c07d8f5d0eca011c1a781eb22b201640188177220206442228083045e45dc861822320f203ec7ae93510f421dec13c80e501921fe20f5c17722021df430c81ea8efb05dc88081eb21861f343be805700a641e47ae93510d46207c3cf477d869e00c4023817722020644861877d0106088c07d90791eba10d4946477d8f9a0d3c02390c30856112c89a879f0efa207c83c86a300a24a341058f5d04ea03ec965434f82ee440402390c31dfa08a41178223208245dc83c824f004e07643c8834f085611149db9158869f05dc880822320f2430c1a78ff7009a08bc8bb861b0452410477e8027049e07643c886a326223d74029820b04f646143c988210f9a4d7c8ac879f8d7a10d4321434f9dfa05dc8808047218608a41178223208245dc83c85ef0c3645bc3c988210d7a190c21a851322b105de02390c3231a113c0bb834f1dfa03dc116879f208209b47fb824f0a261e9c5369159006e10b489a479f8272430c1a78efd01ee05dc8c68339045a089c820826d20f20ccc127830b14d10d3e0bb834f008e463422783390062089c83c822d0f4e3fdc199830b0f3e44d49798601089249a48c48fbd05fe151c16e816f163d1e9e0c391ae8f3f46341169041005e17ec0bb8047044e41e49668339218604e4185820d06661e7c3c9883b03e23ef41a5818d01f228ea0bbd18d218608b4113807b208241e43d38f5d01f63bf4136824f07b63d6c89a847b02ee1184602834506962fdc5ff9301879a467a7add18d008e11249a547a781ca011c8c6844f259a430c3d3804904f24bbc1ed81a510563fdc7ad85130c02456489a87cb885a4a321a7c047231a113c96690c3069e3d743d3822720f2012498892ef0f4a1fdc21291590a2606947fb434f808e463422792cd2186014c980803101f6089c041933d045a41e40b581871f7a0f6c8208ff705b20c2c10687cb069d4c0677e8053008e463422790c3245e4564980822d00f641042a6824f004e13349a58449278e4f5c89a534ba79e3bf2980d0c31dfa03dc023918d089e4c0411690c31dfa03dc820826d049e29b424b8a72a603011c8c6844f267a3ef4917915906722ae4216913525e6462411682dd05fe2a425d3c1a5174d10869808420a413101c9048642a31b45dc023871923124bcc89a90c3259a1af421d935b09e6207c77e918d088a45643be907909023d743c7c05301f602249d9477d8876430c35e84f31dfa4d6c40f925b0f1e1084025877ca31b4634820934b043e41e29a5d0c3008e1c648c492f3226a4b3421d86bd09e63bf4018935b103e1a8c240820d1eba3fdc995c05301f6061c041518da59a430c023871923124bcc89a843b0d7a4d6c4108793231a1f34927802f03e23ef4168834b031a4d2a966c047259a45dc30a8619230a4d8c8ac52cd808e113c11390790c4e18848ac9361230945be013824f03dd3d6e023844f21861ad48c2824b231920ee01682d903e10836026830b04191fe62898ff68f9b011c2f685eb226a4bcc8c4478fa1861af430c84870efb3d749df821f2081170e16283d3066112f62ad851e83af48b431986c8828f0ebc8ef411d815611ea080c14d0219011e023811d208103161e7919e808f03148b790c303ca051c02380fb1dfa09b4013824f0202456421981d7089a45dc2f786bd03b21864184c7931042190a0ebd16f018a011c0a380fb03ca09b48618efd049e04048ac84330b620c246088ff700f6075c0bd8fbd25d620ea080c05308864d7c91790c3230a1ad48bb86c9087e304a023c0471fee3d740a3916f0b62) (ReplayFast.packedGroup 6 0x4db25e1c721279e1d2a5dfd1a5034d2e363e887a904b52dee0da940c95d306d4599463f836a2c8a1b8c7c906e1051e8e58bb1028e2f1c31f833916f62e345744b7b8c7e0ce40a38bc723962ec45df8b7a8c7f051c5e391cb176218fc5748bc3177e2f1291ec2d503412f26380815906612f0ea398ae88c7f051c5e391cb176218fc5c6c1cd16f749345e24839a8ea47cc0d0463fa3962ec4a3891cb1762051c5e38b8d000a2dec31f8bc9074a1c0ca3b81130dca0b0441c4b8d8a6614bc5e28bc30eae4e2a0a3c00516f618fc5e491cb1762051c5c694769753214c42293c30a9e1cd25c6c3390cba0e943728731108a1efc1b1835715d22ea408991d0828f18fc5e4800516f6472c5d8814707c60f3c1e68ba9247a1c0c5c64147800a2dec31f8bc9239e20fc3d791a306e60dd40a38ba928f60cbc38091e917812e365c693f10d221d22a3dc20304222e349f88235054e51ea0a3c00516f618fc5e491cf107e468c1e281468c7f00145bd83a30c7d51e6318869e8fc71d4c1f5463fa3962ec43f187550c7d2efe0e8807b14ad2e6e1af83ea8fc71f8c8e58bb1075a16643a086df177e2e34a3e93f123962ec41f591cb17620ce41b1835d06ae2ba45cd8ba90e060b043a4885110a61ef43b682e502f61c825dfd3ef17611f8e8e58bbf0fc62144a3c8bc517621d541d6820517520f1438183e9079e2e343a4947d8d2a2f02a3dc691050951e63f1885123962ec40e68ae9075a08eca358ba88fc7472c5d887e30eaa1d4c5e284a9178d4fd611a82a704bd1f8e8e58bb107d60d8c57487e30b2607345e247e3800a2dec8e58bb10fc62f148e58bb107d60d8c0e68ae88fc71e141d68755013a162c0d083eb06c62ba4089811517361f8c5e151cba7ea472aa3ac6610b121cdaa09d1a323e949162c49244a7fb0dbc12482e2a7eb01ec9fe53af8b4e16f2002c00507b24ebc9fd483985ca1c843b9c77310714f9e10b8f3ca75f001403d91ca920f1b7c9b64903877e1d2a0a3d1f5178100160a380050c7f2f140e681d114ae01ec574423b879a4eba002c14717620eac9f38bc90eaa504c2c98bc70e821b7c0028ba9040b0f341f44005a85a2e3434893f1120e240c12387030e92214442987c90eda00145cd802b86ba0faa002c7bd073e0b0419f876305c60b9418b871f047600ac08882050c7e00143c881eea7cf051c5d894750b1a0e9c1d593e726de0f8c9268b8d27e20f345e3869117521c0c3a48851234e1cd432c93f50156094a9f3c14717624f9ca38c35717514f9e0a38339176251c457493e728ef0d745cd53e78b1a4f9aa3ac1471762295c0e48ae928e351c45e3947386c64932a38c3ab06c64dbc1f18b8d27e20df41e6869117521c0c3a48851234e4f6c9b691d917861b7ca0d8b9aa8df0d5c1f1546d83e60b1c17c546b8b3e4f0aa27c7030e41051e0da814703722d049fb8541289d47b68f693daa8a30ecca09544f836e2aa49fb944f28a233542df87510796169466b83a70b1a1ccc41f91a30e964f0c3808ca502b2169c28f855d0b7151a62c885b8a8a3513ca289468a8c7029ca31546999ae0e9c2c68733107e468c8d88ccea8a3164c6439468a89f51ac66b86df0dca513c371945118f546c62d183cb236151ae1d985932826321c66a9469999a124c66754678c5e1932a32c6910e99518e0508022a8c30b1417e4c87815619fc64345678ace11f2a22c7012889517e3038418a3af475c39953ed84664fb2a2ec2c128b71baca1c5459907e468ca2bc5a527854dde2c2872126ee1cca3efc3dd0fbe1cd2a2ac56d08f9514ea2786df0dc65146668812902ea1402a27c58f0b2633443718cd6a89b0b04a1c544b84060c5aa1cc3a1287151262a085bea827164ca0954478c16105aa22c1590a3d510e263810ca883150493c54138ea2504aa1fc7510b7d50f641f9204a877168c06181a6a8730b943df88450e6550de0dd81b7157950d61d3858d151b196439a4147836e2a340a3807b03762af2a19c1f3285e50c639c826aa85f07cc17d542d87564f22a15c4c30a3950a60dd8d04a84f16949e18851234e06ec8ec8c8aa84b06ec65c542399fe4db409486df05f91f062c687c0951b051c5469394991b169c2a085ba951b051c1b187570eaa16941d58a8d1a120f8c1be83cd19764f0c42891a726da476436f86e3191a0bf40948d00951b4dbc2d283cb151a50443a65421a33a5066094837d05f92a363aa8a8d036e01ec5604a8d90a2469c54683a70b1a1cd432c8252990f4e1423e4a8d812a21448d3878507560f8c1be941f190e02ac1d381b726da47642c681a10dbe5064546541f8b12196ca0ec3a70e69506e09482fc990f469c3c2936d23b20e9c2c681a10dbe321ca0cc10f05f9505602e8022a8231a443478c4c828f06d4a0681b528222d5c1d583cb0b4a06dc51f9415028e0fa41f593c9079a2c4459980e10e9a432c42987c910a20ce41ae870316460b041cf8763169f09dc18b4147a82a1d545ac83a70b1a1d3442891a723b24db439a8b230dc6196432d8b53169e163c055847d01fa051c22c941780a6038aa0ac68f16a150461d581b5281a1d5c2df941116b2164ca09c6750ffd50461d5875707d20f345998527249a1694a088b532717163c9c554118672503e371940aa81b06ec5aa540b8e064f5c9e15409868a1c0c9e186e30a5e)))) (q (q (ReplayFast.packedGroup 6 0x2014230843b01ea06ec25f54c39a6a00942ba81970ac60664a6294c300460fdc1fc8e111c2a11e4230842d13ae53342278e18a99b0fdc70885dd0bfa158c2b885271c621b1434087391c5213f426c89f4a98707741bc838b04d2177ca62932f004a17f4a61864b0d0a113492c54c38bfa530aa65c9170372270a997c19703324cbaa64c38b070206640ca86290c5e0a6407154c78ba61a22a62c037004a17f42ba838b06f2158ca6286bf0ca200d413494c6a98b00dc7088033006a5312a60d4c11a69531e23c8684a98b34d492c84611b8e36241c5837907020e1c0cc819500e6089c11782991c1a0be406c82d91ad203ac54754c38c9a1b14718549f806e3842012c0251a6a527ca60c033297f066c6c44025a93e0094a508d4ca97303dc2308a6ea94300cc0cd8d9aa93b0654002447f833206548ac807501b511963dc82bc81d3021c074809e804b0de41c5826f293e009401b803308ca066c6c744658ac615d401b847f04aa119407b94b8804b00942ba83790ac60e1c01b8035006611fc69e949d1a5a52fc6a494a100ee08bc57f8d3905f20d2c5fb54bf83b21e643f5939ea97b2df40da8afea9771e4c3db54b980e629baa4ed4b9293a3532a5cc24f04aa376aa5bd4b704fa09e470054b78aea15ac2b185711aca52d613d8d7ca96306640ca80e2a93f0de41c5826f0aea158ca4f8e211a6a52c423e8dc704ae118ca5654b19a6a38841bc838b04de15d40cb85630332077491b802308fe38441fc84651c2a24e404c8883296252ce03f89d6a96310c41168e1ca94f37bc13c8d6ca93f527c2ba81970ac60664a53825104aa34b40ee9237004611fc69e83f91a8252844f88487085a349c4eb94af80fe481aa53d49f06f20e2c13785750ac6529c23f94a1295b065c0cc89371272008a474d207032e06640ca94ad004623a403d81b5114d52b60ca88e700f652ae0da88a4a94f0de41c5826f0aea065c2b1819907ee008c49d94a708fa24dc03f849510cd529e0cc819707ee008c2e885750ac652aaa51c1bb1289527e2ba81970ac606646a6949f004607742e88ddb049e528c72a94a7295711f420b54a79a9a0de41c5826f0aea158ca53847d126d529e04d807f10cd528e1bc838b04de07746ed8d4d049e15d42b183ff08fe118449b549f86f20e2c137949f1bfa35340cc819507ee0fe472a8e6d0052189c02894a31bb6093c2fd81ef294e1e42a51d4a3295308b474554a78d464c44105930d1af1528e6fe83f91cda014431383f71caa10c42f694a30fee108aa51c627104a1e7aa4fc575032e158c0cc81df00460fdc23f949f1a9a528c10f8ddaa9470fdc72a824f08c224e2a4fc5630aea0fdc23f94a3293d529618481d8a947158c2ba83f708fe094449c94a188c6117c69e549fa93e09542318938a93f087c696492b832e06644958929004552761288d2c8cdf1d3c18982848ccf199c33785e4a937181c30284fca93307840ef8296a92f05740b18022a92b167c2c087d2a9270fdc1fd84768cdb19b433285e4a90f08d40609486a9230f542d58165035d523e2ea85c90df552361ea81510355522e2d58153035952262d58153035d521e152826387921a548dd425d84c60da412e547f83a2514e0dd8a54a7f70f443b053f783a221da31fc2110535001631f800527f52efe329845a828f0f2c5df40058c7e051c00293f6a5e34bc417c429f872e0a8ca43429b853e0dfc14d40058c7e051c00281b9180651042bc8591199a164c66b858f19a2198404e83a328a620fc42388490ff61dc40d0947f199d521e11a825ea8ff168c22a84d39022134c233547b8ce611daa29c58d074606e4399947b240a514c63d547b8372151c9ed8cd0a86f084419954298e020cba63ac349068631d2a12c3d326d708449b58298a847164ca2051ef8d2a0a22682c6e50dd2340a31fc005028e18fc8f78d04a397164c8e553f18d2a46e43a7538f8d1a080c1e782989a0b0d8c6828c13249a4fc2682c3631a0a50dca1487e328460ea49c7542386c608ec1f1837d076e4e3c1d19425037616943818d070e9621448d393dd284550a6a1b94289a0b3414a1bd3950eae06dc03d8abe9a0b06ec682542789960432682c2d106c634143f18d0707961694a1b837506e6509c8ec9425107e468c5e4874aa86f0e74a08823b18a232e411a8bc6a3df051ca3d91ef286d51f61d68755235d47bea3e868f28f647baa3ec005028e51eca3f947ca90b0eb43ff547da8fa46cc42891a7036e29f41e791cf1582520e1d6875507d151fe0a380050c7e51eca3e8235054e169c2a0947f017a16fc3aa91b31582214432e83a5234e1cd4a40c5790b7151fe1e582890f6621548d9547d836e29b2a3dc07b0c7d51de3aa9394a8e30a9c11a865f013a097aa08c363252546ce1e591b2a81f151c2df540d8eb20faa8dac3c723694fc60dd8c10a7d30f3c8ce478987464eec3758789109651d28e5c7550ffd46962c48734978f1c0c16092b10e952dee12482e08c7f18fc0a3800516f606d457e8bc716b2473c41f91a323622d425e3c3cb075a1d549e48b5128222c448fa8235054e030c8dc4ae987520f9a31fc1470c7e06d45ab463f828e16945bd87570b7e49342938339178e164c2c7863f06a22ba40da8b59281e2d4a31fc63f02621a2c0da8b5927d22d4a5e3c14716f61d5c9d74bc5906a) (ReplayFast.packedGroup 6 0x373430c8f5d0bde0c22474c435087639223bcc08703be1fcc69e8097032a089c111821f1a9234e4696843b156e00bc2f6843b032e066401183f91a8218643cf88210fce1e4c20481f1249e133416881351a511dde216800483b352cc69e40e98376271a043c0e910fe03a404392068257110c8ac408781d2025c0958379071609a404381d908fe01fc8ac447f8aea15ac2b185711a82093c9be41d991d200cc23f8d9303363502074c08706f20e2c0958269012e00941c082970eee0764a5b8961136a009c1278d311eba1e543cc87790fd603a495d94a681d303dc30380370fe6219c03f841708ba03a46b88037265e4d9a698cd7504f237e24dacdc304f235824b0c6512641076604b877707020e2c14b808706f204ac13481d90bb224a4127809d1ba225849b3925883b3025c3bb80f707020e2c14b80870aea065c2b181990fe611e44da81d900451fce0cb819907ee00dc011477787020e2c14b8087012e35046988d2701e209e41fc8197033207649978023245a01fc43541d98aea158c01b847900e629fc540848f00f229f2043c0970716065c1c0819903b21ddc14b80871a62349c078848704f2259454080730045021e1c0838b0eee0a5c2ba81d906f204ac1348097004a158c6aa8d9708f2356c2308f19010e093c60780752971021e07b8dc31e2e35843138487010e09e43f94f19832e066401194ad1e3227b26cbc38107160a5c6aa80f7032e066401b932f0046177c6cb86a7296d3c6612784871ac1365e435807f12b935560cb8199085a356c01b932f0046177c6aa931f296e24a44b2824f1e31356e6e68d6d1bde093c6a8c48704f22fba3bbc1d906f20e2c0958269012e00943bb887f1aa2365c6ad84351d2310b47284ab780f20012536cab7013a29b26cbc197033200dc0118d551ab752bca4e4d5586f20e1c21584350866517c6eb8e7b09ea13dc1278e911b2e0c0416f892c9aa300941bc838b025609a42fe94c926861afc944925890ff0e2c1c0921c8eef10740cb8379070e06646988d2d1aa2496401b802310fe3524226949d0866351422492f3293e34a46aa83010eee0b7c4c1487f8c4e01440cc8195086a45c443f4d51832e066496c8d3d0c0e00dc20b80230856177c42786851aa21b046ad52d98c4e01440cc8195085a213c6a893431a921af49ad9171903e1a8c986820a83b30de41c5812b04d2025c01285750ad60e042b183f70b9e177423c86850d524b6469e8d311a5a10b40288627005e213c6a893430d8235249ad8821103e1f9c3c986a324b6494c0ec820b22e20a8c24883e90b7a271a96cd2d906f20e2c09582690aea158c1fb8479001e025c0cc819501b623a49bc94b3849e37329bcc461085a52ca96cc5dd06f20e2c0958269004a173c2ba856307ee11e434286a9012e0e0414b94bf298252dc9a194c31bf237bc30c843509e504ae04b80250aea0e2c0cb83810ac606640ee9237006a11e49978023136a04ac14b94bf01ee5304a5b92d90d521afca618df91aca37bc21a848700964de2a61c62704f235b421684f31ae953064b1896708c2121c6b654bf9a62349ca58c48704f2259a095c199032e48dc2ba856308f2077401a8023136a025c0ca812b1a7a10b490394ab80fe001271ac8d9036a246a095c199032e077401a8023246e52ac903822906f20e040ca83e31c6a0f6c480807b036a04aaa55c0f7032a118421688831216275c03e81b5118926d61fc8379070206546a08e4908c2242c0cd81b50372364c46289b503160f8a9cec1952956239a3bbd39d1a81027e3bb809ea93f17f435f82eaa73b12146a844b98d6a121425c537b84d21a1a913c24f17d5487614c94b09c8b0f6c7224e1986f20e041f148bb917629d453582a7156529d615182ab14e922ee53288bb1509383690e868291770ac453d482d80a220b242dc6c10c62489a3f4c633244d04ee32887ee812f530c70e87e9012e1c74706412b832a228c0dc88b8812f34d404b818b297d025e3f494c31c3a065c0ca809702d20c9ca6240978fd2065c0cc8da9025604ec1fb80970046077c6f4413b8a4e065c2b185710332384409d8d8909fe136c0b888d1119a008a09dc1970ac615c4097939d0259025e6d494c31c3a186c3f4812b087e34d41c5819706f206641fb9237004609a46e380270e2238b404b813b02e2362499187171c5104ee452809900fe217204bc04d03b6065445d885b1266241404b813b027a4dea095c7e92986387401282231bd204ac21e949e8257186c70c852707160de42b185710e2238b4a6086430d521c5c7148e310c0a1b4439c93190dee04ac17984ff04d2103c34354c190421f9ca6054c58e2238b2192c3250e11530601b80331c221f6c6c447e9a9821fa270cc5ed0bde38440218dc68fd33864a618e1d1a6a00941c5819706f206643f4802303ba077c2e885df04d2371c6f480270bde186ca6294cd299e190c410879303e249a427b84f51b120b7c71454cf8ba210ac21a84191c2a13d42888e290e1638b2a66c025298638740cc81970fd2008c2e885df06f20e2c0ee826903be37a430d94c50c8206542258004a98b34d42ba85631c2211e421d84f30d521a123f4d4c31c3a34d4012857507160de42b1819507ee173c2ee8e1108f2118448587e90d521a143408e3104d21ce471482290e3238323f4d2bb0fd2)) (q (ReplayFast.packedGroup 6 0x1a02073c083032208c2035c06b01ce00940ca82eb00524ca4474800485d71b4c03580e7004a0e2c1bc8381070e065402b8053052e0bac4b28df31ae24d4413c86bd01e21e843f987b911d20ae430392f324d24ca4123847f09ee080411482fc92cb039c0358195086a00123f9c069239a29f2175c38100ae0e2c0298297032a38546b48435090e31345e08069017a2ae2035c06b1cd23874073802507160e04175805700a6259469c82971a6203c4243806915010bae0ca802926521fcc00240e780d6065c0cc842b01ce112c36982eb1c3a39a44b28d291bf2077c01189ed1aea03c4243807f111134a64b2928d13da35d24b2c05700a637e49468d7485d7259403f82ea84cf066413342eb804a0664175826784ce02ba4b2c2eb085600941c5856b070215c40cc807f015e02c4123866b10fe0c24022805700a601543e5829728f214924adce491bde4a346b64309833202c422e80af048e065c99783090046256c2f688850d7a225c9038d6092b71af444b92071bd10c269038308910b00bc6e8487f9b8e38440178dda8613077c1c08195293213b46948965110a2434a5b80bd1ad1039e07382eb80de00a2073c025006201fc718406b889e00942fe806b28ce01ac01285fd05d601ac01285fd07160e0414c887f12b6014ca5b8d65061201a4073838b06f2299411682688613039c1bc8381048e01a411783089acb256c00381991aca091c03480ae9acb00944ad80070bfa01ac43f80452652014c03487cb8f9600940cc80af04ce35923e5c5750ad6158c2b88e011cb239c43e58d7c9acb52dc1c58381053239ec6b08de91af21e44351834f01e235926f4c0f11ad935860788d609af300bc2fd81ee92b700a4018802500d617f44ad487f9c2a37a46fe887f005200c44add32f0c9921fe70a80511c4a014c6b48d790916206e3d287f7084901ae01286bf0d8a01ac0149329044e21fc4ad8e151c4a37a47088d6900a210b440d495b90fe0e2c1c082990052065c1bc8199296e00c41f4822f1c8a255c4ad802280d70094003806b00d238c60cc80af03b319dc058406b804a1afc1c085750716158c073805300ae0a5c0ec806b08f252dc9438a7d14fe123c54041d987021b142fe837924d201a411783e50a7207647228e309cf7065406f8d29150139b60da8b8e89db0e2c1c084ec9cab19fc0574e21802e4a426fec61f0c4e38026edc025033202c4057845d048e099c6e385fb1ba3101c90781ee907717ec41d4dcd8236045451c4dc3800e481a6dbc5ed080d366e32886c10d3d35e6310834f04160a0c6b44d4d82b2064a69ac1b9122103a60dc80e89a4f24040e9891a99ef07446934b9d832a223c538c1b7122d27b6903893b81f600a2440c1b514b51fce7488e688da7001c018802881d74a84369406b8aea158c23c802900a601640738d691a6a384470a848713d900ee1c58379033202c405a803b04d500960128d4d00d60e2c1bc819504d603aca5588811af229c47368487127601ac6ed8379070e065421a84331d1639fc97984491d3a0c046cd82df173a260c0d287f300aa36da538c93b004a353401e844300b2365a032c1970332077c0328022927701ac2b1857508ee00946a6838b06f20664018826b016d220603580251a9a0e2c1bc826b01f603ae2ba8563033202d4057803d08ed01ae0128d4d0aea065c2b18199007601ac91b8477253a03ec0128d4d033200ec0cb806b1c42077401183f91cda087c6fe838b070235e414b94b080d7016473680eb043e37f41c5838100a635e42438e21052e03c4942838b070202ec2438279052e01ac62640eb81d601647368435295103ae0128d4d007607740cb8199246e008c1fc8e55085a39b2012c0eb1af2025401244f38c421ac4138c43b09e503ae2ba8563012a11f40cb819901d609c424484871d3239b41fc863300b224ec9168e5508c201e4011807f110124ee02c80370fe6110c2e8841684e303ac2ba8563012a11f41c583790ad615c449d805900aa39b44f68e5519ee29c413892310896147267bc0591cda06540358005272610d474549ed88c210b4561806b19ed24ee2ba8563012a11f40cb81991276395423089ed1b8524ee04a838b032e0de40cc87f3246e27b4138809d1275370e4f894a10045031e14186210912031a6cbd32f2459364e6c78bb5036a2d126c7c1cb03722bb2012c0530049356e00380e29aab06ec5d94d4980ba038a6a0c1b514bd34f62c6941c9a7335d421a8d709a5334a424484871ce134b645a81b511f929c6538809d158534a62ba856b0ac615c46be84851ae1159621a85649a4f06540ec81d30372297a0ecc19503b12ade7ae8a6da9760ae2533c27b24f60d3a073c02914ce34d407380531ad1299e07980ed00a6349a477c1bb11dd258643281b910f51de601785fb12c246b2184c3e311750766a3f8ab0810f07640438431087a39920ecce491ca210dc7264087810e39a204bc1b5039607345dc4087885e39ea014c5750ac6021c0ef87f308f2025c1c5819706f20e1c0cc877901ee089c111821f04d200a41fc8023006601cc03c807705f229b4184843b03b2363c51a811314cd0c267288dd7049e52e2014c3091ca2375c73484610052093c2fd81ef085a25869078406861315d42b585630ae21af44748309257613cc3f686190ed63d749be43099c92) (q (ReplayFast.packedGroup 6 0x537e9f29456a9bb46f4672410982120b3aa6dc5ff0ded50e62c69438a9b3006c00680b0a9af0f3c3f954d5877e47d2a69d1a312054f5e6758ce5195a14bc9e2870327ad097e1cb825e9e2f0d8478b54d1800e04ba01fc2fd007e0beaa67c29d053201748594e9d803a003c05741f983f23a72a64c3b10de6165c3a25237a46e5322a66d4cd0a6a14bc67f54cd96da14ac5aa52379c9a48daa64ce4d195953161d49292a98714ec261921988164862a60c1e103be0a62971d2e304c152fe02990b29e7b1824341428f851e3cf2a5cc4c30a76165420584fca96f174c341416182c2056c0114f17858a3c5a9e3c83f0b424f1a6f7c7291bdd52ce00380dc8caf023c32b54b18da247ec37a54af89861414280853b265152b62658576a95304e4101832ca94f4c043ae54a1907e4f72a4fc7031ce1527617c860d05f951d61d2825f25c61cda6cdc2c51b3537ce6f9947518894fc62d093f0a90f0e949ee547f8462015c9114245848a0e42a3cc033025d519e2cc9466a8eb0aa41528c08a8cf19cc3a2535d8ea64d72189c3c90f5e0c4a78cc1251e31519602d816885030f048d187c505021f428f7c3c9018247baa25c691079246e46b6543387920a263488288a85f0f448d5541d8b2a11da9f1d3e304b150562d581650365504e31b8708a7fb18e438453ed87a24672404c5a119c9154e2a9880909c54fae3b087fea7cf02549f653e383ca4a1a9eac05300ae0a5a0aac15527cd0bb61c282ed04d54e4e34890c8a6f3468c9bbc3c1237d00f620d8f5b007a09a29b4c5d70bba1a729b3c00f004204ba9aec3d107cd1bc61d786f10cf61cfa363c7530cea1b1a9aac70322194d0e11886c507d54c861e29412a63f0b14196531b86220a32988c84b0e6d07660ec8268a61b06bc02d91aaa3970f248e552db8dea0bea96cc05502d14a4632285e484ff0c1c13f528d8062020a944d1a30e914a1e08782f88c5718ac38452858012036293ec53d032549ee42b895aa4b31a5468e427f87820c3413f93d4a3971a542d091cb236e1d3a91bc345169148761e883e28d570f448cf4671a16242b435590ae85e30bc413441fd8ce207f28e5c6952395485609e8318a41f04e419b52078b1247362318734a397030414551a582c606b28c4c385060145c61cd873285030a043a4513582a6064a878c1f304d943be33b826ca1770ec4a194f1983f20bfa78bc2110da53a7609282f887db19cc1f64e998cee09aa748c5a127d53a2e0c481ae829304a416381489c23078c70845678ab6159a73fc37d05f139ee33b929e86270c4c142414f829e4da20a4c149288528960f9823085030dbc140831681af035c5124e718dc614bc9bb4e6983ca0be2732d1ab0112375a72cc6f505f9394637a82fe9c9b0d341a18b3a9c9316546e84e45881611ea718d497035d387615482b518d938561c2837705f5289606a80229447288c51285e49c230b1c0114e018b2a102c6be84fc9bfb512c14c4df98122022423c424588ae11641224df385520abc5f84def85920e426f4c3f707f211426edc39123c209042f24dd7835e46ac02d80dc9ba3102c23b4dc785e209b26cdc3d507210a7e3d6829e85430f5c1504d97875e07cc9f14d7d8ada11da6bac65b234907f61d781fd0d3708f413546998d321a6c2f24267886a099a063c049018d159607885649ae30e749fe4c878b26321a3cfc6190f3d120621d84809adb0f24a324a75855229d26b4c5a1290d35961d7942e828b013c0a24d61805a4d726a3c0492621256e2d2895a83d700bc0f54d458c62366a69cc051231134c601691349a530e94a3a4cf787a241da5e0d0f10e161c4c38890ee88ff182c23f4b9d875a472a53ec44d272527b602192da936b0f44a4449658b52151c2dd495b87961d2a49dc2111e7923a62c885b6910b351c6a285768627468c3a483130fa121fe1bf837304d521b6155925c8fe71d4c90a47cb8b521d5c2de47a187a649f2369c15107aa0cb233ed1ab000919ae1c2837503e609aa237c299053a0224a0a446987364f721b5c67f07d90c76234846f0aed0c6e18e836b0635086e10d81ae89f71f9c3c990ba88ff010427d44218c0a4c6a184c2d10d15099e0288420810f4d54105406b83723372032c05312750116012806b008a0194034842b0da600a49979329245a021c73284391c91021e21684331c9901960228195295501163698025032e06641848029253a11cc02281df00460fe41138086808b0c24014819521660c2401486d3004a099c022842b253a11cc43f8199015e091c22e838b032e0e0414b847f00ca26d4435886d00450196022842b004a1b4c184802904ce4a7422e8473033202bc123887f08fe38c40cb806509da0fe42238e5100461af444a447f9bd213b46b0430980de0116035856b0ae201141848028808b1b4c035856b0ae20114997830980b2015428e4065833202bc123929d08ba0094133887f09da256a022c0250da60664994826700d6065c2b585630cfa0114041808707f20194011823106c616e423f4087a53a00940cc80af0cd6091c22e82671c6201ac043887f0612375c72884ed8bf62212022c6d3253a00940cc80af0cd6091c1338e3100d6011402c805700a6021c27687cb10fd19f601286d31c624a740cc80af0cfa193223fccf7173901ae0358059088a1b4c6cb42eb8156) (ReplayFast.packedGroup 6 0x1cac39481dd07ee183c2f286312ba1575e3898e08aba35744aeac71d0e22390aae8d5d11c76390c9798e418e163902ae8c7192ba2574e3898e84aba34bcc3898ea88bd717ac71c8e73269e1c6438e8e4b1cea4bcc73345eb8bd638fc38c8ea3109e396c979871d1d05213e2f6879e8bd71864359934f0c8617acae8884f1be157464278ded1c0e1c749798df6ab670eb4ad955cf80a2021aae6c25103dd572e0248279010d3b2e1288ecaa97752ec15e55c98c1646a2043c61b010d571e0d78004ab8b16a4ae1c3d1035d4c5e0b99316ab8313340985127a24e446c21c91488f3b014413d834f0f3a0ada893c433085a449aadfc05114cd56f60298082ab770b6c12881ecab734ed435055b790a2469c69e54d180265342adac0ab04d938c61e88e30ab671d543a051a98b1e14e48d455b186be5032a0dc2c506aa506a41ac83522e156be1d5823aab5b0ac41ee43ed875a1d4c1f646ef86760f7233cc6790dde1d12ad5c76106d54ac611a92b11ad956a61e581a68acb012c2b255998732566232bc35b0cad3c661b08f189d230f2474849658b1e2592a60c38b008a19641bc826ea5971694965446fa98211ba5e3c3c5178d569e1e28c32ab4b06ec0e688a2aac7569405b5075839a2b92826c2fb0eca0be2792d04d1e4a3d5c13d8f2aa09b41d4ab1904cab4b006409755a18b5a5682ad1c373066156661d19598aaf7074cabd4101823e0402ad0c0e903a62402acfc60b0835560eac18504ab3b0ec43a2559b86fa0dcc17d4107820e04baac8c1dd2b2156661d38c0c8247131c0914d9b832a366aacbc67529913d661fe85e10bae3d62ac5c27b2b1556561fe85e10bae564e3848524ab230784135457b8afe15ec510558f8efa11eaac6c659008904062658100a93b0aa45f6524382b24c7a918d49d1499104e91884132486182c17f52fb8c0a4bec344558b8c4220aaac4c6010831561e7ad82faab0b06ec2d685c1039a28ca176c3af05d90cae2cc8476843718e4195821aab0748c417f55818152008a091c2c7024555fe2e885df0d1104061638100a98f1724a63557d83a607445544ddb875e376aabdc1bb11f955e61be810c9aab074c6aa55778376074c0e68ae6aaeb181c20952f1875e4bc29d4c18b030a4ea2ab9caaf0dc62ad2ab8c1d1153555be0c081aeaadb16b40e98743039a28f2ab5c66b06c23592ab4c1530a861472ab3c05b00ba4c7aa29c1d103a6514aab2ca7f054629ba512c361144941d613e827920e9558e14190b0aac317542e486f4a5b707740f185e30ba24b6a769ced304ae402aa4ed24514c53966a4e8e58aabf0d0c51d555d868a2a6a9f3c39f0f0a1ef43b181a127ce0b823d5d3f50f5635b2aadcb81036a2c12aacd215058254bc3e355579ada47ac6ba54398dca50e2aaac319255a4ddaaa9d1eb0e690b5e36f82d6aa730b04a9755358c1a1bda690d5351a423282a9ac6e52a710b3e1ab835d059d4a16029928501055196a9a9464aaa3073c4e1554f839e271aa59c009296555360c281aeaa97002400380daaa6b006400980d8aa5708c4040864caa17073c6404e0d839e38343a195472a8a3834a8553b9873e161c9dc52ab86e65222706d3951c1a0eb4955550b988a542ca9a543daa5650f2aa4c1cf19e555161eb94889c1b073c70695450942339232bc14b0cad551e0e781b7177155167069543839e33c2706c3eb1c1a0d8c2e04e0daa063832aa0d377279e1c8aa9fd1b7050d5166a2c9402aa7b06dc5c94e0da72a3832a9dc35907d538362e083d11c1a54ec574c35d15d154ee0e48b2a9c1b0b44a9d953d2a7e197415986e51c1954fe0e48b04aa7b07245ba4e318b5638c2a9dc1c9272a2dca030c061244154e63718c9a9c1b433c70690c4a9fb0f64a7e5537872a0b92a9ac0e124b2432aa99c39b0e6954ae1d08280a4034804a9546d78c6e1b5aa98c3630fc554be11a839d0ec554b62c49204a42b0b0419e9214aa570e8439b53038b921824a3f52a98baa4c0a16bc10f05c9096e908876305ae096a901d2030ca24aa21b5c3b306d554462619510a9fb53f41a68b2aaa53165c675552787660e42948c6472521549600d801501b1548e00c801301b9548619e8318aa3f16542bb846b0a0934863748d208dab1b5437b46db8db6132c16754f7aa3e53dc640551f86920cfc656551d85820b8aa8dc21107a647faa8cc3d70bb2177c34e94c0aa2f006400580b0aa2b1a343a355138eb250b2a37c3cd28dd0a061608280aa2314f428051f3a3e6500aa87c1dd03be08c2a86c0e12195542e70e82ad19e1496692c8c6d2a131a3c63152598d224962a83c0310161478e1e891e2aa0b0b2c19854e9812a079442894e904d1540e1e8950187560fa2140c703050153fe3518d388ecf0fc43b354fd86920d2c5a454fb875a0f8a370c6e10dce171aa7cc11b0dd20b92145c6df051553de1a18c76a82b0f54a0a54f58da2523c38454f387a21fca3b3c0510ece34e2a77d4ef0f4153c614c835b29df0e1449d4657859624ea148c2910cad1da68468e0d211109661b782d304b1044608881190ed138363028e0ca9db0b2c1c854eb907e47621b6c63d0d9d0a2e0f282e2850f0a2c1b68286a9d308cc3b154e78c0609b2a72d3c723b1516e2c6811b28b5538e380851e8e430b0442888530f7a1f243b682e5063205c439054e18b1a))))) (q (q (q (ReplayFast.packedGroup 6 0xdec2b483830ac21c9c19a83e31d2e1d7410591f11d2a16e43878e930a72183437a420b9c3e37ec1c6838305323a3c13d820a866b39ac1c18389065e1c1c15bd1011ca614542178e7c841b08b410f8dfb040e39ac1148e3d07060e241968db5102a0c2c3d187cf1c3e38f4394837b07061c9c1f183db262e32c416886e52a6a3a4a103c22d1c3e087c6fd812b085608a4103820d04f609e474791591aed08366fd8e3d1b6a0c2c1c48383065a10ac1c6820d22b20a64105420d9bf638f46da830b07120e0c196838d052e082e70f8e3d06f60e0c1054207840e08b410f8dfb045238f428c8e95061a0e241c1832f1c3e0e341bd8e850532082e1f183db1865081e1168e1f043e37ec13d8e851d1d04ae114821f045a0cd4351812b1c7a37ec70f82071b6a0834735851304150836095822d066a087c9db8dfa841708b410f82290256387c42783f9066a1a8c71e8dfb040e36d4395838d0ae60e3c2b483830ac2077474282991d1e188413d820904160c3436b8e9484173a3c7298e7d1c3e15842b786090c1a3a3474984fd09b21abc3648c68840f1cac026820d06160d3c30982071a8a3a3a095c33524b61a8c114821f0e561f942f588210fce04ac15b861b0f36082c2b4856f1b66205c6df851d0e5615cc1c785690ac207741fc86370dae4404304860d1b5e36e42f88dbc902f15a42b794e28f374d4430d879b1b5a357c40b8dbf061a4c541048db104f611148ac8dba902f144441b8db08f37186c395820b809a0834976820b069e38fc7218275251d0ade10f812b066a496c6d382b72bb64ec46fa41fb835e037a095c21f04520cd43f285eb10421f9c09586130c3607ecaed412b843e08a419a87e502561e6c40b851924b61a8c1a7820b04ea1cac2118d66902f0cd4351834f24b608a440b8e3f1d0a20dc71c4817866a1a8c1a7925b252a3a9474288371ced1e6e095821f066a496c15b84231be90ade10f82291bda0cd43f285eb10421f9c15b95d683f7087c1fc80350e561ca42b0856f03ba44042f28df10c1a07ec7038d311b0e0604081851327450ade1fc872b0ae60e3c2b4856103ba18dc28886d7220237dc304860d1be237fc2f88e06825704ac28c812b0002087c11483350fca17ac41087e70e560adc028879b102e09ec6b3d28f1ce5205e028881706f60e0c1f183db261605f428a8e668f370e341c182990c62440472585150bda102473384cd0fb64be46ca8e7503021e6a15bc21f0452205c0958001066a1f942f588230f7220843f380350e560e341c181dd1bea012c6b3921f04ea0a6431891011be236dc22e83db04e60aec15b80f3048e4b1c699521fa43e37d40258d67102e01541bd838307c60f6c9a7931d000a26bc04180cb02c14c760258d6700fe524406f521f9bea012c6b3881706f615a41c183e307b6487c9a78b4100fe519498e8a3ca69f15a41c1808100f60014554931d81e63994699530b987e0204587412b843e08a409588172616575a90fc05502d605f40bc8df71b0e487c98e89af0106032ca4b531d8a76492a985c0510e2639da40bce3900a237b2095c21f0452205c0954a798dbe196439748178a2629e440b4e85870608a428983f9045a1cac394837b0ad215840ee86330d3a179430486cf07c636ae2dc92c494f3144c53c8dab1c8529e6289830d0e3a3a12095c3890706087c114832f00020cd43f286a30e560e34095829714f24c2c9a8827b269e35fa985c72b1ace09f49a78e0294f3082461a8d6700fe03c453c412b87f20e241c1821f04520cbc19a87e50bd620843f386a30e560e3439481dd263a08246f6930b053218cc09585e51be218249cf8dfea6174c2c61a531d843e08a419a87e50e5609d498e8e0904f63a949a7c6330d4d4c7611485131b554c2e2898df70ad2158404085b90b6205f459d4dab8e261c4471d47e58d461f946f54d8b9c1e1c4c71747e59c1e4c2c6d587131c5e1c7428a8e1a866b08a411687270fca0cd470f8e0f0e3238ac30687131c5e1c7470d92f31c26484c2f684cd081213e40168d8a884f1ac47134335903e1f94114821f045a17ac71e8dfb084e39ac0288335045a087c114881f0bd637ec3f284271cd6189c028934f263a082a9a7c22d1d2a087c6fd872b04ea09ec747928f8c621a9a880c72b0e5207741fb860f0bc917c62f89100884f08b410f82290e5615cc1c785690ac207741fc884f1ca6109c74a86d70a22179c304860d1cfa3a34749910189b2117c2024427845a087c11483f91c7a1cac394838307120774380832f084e1794306870f1d25351613a86a6884f37ec186838d070618cc14c8e8f04f6109c61a484f87f237ec71e872b071a15cc394838f0ad20e0c2b0838903ba183c22186d70bca3a541978633061a0a64747827b186917ae3958573071e15a42b081dd0bd60fe4427860f0dae5742427c72b109e37b471b861b269e4d6c71f86a9251d213e1fc872b0ae61ca41c785690ac2077442786d70bca18cc6a287131cbd35169a787131d49213e304860d109e186c38c8e06909f207438c8e9e8bd71cac2f595d92bb6351413a884f220237c4aeb935b0c6209ca880d1011c961af49ad5101a63a34e2427ce39109e38da6a2d5db1a8a38dc880935aabb7186430d8df49a8b1cac40e95db0c621a7c354935b1cae351473155db8e26397c4278e76abb3) (ReplayFast.packedGroup 6 0x3a2426c8a191b7e0fe41fe896093bf0fec1fe8eab1d5a15da4ddc1d110bd258628e81591eb1237e1fd83f728f5225e44b81b7113a01f44b0489d837206d445c489792023a140e5807d114521a643488970c96490a44bc34f26160d3c2c789df0b2627ac37183a70af221a42df87570e664a54002883f13b64ed48d18e9112bd21a643492430bae173c446c07f0c99187e2c9872707f60ff430f486990d2164c00783fb07ee007444686971caa11e2446c8690b261c9c1fd83fd111a169c2bb488d802e003c94e802890d30d3c43489e7111a01fc44b488d90d20d3c4f381c90102237a434c5dd0b9e0fec1fb8869111a164434b847925461a0c0558927036e2272446c869142a124c5024869a4f239dc2df924300fe21a2438c9bb0396232a434c5dd0b9e1644340858f0bc20074a83875b0dea0204117822d26ce094c17f92711a7a21243b892ed1106223443493bb10e14bb60e492dd919612544624e779cee490a30fc1950c3d490e976924307f20fdc22892dd0b260d3c985d2a300094bb6921834f0b7e1d446f489af13d64a5400292a3276a163c4ed895f13be3a448f58468a52b0d3c43e81cf135d252e93889ff0cc2252a938c65b0cba24e2921c34f0bba173c1fc85e107ee11442df87550eae27ac4f380052546163c2c889df0dea275c34086e30cb6430435e9174a43f169c28e512787a241e2880c7270eb540ae852900904ae3b427f6c3cf24e1193ead79222869f0d3c7f684390c9d3fb61a7843907f20fdc8158fed069e10ac1179093224e44042d880f9222a21ec44986b5249a225a893c07b07f240ac1fb822f21a63fb41a7842b0bae173c2d8817d11b222e4926864ca2030fdc1fc90930b9e03e443d824b07d540ae219834e9fdb0d3c21983f71fda0fe41a7864f212608bc1ed90d29fdb10e41a74e85839e06e4432464f87f20fdc219843f22210d3e1fc83f720564404113921f2486417c74291270d52440436186c51fda447c242864f069d4a3e1d683a929b53a1681583f71d0a4402921c42d205545261288d788c3f16a42bb434f8c3e0d3a232c7950396119271ad5a51c6940ae1fc83f7221e40ac8348227248540ae1fc83f7221e40ac870822f248540ae94a83f9251e428419c83f92056080c11880f907f20fdc88785fb005e452435486c30d8a45148a1827b04a229b4ae6529587f20fdc887842b0bae173c21d864d22814a3e1fc83f7221e08b4921c43b2281487e2169094a313093c77c5101886a10b488e4fed885a44827f3c4dd05be2622751c3d723551a5e2c89492869f014413d8697069d3a162158e778bae173c3264e67875e07cc8c491d49c9f0d549214e41a3463a42505ce91141538fe2da85b323a538ee37189f49c6f127c24888830a6601f44624e21918a12444654a0f9c4227c42548a0e9c43124424e89fe9bdb0fdc1fc84510c9614cc96f885e9b7f14cc4684dbd9c4203726ddcbd10d0b06e466f432186424d62331c5c90ba61a122e2cd470b8a198a6dcc30d04f608226dbd3010be136ce2f786429b6316a42dd4daf8c0a1ce496a477988c21de22fcc5f905b60f6ca5d81ec8a0313fca2385009b5b17d4ae64dab9b5636b421f8fe9034a3d3a6d6cfe7034a3d326d5c433086a3fb26d3c58f0b71349e1f583e3075a1d62074c0e91a4d102601784089b2b164cad94d919d4a1c4c71f4d7f890e12146bf4d678ad215846d542b7856e3a5a6afc4891ae535668ac867c9a8b1cac1c683830d3a038431a82969a8318d43534d319aae1c2c6ac4cfd88c227c263aca0f0d6a388a31cc04b090e4dca192c7290c720c92427ce970e163ab2421c6950d2233f241bc5c12b0a350452348298e8655b452381cb156103c624380f115011d9e735842d1ca5076e0ed8766902f3a943858ea2902b1acc0248a668fcb14ec27e44278d7a109a3e7c70b1c0d1e9639586a68f471ca4a09479b8c6639aa36bcc75194a0cfc63d41478b4a051a315d30f106d13e631380510e524c94384420d8d1e314a105c37b07061c9c1f1875a840f1ca4315412b843e08a4095842b040e082c106934d09f117ae21f843b1c9d13e627c85690ade147227cc51109f24bcc21a85eb1c7113e6aed838907060cb436b84311b5e37c471b87290e4e1c643848e5d0b921bd441484f91b211b5eaed838907060cb439487271c7237d46d888291b2a1c643848e750b92148e27c86f4841b081c09582290a4608343cd87a30dae1c4c71c46d788621b5a3d1ce770862397a3cdd2f30f36390c38c8ea88f371c4c72045eb8e3239d2291c20b0ad215bc28f80590416081c095842b045200d41bd856907060f8c0d7843b0dae183c29185eb0106151c31045eb80f655dc97585ea8daf397c3898e368c43514caa38a5f03722ac22f8d5770bd7210c19ac1b503962ee215bce470e263ac2105c2b70a2608a415b8519040e082c15b82290a32575410342b7840e04ac114821f066a10d415b4335885600d41c7877d0f4e145427b8334871f10d421d8e4a866b10ac01a838d06f60e24307841725e60bf41009407086a0dec1c482fd07060cbc71c8e171bea39dc6ca8e75061a0b7435e8c78841b083415bc43f1ccd083621b820baba638ea103c12b0452087c1168e3d1bf6387c1038e6b00a2189c106820b061a3a5415b86311d1e0d3c3d287f7090a1092105ce3d0e52)) (q (ReplayFast.packedGroup 6 0x1964449868d13a234f42d781d1039a20fc8d18a0513f2217c3a683eb078a0d6443a4a05940a28862ee85d70d4e286606983d720f127460e981cd13a24e544724a05a6d21b0432c8893140a06ec4934a058b5a34f40dd95a11c6a20fc1f58359234651ac47d494f80fa00124a5c94b1462253c32f8a04941721ec0e488b893f307440e9887a93cf04ac13549c7800a01f4ad249c19fda088c9b74865837621924d2d2dd10bd263e1cd8d7493130fec1fb8477141d24860dd892090cb07444324971885615341a748a787ee0ff42ca850485a7229c16989c692371c0c02348a79312229c46fc3f90b56054ca489594914f0f64074473f876619d439f48938b32237a2a1cdc704a50b4e2f085cf0bae177448d8a2305a60ce445389711382263c1cf854313ce224c1ab89a505820b949bc87ba93cf0084007929692370b4c4e0898f06ae269416083631235251e2e785e10dee1bec4a1c5970ea619d4a42491b92361dfc16983391382263c2a18753287228aa48dc2d30672229c4b889c1131e0e7c2a18021001e251c11a836306ae04b44d282c10782224c86148d9849e0682449c3f707fa1b7c37286e91456250c50c42d393ce28ac3f185e10b9e175c2ee8a2305a6279c51583ad114e25c44e0898f0a860084007869f0d22282c1568893120227e42c5891b11b204b41a58f929237229c4b883c91382263c2a191e30476246c4d291b305820cfc9f3885094171a444c785430042003c7c3908b025a0cfcad789a485a7279c5158727114e25c44e0898f073e150c2ee85d70b9e008400783fb0bc20ff44a382011416288c153869f07921a447c3908b1c4a404409a82d30b2e4ac42ce85769417279c3f18a2a93eb47ac8d949e79382263c2c688a712e2481441f91a31415229e45389c1131e150c2e78021001e17844f38a2b0dee1b947e293950259279e45393ee93c319d434d48a7938227844e089a5079e175c2f087090e06229c1b188d9039238d444980d3224d229e1f183ad114d27861e785cf001e0d5c10883e326de0ddc100829904621b0c69349c193c201ec4e049e18752224c0e481b711b2246c1af921c8a87150c46c8113131e270646c8e3503961aac4e34989839623624b0c3512759228e1d488a28a8701ec2a149438b2e14122a1c8930a86553a2a4c7611c19150e2a185492602150c515898f0dca173c2f086f70a920d6403d800f04760eac74e820103363b3416c8ede8a9301ec44985d70bc226942a483630e121c0c4534543aa62150a453ca2b0b9e17844c786f70dca0cfc8844543914e150c449853d1432046c4c78549836e46741e8891a8a8715244fc85e10b9e175c2ee8a23114e250c50c811b131e4fa44b8869f0d22150c2f085cf0bae177451183f713c2193420086412255250e29e88a68a93152451588a7021e24044a383a31286263c08d853d1431250e4808947075a17842e785d70bba288c1af93e9173625c41e482a7046a250c32c873905fe0bf40f282bf1719250e1fd83f7065524061fd83f70cfe02ac9064549821e1cb42a489011432046c4c7835f07521cb42f08e5906fa0f8a480c5cf0bc20fdc1fe85950a0a56c437b45498bc2173c2eb85dd1446229c4fc89011432152425289e092031cb42f0810f099a046c4c7835f075246741be8e5891a30e6c8eb48c58b5655a2453c34f01022782335c66b1ac90e1e0998387031d228e162835105f90e1e2c785970b2a15842b183fb09de17742e7800f003a17dc1c3819b0efe02dc3448eff11460734453866111c9228e5158661128d0e1e2fb800f003a1dfc4a180b7039a0e1c76045f793f20734462418f82660fe4010800f07ee04bc0c78fab1f4617dc3bf8591085a234429f8004913b227448081cb11452346468877f07f23eac2ee85d72a064ed443884850d4e3f0a468c3f71f46003c00e80b11d82118407a88828eff38d43bf88d90396540c4e3477f83a60734a8188b88bef063c010800f025e00742fb877f12c2229c37188e50b3223444624961839a250c2cc86e31455250e4a3800f003a27e4468c0b7013a3b023bfc3f71f4617742e785930b221a247df845f0dc628122fbc3f71f4617742e788d1039a28642c985910d1227d422f8fbe831f17742e7800f003a17dc0cd818f09ba23444a181cd1432164c2c88689144227d405b91c0831f066c00783f7003a3bb405b85910b32063c0e6877f11a117de2fb8115131222e40e9896111b12626a818e3512c3164c3bfc6e311c917de46881cb036a2704a818914870f0274453418f9432045446c41338266474c1c3818f032a16f471a438787ee39840ca83fd10d213f474384d9122a06ec50c418f8266474c0c7818d07ee39841bc8387032a0ff417e8da10a0a0d7c26e89c1037224520c7c13323a60de43a083f71cc20ff40c68da10a0a137451086e5131104ce1c4837b02562584099818f031a04ac6f383f71cc60ff46d185051fcd063e180818f05f504ce09984cd0042003c1fb8e6309ba04bc6d1413392c204ac1bd83890042003c2fb8133131204bc18045f787ee398c0958de7005e17dc1bd838907fa14144f382d105f639dc215877f081139de73b85391b7d39de1fc8e7907ee398c2188e55845e3a5a6dfc8bf039a27824f3c021001e04b2099c12b1bce008400782d105be04cc6d1496187ee398c1fe886909fa) (q (ReplayFast.packedGroup 6 0x3c2f0834f275e156c2c786f5025e063c17f857b22150d3e00b84ae816702cc01d8869089e03a436680e910d20e1c71f83830bba41dc4ef834e8bbb1d4443485b30b6a113c07485dd0b9e0fec1fb80fb0d9227e43e18688816700ec05980170eb6005c30f88968af715ec00b834d069625f22bdc01711720d2445744af8c3e2272059c869002e02cc44e43f98ac215a42de4387802e065444e434f802e364a059c0e9002e173c1fc85e10a8a16a430f86f510e20e1c8c8848522c100ee169801d9446005e00e864f016600ec07492b7114e034c00b8e34803b0d3c01d82d3003a248432784af138d0d3e1a788f501650d3e32780b300760b4c1fb868110a2469c2bd8901023a50d41a74865874e0682327c03b05a621944554351879a0d422ebc59f1ad9005e05983ab282202cc2eb80170c9d229e1e791fe910717dc798486580760b4c43291e501651dfe8c7907d04f643322fbd051050643221fec3ab282100761fe80b30756504405983ab07fa478c01d82d301660ff41d5823b0bee005c00e80e31b8e175c2f0870901d223bc0dd88fb0d2a1c0c7af45f7802e175c91185e10e1203a447781bb11f624443818695219209e483d43fd91060ff401d82d30d5656922bdc2d3039a38821fec03b05a61dfc010800f025a02cc4a3857b2b4a0d3c1e883fd12e201fc6df43fd85a65694010800f025a0fdc1fe88a70a0a17dc2ad8a2b0d0221448d39205092226122bdc3f707fa15e4282857a8eff02cc01d87530efd22ae0e689ba86a30d44064488987924ac2432c3d110c921f60c881850a4102ce059808110fa220e01d82d3137600ec0e682d290fb01fc0594681839a232c74888aa869f073447240db8fce07aa059c87d0d020d3c01d80db07f60fdc059941d00f61532059c681069e00ec16980db092e02cc01d82d307f60fdc23c855b0376073448888cb030e570a059c65900760b4c3408497008a036c059847523a600ec16981bb0b56244243ec68100760b4c43e8497111121f601d84b105a51a0601d8dbf091726d400240db80760b4c4eb803b05a6283c06d844f01d217742e786cd0d921d4c34440db87ee0fe4228803b05a6192c50740b380760b4c2ee85cf07f2005c00e872701661a0434489d710fa39bc7408da10916036c4da8dec90fb00ec16986810166275c3938883127a12446d0894b1272094470d468180760b4c34080b3069e0dec2b483830ac21c9c1fd83f708ee19644b3893513d6276c1d2857f0e6a20fc8d18e9112be21f4515800490fb00ec169868101660d3c1c1837b0ac20fdc1fd847712ce276c24f887c92cf37a436283e88d03158439385dd0b9e1a0ca498680891703a41c68383053a3a6c6bd8e23091609f44b346978ad20e0c33e40b38bba173c05980e9071a0dec1c1803b05a6175c2f0801d0d2e125c4f889891b7a0a6411183e293130fdc1fd8561131211e24f8c0e913bd262601d8989129e38d24c4c569070603ec8d5469786f615a41c1803b05a60f8c0dd81cd12223a2c46540b381d20fe4393803b05a617742e7800f07ee007434486970166220c7378e9b1cae353c2428cfc91071c9c49e8491093e220a34bc03b0d2e0b4a4a5c12b0ad2158407483f907f60ff46ef848526f924f650a89f10cc224f234bc07f13ad1a062ee87270b9e1a242b08988807703a42ee85cf07f221a46af87570eaa16d42d9803b0d061a5c4a5802523a639bc74d848518e900ee34083ab10d2357c2d985b50eae00ec32c804523a6082c4348017001e288429f8868807727e434b803b13ce474a340c3ab10d2357c2d985b50eaa1d5c2ee85cf13f202ac34089e71c7e06541c08a0507c5279e1c689e6940b0fe44348d5f0b66008400b819106ae28126afc8690bae0fe401080170bc20ff49d7855b1abe0eaca8183e907d60f34384819102d214926afd3af0b26163c2e785e10dea03a41fc85910bba003c1fb801d0d1202dc365894b22b63bfc8c39137231612142308e3b142928860c8808293bf35fc07483f91abe39ca291c8690b9e1784291490ba3d64912099c13313bd03a607482d312164da434b86c1134b16449d7490ba6d203a4169890b0eae17742eb8a21134a242c2ee85cf0d124da407482d30eae0fac69ac22f0d9d2886a1686a6940b05a4aca49a5a6d203a4169890b0eae17742eb83ad1409242e07482d312162694505854110d1269607482d310d228842a0889c9217269451080e905a621a444e854b121527e600b802923a60dec1c6812b04d1242e0028d35091e06e448549a581d20b4c0e788690396150442f40e99c6e27e471b8865136a38dc07481cd134938de074807b0bba175c007801d03a638dcad286a701a603f44e080b69c6f01ec0e688b89c4b034ca0a4dc7837624424ebc9d713e2128c4ed49d78922125c4eb4da180fa38dc29988ca9acb3ad42308f64971b148c17c4a3187524e924b0c3a912c1288e0e681d3117128169e486a6924f100489e48f58756478a449c2510bf116be2f6802f241103a69b483fb07ee224c2d78477283a11ec502855b0bba175c0e981cd01d2569451188b881d3156c0dd80950b5a17742eb86a711ea03a448ac0d31d4523d61e793e91456249c48a88f523e64ee2515c0d32355288e1e891ab01a61a9a502c1d1039a21944fc89b510bd27461d28875aaa646ca2d7d3690d82) (ReplayFast.packedGroup 6 0x1c9c35e8325087609c436089e307ca16c623c937a87cb0f946a28409801e00c41c4856f01f602249d4808287cb014c6a24271887609c41f285eb1d0615a41c185610b7203e433e85b101f62af2138c4090c2a10ec35e812b04e234bc2f08de30bd61c5c6ea45eb806215a41c1867d2656571a2f0c12b0e521c9c30286f50dee133417a93751b09102630a843b0d7a1cac2b483830e4e1de42d78db308ba20843c98d79048e1a2430285e10bda00bc3c981f10fce10243748d5687cb04ac6ef87791aa50c9635e812b1b9e0c94123824f1a7e088c6f8812b1b9e17bc01883e52b9635bc07d92d687cb00c46f8812b0e4e0e3c2f580590a22039c72f80e501f635bc0a183d9258a1c2c72e922d0a725582192c38d06f604ac19282691b9e17bc35e8569070600c41f28e5b044637c41338e4b00b217cc04180e7030a17acae345f381ca03ec40a8d6e87cb1b04070822307c913e6041954d25910f966f8812b1b9e17bc1c6838304ea0a5c8ac8e4b071e573a192c6bd0e560e341c18325071e03e41f286330d82456434f84af84460a5a1f2d2251cb604ac6e7838d070637c414c827b102a29941698d6f01f634fa192c38d0706304c36082231cb637c414c827b17d50c26117820702560e342b9837b0ac209ac23b83091b9e394c72b86bd0bea09441928c0f08c634fc11183e4864b0c942e48e5308520e3a192ce530256373c72b82510bea1af43948727095e17ac1928e5d0dea1bdc07c82d103da1e543dc82bd07b214e496244af801e394c0958dcf1cae09442fa86bd0ac215cc23b838d06f609ac3958729181e304c23186c91a7e1fbc1f2d2c71be2572c6b74325871e17ac288870b1cbd0c262b0857308ee08bc0958309064a1844257800f09f21ae4095872b0e52117c21d8cf907ca274c3648de30bca18c43858de489f3003c095838d06f609ac39587291bb2094422f86bb181e306c49b842d0d921e6c2f244af801e15842b9847702560e341bd826b0e561ca430985e5095e3764128845f126d12be21d845f13a50c9611783090ac215cc23b812b071a0dec13584f9095e185c30d843b08be303c1288de5064a371227cc6df02560e341bd826b045e0ce42b483831bb2094422f86bb181e306c21684390d921c94735868d22b220c48d591a323662df2257c43b0d7217cc1f2845f02561c9c3219209104200b43f38d85080a0bd4266868a87cb1ae42f9802f04a25292184c12b0e4e377474686bd005e17ec21d83e5095e4d6c41087e70f2610240f884cd061112be30b861b008e0c946ff43e5801e3a34095872b0e52184474f83e50c26186c2f281df1bfd0f960958ddd0bf600bc9ad88210fce1e4c20486e903e10cbe12a8d2e841b210c1068c4c856f04ac6ef82511d35081e10383e51d2d081e27c8e89056e081c1928e0b065e39e42578ea709f23a2421b812b1bce17bc32744af865e39e427c8e890e5215a42b784af1c1620bc27c82b71d1112be15b8437095d13e61978e79086a13e22eec27b17e513e610385dd064a382c0958de70bde0cbc73c84f90c623a9c327c82d1c65187e3818bfc8bbb3ac41978e790c3238cc2ee86810c3e398a2eec32f1cf218f4218864f1cc50cbe1038e550bba0cbc744934d1d621a0631e864fa5e6213a2eec5dd1cc64d3475883e51d2e185c719861f8256379c2b483830d7a1de46ae85e1a77e19f22eece6307ca10ec74b45cf84f603cc16943e5845e081a197d34d0ad215bc293851f269a3ac438880ff1d2d0ade3888eb0840f0f9415b8207044e0e0c1c4832f0a2a0cb22e1c12b0e520dec39383890b85081e15b83e502560dec39487270712081c2e1c5ff171a536a103c2071d62391c3878eac856f391c1f282b70256379c39382d105b60b6475692cd1b450ade74b83e5056e144473c86190256379c2f78e330e4e170c9798e63005e10c40f887990f261fac4108409080e190c40e84cd08ba1aa42108ea08b873a5c72387191d590f961f28e0b0af7489439485690ade20bc28d43e59d12391c1f28dc10af639e421988188af70e0c1c48203065a1e8c2b4856f0a3d0f967448e4707ca14642e143e59c8e38cc744820306f60e0c1f2838d1cf2173c2bd8ea7053209ec21983db187d173e7448e470b871c54758457b8c6210cc27c4523806601540c08082895f18c427c43fb898614e427e43f7801e09bc135808924550e1e1d3809d10710d3e1c2837705f10b4e1278ab6831f003c0519580826700cc09640e9801e182409d40c98192118c22f8ee281933be4230911e80d735540358bce816706ec0e68ade80770d542e1401787aa05441aa80c8801f005c16988690a82003a00bc017001e237cad0400f8076003c00b81cf141500ee007801710f6072c42f402181a60f5c90d401d87ae4e22007c017016603a400e82d3002e12bc00785cf003a0b4c09985e100421bd42d3803a8267005c3ad403b826616440c784990075008600e82d30166003c00b875b004216a444e403b891e27fa010c869070e163c2e785e10266474c37b852307120dec0958e7705f1003e01d80b3001e008400b80e9935e072c45f402190d216d4074801707f60fdc44e8195276a38fc1c1837b071a04ac83b80fb04d211e40c7894b091e008449c8e27049e354a0c7c01710e10086247869512c5003e07486cd045e08b443485cf0042)))) (q (q (ReplayFast.packedGroup 6 0x39c0c0818d00f6571c73e80f301b6094474693290872394a06dce1f07b603cc09980db04ce394a099ca6b01da4b5c6bb40f39c3e04ac6ec838d06f6352c134824f01e629aa073c03300ae020c0738e531c3e38f41ed838306f60f8c0958dd9071a15cc2b0813301f6352c1348479049e118460241339ca638f42b48383071235dc33e91ab013e10e473e85110a263a541988db5061e2e9a073ce1f1c7a0f6c1c1837b07c604ac6ec838901b61d9417d8bf503da094407340f18256376471e823100ae0b4416c8d9901e2394c0f5837b07060f8c099818d1cfa099e21792251cd504ce70f83db0256376416c8d9900660b442b48383010607b407d8d77235604cc0818db502e6069457341ed9c3e0f6c0958dd9071a0dec6a58269049e4b9c57d81731b6907ae01985690706571c0c092e681e304ac6ec82db05b23a4c3b28d9881cf4ca47464087836a2922024c0b32ab5000e0f580f1045e000c11180e703da04ac6f58dc91c4e35ac21385ef0506012404341ed870615a4ae38053025607b407d8deb1b92389c69b85ef09e6099c7098e17006e00140078053019648b40ae932c83db06140418deb1c4e00dc0188e1309e634da0f5c22f0006387a078c22f0006387c001822f01e1039e70f80e701e300bc21f843b1c36384c28892f324e5039e6f580e71c2e18ac394830523e21c0c71740e78ad20e0c6ac409f871e1d9a017ce1f086a385a001c22f040e1cac393802f01b600dc07386072652517c81c868308ba1aa436080f1044615cc2b485610ade000c6a581d7087e221428892f31a61000e09585730ad215842b781eb0006376421f84351baa0c949be4003804e093c0f68dfb01ee09ec53382b90006027c3db41ed8b9e0cbc27b819b1b0d07ae747843f086a3a0c739851125e6205a0ebcd4b086a350a078c569070603c4117802f01ce4ca4103872b01b61c9c30386830d8200dc11181ed03ae0e341c182990d5240e422e80830ad20e0c33e8005019607aa0f6c12b1d1e377c6a993d11c0507ae0078005070615a4ae3808301ca04ac0f58dc504f62574a4b41eb83d637ec6a5827b244d07ae2f786150f9a190c699882304f6201458881cd097d075e1c18569030a571a073c02f01ce075c0f680370ad20e0caa680832356003c01b80db0ad20e0c07d80cb03d606bc499949683db039c00241d781ce15a41c180f180aa571a073c22f005e09c406d838d0ad20e0c073805700b20154029840903660a5c034814304f2075c12880f11cdd075e5f78a65017e2de20a1c2731aed039e103822f005e09c401b80db02560e341c181d704460f940738409056e050c7468e6b04a217d40f682971aa235da0a1c207045e00bc06d827103ae088c1f280370256039c20482b701ca06441c68569070617bc0f6829723563514354827304f2050c1848251086a39ba184cb79037e2bda139c4351ae507b607292f3006e1cac2b9856101f611f40f58417082a172427b81ed0f2a1ee43d2827504e60ae20f6d16f03da355c16f8d2a856f0e341c187270d920a643ad83d909720adc21380fb061112e67468e6b1d1e094435d879c881337ec21a8df487cb075c39485690ac21c9c2b785b91ace0d5c3ac86c923e2146a197c43f1bed075e13880db071a0e0c111832f1d1a37ec12886bb03ae45643648e8f053217720ebce8d0d7609446fd838d070635dc14b827903ae2fca197c223065e10fc6fb851125e61f3c704432f84e2088c01b80db071a0e0c197829726be0ade364842707ca2fcc63282b704a212246bd43e58ae615a42b0856f04f252d2197c38d070645643648299065e109c184432f8ad20e0c07d84f8861315cc2b0847d03d6306c5f9827b1d36118c6a9427181b604ac2b985690ac215bc6ec830926fa09c421f8dd5064b14449798de50e16378a138c56f0ae604ac2b485611bb20c249be8ddd0bd240c41c6838304463714ae58d6322b209c436482b7053209ec6294309825610d46ee85e90f3e207c92d86391ac6014c13881eb01f6022411193b31b8909c6029812b1bba15cc2b08933081211f46978463181d07ae09581eb065e37720f5c251049e353a06dc12b071a0dec134932913cd00be11782711ca6036c1c6837b025609a41238dd90bf600bc1118dfb03de1e443cc86a30fd60c2473581eb0322062c73e8d9908723582184d25b085a4dc43c78d7683d700c42b4838300b2020c07d8d770cfa351c21c86251cfa144474a40db845e09c4729812b1bb20c2410385730ad20e0c2b0872701b610b421c8e6b1cfa06440f581f1064a144c0d7928501f6352c23c824f08c252f2192ce8f0ad20e0c6bb91ab091209f47368b1483e31b0490141eb871a0e0c0f5829d29321b041f2832483d70e341c19159053218ec18140db845e09c4729812b1bb217ec0178309040e1cac39485610e4e15bc06d8e7d09721a2422e81eb0fda1dac0f882d10dee3a4c27e84d905a21ca439386fd1a061b9474944b9845e39f40958dd90bf600bc2b087270ade1814a4d8e9325f21fb43b58d0503e1036e395872701b61aa435a868323ee3a3a06dc3830ad2571c33e800501f204ac6ec87791a961c9c2d88e8f258e12e422e80db100516c63609203122a2afa25cd2c708ba12e42898e6a864b04ac1c6857306f6158439385b084e30c24117820702560e342b9837b0ac2) (ReplayFast.packedGroup 6 0x3b341288ed685bf433c128904483d7007c006812d03ba38a46ce8de104a217920f4c5dd0dca173a0cec0d3052d039e02291e10eca0ea41c980e7045e06720f3c1cd1159067602291e107521d941c980e707c21dac19c800d003e01ec03f835725320674456897f036a0734478898b09c607aa0cec5d10bc61bdc02291e10726177c0ee81e9033a0b7c2f481e702261a247ba42df83ba41120f4c94d0bca24bc2c682c10dca48020cec5df0ba2003400d819d0bd20b7c7c6824f03ce1a2405b8ebc83cf06d40e686fd09c61b94491419d83ce07a42e885e30dee01148f083930bbe077c0ce8f892182413c85c86832afe186c354845d05aa4274994819b1dad0b5621d9208833b17442f186f703be0784124824f1e0603ec14b8fc505aa044c47088b1115206741e087d926211dae2e8800d003e178c0ee801b015e21bc43383632532217437b86d702263afc7bb824f1f11039e006801b07d61dac05788991a7a21243b8858d10ce21bc2ef85d10bc60774a8780e729b61e3c36b87788f1f4074844824f1db91dae1f585df0ba2003400f85e303ba1daca87807b01ce536c09690ff203a42247c885e505be093c4568edd036a073407d88f119ee262a3b5c76b2a1d1de6860903f05b223623b5c3eb0bbe17442f180e729b601ec2ec85d1001a007c0ee812d0ef21d9c3b588ad089e0734326924d13151de60ee8179115a0b6416e903e8ed707747d7876702fa22b23b3cf911f760b6c7ba4765801a006c07280af01f21d9407a8ed48ecb003400d80e5015e177c2e8868301ea03942ef85d90ba2077c0f085e300363acc3b282991b791d963608eda8e8f003400a801b015e00a238cc1e103c60eacac8958d07211c4e4c886e514591bf64c586e5144d1b5e44c86e510dd1a6633f83b32b211a5e1e883ad23c11a06abd94ca8cdb046c4564667839a072c4e141d9875600340f081dd00360764ac846539d22193e8cc925c8c77072c4e64639839621da315c5a9002a006c9c081af07ae0372312c1c9039e22d230fc0e50be6073c47e461d855e0ad44a44617929228346b489728c2306dc48e45fb85820ceca2d45f9801a006c057836b29b117ce0dc81b710ed0d061a0833d067622d21a0c8ad068225ea2f7c9930cba26422f5c92d0dca25322f4c8ad0dca23822f2c92d022622922f0c8db0cba23822eec9930dd22872196c3730659173e37189868b870b04a9045b1842248e22bdc703154512d62bd84b5093a290a2bdca49093e2da227ec5ad09fa3fdc5b044fd893a12a45ad44fb896a127c5ec433181da0cc43148450871b04ac1c689e704d21b0410544f987a2520a0a7c011000e053a279c1292351138e2d4832e89b30f5c06981aa89730f5c00744b7854649720a7c5a9029e033c0d644838bfe484a23cc6e909c511be265815d0a3d109e24184850fa621443a340e9847a486c14b91df01d209a2007c5a920ee003c0d7430f861e0c2c82844099fb20c347e443e5886a12dc93b9372871f1bcca5794c88713014c07d933c826718c43ff865102650cc6328863301d90cbe2c885bc864b18746dc43098ca6023422d400f801e4632139c00f1c61099e0078dda8427003c7084161801e05820a7c00f029d035e00780d68417003c237413b801e04ea103c00f0d3107ee0079496824f003c09341ed801e19b20ebc00f0ccd050e0079462826f003c94d4133801e04da076c00f0bc9008e007802281b710d499f863880af015c7ab84872289015e24284891e99000e0018132805f47245a081c91551000e01782670ad20e0c184802f01da000c06d82670ad20e0cae381430a2a48946c5869704e604ac2b985690ac215bc6c886b300ae20840eb937d06f60e0c1f184851e3d075e3c9809f0f9a34ec9278d2b006607b49898d3e813f00c49954057825636cc6e587131bc900be07682070006036c133863d244a027c979802f04161aa4095837b07060f8c962805703f6039407d81d7086a38e46e98e75049e17e20fdc0370ad20e0c3d381fa80af00dc02b81430d92517c994854701fa020a0a1c72b1a8103b6103800304ce036c095837b0ad20e0c1c4805701da0f8c9628143267a0be41098309830e571a109c05702560e34394837b0106084c10880310e121b5c1348dcb1c86383c69d824f0c3d050e9da800481db003c31e9225013e082c0ef872b0e5203b414986c90c0e084c2f240eda44a0e0c31e809f25e600bc10586a9071a0a740a186c101da10d40958e391ba639d44498e6e856f00dc20a42738c2e185475242719c8220fa133c57b026507b60818181006613ea099c0030256036c31e823081e74d3428e40db81b6000c103812b06f60e0c1c483e301e60bec2e18d6681e7003c103800301b603cc1c1837b07c61cac2b987290ac21c9c09991010eba1b14133847703d9099e30080370a7210620f6d29112fe07ae4c0848f130503ce1c1837b07c61ca439382d129b604cc880800f05a203cc0c680330e561ca432286470bca007c096413387060dec1f18d6681e704ac0798dcb1bc60b746c240f3a4de0b6c16f8d8c81e317f4073c6c50d05036e00180f101b6003c6cc812b07120dec17c950f1c3e38f42b4838307c60f6c0bc8b21033601ec03b8d4b151603b40db8d77173202240a781ae81b703c409582311bb238f470f837b0ad20e0c01983e307b6)) (q (ReplayFast.packedGroup 6 0x173c1e7801500360f4406c83b707b2077c2f0886f10ce1c0c19f82c12a5e21443e393770e9e0c6418b868d0282562c44145e18bc6039c1e685d90e1207042e783cf002a006c1e880d904b602f42f085e5055a0a94a9889488bcb1c0c79845e18ba2178c4a686f70e060a9486645cf81ce0f3c4ba85af8bb217440ef81dd06c61f8ca9541c184b6039c1e781c1125201ec23bc3cd079e254c4a882c1076e22a409e833d08ee1f1ca004477879a0f3c4a9833d05820e743de837b82260b920e0c47701ce0f341db81c10b9e0dec2f185d10b5d173e2e885e3132616be6ca875527161bea0e0c1c10376262a0e0c0e7079a0edc03d81c086f72534a9c89a883830deca9c81c088ef169407383cd076e214423b89790e061d3c34a898288ef039c1e683b708ee16bc2e785dd836a22c22e7c7c710a21694381874f242a1a5446345af81ce0f342d788510b4a039c1db93c08b5f17442f189a91b2a1d54a0786fa88ef16940dd89450bba26820e0c945038222921bdc9a1038222c2144c7872775096e36f80e7079a0f441db83730bb217440ef81dd0b5e365412d892d11ce24bc4a286e90e0651ac49f88530b2e1f243a092150ea60f7ca9588a484b71b7c2d78d9501ce0f3c1e683d106e6096c3a28597051211da12dc5af0bc6039c1e685d90e12196436f8d95079e0f341e8837308ee096c3a085970513167c14481bb11e10a261ce86e912d20dec4ce425b87a20f341e786df1b2a11dc1db85df0bb21d4c1ef92a50b3e0a244d3897912a60a9c6b6839d046a096c42842898b3e0774381946b10aa1ecc2e781df12a2264411a82a70bee0a222e7c703073a0cfc5e3908f0492408223bc917134225b423b898a8b5f039c1e783cd07a217ac2d785cf0cb20f341e885e10bd21694adb93c28b9f178c1e685d90e120f3c1e885e50e261a2432e85ce8d13264c49189a912ea16941ce85ef858222222f2c3d1079a0f3c2d785e10bca06ec37e45e98dca25e22f2c5df0bb21d5c35386ca8bc31b9447845dd873a0dea2e7c0470dca1c0c4bc45af9326248c4d4897508ef0e741f0c5a506f708d45e340e78ba2178c07387270ac20dec2b9919f0dee0f8423b83e307d21d6400186a90b9e16bc0f485e10bba37445008491142117768cf80e70e4e17442f186f707c20dec1f484770eb21aa42d781e9000615cc2b0856f0bb91786073919f0ba2178c39386f707c20dec1f484770eb21aa42d783e30b9e15fc0f480030ae615842b7859f0bc21776abf85dd248d178637283a50e4e07a400185730ac217843308dd1130117863728735107e468c9e1835712f11776abf84730fc916be001842b0e4e177c0ef81dd1bc6381c715824f04a2355c74f957f01e211742398e931cba186c2d745cf8ba2178c39386f70bb21bf41ab870913421c0c754447781ce0dec1f483e1233e17442f180e70e4e1bdc2b985610bbe1d5c00186830bc2173c2ee8a2d08ee102c35d81e91c5517862e885e30e4e1bdc2b485611d3e1be40f445dd8ba2178c39386f703ba19743898de304a238aa1f0d19f0ba2178c07387270dee177c2f58e2b1d5a0f843ab868312921aec74f43e1a33e17442f180e70e4e1bdc2f5894d1d5a000c49689450eb215fc2cf864b240a543c41f835723464f0c49741e786ba543a073c0e7075a079c1ae83e283d7176403f91c283cf039c006801b002a07840f183ad072200a405b83ed0ac6011432c87450aea17642e885e30df6079c8e1840b0655079e073800d003600540f081e3075a0e4401480b7008a19645ce8747032a079ca5188e683cf01141d683e30ac619643a285d10bc61bec00a80290aea15ac2ec80fb0d120cac20592f30cfa48b41b181dd008a065400a801f06ae05a436b8dab113d039e2e885e301ce079c2ee81eb07520f843b586f70d12179411786590d9e17847e281130bdd179632c85e903d2179432e8d350e2517962f2858f036a248c3bcc5a90b791dae1b181e68ecb074470641eb8bba079c07386590ba200340f080150bc6078c00d83910ae2158c2ba80290e8e02dc23b835d0d121bdc0f5819100fa4d2420c41eb83ba17442f186f70d1200540ca801f03d60d5c0b485e90daf1b5c1288d8302da369236bcd8902da36a22eec1e703c2078c2ee835f07524e741c845dd83ce039c2e881df001a078400a85e303c617741c880290e8e1bdc07d8297125617ac7148e0504f236022eec65907c234d42ee4689801a007c0c5812c8bbb0f844a485d10bc61bdc2f590cf0d7208bc8c041e781ce19642ec85d1001a006c1f181e7129a543c34489490cb6177449b4689875224b44a6950f03be07840f183eb249a1b0c4a291d9053220fc2cf892923460f24a35874b285224ba0f3c1e707c517960e68a268b9f173c516865f1401173e330865d13f5079e073839307520fac2f2865d0bc6543ca6d81e70bb2174400681dd00361c4c32685cf00fe02ba0f3c5e32a1e536c0ef81e1249a1b0c14c868913160744437807b03cd1a2600681dd00361a2403d80af0b9e1b5c0e886fc8d13003400f812d0d121bf446a834b02263e52344c1cd0b3e077c0f185e911524db411a83c9107e2f1c8d188b128521d2a2f2d50f0bca493451381d1039a226403d88e08bcb19642ec85d1001a006c516865f14021776326807f089a02bc23d45cf8b9e095c12a90128b9f) (q (ReplayFast.packedGroup 6 0xb7c1ea93fb01ce16a434c959108b61ce403d8365060204bc2778da68dfb06f434046a1837a060c35086f985be1a0634094230c2d1a8634981b90732199c19c925d0fba468c7488a0d1d2224341ea937713311a4e0c181cb00f622a2333c5e90305193e07d82688c3f193c0de81830c3e0b7c30bc6171a59187e18785df0bb2178c350861f139234b44ab89b707aa1a4c38493d91329187e0e5861709c6187a327c07b030517e62a585be861f0c3c33388b48bd317642e885f8837b06f40c185d90ba217a41ef85f9911a543a2f4c72708ef1c6406c41bd875a0fa423b93ef079a177c2ec869f037a0edc2f1939500560fac38483390bd207340da891711d623dc4788d95237e1c0c1cf86df0e4117a645485e10d22464a0dec477123a4e540da88da830706a40c18877037a22542fc83bf073206a42f483d707aa21ac43983430c9e46fa2fcc1a9030621dc31c85e9291221720c1c1a908ee21840c181bb111d060e3aa85f9035211dc43083ad0e4e17640f085e303c61be442e947d10e61c243818eaf07220f3ca92818310d51be60d48477036a21820c1c275112a177c2ec86910d3e3c047b0819b036a06947e185bf10ba060c7fc46d78e121c0c86443b586760b04a9b41d58cea56420d4c1a9076a554407281d527ed1a5e1d989e08cdb0744538463b879e1c6230fc8db118e124c46045f785ea0d920e3c1df03c61c04381861f132906f6006801b0bee071c0de461f82b20f4c19b461193921a444ab45eb8a8244d20d4c59303521d441da87790c3d0ed61da85ea8bef07840ee85eb037a0ecc13445eb83c207741d6826901b106a60d48611036e128448641a9876a039439381e103c6065431585eb072206a475945eb81ca16a400d83732a32375a23bc1950e4e1a5a1dac0e5001a006c05781c78d3202c20e2c1c511fa21840ea8916838b0ed40e381c510ed0ed64e181c3111d06460c281910a3d0d1e2c992a285f725ec1a381698cda11dc0b485eb0ba2003400f85e303ba04bc728416985f611dc33683d90ba2003400f85e30dee04b41da85f7235205a40f481c11b3a367c8f083d50c2d0bee33683d905f618ec0b494910c2d18ee23b866d075e4b6c2f5c5af0c2d0bee2f584770cda0bec2fbc5d1001a007c2f186f7025a46a40f485f68bd719b41ec863b11c111de19c866d07b21744006801f0bc6072c0e7861729222384458885d0b1a0ee450c88a90b5e0d9409786f5119a17ac371847705462342336c5410b4e17642f1866d27f2054c384851f0d131574951466d80f617a230ec2350d2621048e740db890e036a30bc1cb0372227a2fbc1c11f2917ae0f181dd268917a60dc81cf10c11796ac695908b630d4c2d842fb8b1a0e640f081e303ba0ebc17d82f90dbe043c39988490ee24f8413445dd8b1e17722f0c703116117762a392a28b9f164495145af8b1e14e4951447783962292204c53f0b7d0d1e0e9898a8683073c439430f8cce074c46a42df83be07841eb819c84b708d4348831283d708bc2284015801a005404141c1838219b446641c1822a044c4c341bd837a187443382b1112906f643b89c9056624c20b4c34112f226541a388b081cf039c4948957056225ca073c0e712620aac4a440e785460a9c4e440d981b20d742f180e7079a176438481bd01b20f441b981df03c6077417c81c102d2079e0f381eb08123f420f5c315061e411a0f3d08f061e3f620b4c015003e06040b441c183ba039c1b980d903c60be417d86df037a0f441db85d10bc6079c31e81eb0dea04a40e0864b04b6248c44f89050e060d1429a8bc484b71694381874b10a2214c8d3876d0e3e0d1447088a5074a471a0e0c0e701b217440f383cf0bb2193403f81c083d703640f380e706e6078c0ee82fb079e1f8c0f581c18382096c49482b310d5096e15382ad10cd070630b8894837b036407383cf079a0f441b981e303ba24bc47b895306ba079c17d82f9037a1bcc2d781c1054e1f8c4d341c1933a22c429787e312a6177c2ec85d10d3e269c3268691089e42c20dec5d10bc61bd409485dc81b3039c1e683cf08ee254c4bc892f038206f4396825b0bb217440ef85e303ba1bdc16f83df2a1e173ca95864d00fe03622e7d50f05be07743ab89a10d8a173c1a581c5116201ec43945cfa03e423412890fe85bf0e940ef81dd219e41fc16f827b13ea1cc223bc1bd0e5a096c07383cf079a17642e885e30e121bdc23b8951067e1c0c88483df232911de2e885e3037a1cb423b86f704b6039c2f183cd0bb21c240ef8703232a1dfc1ef86c32a1d11de0de872d04b6039c1e783cd0bbe17642e885e30d3e1c2437b85df0ba21cb43418477125225cc32e891a88ef077c381877e838306f4396825b01ce0f3c1e683d1076e239c47888f711d6070447b85d90ba2178c38486f70e0643320e0c2c1046a0e94152886100f6227c19e87d1074a07020dec25b01ce0f3c1e683d1076e06f4473892311e223dc475823505820e742d7889f06f70cf43e881c18f760dea0dec25b01ce0f3c2e781bd08ee24a20dec5cf0382036600f80e7079a00541e88169079e006c06c83b70bb2178c38485e110e606f445845e183be178405e85e5054a06f445245e59e423cc418a8f0e8bc321bc433885d0e0655622e7c1c101ce0f342e781b710e5173e2f180e7079a176438485a50382) (ReplayFast.packedGroup 6 0xfcc2c687d5109211a4975891285d714fc17581fb05f6218c1a3889a85d70bac17dc1cf03d90bae0fd88630b520bac37f888a85d716340f683f507e611a441f88110b42221a0f6c1ed0b520bac37f830f05f61684503852f136a232217dc2eb03da13e42d4830f0a4e51a42df875709720e9c17d430f83da16a417584f90a7e1024a348757061e12e65098a03092628ba187c1ed0b521bfc18785a108ea281a187c3a705d610243ab81ed0b5214fca3484f905f71bfc1c683f507e6204417d883f061d11ce74885a127990e362c68587143d07b60fd8273124a07b443192eb122611d4297807d11410bae1758273139d0bae0f6887905d601f445b42eb83f623fc2d486ff137e04542c383ef07ea14bc9ed926b09c10a8636f87350cb238020f6c3f7054207b4175838d0eae16fc2a581c911c50e3650184ad145d0bae1d3838d0b5211cc23b85bf28d21d5c17585a1097212b44f744b988ea26d429788dc88ef149c23ac58d07de0fd49ed86e324d911ce1c685a90dfe0fdc4f984ad14361d5c2df854b0392233a1fbc5910e410e362c681fb07ea0fcc975891327b620fc40885a1121d0d063ab950083db0a844e789b90b4207b424a89b283db16340fd88ff0b5216442dc86ff0a4e07b44df4331a7b626fa150c2a113720a8419884a113950cc60fd879111fd0a860fd84f9121e0a841f6849512110a8627c81fb121e128448f41fb83f609ce2c9872083f707ec13985a507ea0fcc2c688110fa620fc42882a126d90c3e1758d7514350bee4f983a705d70fd41f985851022528216fc3f507e620443e9883f10a245c4150c70d12b507ee0fd82738b4e14fca4081b9139e102450985a307ea0fcc3ab8a2f079608369e691f483f706e4975840907ea0fcc0fd89bf0eae1c8450d85790b2216943ea89f31092507a0fdc5a503f5081e1f783f50dc61614936846883f716140f6c3ef07ea0fcc37193cb0ab107a6272855109d107861f983f50fa5077e1a18345067e2c820eec5930e8905860b081ae83b30e5cad641d78afe4f94a3541d587a60d5c9b541c5879a24eca1b8211070a1c04a8a82988383136410640e9845a0bfa006c00d01d1053e006814e837b00341984133801a04ca0d4c00d0971003e006800e831f00341fb4189801a063a0c1c00d04e50586006816081af003406b4169801a081a0a1c00d03f5049e0068126825b00340f640ed801a075a073c00d0285036600680ec80470034011401f955606e452c401b879246ea00ac5a5281500360b4800d0352075406c887700f606a40ea80d910ee24c42ef85d9061e185c9da85a90f22255c07389c9037a08d48d595b9136e02ec15091b7286500360b485d1001a078400f85e303ba006c0c180d90f1e0eac123826b29b211d422e847303120d8c1ae8015025a1bdc21594af0ba2178c37b800d003e04b40ee81c103d23ddc2768fa0831305a400d818301b20eac0ee81e104d61e3ca6c847503b217642e881df04620f8c1e881890e4219320c4c66d111e06ec43041838c7218949fb81c5116a26544e1818303ba16a44e685d10bc617744de86f50dc6062417d959b2ade0bfa0c4c00d003e0b4419f811b026a3e520c1d3f7138618e445a8183038906162a38da683070614315401b83061dac0ef81e103ba03641d5826b05d64d0c06c83ab05d617a423b83df003609d42ef85d9045e1a9c366418383061e3c1e884770ad203eca17418382d227341d3866700f6524445a8995068a27343818e710b5e26f20b4c3d9030606240b486668313060c1ec818929221daa0c4c3d90d02060c16f81cb07b207542ef85d90bc61c240c4879100f6039c34f869311b617849c9418987b2199a0c1c1cf07b217642f185f30c720e34430885d0306074c44793f90ea2164c1a08db10c560d0c384818926a918962f993f710ee23f44e193f90c491e462d492e48f0f0a8c11a83bb0f0d1e3e0f081dd267203623c3ce910d2a46e2150ce912362255c47e81df03c2034c150477f8e0645ea3bcc23528651dae03d861686030f5c18047478b321d12398c6cd0ca21b3a390c53f24f1108639c842085970b2ca13471f9b5a09445364719821e0682074c3d3047a0a5c10b8727076603a40a1819729d903a61d9872707a608f4a60905901d118e60e48638871f165c1c743878b160e1a237c5ab08dd1c4e1d5939a87f7163c1fd46798b3219e237ec5a52b510c2623683088df30cfc390427f850609fa36bc5fd260509661b382588d430f249f8469983a2551a31dc3c3242907e61b081f88bcb0f343f942cd859a1b720f1c3b30cfe50120eac1d503c50e3643b816903a6223a00dc00d003e006c9e483cf071a18ea00dc01b115207340da896d11d602c63ab9502803756440f081dd04d2003400d867700f602c20f1c3b30bca078a333c07b061d07561d981d48c3f02ac87741c5838a17cc0b488fc83c707840f181bd0601184613891d88bd301fc00143018e4e549a175c5df0ba207840ee826905d656420e3c54b254506f60de83011392071c2f480e70d3226c424989b68bd306f437c8182838f06f418081830bd2187c4e485df0bb2178c30882df0c2e1c240e3869d136e1a3c86446118bbe17642f185e90c3e265434f86110dad187e1ea835b0c2d0c06350861f07020dcc0de81830e4e177c006801f03c6077400d86670dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e60a680228c57124455646259d222ab230bc49516d117ce2eb8e9116d1178e02f8022815b16ac2f183d7291246ac0d780d5028607442d68829039a290c1d5823d03ea09a405684911481178ea4885ab0bc626d41d583d1035e467c1f18139067207440e68a39147628dc16083c10bd31c0c957946a8bc70744ab681d30bc30204abe84971559177e34a953f1d2117661a7943105fd15fe0f991d504da1ce470a4321864215fc0b482988ba314ac374872484bf08cc12f45c78cf619a406c45bb8d163c0a2d1c34310d915fe39490588ad307cc8cd419f833e1b82088c19f022115660cf85c68aa302ec09c938089c314d4239c6410e4508963898225114d103e3ad85bc85430a8439943f58a5e1b8c9a593da87e721344ad43f1875a478a1f7d3dd068f47aca3541ed8b221f2a0f0c6e3124d067e0cf858107ea0fcc0e981d103c20fbc43c9495143207b4428895907aa51ac1a3899a87df07841e881ed83c252240cf83f507e65254428946b03c20734a4888b283c3067c0e681d3037616041fa83f311fe22842cf94950faa2144424946b11f2078449283a723b24db49ee88f30dbe244c1d4941a83c3067c0dd81cd1142074c47f83f507e65254428946b11f20d641e683ad07ce4a4c3a988ed0bae247a0cfc1ed033e27140f081cb11ad08361ea948883c307b40cf89c5039e01ec448419f83da0fc40cf807b11ad067e1f881ed033e27dc2c581e1036a24620cfc1ed14120fc41068a1707de06d448c83d1143207842d59127035e4c344b7858d033e032c0ae80230d2a28a40c4840f07da038477443f183da22440f681c911ae26d40db8918841b07b423988d7022a161c1f783f5041a201c29784e083c307b41f883f3224e286405d8a0912de168434a81e0841b07b41fa83f3041911ce2c3847303da0fd41f983d1079a24644d185a50e061f5493d447383da11cc8ce898c88e7161c0f686e9023611cc4da891889db081c8d544e782260d2c8e8447387de0fd423984e688ef01dc32b847580da008a0d9c5ab028606ca1c6c08900a600c40114331846a006a0fdc63b0f9207ea106c8110b4228220f0c1e10ffa1232103c0cf0196008a0fdc85312b507b60f683ef07e2083429c81fb040e117423b95c529220e3428985152a060cc44cf89410e06027488c8fbd1de90cc610682070b16150429383ef07ea0cc4276811509c2201c1fa83f31022168423a8a1288ef08342a0852708ee1544198811509d9154610685410a72154223bc20d0a8214e423b8551919e06d44894477840e162c106852707de0fd42708807066211dc23a892489db11d44714331866212e62d385930b7911de103858b08e70fd42394207841a150429c85270b4e0fbc1fa83f3071a0cbc4f988c30b0e04542708807040e27ba239c3f309710e36106853903f61d5c1988a1b03da15644ee4331841a14e40fd8755071a149c1fa83f308ea0cc440388110b42284a198c58703f608342a0852707de0fd427084df022a1b7c6ca88e283f707ec1068539137e0cc423b89ce8663169c2c985bd03f607b44d68751139612644dc430386ae0cca175c7570b7d08362d3830308e607ec1fa83f3041a0bac4dc89cb0b420c4c40889cf25d620fc19842eb841a07b42df92eb0eaa1d5c50d8a2f0ad211d2106c5a70606083418181ed05d627ba272c5930eaa16ea106c47303da0832239c57908e616ea106c68f0b420fc41f981e1041a1ff41db848d0176126433e447383f611cc3aa858b136511ce2c6858b14050c0e2d3946883f707ec2c885a70b72169c18185270a8213942a842078b4220420fdc30309da07ec4fe85a708e60c4c501820725d627ca181c57f0606164c0e59441119115fe24c84ec860713b40f6857f040e0c0a2bfc6a907b21d6c276938b0ab3126450342078a56081a239c1fb0a8211ca2a8c1cb25d6233a276c1ed03f6275400285a928d215042d144738396230a181c9e90932284a0fdd2eb03f50beea45815325ee130c16fc51d0c6e0c0a0fdc2df0b5213b417d81fb14360c4c50f8589039e222c9da896b140e0d1e1fa83f308e50c4e2c9855883f70b7c276834705be13b495181fb0aa20b7c2d484ed03da1574103857f039e226a0fdc2df0aa20bec189879103f5168e0e588bc8aa30b7c2a885a905f607b429589e50f2227a42d191c508d2265c41f91a3278a27622a8c2df0b5213b40f689dd0aa2222c951855d0a6a233c2bfc14f25d2054c9b2851c8aa307b425389dc85bf15442bf891305f6286c27681ed13ba14d446785a5287e510450f857905bd168e295852f117915fe0f6852b000915a629589e48aa30bec2a881b9123d15462a881b91225154610384ed0aa115663a885ba8aa350fc0dc892489db149c2a0853909da072c46744ed8b4e0bec272c31325ca07ee10381fa89731694408431383962372187c3130f510bee2c581ed077e0834175c4a513b108361fa83f30b420832139c53f0e424b042df41fb8396238a0f6c1fb05f6243c17d82eb03da16a413986ff1426281c103852f00fa232217dc27305f60bac2d4891503da0fc41f983bf0b420c3c4bb8e910d2a214c42a88590f921dbc3f0848d017641dc9c083d5027226ac381834306320c6c1b3827907b90c3e2d082eb0b522454a48858d03c2214474893c512a90bee13981fb124a16840f681fb07ea) (ReplayFast.packedGroup 6 0x20fc8d1878b07a6084443a895b0d1a1c0431f829901760e1490786fc877b0bb45ba8b5f160a19842c48b4907361cd442587e115e20ef41ee86ed1632393457886610b122d241cd8735107e468c4ad870110ea1a3419c94248ddb1984322c58907361cd4461883e85db22cc46b88291692231c2f842678e7e065433a87270de20bb4376856906fe099c32286ce918f231c58c8697847a0f5c0698697043e0a5a463c3bf0cea231ca488b3b11ba2cac2b490f106fe237e11f80a710e716ac43948dd96ce168474892ad11a9231e1df83992922393446383dc91af20a446b88db943217c246ccbc705822dea46bcb5f160a2c645b38b49054608d41cb8e9110a221643c292110fc2497419c8349246e2cac1d882c50b1602749f181a091ab1c0c19f88bd05822d3a459cb7311662d7a3f7c7ef09c92346525849516d5233e1ab924c919b55d491f86ce91970a043ee48c9a6022cec4859456918f1f74461d1a311833a445b348bf892a2d9a36cc6d927f922f61cf8bc691771c0c78248b98eaa4fba45bc493095a290a45acb3706862d12430c861161d22ce2498b668137026c04e8a3490331a4440c48b195da57140b288afa6ee2cda456c493162922964528b429157044c08a8c90807300e4ab142b5856a22ea454c353263d1a6e1a99460851709ac145874484b307cc943421d84b254ba09dc0d307564dbc95b8fed23f247dc09d821d0d35207e6f781688d8f034ca81881f26dd18361cb839517ed13f60e684ab09fa1b1c50c81d1148112ae0e6860d095522965a28495147922865fd91bd180d18d608782ca838b0d5c0e2460d8c1a16ac48a84fc83ff18d40d5815d02c60ecc8fc81fe913f1254576489d8e062cfa44dcb830cc22f9a304c0cd01a2008a190c0fd006202da095c23d24665304304812b064121ee9a592048d8f073444d44fd8d8e13f40e68b1289fb21ec44e81cd113e53cc27e489f90f6227436381cd16b62d8c7488851234e0f448ec919f164922760e686c7113706ec5754897907e468c7488b5a912b07340dd8ae08d8f1b1c0e684fc91272da45b583a72aad220e3ac95028d8f1b1c44141a7a41e069a441c1cd09222c52411c1d114711b1e43d882329e618360e6889485e71d4c1d6873f0cea250c135860d05e6220c3634823912e0734449849116022dac485882291332bd4571878915dd0d1e572834727b5225e0e680ad10f6224444ac1bb09222bb2449c87b29224c042be81bb15c62bd4902883f23463a44576489187a216ac0d7912702ba1c4e0398206895712ac389488f846a4ef2446c1d114c5222e1e49538910f0dfc3f94867839a2bb2315cb07248a2dda2e3c65b0cbe2c22120c65b0cbe2e120ffc0e70b8e09bc1368241026e07fc06c45339e72092a298c68f171d14a629985310a522d4a13bc2770c5517a61e285e8844b1b1411242b590ce039415a44e7873e139a3bcc3af28d90ca6153877880c30ca403045b187a616c2328c35d0d151876153861c884f168421342d58bda0b520dec6510379221605d801a91074aa437d487b83a607345a184911689116e11f824108b521e61518b06851308d41444877963a507c58d4873828606ba329c39b0ca512de1cb84b690e3039c07e486f828606b2435c0e704dd0a261d182c1051121a656786911501219e4338c4705662fa2433c2ad054a302a431c69119cd21861a18b0c8c5718ac55542b5856a29d41578bf290bf18b428d485daac21b14a3f484f978245a2191c3230a49210e01b841a90730eaca37440d8b2a103427f46c7875619d441c86c690833d1c13d8f22907308ac135482f826e09a2416c6270849208ea358b36903f08f41d592b71fda1b0410e826a8e771cec33492fe903b1ba45f048198d1e2c5240bc5fd29cd20562ad9306900f17348fd48058b9a1724ac946f78e0e0cca1a7c34f23a9132637b85d528fd0b3626482cc8bb307cc2ec47e5a44a4d3419942cb82be0b2a166c7050599063e09b818e836702f43f2400b8032002ca9181b28ffb00dcacf47efa9661fb61e885ab032a06bc0c180910a1d1fae2e493a68adf15c42b747e5817e319a398d217257a148236dc6cd0e621a9a304c26f0c1209a22b7c56f0db60e423eac55d1af91f3e09494c28f9b295c3e5c49714b50b7e0a985ab05be4ba2180c23d06011ee601b90388f4b065ca5646938d26029401147a39b9a29140898a928f3f557c51e479d869a55723ccc6550f1f024422d41df8f32077c3c7479983be1e623cdc16702be008a3ccc34d06922c7a3cbc6e319211e3e598834b18e51dae9708c850dc631fa389c79714811c365578ab528062a2a25ec55d09791b8652e8a5508d2298a19bc2c5066d1a4e34980228dbb1324292469f877e0f24ad34693826e4dfa336d22522b247fa32bc4c90db918e600c84cb25fd055e0ab863881af16ac1eb91ab035e057406b4277893e12ac66c40ad837602b42d68621106e0eaca0880ad0b5a20dc310836303a202b42d68621106e195c531827714a2467c9ca837d06fe42ea13bc66d14c2293c2eb88530f921a441e4859f073e56bc5298703178e0b0419f8319062e04e4101827703ce1a06982908a8caf16b431088370756195a33ec49d14b519b61d586572a62298a32bc23b14a651ac42891a727b6195c9b68a5d06be199e8ce86df2831195e52881d714a5)) (q (ReplayFast.packedGroup 6 0x9c6015826396e210045b8868b02622cbc374811b1f41085e2478b6480c3123c03041bd967e2be459c8789163d069e4288853234e1db4391863d286a1b3a030cb010f122c9a01ec0750256169c03092eb16de0ef45bb803d276a2c6c5b4827127b500f62d383bd16ee2d849758b6f0b062bcc2d28b6908aa069c9ed883f2346204474891b312b64f142608b1b0d1a1c0459e83cf26de229c95b803d0cda0c8a0d3cb77160e18ac41f91a3278a2cf498087891659018603a812b00c233dc9da84f9017620640d38b1316b62d8c1e485a10e9a18744288aff0f0a469c0de41a7a76a13e40d18217070e0e9c2d08d75162a20fc8d188b080c301d4095806115d6134c5b18b5b236221443c291a7034e2bfc0decd3d0cb24db436f83a70b1a1b8c9028b5d164a46a43768542834f134c5b191b110a2469c32e83a50e6a161414f4061825601d40d384d304c600f42528004807b4bac11e936f079e0eac2d3853f0e4215742b08563072201847f688a723ee47e401e81bd01f6477a030c31f00c21b6428f41a789a6171c97582170b12069c1d38d75107e21248d18771062246c44ad8b010e064eec59b9301164d069e5778b65034e2c0a269c5a7077b164c3aa85bc870f085c1d395571159098e1318af515da2b841d385a12aad098e40c85a5236621448d388770926224a10bc49316d5069e34789d080eb069c03a88a4836313540d04075834e2d0c0d8812b0b1621ac5a683a70b4e4bac5a3826327ba2bec41f878b23462d1422a85a1278a3a444088b31161e1304a4883d315ce46cc4ad868d0e0247fc90d82170176033437e8075027214fc912852484c7198404e92eb168e162c3719245070e20fc42387fb168a11542d084d2834f06c409581a725d603ac13188d708d220fc8d19491115e4f1443c426391921e4407541a7836204ac0d383bd04c60a7e9758b5c84c71e445b193b51626225c234425f846a0a8c13141a782564bac09581b1034e097ca48829f0b120e6c9da86c7162e2d9459c8e9106862144a1e91a716521cd439986590dbe058c06581f31b2e43c443f863e8d8f097ca48829f0b124ed4234883f23461b1c58a93c516191b1e234883f23461b8c74888b5166e1c0c41a852b00fe2d4231fc0a7001d0a7ea288b6b00fe123c5ac425fa5d60a7c46383bf28a218d412f8469107e468c6c785a1278a1d34461868d2a3501d62d385b9097a15740af851b004601d4912429fa5d6514431a825f08d220fc8d18e911b1d097e0dc8aee834f06c409581a70f220e649da825f15ee2c742c5809d0cc234f441f88471092468c3fd8771034252449758b0d10c22c5c38193c30dc615545e284db08cd097e0d3879104be0a7c31f8e9110a2469c23492eb160518fe1389244853f0eec1cc8b090b421a5474882350546006c42a885901761ecc3f09077050a12dc1ea827f167d097e580825f16d5069e3788d8f10d618d4922883f0f16468c97583bf053e16849e288c70e9a240c461868d0e020f4c108863f0b620a6405d81a70d8d21ae2d392e48de306e456f41a7870a069a363c89915bd0a7e0dc8adf04bf1984922809d053e211a0d8c12b04be06c45a188bf16c24ed458983bb05561544a488b3483631bc43638b4a82c741dc0d8938106fe058c0ae886a8de31bc445b88c08aa30d0c9bb88590fc221543d988530f921c0c436836906ce50cc2a88318915f073c51d46f182561bc45b48273091e2d5a378c12b04be4ed446e88ad073222bc42c87e10de221b2457d4d5115d23761ea90770b5206bc0ad871291af073c52248c9839e292a463c1b915c1230e0dc8ae49183073c52448bf839e290243cc1cf14851bc624988b484bf097c5a183bd83722baa12fc3bd04be2bca1dec3bd0d8f124c5a243bd83720ef231ac1b915e916762ce88791695167615582a715f50ef6579831189262bb212fc1b9169504ae5af88b304be04ac1888b75077a167445f8a468b3b16243638b671632167474843bd82562d9c582831116ea2d7ca488b3b12164f12188c25f025653cc459412b825620da176c3110df904ae578825f11660bb41de8b5f0b1204ac59d94570b3b21448d392051656082e0f9835d233e21fc53c959a82570eac57883cd26020f8c59583a1240a20fc42491a30ee246cc3468b670d2a2c6411e812b012a029c105863503410ef65af825f160a0e94330858911922cac37283bd1a5220fc422884b0f16468c3df859d16760f0c19f82c11ae21f622cec3a5079a51bc1ab837506ee4b2c43a80bb04fa1a3414e8b18877b1b94694883f23461bc43728d29107e468c1d286610b120ef411a8b1910ea256c346870103a90ef63308589013a51d2176c25f11662dd4a6b87530fe60fac1bf82f316ea097c4598b050ea60fac176835d16550bb612f88b30fe60f3459d870329ae2c6457885a5076e222c42883bd0e9d097e4148b5f05da2dd42c4825f0be22dd45a4859d073623044288785234e54cc8b892050cb21b7c5958d9721e21bb608793e08c8b52442f843bd8d2a2d9a12fcb4905da2dd45af8b05077a097c151859d94322c6212fc66116920e6c2c48645163224542ce83bf0e6a20fc42391a30f5a1d34346801d013a097a322c6610c8a2d221decb4915e20bb45ba8b5f160a19841cd85890e6a20fc8d183bd05462c6437686f1a8ae2cea376c5890e6a) (q (ReplayFast.packedGroup 6 0x4441d8807528ce1b7c33994c907da0c8c91b830f27ad0c8ea488322861f072c145c111003601d41f6828b18122c1408081b9061e2e02145c111003601d41f6832305160c6c5a4428b864604441d8828b077e0e5c191807500360fb4a488a19167648dc58c8235054612dc5b383870fb90bb61e582350d2a030c3b182ed05190c8e00d807507da0c7e03d85f086370404187d48b00e2081a03ac01b00ea067c0b5830f29e60122187c075063e302212dc753173501d600d807502221d4c0154075863e006c088825b033e33740ca8727061e32b41e287030b560e8c18d8075021e045467585972992130c1c786650aee1e3c07e431b8f06468c404874a861f524412dc25b0be109fe385901484b705ac0cf424986ea0cb2090c121288504f638183f305c9044603d811082331e940c4411180360444a798049027a006c08883ed075a1d4ca7981190b2e1d0436f861d007a0e7416083c5279218fc11a837a82330fb41d6875329e618741e2803d073a0cf416093c90e0618fc11a87d102321eec0f08bdc827b006c08883ed007a53cc09e813e822304441918c08822309240888c80849309245a4813d195a17c400d825b1432311212dc703078a044c160833d073a08d444587d10f8e1e0c3dd831900ea139c09c8cdd0dbe16ac0d7837328cd09262f8813d03960922126c39d119612da124ca190cd908e62d5886e827b006c2f286448223072c595407580ea162c0d0401b80f6006c5b982390036096c678835d022233248cf80c507a231b41a2870317c6256c09e885310ae1f243c6831b0dfa0a0c13c81408473096c00d8cf10472309464f839d075a5044a3791e318da33241f08be28473006c64f8b73184a0e7412d8cf1075a51bc664870303b631b411a8d1d0b422f1a0edca1903f62f8a08cc2c106e218ea088c25b00361584678401b80f60c3c08886ab02220c3c0628049061e04448cf83b706ba04640ed8af116322cec2d291b5054e08d434883a30e06006c42a87b3046f0a1413f814083b704fc1a287030c7e0a9c34881418d02423a09fc1b5175d04661879301022304640888048823328643154111861e18ac9f783ad25260ce41e7834f0e4e18741ce946f022206d45eb8baf0232044c2d091bd0e0647e45e3885123e208cc3de88d91c5a46147c5411997ae2ebc2d091bd05820f143818bc710a608cc3e48dfc82230e7413a859915e2234c59d83cb0b4a0b0445e8703046608e411b895b0ade214442987bd0f92078418b831916da080c0a0813f0cf20a6414b91f923e20924a8e82e10dbe1b9c08781190e8e52e4088850503b61fa4125861b13da40b2124c249049a03ec76c462b861e18ac5828bf917e201241e883c90ac23004160833d0b5606bc09c87032aa918ae18788910c55060e0658073030519b658c8b3b0b062d9a2acc33d0ab118ae30e862b0cda06d45c98bd7175e160e11a85828cdb0e745788b19167616942f7461d8c3a2caa31fc1b517250d3e1a78a191166185c0da82628c571584187461d836a2e8230bc1b5179d0d3e1a78c19092630721a7c30f075a51bc1a78c630926316a1a7c34f26ee21444458c930b8f124c64b434f98ee32fc661839d013a197c30e43358df21d2a187c07b066a286412d862b19020ec430b8cad078a302462282a7046a1a4467280e1061e0e8c66e83870b321ea41a7865927ea066c91b87610e82441c2fb8fc2861f30241d18691046a0a9c18785c68c570cd450c825b0c2e32b46048c4511162144a6e461d8b421eaa30bd4910669171e1d19470866b096c19a8b488b77168419845838b4222f22b0c3ad28dd15661a58c7689ab1a44a84436786ce1dd212dc25b039601ec5b943b5a7e621521c3c5a10d2a468c3d7866f0fa1096e12d807b0647072c582425b8396096c50c8322869f0ec49f54323837201ec578425b86460e6403d82b116322cec12d87dd0b450c8e03d83d90c890c7e0e5819e86230b7ca4542e3883a1232092c7bd024a1d8a161c7bb01610496119812485170404a44948b06fa07e4103419f80f600f2088c1110ab2067c16182e284e30f6c88341bd837a33c2131c49317ad085e34882ab219507861cf94f8837b124c672412b80ce008a092c3b3051502c608d80b0823f047c092802281631ba41da409b83e60d841a74075813a302201ec12b00ea00f40de949103c21d5c9c5809b166a2d745ad821727be2d8a04dc1bd03c202c405a87572716524404d821711a2098c3ab80f91db5098e04d8a450dc6098ca588f0284c722ec51d421799ee169c39394d70b261fba0f0c1e125be29020f0c1e1095a185a0f0c8b7149106f60f0827104c61d5c9c585a714860ef410b8a33037a1b8c9ed883f23463a44a2b8a37147650b498080b5013616ea131c1e100c2134c10b865b0b1209c45198a43074e098a14fc33f287909c60db889e84c71a3c43a4217949606dc57a41e1948206dc57541bd95de06dc5224061a572292201ec075025600f43ab85bf07d60ce42d3938b0a7e4b942de88cd0af207841e880b1276a52441f483a900c22d8c5898b35287a2c92030c1bd042e098c0308b17287a2ca210bcafd16b22d4c3c48b2283c31d5c2d392e50b7e14fc9c583eb0672149c00281e115d62d8c5ae85a50dc6502c4678b3483c31d5c2d3938b0b7e14fc46692e504e200ac34581e1042d) (ReplayFast.packedGroup 6 0x954765440ba06e462485742df87721bba13bc6eb280649ac274425ba8d62134a8e4127826a065c99940b9936a02e426c82768173096c26c948b017214f426185ab02a614742ca82df00be03742058df8817314f426185ab02a614741eb80b905be017c06a812685131d4c1444127824e486226cc4a904b512d609c84b0895314f403e84a889630cfc16085e88953130c188449190d21a543478a8485130eb48d7425b84b60a240e989b519b61244671428984b6074c4da828889474c8441f4289aa8a128ca48869f095212446038ca90512310a254ccd9194e30142c18c4084b7096c03d84a9136a074c0e880d10e1a29ac5459599107e5244aa28a9b0d3e223c53d44a983a6074406883ed14d62a2caa28a7b0c4a214444594912ae1096e03d89b503a607440688a6b15162acc2cf83a32922551454d85ef14f50346068825b095255b212dc2d10952096c06885ad11b512ae4508c0a895301ec16880d128a6128eaa281fa84ef074c13b449f8e061c8a24ed1eb27b5034616880c504b5019e049806701a201c4011441185a2096a11fc575047d0c7632c804506390fce3ae90f2866f13ac18e42d38dba1bd210cc219066d090e35e82d28127090c06684590146024a1f0c18908f50dc61e78d2685c31574a2a41fd822a346a010c3d7032a08f40fe83af103e0082150c35329dd098633882610d5e1acc8b24261a2da1ae48b3425b86e207ec15082e1037607ec1f0845d09560d7c2be83a9052e07ec056825b111a0f240e883a7149a48c411a809d04c22122170c1bb05c109863b8871904c10b86170845d00f612aa1f0c45d0956128c4a742e189520d1a130d245074a1984130425b88ba096c25542a183760a82033c0fd00ce0622150c371052e07ec150807b05c2074452c42e185c20fb444680ad07c21f3c00284b10f990f860e883e114b50d1e0e88a60825701c409542a186e20a5c0fd838f09fa0fb41f793010b0213f41a381cd15da3a441d38851092e469c1508004868f07341a38aee87df073457a43e19d22214424f91a7149a521c52e438f871e0e5e0e68af2871f073424e8aec857f1a543488bd884c320fc42387d10f5a0afc734826085db3a44428885510ae1ecc3c682ec86e306ec1b84387818602f4568437183f60dc21bdd41701f90dc60e9957728a62ed424b807d17610cb605590f085c313ec33e8a60852f0a5c0fd81bb170d0a5e17081fb052e0cb40dd835f075208ec5c4919d06fa0e9c1f7946b1722214409491a7120e0bf21a7c5952a210a5e17081fb065a0a5c0dd8b96852f096c0dd8296865b07ec0dd81d317150b860fd8894852f2e5424e8b8e83f7074c0fd82e1052e0c6c4da8c28852f07ec0e982e1052e074453b4297a7da0a5a170c1fb03a60cb435582e0865b073458542e1839a2c3a14bc1d114f507ee0fd89b505c107ee14b82e103f6074c63e849700fa31ea191c2290c3d0b8614b889105c10c06039814285c307ec0e981cd16410a5e0e8829703f6074c4da8a8a854314ec150429783f6098a145d4b32b79098e0e6882283f707ec18d826284cf1a54431426383f6074c9f681d10bc107fe1a2944e83f707ec0e981ff039a1aac24b807f168109162ca8e49081639142b686ed0a0908fe2b9824483ff074c0e686ab168907ee0e981fb09fa07fc0e6956d07da12d20ffc4fd0b0207447488851234e07345258a3d074e1cd41e8865927b6291424b8a3f1c8a102c40a8e6483f707440e68a4283c302ac33b958f0c3d076e0f9861e837b0f641a688b4833f00c496b414b8b1a0e7404e814b248a20fc42487d10ee248f20b0c3c72875052e330809d25c64912099c53d1a9904460a5950480871044011401d8082105a00dc0091ab5003600d800d0646003400d867f015643c4099400d803a003400d80430222540a021c01b001a00740b082670086072c0de8cdc82c3006c00681f3003a1d8433a856921e221fc46f401d801a0074015801d001a006c088c35d02c20b1c088416186ba42ec1bf919e827f18c406c41118afe042603480e6803b025c021400d803604cc08894d7027e08f40ca801d01a60c0426c91f9001a042209fc04302d618740b081330222535c021813f0c2e1c0c0ed81fb04c50446099804302d605840cf94f30c3a1d4c00d873f1286010c0b594f502621564021801b29e6044c09f870302223e5a0cfc19f1926171c64f419f82c2006c0998043076622442ac863f0792044c1cf813f0c2e06d416082810b162f8c3c187bb26ee0684a7482e082c3006c09983b328dd04ce099804302d6006c0b0804302d6006c11e85f1003a034c1eb81ff052d058634b85f0826705840cf8c4502663204656839f003619d416083c100860cf43818ce50b421a543a788510f7a04940f095288267010c0cf8c8102c231140898cf1195a0cf40b5801b07660d943b08f990e061a44098910d220e165c099416182c2067ca488bb8833f072c0214161808605ac0d185f08087006c1458675033e02ac878828b0036067c30f8675023a010c05585670766501c11f837f23b6079436f83ed00f62d245b394fd165616841968b3b02c217c2196c3950e065474426890285170a2c0cf801b064719fc055826d0452094a187d1510eee44ba179c33f11aa0502145c01b2b56067a088c88705e501d60f087730ba1006e145816b0036)))) (q (q (ReplayFast.packedGroup 6 0x2b46004697815a309a340c0ad170119fe0568c1c8cfb02b460c4679815a3022339c0ad184512ee05684ba8ce302b468f466f815a3472336c0ad198519960568acc8c7f02b4523463b815a2b6a31cc0ad18d918ae0568c628c4b02b4622461d815a345230bc0ad199117ce0568b668bc302b45eb45d9815a325a2ebc0ad17c916b60568d068b3f02b467d4595815a2af22c0c0ad191515ce0568c508ac302b46084551815a327c2d287551946169c0da8b2d09fa1504a208c9d0aba4f6c41f91a32786256ca228c788a93044409a44ff839e320a27ec0ad25d6327a268d561238507be75c81ee819b03343cd44c9a5021e8c7e244c582620b2a25ac08901f6541a258c0ad039600f223ac1cb015a00f400281b51b26123c5d9446f83960b8a1fec2e3036e2ad2171c0ad19e611bc2a08b4d05c606d45de42e3815a0b8c6068cf308de15045a6853919de149c9da9491189232c434f8235068a04542c3959907fa214442988550f0a1d8c3c087b30342025407e80bb19d205fc34a931a87fb02b467993b518923a4467442e3815a33cc2378541169a06d45de949119620d149da8c490a72149c1718cd708ea33d40f083fc88eb1c0c320954088df02b41718cd719e6169ca3483fd88ea3382171c0ad05c61c8467942e385c62ef403e83fc85c702b46748cf30b22338422a855d276a312429f94910b421a5474888550ede11bca4588c501760b8a237c0ad19d2312474888530eda33cc2c88ce108aa16842bc88510fa61a5465887030b1e33bc5a681150a5e07fc268846f26ae201c7d8912100824aca237c46f224a4a2c7da4475891e33a21fec1b516990366394872b01b1063e05680a503f209aca4882812a8a063c32c867503ee0e7c2c686e50e6e20fc8d193c5039a318a0c7d48b00ee55141fe847500224aac0c7447580ee522caa2847507fb0394a914281815a073c656426b815a542a0fcc0a503f107de0569548817b02b4aa140a587560d8c8f295af272a0ff41be837f014a07cc85d959b05f2466c094885d0eb1029607280a511ea0d1c04084b3000902961fe88f501ca07dc47a91e507fa0d8c3f1826b00ee01b4052837d01ca4b240408f37015a039496481f5031a1e9c29e94271a421a4c0e880bd258509ae8f2837f272a0eac362822d04d5029647a83fd01ca02940fbc0df1d6507d6056953c814b0d8c3f1868b075656bc9ca83fd23ca0dfc2589535098a17540fb92d503ea23d4072853d01020a040c98157014a105c27f8579036e02b45c98baf17420a7c5f242818a7a148c14044b184d61b5c36284c883f302b41d784b106fa07e41bf80e50d32522c2a485691cf64752258d1e529121a6224bcc57276a2f2a208c43b0009070e3b5928103860fbe1f78b9f0dc62e921f7c6e510390e3e1c7884f178243dc38a917e871f1b7c4098bc122d61c6c87c41d9a3ea21643f081d8850310a42904263856a4212129c25304b702b46f94253815a2ac453982a3150508760568a9506922ac20fdc0ad1c39079666784951999074605681d1179d075e10894f083a70aac2a841d1892a2f5a0e6c33f050106ee0568548817f02b405f80bd18c50346908821c817308d435040b399ca02b60e980b90166286405681bb0172219c24b94aa816702b40e681fb0172034444880ad0166073430e40d1815a07340fd80b30e5a06ec2c08ae10c4a185a05cc0ad2b0a02cc0e681d12922034451d81d704c502ce05680b909fa02cc0f28a19015a02e427e80b303ca07340fd825306460fb42f08b1c84a702b40e681fb073e104405c84fd016607945a68b0f07922d14a488e911662214416087630ae608cc1d9940683cb16b42f883ed07dd02ce05680b9016628640dd838e816702b405c80b303ca524412981cd04b612c459e425b839a206412d84b1839a07ec25883978272171a12dc59f161a2be411a82a7110a449a129c3d109fa16b4a8185d90eb107960e680ad017202cc20884fd0b5a2d345878761079217cc1b5949110a215cc59840b3839a07ec05c81bb0b5a17c41f78ae1072e0eb42eb885103ca02cc445946f20e907960e685ad0be207ec1cf84fd0156476c33f856104a61b7cada85950672079412d40b9aada56141e881cd03a252442d580d1096a28ea056c07b015a02e2312c83f23463a44433461da922075c59845e9a92232a225ac1af096a098a031c05f00c64e32133c2670bd1185e9028af48bdf2f7ca6a8bd485af530c16b94b88bd3311c3478c428bcb48bc36445e196d62c24748949110a2222c59f45d9875a19fc1f182292b690e1e53185d9172d06ce0d983868bb3030405e8bda8ba318bc1994387870e2a1a2e3c3d122ed1666089811b16c916560dd907487df06ec1f7457f86ea568a2bec0ed0d9515ce5878b212a722bea08ec67f023907ee0dd81fa864702ac33b832304a513f603d84fc83f710440fd8ae289b3469c3c283a71a7a068432c809504a50afe15f84d91729047e00c8361023e1de22b6c5c90b964b4213bc58504ed0e5e0dd8396849b0d2412645678b0a517217dc5ab05f50d1e1a3926285bf0e5416f42258d7e0892294c52929990a5e14b8c2e8ab31c9c39d45318fda449a27dc3af0bb113a60cb863885f714f417d40b9810202e226cc2bf0a6102e60e8807b017213640dd87ca89b306ec52b434783760d1a205c40b1da6) (ReplayFast.packedGroup 6 0x1d7c86581f304e50c0605981cb0be509ce354800d0ebe038412f821704e61cec05986250b1a0e9c74885a12aae214439b91a7151a56d2139c2ab0396213a10bc861042e19e212fc2a7056218920f1d0c50d6e42f20e9c5410b3d070624c84a519b104ee2b0813b00ea078c1dd81c102a6097c0e98b3284bf072c0f1c1c103c6056c09d83d50e2641da0f1c1c103c604ec0c18ccf00ea0f242c985910bf5078e09d8183199e220c09d85a9032a173c28580030aee116418041c1866209cc09d85a9035a02ec0d783d5076e01d412f849329aa168442c944b0fc20da41ee81c1068632ca0e0c13b00ea16a40d783b707aa0cc412f8273035a0dfc35481c12492060c27181e30eb5097e0e98cb483c702eca6a85a10bbe216412f944b0fc20da41ee8fd703c60c2c5fe433184e604ec2d481ad017606bc1bf86a90382060c03a8ccf0b42124c1988ccd110e300a139c13b0b5206bc1bf818300ea1aa41558273199e124c666888789c6078c3ad488389263332344c5bf258216e22cfc6890621158646e813b8d52220c2b9859f0ac201ec35c813b03961caa2cfc8830ae6167c71287e28b3f00342d6859f0947128c8e74883801a16b435488870b3e3a4442891a7239e220c2b048878e560aac00686a90ebe1a4413a950c8bf701d40c188871d2221448d385fa910f01d424981d3196517ee66b941f199911ce1dd81d284e70aac1538c028307060c67b4075a5d64ed4239827300ea00f444385fb2922124c61b45fb8bf61684a04488780ea09cc01e8473276a3184297888684e701d49da888b04e6223c44681151629223e445827300ea4ed408a9491161922364458473093a46f2445c591276a31843908499189d09ce2e7852708e601d49da8273162a221e9ed86e3108a52443b681ff187109ce2398075276a09cc9ed883f2922468c8de8b0c84e711cc2e7852704e6571409c93db108a1e0424c8887068a05fa443c591276a52443908c3488e709cc27c95c5027201d49da8c6b163a319c08a852f292230f41a291bd10a61e040bf427380ea4ed4139949108e600f458685910b9e1c842938b110c820d0c38187231062468c8de8b1488e7072c139d49100ea4ed458786a91866310c24991bd1882214c2e7876d04e6149c61f83450e0611ca1b3c34506cd125e4da827280eb01d40e3c591288101d603a93b5136a125c6204075a7f24ed403a8493187101d69da8887092626d4621831b185a0cec160945b18ce164c0e38c4d0c8201d2443d3b5095231849da84a90a82173c2fdc49318b1125e9da81a3092e17ec62f8593110e12646254887838e12c22fdd491276a30dc0e5803d09520c6c62c85fb185520d6371858510690d9e38183c50dc607fc7388367106121de3808033022248ea090c14d02411ec62d38757065d1bb60db87728da706dc3b5456b836e1a0223bc1b70bc10de629781fe84831724a5b419784822df432e8bd280bb226c5e8405b88ee01946e181970332008c02e805f00b60e2c1bc83cf053251bc1bc856b0ae2065441b86a123f247c4292447786c611da350c757279111de1e7837907c508769a5872e83f30eac74c40d18c8a21ba04bc09701a20d0c140886681a320a404b80d1039e0872068c09701a20b1419c83db0c4252343698f170176080c43185df0cc903460e78097812e1cfc068887708ee204c0fc86250cf235a40594477812e1cfcaa2862081a3025c39f833901a2188406ac15129de035423b40d1812e1cfc40986a10dda06ec068818f0c41034631283c9102619e412d8099046a03443d891ef01651a8634c81f9291a005c78b867901761c04312825b046a1a8405948858e86204a04bc16b10de524404b43e181da0f82406c74d03721ca23edc58d053d1f4e35d86b50d7a45ca373c0ab0dce11ea3bbd1410eee4472373c77d2b6919de055867708f515462268037083113fe5ab87510d7113f621e87db101a14da10cc3d30e0e086222ac1b517b106c63738551174606c4651845509f2320a22ac6e703962cb40d89423194506c60d88b2d0aa22e8c373949118f2326497585a1281232720d8c1b1152e221427f41b1836213f464e41b18b0a2214641839b0dce15445d193b51862150464c85cf0b423254748845510a21e148d387d3240e06c49b648858aa226d45d145518372320c0da8b2d0dce1544a2440ad815a496226ac0ad09a90036056800c807b02b401e43e5815a0f922bdc0ad0af5036e05680da90f302b46904877815a53da437c0ad246d1596056856490db02b4578486b815a2c12433c0ad1545218e0568a8290c302b45f8485d815a2e4a427c0ad163121360568c6e904702b456c481f815a349240ec0ad1a2d204e0568ab0902302b46854809815a2b1a29bc0ad0a6d12fe05684be8fdf02b461d47ed815a31da3f4c0ad197d1f8e0568cb88f9f02b465647cd815a332a3e5c0ad19fd1f1e0568ad28f5702b468847a9815a2f723c5c0ad16d91e260568cc68ef302b46754775815a2f3a3b9c0ad175d1dae0568ba08e9b02b45f14747815a297a39fc0ad16911cee0568cf28e6f02b466e472b815a334a394c0ad19e11c660568bf88e1b02b464946f9815a2a52378c0ad16551bbe0568c9a8ddb02b464046e7815a327a36ec0ad19411b660568b3a8daf02b45b946c7815a2dd235cc0ad16a91ace0568a728d5f)) (q (ReplayFast.packedGroup 6 0x4940ce803d07da073c39f40c1839e1de205fc0bf10ba03042f0419d812e02b4092819d2a621a620cec125012e02b40e783f105021c0caa280b8824b025c0fb81250bae06dc04b4125817a26d43634097812e02f4363807b0c75025e05e80ad012e0034a98863e812f003443380bd0c7e02b440983b9012e15ec1cc81b90e8e09c448188590fc20f74092954504a50496006881310ce15ec1cc8097077209c448188510f7a19d40ce86f9058202c409285970f8d067633a800d1026219c2bd8097077255ac00695970f8e09c436f8bc30a5602042ca40bd817a0674006816b105109c62d0866484bf3a44059421b8b56086c90b8524842f16ac06791a4833b02f40b5825e817b06d405680bd0ea61f342eb83c50e0619c42d0874b10a61f2435583970db902f60da80bd0bae1f340b58a310dba0f4443b95030c761a5c9d2867107d60ddc2c1884d0446067205ec1b5075a00340e493a50e8d02b605680bd257e021a05ec3850c2e02b436b80bd067a0b0410b8113287102f605686d70c9e06c405e8087001a02b436b81b506621d3205ed2bf015b02b40438271037502b605e8639015a0a1c1b081b0850f085c1c287db0c2d09c61b180ac817b085c05683850c2e55143a6827106be53840d840ad815a18e405e82718e5255140dc874c817b02b41b88638815b02b405d948b0e9a030c33740ad84ea02b405e828704ea038400682a90e521d7c13842a9801a5032143c08705521ca44da8346817b203405e89b50e9a09d41c286172366215442b87b30f1a0a1c37e80e10616422a05ec80d04ea1cec00680bc901b09d40564385870a20341e68d26901b524440640bd817a021a32bc34b03610e161c2835b0dae193e0e58728870b0d6436b9491036a1d32147c385051d12be1eb94891109096e3a191c50d3102e605986250182063c33c825b01710fa69b7823d07562704114864e83df0fac1b189a508120f3c1f583e906ee12bc45a88b3276a0394114822f00e6088c07d8609053245649c583cf07d20ddc14c85bf007a0dd4574948304ea0f6434594270a2a195c00292a7116e1aa40b485e703de226e089889a83df22f415d88bb0f6e1e4c0f748bd9f0610d47c248bb8576093c3da8eb729fe3aea45bc8b71f4610ec7dc48b79126129445548b588122694039938b082922ce1e78ae9271604c2277c13109de4e5a3d0d3ab201903361e7835707c60dd41bb893b0f4201cc06648b18dca1ba469148af8e32491438648ad836a175a452d0b50d5a42da450c5930019226e08a889a913f06d41f7489b836a2e7a44cc1b50ed5225e06985d6912b118495d9383097d224e08981b0911f0d7417c488d95822a741b38aba91171a2c09884c8910f1a2c09887a325023e5230ac6150c32186c8374883877e0f2431246ef822a1bba43bc1c90d8d218682b910304f6423227ec4db09f90e7e1cf823501321f443c193b890471aa40dd481f80f600f239dc75f2a19170e0e586d8872f0e5c2e140d380fe034a375cb690d222c52091c1b503962eca082c47f020a048cac341758aba05d2342c75b065d187609d8b568bf74bcc8ed45df800a12942e7c1cb036a2eea2afc55f272110468c08411227915862af9384892f12f4a204133825204ca1b4c52f06cd0d461b4835117a10da624b83690d56337a1a8c35109a706d401e449783620da466f861d092e1d5468c86e506a200f41a581130b1a51340da8cc129222f4224bc351007a4d8c0d8836919be0d4401e861d0b52044c27c8d19092e021c9da85bd1a1a038462e858f0d2a344c09886eb0d163f0224bc3510777072401e436989620d461dd81b106a2125c18d8dba86a30eec0d8835106d1125e04381cf19bd0eee1dd8bd10c3a150424b859e87770eec1ec86848777187466f94771a3226d45e885410b4e51042ae91d929c20f2c2d2883f1982468c0ac94e30e950da630e8cc10776344c1b484d31a3113ce3aa93ae87774bac30e4369a7b620fc8d19457136a2f421a8c61d27f24c046dd43018a961a2210bc00d103d021e411821715ba021c530830109f22aca180c3691046085ca118adc842f0c0410b8ab31046021c53083bb15aa11a441f91a309e629249fc8351154913ce10b92548777208c0438a6112ca0da60e58a488603085c396875a842f0c040d886e5042e29241a581130b1a0da4a268aa486d3021ca488a6086030c0456a808714c2085c52488232b8a04e4980852f06ce2a921a8d3c5159d0c069758822842f021c4da8a60810f06d45248823042e021c2d394770a822b74a7091d9154a20fc1e6835902b235348d1887712b5085e0d19264810f068c9288ab3042e021c42891a71046365456e81b1036a4f6c52484f315a9021e04381b0842f2acc0d88217010f256c3808703154a0d440ac8086842f208c2d386df10a2469c0da8a490a8213949b68adc81a70c041e8800d0d52085c06987591a4e0fa41119336842f1aa400687590d52038426a8301042e0034a8183eb21961af48be835706d2461c115904304a21c64430869724520a7c357436984824bd2180c07b0276126418042738cf2072c435421780f61aa410b84d504e61a3c180427387ae00341394217801a1aa410b833187a209ce3ac8ae8842f003403d86a90ebe28640708273042d097e39d81cb0d8d085e865825f042d09ce35480e1001a) (q (ReplayFast.packedGroup 6 0x8c07e8e670122224c2868396849722841d987450cf61d04006811d28a203941238507045e113c125807b09f6089c1f8803c8803039c41743f19126195c7bc8f931efe56fc7c7411d801a321c2fd811c87bb024407e43d38d761ad487e410ba5d60032071c0190026038a053c37f08b6042a00dc0a72466006a1e1c0190ab10f062528004876b1af41da43b9898e14121dac6b121150a3e006828e876322842c9828e872b181c934416582ca21321b8d35f0bc90db6815836d1d920944778436d849e095481743678a521534345813110f20ed47d943358e5a02f2161c79d0f3d03561ad80d4851f1cb400582c3017a1aa414786ab03750a3e147883685870a3c9808828851f0ec439382c3066a0d541ea8d9b291a05440479567051e037219ac72d017a0cd4411800a866b4fb4161c00b0c4207141af82c31ad211da196c40100090bae04885e285bf130c29e812926910b0ea6281f483ff14d400241e58a9e04ee1e28334805f0f140ff4005800a0b0c39583d3176216a409d8aa9005e1504a3481e482770cb41b680e50586001439583d317620f0c3c892eb19ae33449ed883f23464f1466740058276122c35c81c90b2a00342d6858d000a28642b9949107a20db414f919f0b0104ee00283d10b56571c09c9491091613e416f81ed28d20dc4293813b05d62d5c51f84a116a10bae0e4888c827700141e885ab2b8e04e4a48836d091604ec30e8d0106ce342216fc00507a216acae3815d224e122c01e81c909f204e4a4882df0a4e4bac389888c85bf0bac975848b007a001427c949106da0b7c09d93b51a02342462981150dc614bc1e081fe85bf4bac245803d0392001427c83d10b56571c09c949105be22321b8c5a706e10b0e1ca800507724fe41b6942305850ee60e58395000a0f64017803d0276138c27f82c307b90e561ca800507720f76a48836c87730034161432da9220012161c2c3065a0e560e78594865b0b0c00283d90b5200bc1cc81cf15820cb40c28aba865b4f7441f91a307b90b0e1a1800507724ed419681cb05860b042c6945b053e313c2548b1085870e549da8b5918aa17740e682c31a050ee600283b903961ae21dcc5ad06860c6c2c084a90f960ee42b3432d800a1c0c1a181cb065a2c8c64785dd191220d4293859e865b00140e98399000a4ed41a1803d16b22c442c68b51278a214442c91a70fc21cd425b8659065a2bf21eed3c5157107fe1a2870303fe2f0c419854f0aa50f4e0d180048787335409d8aa88773160408d87ca876b0ed4378811b0f150ed608986ee872f0e5c7d2842d1f390e5e21a839687373d8c7b58f670aca3c1a1cbc43b1f350e163be904c86db0db43f18005276a30d41c28e9119690e161c28ca5072e32f43f1800510a2469c2348cb70bba072c599439786da1f8c002813b0f2232ea1c2c00506da060c3f1436d953a0db46528005039226d459943718a7251a21b6c1cf15390cc635e9178862f14bc55742f3882e572420a42df957614bc51f42a99052034c2f841d787a6075a138c00d0eb905968ec883f23460aa43f78165109e06d4a48885c82cb09c48ec883f23460aa43f783cd06b208ec1ba89b502ca2172154d3c50c5509c68ec883f234618940dc885d292218ac9e287ee8467091c32e82b30ed10716072856b106e029603d80a5001506ae04b94ea833b1784748885c82831fb4308866c812f1c0c1e2833f0582468c3e281cd0fa21d2418b885d04664e3a005c00b0c4220dc0d5863b075a025ca088862812f002c3a38621035618ec41b819d012e4e542bd895b10a61f242d286a9075a219c1e182750d220d8c1f1837d06fe050435990bb05e61be20a0c69104ea1aa41d18235054e22241548307028106ae1d3858d033a219c00588370c421d1ca6f94570df221441d4835f234e4f6c39986670f8d067600588370c421d1c1ac83cd26020f8c37c8375075a18ec1e6835923b220fc8d181659792256a005d49110ce05940058813073215ec1388903105221643f0819d012e168caa28862833b204c138857b120621448d391d908d21be43e3812902a649f20b2c16510ce002c409857b04e2240c414885110b20d848d387e10df2476416f863b033a0ac435486b30ec20dac1b6866482cb002c1ad882880171aac37c800b0b1a481441f91a304e24f0c433833110c609c40b281c4801706ac005863b075a4d720d5c6ab0df2002c1e887f30c76163490286e5108a1efc1ab886709ce0d8c31f400b80165244433400b84e202b41e88703078a1d2c42888530f7a469c3b689b50cca18fc347834509c216541b887c7022a14bc1c2944f0016038437486f906ba43b48828f930a2a5344097934103550dc64da863f06e21b7c273936d0df21bcc31d4385868a14bc062944f0dd21be21b8c66529720db62498808868f0d8c69343319d221992154c3c9076a1d3a143c7570bf1049645881b0804302b405e88290e5a1d74092802103e6187c01e81cb016607dc31290d126ae1a548654125815a02f4143872d0eba21bc1548701024a0f14198873f0cf202cc73893c50ef2214442991a70eda4db469e92450dbe196439b94b90e5614d41b687228663163438083dd0fbe1f7432c91a30e921a3436542a98b861f3a143c0bd0e5a1d7486881f70e06170a0fbc7030f9d04961cd83a50cf102f605680bd012e) (ReplayFast.packedGroup 6 0x3f1c38785152029004e0e5803d00260f6403d82b88027072c01e806b0bba072c01e806b27f2073c0098a9f158a11a441f91a3278a2b0a009c1cb007a01ac058814f075e07cc0098071080101ae05881cd03e21fa4119881100d613cc3d5406b839e002c0e5803d07b201ac0a4809b014204aa04dc1cb007a04a404d42338e1a0b041a1870d07b2073c0e5945b00d6002c01e84a90f5507c61ec949100d50736058881d014e139a058c0b1039e29ba058c4b10cfa07c45f6823717ee18341198bff039a1eec05892eb182d08de0dc831b16f908ce119867c83e328640f84233a7f207c60dc8b7c83df07bc0f8827d04f23f320f8cf0d04f63c4a0f7cfc91fae0a0c78741e58d2a16ea0ecc23523dd071e0e38b7f0ace2edc3d481d917c251440f78bde83b3159c5db81c716fe1ea41d5946f175a1c0c39681d90d424934a398b9106ba2bbc5cf83ef0742079414f41d98ace2edc0e38b7f075651bc5d68bdf03e22bbc1b1941123ca2e441be858d26ee0a7c4288b9f04b213620e3c14b14ba071c0ec814b14ba08cc1528567176e1ea43ab924d06ba19441f790ce83b3159c5db814b14ba07640e3c1c717bd08ce2b38bb70f522e441e7823329062f82119c567176e052c52e87a904662f7c0e4947315dd08ce32e814b14ba0acc35483a50e5a159c5db8b91079e16348e780990392211c4248aef0f5a1dc48ce836304ba06845cf83ef05b208ca0f8c14b039229720f7c14b14ba1ea43aa836b095a2f320ecc14b14ba0fb45e6849517a9071e2508bd4829707645cf81c7175a0b041e2814b17be08dc5f081ef16fe19741ce83ef17520cfc38187bf0f921db418c82e5289e05c42ac41c782962f7c11b8be103de2dfc32e81c7176e07640668b910d220a9c1ab83ef0d16431c1f581f1218108de0a58bdf03de2dfc0e38bb7082e2e4415380e1057e1ea43aa90ca838f07645cf834903de2dfc0a581c717bd07be053814b0a9e2edc1f48b9107562f842c681d9173e51bc14f8bac83b3052c5ef81d917c207bc5db83a9233e0d74a3780c5076e2eb45c8870326ee214442a91a70f6608dc5bf83298b1a082a11bc691074a08d41538237065107be0ec814b0a9d07663d481ef03b22eda0f7c755005507663d485930aa1071e0ec8bd482971ea42b38bb70eae00ac0a58b7f0f52159c5db8341079a2eb41f48b9128a22f842c6829f173d052e0a581ef038e00ac5db41ef83de1ea20e3c1c70a6d052e3d4814b03df1d5c5db85730aa5052e3d4814b176e15cc5e68591275e1ea20a5c7a903de2e445cf814b09722f820a5c23507921ea43d8814b1799071e3d49473176e1ea42b981c7179915ce5ea81cb091e01f4577456787b2072c1c8855980f62bba2a9cbcd0b2215460e5944115dd153e5ef8be107b21ea42d38685179a263c41f91a30bdd14de0e58aee8a6b003444b80bc8a0b029c3ad413f8da204fa280cc8d097b157425e934d243d0ff62d283cb037247b41fe43918a020e4452e4501836e141215cc01f039e0ae220ac0370a021052299c1b7037255ca297c52f086610b4891452fa28e0f0c88b45018b1e1402296d12d078645a2079c5a702ea03cc24b452b839e2ed2282c1cf176d13fe84b90a3085e42b227dd095086e424a279d3c708d102e60fb80b889cf073c005442b8856190a25fc42b0a6d10f621584be880b10ac20244078856101a211c42b0845107e215841e800b10f400244a7894e001224dc49b0009126624c8004891f123c00244b38a56001221fc4b3000910ee21d80048807100c0024437886e001221ac435000910ce2198004886310c4002442f885e0012216c42d00090ed621f8004819f0ed4067401b8036552a270d03b0f4104160818104892f150424b44b78d8614ca0ecc3bf03b1058e0b19564841f189c10744a5887622520e2c3a9111d067e0e28698823f03ec0cf40138026047a245d2e50019116e1718ab4887318042a841838306034a03ac07501a5105e45c800c87e30ec4ace420f80a2206c10743878c0200720d9c1b3070d0f0e21c8004876714b40024397836219ac605439183722aba19ac1b915590b5e0db8bba857306dc5d9426f8eca002a0a3c147236504ee84186b521cd025e3b5877303a20294340839d012e04ea0e8c7610eba1aa419a413b827616842f0413b907e1dac09d886d23b202f42eb800d001612cc040800482771dcc381833f058220c43dd826f027602f42eb86e909c200343d4800500160b5c0e8426f8e061cb437283a10eba04ec2a7826f0e650abe1d3858d036a1dcc3b5920504df025c41f424b84a217d413c82b90f6e1ed441386a30b89065e11e83ab079e0e4202ec19700b907063e988a50d621adc85f4163855e527209bd2a1039606d452a412f80e601a4011411d82f205cc7b540a780f6029a073c0e7040e03f2053c8a1001a13cc00680a7114249e2053c11d001a029c29f8005007a072c0e0410b8c820012067d0f50d6a421a053c11d00f600f4085800d28a222841d987270b4e4ebc1de87390b9e058c06780fb04da09bc01a80a7026d042e00688a102164a8c08e8d9528a2173c40f410b91420ecc3a28659008a1d04085811d001a16cc1258033031a04bc08383c2849701fc125800d076622843a085b3021604743a2867b10861964022866928a21c9c002807300d201ec01e84e901ce))))) (q (q (q (ReplayFast.packedGroup 6 0x60c32484990bfe07c46ca8bdb00f606d45b541dd8c92126421f81dd001607c6006867083bb192424c83c1087e18042fe85ff03ba2ab40f8939908f6116456891db006202ba0f8cac90b26510425841dd8c9212641e086010bfa17fc0ee873d03e107760fd86470eb618042fe85ff0c8e19242e480a703ba0dcc1bb91f70852126410a807b045e086415882ab17dd086624c81f50dd61ab41a69088842b089c14c41fb8c9212641e086010bfa17fc32385c905c6336405381dd08f6301c1b9837723ee10a40fd811f053907ee24c8c4304ce0a9c0fad09b085a429a0f8cd0f102a0cba0aac1551a1e197c61041eb8932364a0aac65d0cb630520a5c52f020314641c7409388821dec179403b80761644049803d2602524423a40ed836a052a049c03b0a82056425e404387fa0e4201dc55b0076002c980825a807707c40ac83550fca07c477e83b10eba00ec0ac81eb0af2156c2ae85250a3a1c0438387050a7a166c0f080ed0afa566436784830d1a03b477e888302023c64ac483e108f6085404a8e4f06e61a6c08781a125121e0a01dc1f102b204041aa8efd03d60ec4162855b0aba00ec0aa82190eba1c14916851d0a7a166c2be809307c2010c0b441f183e20ec4a5341f192c219120f5c0ad01a607ac4b0831e83d70ec43ac41e58a5215341f941cd801a002a0b0c1d12121030e1e380c30d2a3a4442a88570f661e3414694a902c1067e0da85f2830f10fc52141718a4e14fc085872281e3290c0db8aec80c303c4043925701e201840b89491167905c605680f100c213e45bb92eb16de4f6c41f91a3278a2da2078c0ad0b4e02b407892eb16dd03c60b880ad007a03c40d89301167a1c0c1d494690a4e0ef45bb93db0dc620fc5e291a30672515c1f183d115e503c60cf8b6f023600f4056946902e20ef45bb832f23b220fc8d1819f16de0b4434588490ee2211440586e50b1a0e9c29380e50b22068404a80fd00ca061c23c827716d2367c26083ff094a3a442bb847b1f6e2c6c1f4845701e1067e97580ac830f4bac0984171807a061c58380ab02e1061e5a581b915e6286458d80ad0b520e640c383bf046a2da4748869503ca214442a885901761d8c3d987e123560a1492e83d5060e2cf20b8cb4b03722bcc50c8b1b015a00f4271818701fa02ec5b481e502e1061e5a580ad007a06e457984e314322c6c282859c82e31414583416f8d760cc20b2cee5085e3bda0a7c4ff09f610c400290a0828b10fc24c8a42827f12142438f3a827b180c3008ec6812f025c7a08f4d08623d5204bc0971e7e00147a74097885e10dc7a1406b900e0e3a00ac13f014a01ac0a78165028a0054087813f00d60f3c8ce86a9017a0d8ca0883eb07261b4c37682c1067e1b9409e809682cb005409f80a500d60d640a7821103024cd20a2c06b028900560b2813f002a01ac0db885d06c603141f58d4d012d059609f80a500d60a942b5414f8ad60a940fa4145815a0acc0cf40158a4e05142a0814f014a01ac2b586ed05660a9405e81f5018a0d8c36983eb0dca0cfc00a8096829f05142a080a500d60d6411d856b06ea0a940fa8187127505260e782d6828b01ac07285410c4104fe072806b0c41049e352883a813706dc295406b80d615040358153010203ca038d489291652cca91837306fe01c41c6928280f3163c261942b05d615da038d48907060dfca4581530a8216a402985eb00460524040809123aa12f417d812680d7551403580a500e207ec05682ad0c4901c60c7806a80df059414b406baa8a03944da8252809f013c000900b013601ac03c806f089a4034000900b0e2e1c448099323202901ae0278001201605f4802404f80f201bc226900d0002402c038804f1f8e01e4037844320121134806800120160204111803d1ffe1174028806b0e2e404c3889015064e4b3a027c07900de110c804844d201a186401b80012016013c0a28717202e1fd4809880f097e1c7438884cd200a405498c959f2646403c22e8f6f0d6e0f9426784d7084d01be03c80012016401c0378447201a405c38e85ed0e2e1c448029013202a020428c82231f8e3ffc30d813f1ede0bd46d7900f08be1adc21588210fce5704202413f82e213f2037d009000201e4228814f027e4044242841f0fea203c805808103d61924802817d0e2a1c6c01e84bf202a404c26683f700dd04fe000807908a2402c04081eb0c9240140be87150e3600f480a9013202e1b4409f82650caa0cac72486f4829f189c1138ffe8293022485980d701b904ae24980a1866a296a04dc17b1edd01e6000900b00f210cc804407988520004805862d0c6e4034388901480e31c74802406f8da2484c14786fa800301c429f800080d74eac808848507c900060388001088a4022000c09b00d6401c038900d00fe01bc03c800b014200043f887e725763b140448023248204aa000c6190846107c000849509420b52095c4cb00e201ac8068619083a17b43f887f70fce209421586a909c21adc2568765201e494c0168f6f0206216c29240a1907a002a04dc44b00e301ac806843b086a401c80492f30a2209fc809406b8a0e4024227806b085a401c29c843880d708bc2278507201210b480392f3202611247b7843900d6401417f82dd0a7a1bc2035c44f0a0e4024035842d200d01ae22492f31ede404c117900502de) (ReplayFast.packedGroup 6 0xda42d78aca803b21d452d949115421c0c1e287488027004c52c85a501aa2b240898a9f278621448d3936d27b61b7c5628079151e007c555801314b2002c0da803d06be04a42a3801d0a05044e03c8a8f003e4c0455540d5803e2aac005801314b251dc269401f87b2004c00f40798026296403c81b9155501e603c803d002606d452c4079801601e49758ac480f3002c03c8a9f28fa2b241d0835927ba20fc8d183cd099a0b440098a590a8235344ad80330e02152203cc01314b201e4a2c8ac880f351dc00540138026524454f401381aa2a3c03c803d067a0b040098aab0226002c27c9439159103560098aab00164c0454f8079007a13e456495c502720da42d78ac480f3004c4da8aaa8027004c547800b0b520654a488a9f0676035456481cb007a5224a4581530a8255140b1837306fe0e0ca59952300f21f0456240d5a9222a7c0098a8f031e29fcaa284b08027002c2d481cb007a4fe454f80130a82551418980d514fd004e564800b039600f49fc8a9f0686004c1238163aa8a058c0fd418f801611cc126808728a229ba0a8c17902e63eac2918fea81ab11cc04340c18d0202743ba40b9a1f6437c21890e8816706d442e409987860ed484b40179052005c00586210182002c0e7826b031e19e404c93b90f061ebc0598281078a0b04257839f0c4902ce0e7818f0cf2005406a80b303b2189200bc621001620a40e7801506c202e41ea80171e2e054498f87010c4a02cc10191ca817320a431095451052002c0e780b90c41077637181c6820b002c06f8015017e3cba035c1b90acd00761d4800b042a00740ee806b058e041417c41dd8b1e151427b84eb09ea560a035c06b07524a2c17c82ff06fa0b2430583e70eaa1bd2035c54b0a8e104a00ec215003a077423f804108361804980806a83bb1ff417f401da602077423f8219003a0e1c03542198016163c390800a83bb002c10a82ff09e2077420a421580164bac7ad420f8dc6298a0fdcac31592194c53f41dd8b4e1bfa0dfc1bf078610cc88941bfa23e10b48a141b1801e19320bbc4710231055636481c1015905160a2843b085a452a0a2d129086a444a09ec43f094e0d4208fc257016101760da805c81df06d4340406383fe12cc522405180a220b2012c1ff0dca21ea007c6030bfa17fc32386490b9200940078351094e021c031845f085a11842018429214a40bc8ab8ef1045e089c07d90e520da3d441ed817704f21f5c3ca4063804a191c324800f06a2129c043806300f60182031c22f044e00943238649001e0d4425380870c0617fc2fe860100c603bc24785e7027a03ec0a2811f07d644dc84f902906960f6c1288396827b18042fe813d2132118c767413d902e180c30085fd02aa118c09e8251183d05568138ee7049e307a08fc08701f6051408f91131e8a4264831862700a24e820a2d0d32102414c799862700a209e497781bf1055047e08f904920020f6c12882db072e08540d8411f810e03ec0b580ad02f205cc08f8fd31f02040c1fd9478823f0f6c08f82bb0f6e1ed43c986a31a7256ec811411f84ea09e425b884081df129c899909d222e118c11782271dd6437483280fb07b6189c02892671e91018e324804f8b9210a2007c0630bfa18043238025015a192400780870b2211ec40a86030bfe047c07785b9009e08bc84e8f2721020e2416d82ff0361047e0128647001e03e404340638c8e0094007808701f2192421683c30bfa18043238025001e021c24d847b0c0617fc2e48429009e42a4850822f044e00c43d3908320963f5416d830b03623314acd88a8801f18043238025015a17f49cc845908f6180c2ff86490b92039405480630852047c216807b045e018400781b102aa051485482db2105055680d83fb02f204c47b9414584a211948a4411f8c92191c3008603004a17f423d80ad2b6a018c2e485ff085202a49cc845900f608bc113811f00c2003c0d8814502aa013c84082db21390556128902320323c6c800833d090e09e41074145983e0d2c86984871e65018e2fe86010c8e009430185ff08f602a4056939908b201ec1178061001e06c4031813111261d9a031c3fb0159003e05682ff042a566c00785ce804b192400186030c0217f42ff81dd0e5a018c0a288150faa11ecada809502aa16340fd80251a7a21243b88865021e547c10c82ff06ba0d84154421980f60d9a0fdc4990cba19fa0aac6470bfa18040ee814502aa2054396868482ab192424c81dd00c617f430081450c0611ec9cc85750faa205400185ff0c8e17240c1842923ee01ec117821502aa07c635d86ad03e905562c680951a7a21243b88865021e547c44d8599164d05160a280630c9212641e08cd900f612c2058c0b11809051603181dd0e5a192424c83c10c0618042fe85ff102205140aa83fb045e085403d803d026222ac7dd87670f2d051630185fd10fe08bc8f340638c9212641e0843f1586192421f800b03ba1cb430085fd0c8e20542c8840f0c9210fc24c85fd0c02002c2c8881503ba180c2ff86470b9216e48fb81f1028a08640fd80ff245a4894031851107f6296c56585a528120c0c55041fb887e11ec24c81fb251a089c2168053053621a489c42198dca2a441ae8215ab36467a0fdd1570d5a45720f8d441001507763248499087e17fc0ee81f10016365456841f183ba)) (q (ReplayFast.packedGroup 6 0x42f204ec07d002e00540e688ac80cf019c03ec021015a005c00a81cd02c61b1c43680d100921bc48ec883f234646c42f9404986ba0122037c22f004200540e6875907d60342033c01701dd01260108015039a5032010c015001601bc0da881f00de019c01086a9017a0054005807b002a002c0da83a701a2005c36c85f328ae21448d3936d1a7a1b7c32c80c5109e0bb402480ab0a86399a037c02100ce01f435480bd0b1a0e9c00b87730eea01bc9b68d3d0dbe077432c809d10a21e1412280170ee64db40ee809d10a61db442887851a7a196436f870301a20ea42c682df10da0d140ff8723018a082c1ae919f0c7a01241be815505fa4d5c087908f04aa219204ec017018501be00b80210ee6038441f40678d52008405e83a701a2005c033877303561daa033c0170d52008405e80d1055e019c03780a50d5e538438c406f802e0054005803d06460122033c0170d52008405e80d1055e0304087812100ce538436c40678d52008405e801701a20abc060810f0242476441f91a3023601f400a800b039a515c3f48789013a0504033806e8243005c3548021017a0344157807d002a073438686f10fda515c42891a726da1b7c1a7887881830f2c35480bd002a002c060807b0de103062c683a7002a002c37291d9108a212442587bf0ee2219406087d9058201ec36c40c186de0b9a04ec4c70a7a04849a4840d0da901f622e802101a2005c03e883f23460274052803d036a030c3b9409d8d52008405e858d00fa21243b8883f23460274432810f02c1027622e801701820274a2b86ae82c3008403e88490ee2211c3fd88450eda20fc8d1845d0d5202f400a800b02c2207c00b81b50ee607741bc81c682c3117435480bd0b1a005c0b1803d009206d404e86610ee621949e183450e0605ec2aa944f0e46119c36f83ff087614ec281407d88ba008406886a9017a005c8ec936d27b6491436f807d009222bc33983a906be5082070d1a301874f142f0407d802e1aa401080bd23b20344052803d06522262010c0212602030c00b8015039a008400580cd00fa175c069c0d323b101f60618015039a008400580cd00de01f400a81cd033e3a4442881b5234e476436340c3802a0734010800b019a01bc0708719046a005c3b583cd06ae51bc1ba80c30bb103860b080e1002e36da0b0c0e1002a002c0108323002e03340b0818d0eea1dac069952c831b0054005832309a5058600a800b064600f40e680171159008601080e1802a01f400540d3a3d6067203ec07d001903460b180218be2005e00a800b01a652440b180e103a2034400b818d0042058439f807f03fd06361b2807f076a10cc87d850721d1038600a88910015005e0b19491002a002c06980e106ca00840b081f7002d05860b180150016034c0568a190396213c01e82a303b621aa00bc16301a20054a4881d10016034c05681a30a6a069c00b40e182c6034400a81cd2922074400590f301c201fc0f240e182c6034400a800b01a602b4a4881d1042e14ec070816121d205a6917935f0d990586216843521be43ec979844901d10386261949102c6034400a81cd001605840e88217143201bc070815d0a2a44340fb82a300e6039c13940e1802a002ca4881a30a6a28640e6806f0282058c068816103a2085c10d8fdd01c20c5413d910d26ae441a0b1c01500f6002a0acc48503e903860e8905a817f01ccac44017802a002c50c825f0c49005600a8477039202fc040849a802b00540e489b5017d00563a1801501ca005c310808105f502fe05f886d0e860f448cf86f1017e21b42f9801529221aa405e94e50db102fe0d185c0802b072400a85f3094202b200ac1bb002a0d1c0dd80ad01ca0f441e780df017e038426a8f2c8293181c42141338996487a021c287008504b6040800c82530f0409e8086822705240434111881603240584105801e044a06ad123228e10c48b44033a44a1bdc916400d801a5124a48803300f61882019d53b001b01ec01981110a8214f406a818d2922003445183cd02b253ec43c93350422041206ac35904e20352089c0790ba21932088c15901e601ec005801529220d6c088815900660b34089812901be02fc79484331e5504a60eb82110d8605a4118860f029d044e21f80ac801b1d740068620822305641ad87e480f3003c8fe403380f2169c0c280790a82169c019868b0b2616e2019c03300f301ec088807929220564310835904764cd41d6857f244a044a088d4912602188203cc0790d161fe4a47873901aa1d4c05691c30d3a070206ac00b002e06ea03cc35b01aa01e403d826f002e0f3457482890d15035603c949102b214f406a92250a4250ac38287070ab601ec0898111075a188206ac07902b2092419987050e0e14f406a942b0ab6044403d81138a7a1c14005801502664b4ca6d814e822300343ff812d04dd03560ac87e480f315040ac850080770cb4891403380765102012c00b003a021c3ab9449004a0074043800b0eae0e9c01e81b500f21c0c1a28e7100664e2c0e340338066002a03cc00b0eae294c019c3d127162ba44454025803a021c467800a803f0d2c012401d8026124c1d38d75107e468c32d86a90b16002c00e8491079e007c52d895b28ae06d43808aa1007a169c1ac81110a8205646a680332475007e00595c5027226d4a48803d1542) (q (ReplayFast.packedGroup 6 0x6c2002c09b02c605d40608185062202b400280d301d2035a04dc24d0265025e124823680e304dc075400b840a0f348d040058016096c0a08235041e107400284370265001611a841d041e050403d800b136a01dc0c0800500e2025ca5f819b02c901c611a841d041e05040388141046a083c20e800b00ee0604002816300f626d40e6809b15ae06cc08d80c51531026e0b1814100f6002c0e6818d004900160028fac80ef0504079407181f2053a005c141001605d4021406d81360282005c235083a083c0a0807b0016551411d811302161dda005c06d00ee083c11a841d028201ec00680710302002c3988135029e289415a407180da01dc10780710282000c03d81a90326037c0a681c30d26055c1314071846a10740a0807b001a21f41b0818b29ea01dc0a780710722044c11d810b01aa3eb426e911c82af058c0ab8517029108d60578081002e083e15b818d814a06320fdc1bb056d07ce2c2872e83870e4408982b90476042c196911c81af0ae41c8832d038501c606b8071056903fe41d86a5064902be07f8081015e096c0a081750622058c06080ad002e01ec07481c38d1608ec0e19122815f0504040808b83ba00ec10b807b011608d400a408b8282058c060808102ea0c4405681dd0076085c00b807700f608ec15c81fb0192083ca83808b015e01042b4868a81ff050404081750622077401d821700f6096400a823501fe07cc12340ff8282058c03d81dd0076085c0408015046a0f0c0ba8311018202b400b822d045e03a405a868b2a2e41040c980ff04a5096e0a08175046a010a12cc0810875095e0db8bd884a70e440e18fa909b6451a088c6bd0d76459205ac26d022102be05780b5011a085a126c3b508660f0c8884005849a10bc0028fa4849b3e7421b8f9a83f7020425341f388be0ae2074c507002e058c0a081750a360634056848303e60d8407441f38282058c0ba81810a39064625083508297126424d8086829302940cc91dc82030404009835109423362080c101025b021c2498aac820312b424a8ce68087058c0d8807910bd010629683b50876448a01dc18d002e04040208141019a05d40c081fb2632010c01d80810621010e0a0817502c604040c0851d03f618dc0c5818d014a02b40bd812d100e176c384403b80f606340528149028201ec0c680a5015a005c0098391041e010c11d803a808701ec0c680a5002607ec38080ad002e0284249808700861b8452a883f0b42534a095c149010e04ac00941498572125404d4101820218140a58191031a0294056801702924bc497d41498202005c0a5818d014a02b40f992fa820306440a08193031a029400b8149015a0334129810108a2095a0a5c1410322064c0c680a5002e052406680ad0d16094c0a5817b0fd609342148257813a04cc38d852e84a71b143f580810361052e0c680ad002e1a2c0c881a90282064c052814900f6052c126c10108a1052e056868b0386052a0c8c18d014a005c0a48163028201ec06680ad02ea06441b08081045e0d8c6d78311038608ec891843b22d101060209234841f14cc1078390847712cc1c8409d847610cc04e424988660f0c8494247a2ca0f0c8944099813242b2122c095085108ee870842d21a908de850842d212904ce099910f086a4472099c42d08764502005c1330015010e021800a8127024c0054235a8e6002a119c287001505c60b8800a80e301c4005421b87ee002a10cc7b1001503ce079800a842f4e64005421585e6002a108c4ef0015082e27c800a83f7125c00541f7a75e002a0f6d38700150796204800a83c7157c005417582ea002a0eec5610015076e344800a830b061400541d98bf2002a0ebc8cf0015074e1de800a83a307b400541cd89ca002a0ddd469001506ae390800a835317ac00541a78352002a0d0c32f0015067e1fc800a833b23a4005418f92ca002a0c6d4410015060e5ce800a82ff4e2c005417ba49a002a0b7d2e50015058e2d3800a82c316cc00541558a72002a0a0c541001504f629f800a8253163c00541218a96002a077c751001503862d4800a81a71d5c00540d18eaa002a066c5bf0015030e2de800a818316e400540bd8b6e002a059c5b5001502b62c9800a814b1644005409d8786434a017c02f00c1025633180a70fd501f60b781e280df0cdca2f4067804621cc0a195788093002c97585910e421f0c23e807328bd00be005803d0b22169c39092eb093201245a28d9300ea5244017404980160ef40c18b6515da2dac9ed883f2346515c8d98b37019a2062017c473166d008600592eb001616a401080610602002c01081d300c100860058ced1432311c673802107ee1c841a885790b2633d474883a7022a21443c291a7239a0682010d491195e339c2d08a1904ce05ac6768c4707920ecc0108cf5014e302c1d182350e060d142c381150e9e214442988550f0a1d8c3c087b30342025407e80bb263605fa010c061002e33b41d99491195e0454371802e802f4bac0054015827a04a4009400b81a2005400b800b00420734a894017813a0294024801701a61daa024c04901a1002e033801500160344066807d036a005c3408021015a005c00a81cd0bae1dcc25185e080cf019c03e80170165019e01080ad00ce0a9c00a800b00fe01ba052c1b500f901be01080ad00de00540e6810b0eb2) (ReplayFast.packedGroup 6 0x52446c94157837a513c59b4151829e034c0028d930396005ca4883a719c632a403d949e829f03bc069800516d6072c674414d836a071a09bd15b085a44da09ad49100e104ae2448f3481170ba4098400582c605040dd80050102005c15b40058102022c0a0804102c6141c06681bb0009022e0a0808a81c3446421d915080db040403681350256038466c84a703b20eea070c0e1179604dc25340e181c20f441f580cd1d160eea095ca5b155a082c095413784660eea09ac4b100da073c52d80e1041a063c55080cd01862b2c38183430a4e02b441a8ad080db040403681b502f60d8c01e412b804a2b42036c1a300d904863818834820304ac09a8121007a040422a412b826a040409b812109a50406090803d0256082c0804135826a0644009413794b612b45e5412b825607240a68135010e04dc080c1cb0201053600981c9025700f4090c015024204ac07081db136a04ae00a8121019a04ac068814d00260d4425081b7179505360958135026e095c0434137895a007456841358926125404341338296061c0304123a2a610ec88d411f81c245dc0d6811d06e60dfc07d82f10261047602d816d0139046e0a890e881bf44f42169160811f10ec7f9405b80b6023a050c03d02f2028206cc1790139017e1ea805f035d00d601a8fea80b710ec2168fe880370eac03f822d045e4ad400483ea8023004400d80fb01bd006e02d83e9079e004411e94cf0c52003c06c819724ea552c94f936f04560b3c0fc91f880230eac008920b047a0894134822120aa229a008c3ab01be038c1bd8011045a006a089d11b086a44c2088cf29091207d2084c1ef01f306d45ca40f594d21b22079c46304aa02c2074d027085a40ba06bc0d7085a10ec85140d59dce10b477840c981aa0324231811e81ab3b3c2168ed0808f011c216843b21c502d613d882a815f01cc20c4047a1ae10d48694037806e02bc09e8047028a4d840e04047806e02bc354813d045e01e493f81b1008e18b4a4780b5019342942169098816b1ad41e9870f230502be05780378872070409e803708321aa48fb40af827a02bc0e086bb0d6e425c2169361214502be354927f036218b40f840a1807a05cc0be8f6901421114227844b00fe02bc75a8d6501ea004a057c4b50735028601e8173014202bc7b340a1807a05f40b98f690126028421d85070239024e01b8092815f10d4216811d14fa3d92050c1731ec9027604e843508763e6a04ecfa5085a3e7204ccf81085a3e0a04bc04102820114017407b869a0d14654405783064a3c1f18e7f29b501060208163002e07ea020c0cd00f6027402080fb03da0024064835100ae025c35d81be80af4d1c02b404180f6015c02085070169015e03d8041013a026405080fb019a07b402b40a19eaa10ec7a0405780120444050404181d2058c05782030176015c04d8633053601ec04c8279013a03540dd8017015a0254ab08261008231a43718c7081d3015c07940a181920d4202bc09d036201ec0578203017602743168629012e0a6c792805718ca1ad48a2842d224101ee04e807b014102be05780e907860ed421990610a0e4172074c227244a026a057c0af01d210ec07c922520e503e628380ae81d302bc912905e815f027404d80e9015e417a074c09b013a10b40579068816b3d042168f4c8133026421d9094813b02d40ee80cd0d8a085c03d803d03fe027205ac0b501ab058c06040b5819a026c02c80a500120dc204ec1dd042e033406986c30a0e027411680b4813b03ec04b8227045e0a6c792809d07b631042478c42815f18bc0d840438986010a050c1ff005d020e23786e301d9011601085ce807718b40d84035885a3f92010c1cb0041002601d80350166196400180450a1e02bc3d38009177d017e1ea815b09d900ee02f803b0079017e3dc805f01de1b14069803502c202cc041815501aa072c17180a119b61b8c073860526320b4a050c08300be034c07780350166058436287b903960b8c06a81550a4e196400180a127a602bc06587a5025d039e073843b085a453a073d117086a44b2050c58901da1b8c0f9832d108a211c40587fb03d2137c08785570142119a06bd097086a424a06ac659008a000c057850c814302840b6846101cd0286230808f9fbe10d47f0408380be00d40b080d302d601c49e981af07ae0a2a02fc015006a05840598003015e1e940aa814128f200d40a0803d0166058400180af0f4a017c07e81ad01d60344084868680bf00d40598161000602bc3d2812f0142017c01a80d701f6050401e8155084202cc0b08003015e196402285770196023c06a80d10d0e399c1d588390ade0f7c074808301cf3e7421a8f9a81ab03ac01e40af86120f745df401b8036100202fc245000600d4059816100be016401a8141245a1fac068807080bf06549e981af00be0f5c9a9850c8107224c1e088aa806b00d406980d10fd610a401a80d301a21fac0d88082806b00d4073801481071ee404d403581ce1ee436280ef0d82026c20e80af0136016400b8083251a4cec01a8429244a531cab080d50082399c1458eb32501039e3dc80f90d8a03bc03d803d013601640ba8429269a531c0b1851f08ea057403980e681f31ee404a80a101e710a404d40eb8bbe048a074c42d0876047487140d780e640e206ad23306e647fa050c6c5012a)))) (q (q (ReplayFast.packedGroup 6 0xac01486c10082002403680510cee034c077815501ae0014025824f15f606e41ed8adf2922013a028c15702c1012e0138001005600a403686c102ae009c00080d70d5203940b08165049e1192014c027000201a40148041005603f400180b300e605540b180050d9211ec3cc803d0a1e15dc083811c80030004117802b0d8a1b0c354802701ca014407d804b00da123c0a780530bea04441ed8251057a1edc41387932662452488a40539ea212248aa4051800208b401580d30d8a009c23d826d01920144128824f01a90146013847b031e02c2000c22d0056034c362802700820004074805101f6014c23d826d016203cc22f8ec680a703a412a836d085a3b1a028c6c31e3a01b2027c52716062be40908b08804f009c020877b00e60852013c041004e058c00180730ae201bc17084cb014604ba013c04100064bcc0b181a100e6013c0528051000a052418e80530efa02bc37385cd00b20154354848b01a61b240a6868d04ea01f423e80fd0aea02ec14881590c120a54118808b059647c42928139004e020c0028147038e1b8c57a402780ca009a03ec46b264e05dc1c0838b27a9019607284351de640cc12190a8804f039485c903d22ea3bec013871e80ab058c001804f00e6052402980af00aa01660b194910286201202ac0510006058c027807300824bcc18e80530efa02bc0c585cb0b92010400281630292029429881d30d3a070402a8525100e4c04262812e80ab001402a924b0f3648840e280c1024a3edc21a8fa880a70554020404f8082055402780ae80a301040aa80be809701b401dc13f0256439a01ac89f006205b47d0843b1f6d00c67f8843b1fc500b60028131023a039c44f912702ba081a015c0cd00fe001c289802d07fe10b4091802b044e41c2015c0070a2a01cc289802d085a0ffc091822d206a05fc8b180350d5242ac00280e50056457c35f813708be092c0188f52805710b4003822d206a0ffc117924b005603fc7d54035885a42ac1ff8123000e00140d8822f24fe184c317802b00e6457c838924b04f60c3410481271f5500b60038513006a00b40894035805a001c28980350062039488d909f1e96012c243803b0976200492d8515084a188c89f403b8d521ad493f913a806b001c289845d091e29f488d8515227e08bc015822720ce0c34028403182fe001c04f800503c6012401e8031087610b48a9803502f201cc9258faa806305fc003809f000a078c02482b7007a00c40bc807324963e8a018d11b086a00c4898403587fe0334227822f005743a421690de800f01dc0ad802b00ee0334016800702da05cc01a822f0076016499e808e807701dc08e817f010100d67cc90df267610b402c811a805700d4044915900fa02240f1804101f60124001803500ca1434056802d0076014c2e3802a811f3e8c21d8fb880a700ec02987eb0851022601a8005005a4f4c0b181a1007a022401d80eb005700140bf8163034200f40fb80ad00560faa044c05902d100ae0158651113e104203ec5070d9900d6002802d000e058c01a8151024605cc11790e8806b058c0bf8005005a000c00381f703c606842ae8563015a00f40b681730a4a00d404e80b927fe08441ae80df00fa1b34318808314321b6a03ec02d000e00140b181a1007a05b40b981f7006a158c00181e3013a08440bf80b906ba014c0568687023e03aa029c07d0d9e025a01ac42d006308bc86f402d82c605fc0d082b6800f00b47f281e5006218040038feb08663fbc0bf9268800f00c40f2802d1fca48bc003817f2b1100c60f2802d1fca3fcc21a83b51fd63fbc97985111ff61c2c7fe402d806200b41ff8034806306340c88101005a192c0c883c301263fba016c053006200b2029cff31d8603dc7ed40319fe61af47ed402d811e3fcc0c9802d096a014a016c1931fe617b4047845d087a200c3f38407005a3db47f9803100a73c5406d8feb088a0332018c03101f6014c04494bf034e03720c9c08f031a039404780cd088a04040368feb090e12d478a40f78d7a03dc2524191819a0ffc0c8808f006b141c01a41919fb60394222844f1fd63fcc2b286bd1e2a129407d8ec2812705040c880931fca023c7ed85111ffa0164946822f044e3b0c7ee83331f9e03dc230830d153d06467f58035086a29f47f9418f891e01b2012c0a5004a2a9a0c6c163027a06720c5c141030f00bc0f585ce830b1aec1254181885a10d48124165a35a3d74888409b813605040b241758a1e04720b5cf4f08763cfa0b2c1df06ca011a0b0ceef08763b82028d315261201420acc2931a91055e2168485086a44aa0a7c42d090a121c7a3411182b204420a6c3950ada49a2078c3a707320b8a060c89300c10206a68933a80ef020403b406d829a05840a780c101e205340e8806c82a3068401e40f1800a0534078814d039222020a6c0c102ae05940b0817502a2338c448814c82a305d40b5816502c20544002813d03020ce41a2817b0bd2364a0c0c11502a2149c0608005119a06046748d0f02f60cb47d181b502620bbc9d28bda8303045437193db07ea21140bec80b087607a20bac1cb02c105ae06080ad03ed0596060817e82c30014060815b807a055e05281f682a30304066414f8396072455640c1829e034c0028151007a2d140528163002e03045b285270dc611a4422876d02ae) (ReplayFast.packedGroup 6 0xbc020800100d248bc289803326be033c00d85ce801f01040158001085201cc034922f0a2600cc00180b302c64cbc284857726be001407286a90d92122c036865908da03f405d800f08b600441a6925e802303c401c8028801f058c020848b01e201a4000935f245e1b2432c806d0d52144c0198011005200c4034800126be48bc364865900da01040aa8513004e001469e883f23460084371800e8063000403480410a2600cc002834d06862be43c38b0c802301a4000935f245e1b2432c81630916001450c801100720d341a188c2802301a4000935f245e1b2432c806d0082055428980270a4e001469e883f234600843718035001f00c40b993c516610026020802b0166000c00081630852174c274801900d201cc99785090aee144c002833900120d741098353021a17dc087800f0cb211b407e80bb00221aa4245806d01e200a450c8037007200ec02081550a4e001401a8b46807701040aa8527006a03b201cc037143201040aa8527006a01aa01bca1901ca116c002846f0c6900a6078804102aa149c34f8029006e00d40e5802b00060104059816300d201cc0008429265e14242bb845302aa4d7c9178005113a014a01bc1cb008200140278787162d00d637193dd0b0a21140be821c805301040aa852701ca0b8c69e858d107e211442491a310161db43b8886500421b8c0f484a50e4900869e28caa802300241ae83530022006e002802f00422864002802f00d200049af922f008214440858499039632a4133877e802300140c3400f80d20004015837107e21d6a004c041005600040b18429003214240aa80690a2648bc0398027000a1314a47813106ca019c06981d3006a00ba000c011015a1c9c00080090362003c2e9816300e601a4997801b005203f43c794ad040d00a60b18073001e004400d805f014e02b439380fb016e00dc9e9401b8012000400881b1001e02540c1800501d600ba008c009045e010400080090362003c04a85d3000a00bc0138163000600441f58e190166006c01c80fd0f1e15dc28784cb0b8e0174014815528f2028201cc00f0012004400d804107d602cc70c8003000206c404a862f24fe0014017802701ca03ec893805d064200a4042808d02e6143c7888fcb018e3fd2014d0d9085a4392008c0010eb600aa007c1630002002400781b10ba649fc013802908f603f41178011007201cc002802f093200ec09d842d21021ad486d401183a60044341403b82c600146c9805f00f500e60048001005208bc0b181a101fa009c23d81b1000a00bc01c824101a2011201cc0a70eb600468f383d1002100a601c8029000602a405180010012029422e81b10c5e01e4013816301ca00ec03480fb025e4cbc265857708da011c0818524808f011c2168f711ef63e7c0c28f08808f3df47d38f73030a3c2a01dc009000206c4317927f00f20014017802702c608bc07d812f022202640818333035a079c0da8baa807300240028001005e009c01c8179045e420c2169080807300a400180a90146029400480010362175493f8005005e009c0b1822f00d203ec097932f099615dc236810f014a05e401d83d303fa072c1dc805719cd00a61168009800a000401780270082055401580730166000c014924b01b20274023800906a600dc0a1811501d900de02080050032066496c850f019600b604680fc801300b4013804102aa0014014807324960274285802b000600040b180c1013600dc3cd8149001100b60138041000a00040178155005201cc92580d9008e058c0e9835d0d1600b2014c027000a0004017804100b605cc023811d00e605540b18131020e0d742928701005228642e781711062468c8f48d928053009c0028001005e010402d8173008e055408e813106ba01140008163004e01040158005005e04740398155020e149402d8173008e04c41a993050e020d74a3c801900d2035c0e08171009220c41bd91a3023e01d415382ab0955000601381630082149c002800101ae0554015807300d203bc069802901f60124025816b00721f540518239009a0144292805b0e0206945738aef15ea0f6c41a40518002009c01580d3008200a401c800500e603ec0518239009a012c28a879b01c21c0c4618b30809b01040008027005601cc01480fb0072028c11c80d301de03c40348189009202cc8cb87d5009605ac0a286c902aa035c35481630a4e039404180ed08de039c9ee9561108a1a9c3b68275009a040c06c809d008e1c9408b822904461c7c8018481204501363458525054252c201cc027000200a407d802b00060104059806902aa058c002803d009a1e940978871033200e40ba404d800200a40158069009203d2025c001004e00a407d8435085a3d0c243806c8093000c02080b302c60024236811880530004013802b00521b040368157009210ec01380010096087c01580290d82012430a804101ae08a402383db0d52039482e9115016a09ec02682bb00b61ed428a86a3064a4462024c0410002009c01580d7009608a402383db043e00a4004804908b204bc36086a901ca41ac8a6958b04f6013415d805b0f6a14540ae86a3064a0c3a025c04b004e000401580290d8201b402886a901ca060481684a52045014e01380050b421d2c4288855234e1dbc029869502ae1232029cb1727ba2c72025c0270002)) (q (ReplayFast.packedGroup 5 0x21a007c0cd027a000400480030029003600180130926021a005c0090002002c001812d0025002e005816300120f640a081da801712c4001c1630376000c0058155028204f4a4881cb001200041ec82c3010e290c51d94d5279e0082005c0010282000c1ec8070800f058c0dd4003814a06ac008949100020044001800d00e1000e0048001010e003c09e80030216001c068800b001204f41ab810502aa4c0400080050f46005a005c16302aa04f40af81670a2a142c0a4802300020344002883900321e8c0058016803300241ab83cd07520b142d8803f070a08fc97e8216802f000400292810d1604c47db400b80020024068800524fe134498081d5250204c42488fc0800f00040048155027a00144b080070a2a04c43d18fb9036218bc005400f82c6029405e800900025244043800501a2003c5258a330b1a290c8d88851234e48149808a38801f002400080d12922021c10d810b03fe4c0400b835700020014875800f110d005e000834b036a2942008c0110036000400483d1041600140438017154e28ec2c6821b0216007c8cf8a88802f02940d5820b0b8e04e40028017004a000400c4025801200040a5401995a20064521402180120004043810b0e06018c391401b8022006c0a98076803700240008a9b043628f400b8aaf0766021c55691bd10a61db400480011536021c161810b093d00661b48aca8023001410d80090002052c4408132801f0024021400b86ae002a004c009000a00640088009001e001400d82190775006e0e48b308033075ca4892a08023073c004c001001e00440048a9b000a072c51d400982c6000400780110012034c01280c28023000400281d70269003e0b18001001e034c0bd8009018604a43288005033e158c1ae81e3042213240b18005001e034c06180a50775003e00881cf001d00460b18001001e0d0c0048005002200f452581bb0a4e1c0c41a8155148900460e5800f80020c140048005001e28f4161845b002e0c5c55786e30e062f12007c009000a07245a68017168e12749e2806c8013058c0b7400180fe00ac0018041016601a4039800102c610a4284932f0aee0024097809100590026020802b000210a42e981550a26000c0598163003213a400480a703c21d6c05585c707d20dea004c041005602cc001800102c610a42e984e900321724284815500d24d7c9128513245e01cc002800904620804109810d021e0bdc00780d303a6171c062802f1e7a038c0e0801101f221840da81c70dc62f9a008c005005e01a4000935f244a010428981730211003e00080690082144c0198005001e00bc008807b09324982008c005001e) (q (ReplayFast.packedGroup 1 0x24003813d0001001e0018005000e00f2004c00900c1000621f800080070724000c0090002002c00780d1000600345684003800200240058003003a) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35086 : (runProg 6 (evenMask 217) (s35086,get4 s35086 0) p35086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z7491,(R u1 Z3 1)⟩,⟨Z934,Z4614,Z934,Z934⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),Z4014,(R Z7633 u88 88),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1161,(R Z4818 u103 103),Z1161,Z1161⟩,⟨(R Z1976 u104 104),Z5603,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2781,Z6636,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),Z4212,Z7725,(R u1 Z408 1)⟩,⟨Z1358,(R Z4958 u103 103),Z1358,Z1358⟩,⟨Z2185,Z5770,Z2185,Z2185⟩,⟨Z2999,(R Z7033 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z593 68),Z4434,(R Z7841 u64 64),(R u68 Z593 68)⟩,⟨(R u93 Z1491 93),Z5217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6158,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3434,(R Z7228 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,Z7520,(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),Z4668,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,(R Z5486 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2588 49),(R Z6474 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z4055,(R Z7653 u88 88),Z276⟩,⟨Z1200,(R Z4841 u103 103),Z1200,Z1200⟩,⟨(R u40 Z2040 40),Z5645,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2836 u103 103),(R Z6688 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z489,Z4240,Z7750,Z489⟩,⟨Z1391,Z4980,Z1391,Z1391⟩,⟨(R u107 Z2239 107),Z5845,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7095 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4494,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),Z5242,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6230 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3501,Z7254,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7559,(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z4742,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z5533,Z1846,Z1846⟩,⟨(R u60 Z2645 60),Z6524,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z310,Z4086,(R Z7679 u88 88),Z310⟩,⟨(R u29 Z1255 29),Z4866,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5676,Z2083,Z2083⟩,⟨Z2868,(R Z6916 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z529,Z4343,Z7776,Z529⟩,⟨Z1419,Z5002,Z1419,Z1419⟩,⟨(R u107 Z2275 107),Z6066,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3207,Z7130,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z784 16),Z4528,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1564 29),(R Z5269 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6292 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3569,Z7287,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,Z7591,(R u65 Z128 65)⟩,⟨Z1120,Z4780,Z1120,Z1120⟩,⟨(R u40 Z1937 40),(R Z5559 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2754,(R Z6566 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u103 103),Z4114,Z7698,(R Z351 u103 103)⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨Z2158,Z5723,Z2158,Z2158⟩,⟨(R u60 Z2950 60),Z6992,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z555,Z4386,(R Z7795 u64 64),Z555⟩,⟨(R u84 Z1453 84),Z5025,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2316 109),Z6114,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z5296,Z1645,Z1645⟩,⟨(R u113 Z2518 113),Z6390,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z7356,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7503 u88 88),(R u65 Z20 65)⟩,⟨(R Z958 u20 20),(R Z4631 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4020 u103 103),(R Z7638 u88 88),(R u65 Z221 65)⟩,⟨Z1172,Z4826,Z1172,Z1172⟩,⟨(R u40 Z1987 40),Z5610,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2785,(R Z6652 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z4219,Z7730,(R u65 Z446 65)⟩,⟨Z1363,Z4964,Z1363,Z1363⟩,⟨(R u107 Z2217 107),Z5784,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7043,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4444,Z7846,Z601⟩,⟨(R u93 Z1495 93),Z5223,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R Z6186 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,(R Z7235 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7530 u64 64),(R u1 Z42 1)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4703,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1814 u103 103),Z5510,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6482 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z4066,(R Z7657 u88 88),Z286⟩,⟨Z1209,Z4849,Z1209,Z1209⟩,⟨(R u40 Z2044 40),(R Z5655 u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2840,Z6704,Z2840,Z2840⟩⟩,⟨⟨Z501,Z4314,Z7754,Z501⟩,⟨Z1400,Z4984,Z1400,Z1400⟩,⟨(R u60 Z2254 60),Z6034,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7109 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z767,Z4506,Z767,Z767⟩,⟨(R u93 Z1527 93),Z5248,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z6246 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,Z7262,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R Z7568 u88 88),(R u1 Z100 1)⟩,⟨Z1096,Z4747,Z1096,Z1096⟩,⟨Z1858,Z5540,Z1858,Z1858⟩,⟨(R u84 Z2670 84),Z6534,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z325,(R Z4091 u103 103),(R Z7683 u88 88),Z325⟩,⟨(R u93 Z1287 93),Z4874,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2121 107) 109),Z5698,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6950,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z539,Z4354,(R Z7781 u64 64),Z539⟩,⟨(R u60 Z1426 60),Z5007,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2283,Z6078,Z2283,Z2283⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7134,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4538,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5275,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6356 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z7320 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3992,Z7598,(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1142 u88 88),Z4801,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z5568,Z1956,Z1956⟩,⟨Z2769,Z6578,Z2769,Z2769⟩⟩,⟨⟨Z356,Z4196,(R Z7704 u64 64),Z356⟩,⟨Z1336,Z4927,Z1336,Z1336⟩,⟨Z2162,(R Z5730 u103 103),Z2162,Z2162⟩,⟨(R u60 Z2962 60),Z6997,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z559,Z4394,Z7820,Z559⟩,⟨(R u29 Z1470 29),(R Z5032 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z6122 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z7181,Z3327,Z3327⟩⟩,⟨⟨Z901,Z4583,Z901,Z901⟩,⟨(R (R Z1656 u80 80) u88 88),Z5420,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6402 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,Z7364,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7508 u88 88),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),(R Z4642 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1757,Z5468,Z1757,Z1757⟩,⟨Z2574,(R Z6454 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z4031,(R (R Z7642 u64 64) u88 88),(R u65 Z233 65)⟩,⟨Z1190,(R Z4830 u103 103),Z1190,Z1190⟩,⟨(R u40 Z2032 40),Z5618,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z2796 63),Z6662,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4224 u103 103),Z7735,(R u14 Z465 14)⟩,⟨Z1374,Z4969,Z1374,Z1374⟩,⟨(R u107 Z2223 107),Z5797,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u60 Z3060 60),Z7063,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u68 Z611 68),Z4454,(R Z7850 u64 64),(R u68 Z611 68)⟩,⟨(R u93 Z1499 93),Z5228,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6196,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,Z7243,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,Z7535,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4716,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1821,Z5517,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4074,(R Z7669 u88 88),(R Z295 u78 78)⟩,⟨Z1216,Z4854,Z1216,Z1216⟩,⟨(R u40 Z2048 40),Z5661,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u40 Z2846 40),(R Z6712 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z508 u78 78),Z4326,(R Z7758 u64 64),(R Z508 u78 78)⟩,⟨Z1409,Z4991,Z1409,Z1409⟩,⟨(R u60 Z2259 60),Z6050,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7116 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4518,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z5258,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6260,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3538,Z7274,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7576 u88 88),(R u1 Z104 1)⟩,⟨Z1108,Z4771,Z1108,Z1108⟩,⟨(R Z1865 u104 104),Z5546,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4096,(R (R Z7687 u64 64) u88 88),Z332⟩,⟨Z1307,(R Z4881 u103 103),Z1307,Z1307⟩,⟨Z2144,Z5710,Z2144,Z2144⟩,⟨(R u113 Z2921 113),(R Z6973 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,Z4370,Z7785,Z544⟩,⟨Z1440,(R Z5013 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6086,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3304,Z7140,Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4548,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1582 93),Z5281,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R Z7332 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4000,(R Z7604 u64 64),(R u68 Z178 68)⟩,⟨Z1146,(R Z4805 u103 103),Z1146,Z1146⟩,⟨Z1968,Z5582,Z1968,Z1968⟩,⟨Z2773,Z6586,Z2773,Z2773⟩⟩,⟨⟨(R u40 Z363 40),Z4202,Z7716,(R u40 Z363 40)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z2170,Z5743,Z2170,Z2170⟩,⟨Z2990,Z7004,Z2990,Z2990⟩⟩,⟨⟨Z569,Z4404,Z7830,Z569⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5040,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2324 109),Z6134,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩,⟨⟨(R Z907 u20 20),(R Z4592 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5426,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6412,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,Z7385,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7512,(R u65 Z28 65)⟩,⟨Z980,Z4656,Z980,Z980⟩,⟨Z1762,Z5476,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R Z6466 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4042,(R Z7647 u88 88),(R u14 Z261 14)⟩,⟨(R Z1196 u88 88),Z4836,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2036 40),(R Z5628 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2817,Z6674,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z476 14),Z4235,Z7739,(R u14 Z476 14)⟩,⟨Z1383,Z4974,Z1383,Z1383⟩,⟨(R u107 Z2235 107),Z5812,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3067 60),(R Z7083 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4482 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5236,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2363 109),Z6212,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R Z7247 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7552,(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),Z4738,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 Z1829 40),(R Z5524 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2616 113),Z6500,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4080,(R Z7675 u88 88),(R Z299 u78 78)⟩,⟨(R Z1224 u20 20),(R Z4860 u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2053 40),Z5667,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2853,Z6907,Z2853,Z2853⟩⟩,⟨⟨Z512,Z4336,Z7763,Z512⟩,⟨Z1413,Z4995,Z1413,Z1413⟩,⟨(R u107 Z2269 107),Z6058,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3195,Z7122,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4523 u103 103),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1554 29),Z5263,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6276,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3547,(R Z7282 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,Z7586,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z4775,Z1116,Z1116⟩,⟨(R u109 Z1906 109),Z5552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6554,Z2734,Z2734⟩⟩,⟨⟨Z347,Z4104,Z7692,Z347⟩,⟨Z1321,Z4894,Z1321,Z1321⟩,⟨Z2150,(R Z5717 u103 103),Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z6980 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4379,Z7789,(R u107 Z548 107)⟩,⟨Z1445,Z5019,Z1445,Z1445⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6096,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7155,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z5288 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6380,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R Z7341 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4007,Z7625,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1154,Z4814,Z1154,Z1154⟩,⟨(R Z1972 u104 104),Z5594,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2777,(R Z6600 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4207,Z7721,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1354,Z4954,Z1354,Z1354⟩,⟨Z2178,Z5757,Z2178,Z2178⟩,⟨(R Z2995 u124 124),Z7017,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4422,(R Z7836 u64 64),(R u16 Z577 16)⟩,⟨(R u93 Z1487 93),Z5208,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6150,Z2329,Z2329⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z923 84),Z4604,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R Z7394 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,Z7492,(R u1 Z8 1)⟩,⟨Z936,Z4615,Z936,Z936⟩,⟨Z1725,Z5454,Z1725,Z1725⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u68 Z189 68),Z4016,(R Z7634 u88 88),(R u68 Z189 68)⟩,⟨Z1167,Z4821,Z1167,Z1167⟩,⟨(R u40 Z1978 40),Z5604,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2782,Z6640,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),Z4213,Z7727,(R u65 Z434 65)⟩,⟨Z1359,Z4959,Z1359,Z1359⟩,⟨Z2186,Z5772,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7035 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z595,(R Z4438 u103 103),Z7843,Z595⟩,⟨(R u93 Z1492 93),Z5218,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6178,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R Z7229 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,Z7522,(R u65 Z34 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z4694,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1789 u43 43),Z5489,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2589 49),(R Z6476 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,Z4056,(R Z7654 u88 88),Z277⟩,⟨Z1203,Z4844,Z1203,Z1203⟩,⟨(R u40 Z2041 40),Z5648,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6692,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z495,Z4246,Z7751,Z495⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z5848,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7097,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z724,Z4495,Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5243,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2397 45),(R Z6232 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,(R Z7256 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7563 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z4743 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1848 68),(R Z5534 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2651 u20 20),Z6528,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z320,Z4087,(R Z7680 u88 88),Z320⟩,⟨(R u29 Z1261 29),(R Z4868 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z5682 u103 103),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2871,(R Z6931 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z534 u43 43),Z4344,Z7777,(R Z534 u43 43)⟩,⟨(R u60 Z1420 60),Z5003,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2277 107),Z6068,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3208,Z7131,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z785 16),Z4534,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1565 29),Z5270,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,(R Z7289 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,Z7592,(R u65 Z129 65)⟩,⟨Z1121,Z4782,Z1121,Z1121⟩,⟨(R u40 Z1940 40),(R Z5561 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2757,(R Z6568 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u103 103),Z4115,Z7699,(R Z352 u103 103)⟩,⟨Z1329,Z4924,Z1329,Z1329⟩,⟨Z2159,(R Z5725 u103 103),Z2159,Z2159⟩,⟨(R u60 Z2958 60),Z6994,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4388,(R Z7796 u64 64),(R u107 Z556 107)⟩,⟨(R u84 Z1456 84),Z5027,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2317 109),Z6116,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R Z7176 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4574,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5303,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6392,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,Z7359,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7505 u88 88),(R u65 Z21 65)⟩,⟨(R Z959 u20 20),(R Z4632 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,Z5460,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z6448 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4023,(R Z7639 u88 88),(R u65 Z226 65)⟩,⟨Z1173,Z4827,Z1173,Z1173⟩,⟨Z1996,Z5612,Z1996,Z1996⟩,⟨Z2786,Z6654,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z447 65),Z4220,(R Z7731 u64 64),(R u65 Z447 65)⟩,⟨Z1368,Z4966,Z1368,Z1368⟩,⟨(R u107 Z2219 107),(R Z5791 u103 103),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u60 Z3054 60),Z7044,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u68 Z605 68),Z4450,(R Z7847 u64 64),(R u68 Z605 68)⟩,⟨(R u93 Z1496 93),Z5224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6188 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3460,(R Z7236 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7532,(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z4704,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z5512,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z6484 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z4068,(R (R Z7659 u64 64) u88 88),Z289⟩,⟨Z1210,Z4850,Z1210,Z1210⟩,⟨(R u40 Z2045 40),Z5656,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2841,(R Z6706 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z505,Z4316,Z7755,Z505⟩,⟨Z1406,Z4986,Z1406,Z1406⟩,⟨(R u60 Z2256 60),Z6036,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7111 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),Z4507,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5250 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6248 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3528,(R Z7264 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R Z7569 u88 88),(R u1 Z101 1)⟩,⟨Z1098,Z4749,Z1098,Z1098⟩,⟨(R u68 Z1859 68),Z5542,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u84 Z2673 84),Z6536,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z328,(R Z4092 u103 103),(R (R Z7684 u64 64) u88 88),Z328⟩,⟨(R u93 Z1292 93),(R Z4876 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2122 107) 109),Z5700,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6952,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z541,Z4356,Z7782,Z541⟩,⟨(R u60 Z1429 60),Z5008,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,Z6080,Z2286,Z2286⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7136 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4539,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5277 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z6360,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,Z7327,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3994,Z7599,(R u68 Z174 68)⟩,⟨(R Z1143 u88 88),Z4802,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z5570,Z1957,Z1957⟩,⟨Z2770,Z6580,Z2770,Z2770⟩⟩,⟨⟨(R u40 Z357 40),Z4198,Z7712,(R u40 Z357 40)⟩,⟨Z1337,Z4928,Z1337,Z1337⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨Z2965,Z6998,Z2965,Z2965⟩⟩,⟨⟨Z565,Z4395,Z7821,Z565⟩,⟨(R u29 Z1473 29),(R Z5034 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6124 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z7182,Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),Z4584,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5421,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6404 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R Z7369 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7509 u88 88),(R u65 Z25 65)⟩,⟨(R u84 Z969 84),(R Z4643 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1759,Z5469,Z1759,Z1759⟩,⟨Z2575,(R Z6456 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z244,Z4032,(R Z7643 u88 88),Z244⟩,⟨Z1193,Z4831,Z1193,Z1193⟩,⟨(R u40 Z2033 40),Z5620,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2797,Z6664,Z2797,Z2797⟩⟩,⟨⟨(R u14 Z471 14),Z4227,Z7736,(R u14 Z471 14)⟩,⟨Z1375,Z4970,Z1375,Z1375⟩,⟨(R u107 Z2224 107),Z5798,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u60 Z3061 60),Z7064,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4462,(R Z7851 u64 64),(R Z614 u80 80)⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6198,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,Z7244,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,Z7536,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1042,Z4734,Z1042,Z1042⟩,⟨(R u40 Z1823 40),Z5521,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2613 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,Z4075,(R Z7671 u88 88),Z296⟩,⟨Z1217,Z4855,Z1217,Z1217⟩,⟨(R u40 Z2049 40),Z5663,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2847,(R Z6889 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z509,Z4330,Z7760,Z509⟩,⟨Z1410,Z4992,Z1410,Z1410⟩,⟨(R u60 Z2261 60),Z6052,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7118,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z776,Z4519,Z776,Z776⟩,⟨(R u93 Z1535 93),Z5259,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2467,Z6268,Z2467,Z2467⟩,⟨Z3540,Z7275,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,Z7578,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1109,Z4772,Z1109,Z1109⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6548,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4101,Z7688,Z334⟩,⟨Z1309,Z4884,Z1309,Z1309⟩,⟨Z2145,Z5712,Z2145,Z2145⟩,⟨(R u113 Z2927 113),(R Z6975 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4374,(R Z7786 u64 64),(R u107 Z545 107)⟩,⟨(R u84 Z1441 84),Z5014,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2302 45),Z6088,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3305,(R Z7144 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4554,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1590 93),Z5283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6368,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R Z7333 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4002,Z7612,(R u84 (R u68 Z179 68) 84)⟩,⟨(R Z1147 u88 88),Z4808,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z5587,Z1969,Z1969⟩,⟨Z2774,Z6588,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z367 16),Z4203,(R Z7717 u64 64),(R u16 Z367 16)⟩,⟨Z1348,Z4933,Z1348,Z1348⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨Z2991,Z7006,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z571 16),Z4406,Z7833,(R u16 Z571 16)⟩,⟨(R u93 Z1484 93),Z5047,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6136,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7206,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z920 84),Z4595,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5427,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6414,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3645,(R Z7387 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,Z7513,(R u65 Z29 65)⟩,⟨Z988,Z4659,Z988,Z988⟩,⟨Z1763,Z5477,Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R Z6468 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4043,(R Z7648 u88 88),(R u14 Z262 14)⟩,⟨(R Z1197 u88 88),Z4838,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2037 40),Z5633,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2820,Z6676,Z2820,Z2820⟩⟩,⟨⟨(R u14 Z478 14),Z4236,(R Z7740 u64 64),(R u14 Z478 14)⟩,⟨Z1384,Z4975,Z1384,Z1384⟩,⟨(R u107 Z2236 107),(R Z5819 u103 103),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3068 60),Z7085,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4483 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1504 29),Z5237,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2381 u78 78),Z6214,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3496,Z7248,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7553,(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),Z4739,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1830 40),Z5527,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2617 113),Z6508,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4082,(R Z7676 u88 88),Z300⟩,⟨(R Z1226 u20 20),Z4861,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2054 40),Z5668,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u40 Z2856 40),Z6908,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z513,(R Z4338 u103 103),(R Z7765 u64 64),Z513⟩,⟨Z1414,Z4997,Z1414,Z1414⟩,⟨(R u107 Z2270 107),Z6060,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3198,Z7124,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4524 u103 103),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1555 29),Z5264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),Z6280,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3563,Z7284,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R Z7587 u64 64),(R u65 Z125 65)⟩,⟨Z1117,(R Z4776 u103 103),Z1117,Z1117⟩,⟨(R Z1920 u103 103),Z5554,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,Z6556,Z2748,Z2748⟩⟩,⟨⟨(R Z348 u103 103),Z4106,Z7693,(R Z348 u103 103)⟩,⟨Z1322,Z4896,Z1322,Z1322⟩,⟨Z2151,Z5718,Z2151,Z2151⟩,⟨(R u113 Z2939 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,Z4380,(R Z7790 u64 64),Z550⟩,⟨(R u84 Z1447 84),(R Z5021 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2313 109),(R Z6098 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7160,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),(R Z5290 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R (R Z7342 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4008,Z7628,(R u84 (R u68 Z184 68) 84)⟩,⟨Z1155,Z4815,Z1155,Z1155⟩,⟨(R Z1973 u104 104),Z5598,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2778,Z6630,Z2778,Z2778⟩⟩,⟨⟨(R u68 Z380 68),Z4208,(R Z7722 u64 64),(R u68 Z380 68)⟩,⟨Z1355,Z4955,Z1355,Z1355⟩,⟨Z2182,(R Z5763 u103 103),Z2182,Z2182⟩,⟨(R Z2996 u124 124),Z7024,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4426,Z7838,(R u16 Z578 16)⟩,⟨(R u93 Z1488 93),Z5212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6152,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,Z7217,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z924 84),Z4606,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6428,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3675,(R Z7396 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7501 u88 88),(R u1 Z18 1)⟩,⟨Z953,Z4616,Z953,Z953⟩,⟨Z1733,Z5455,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6438,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,(R Z4018 u103 103),(R Z7636 u88 88),Z194⟩,⟨Z1170,Z4822,Z1170,Z1170⟩,⟨(R u40 Z1983 40),Z5606,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2783,Z6648,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z4214,Z7728,(R u65 Z440 65)⟩,⟨Z1360,Z4961,Z1360,Z1360⟩,⟨Z2187,Z5779,Z2187,Z2187⟩,⟨(R u107 Z3041 107),(R Z7036 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4440 u103 103),Z7844,(R u68 Z599 68)⟩,⟨(R u93 Z1493 93),Z5220,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6180,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,(R Z7232 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z7525,Z35⟩,⟨(R u84 Z1024 84),Z4696,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1791 u43 43),Z5499,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u49 Z2590 49),(R Z6478 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z283,Z4062,(R Z7655 u88 88),Z283⟩,⟨Z1204,Z4845,Z1204,Z1204⟩,⟨(R u40 Z2042 40),Z5653,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6696,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z499,Z4247,Z7752,Z499⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨(R u107 Z2241 107),Z5864,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7100,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4496,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),Z5245,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6238,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,Z7259,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7565 u64 64),Z88⟩,⟨Z1091,Z4744,Z1091,Z1091⟩,⟨(R u68 Z1853 68),Z5537,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u84 Z2661 84),(R Z6530 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z321,Z4088,(R (R Z7681 u64 64) u88 88),Z321⟩,⟨(R u93 Z1281 93),Z4869,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z5683 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2877,(R Z6947 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z536 u43 43),Z4350,Z7778,(R Z536 u43 43)⟩,⟨(R u60 Z1423 60),(R Z5004 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2279,Z6074,Z2279,Z2279⟩,⟨Z3209,Z7132,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z786 16),Z4535,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5272,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2495 49),Z6352,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,(R Z7291 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,Z7594,(R u65 Z130 65)⟩,⟨Z1131,Z4799,Z1131,Z1131⟩,⟨Z1943,(R Z5562 u103 103),Z1943,Z1943⟩,⟨Z2762,Z6574,Z2762,Z2762⟩⟩,⟨⟨Z353,Z4116,Z7700,Z353⟩,⟨Z1330,Z4925,Z1330,Z1330⟩,⟨Z2160,(R Z5727 u103 103),Z2160,Z2160⟩,⟨(R u60 Z2959 60),Z6995,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4390 u103 103),Z7818,(R u107 Z557 107)⟩,⟨(R Z1462 u124 124),(R Z5029 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z7178,Z3318,Z3318⟩⟩,⟨⟨Z883,Z4575,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5305,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2521 113),Z6396,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7361 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R Z7506 u88 88),(R u65 Z22 65)⟩,⟨(R Z960 u20 20),(R Z4634 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6450 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4024,(R Z7640 u88 88),(R u65 Z227 65)⟩,⟨Z1174,Z4828,Z1174,Z1174⟩,⟨Z2003,Z5613,Z2003,Z2003⟩,⟨Z2787,Z6656,Z2787,Z2787⟩⟩,⟨⟨Z455,(R Z4222 u103 103),(R Z7732 u64 64),Z455⟩,⟨Z1369,Z4967,Z1369,Z1369⟩,⟨(R u107 Z2220 107),(R Z5792 u103 103),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u60 Z3055 60),Z7055,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u68 Z606 68),Z4451,(R Z7848 u64 64),(R u68 Z606 68)⟩,⟨(R u93 Z1497 93),Z5225,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6192,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3465,(R (R Z7237 u64 64) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7533,(R u1 Z44 1)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4714,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u40 Z1819 40),(R Z5513 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2604 113),(R Z6486 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z4070,(R Z7667 u88 88),Z292⟩,⟨Z1211,(R Z4851 u103 103),Z1211,Z1211⟩,⟨(R u40 Z2046 40),Z5658,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2843 40),(R Z6708 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z506 u78 78),Z4318,Z7756,(R Z506 u78 78)⟩,⟨Z1407,Z4987,Z1407,Z1407⟩,⟨Z2257,Z6046,Z2257,Z2257⟩,⟨Z3158,(R Z7114 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z772 u80 80),Z4515,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),Z5251,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩,⟨Z3531,Z7272,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R Z7571 u88 88),(R u1 Z102 1)⟩,⟨Z1101,Z4769,Z1101,Z1101⟩,⟨(R u68 Z1860 68),(R Z5543 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2675 u124 124),Z6542,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z329,Z4094,(R Z7685 u88 88),Z329⟩,⟨(R u93 Z1293 93),(R Z4878 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5708,Z2136,Z2136⟩,⟨(R (R Z2891 u88 88) u104 104),Z6956,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z542 107),Z4362,Z7783,(R u107 Z542 107)⟩,⟨(R u60 Z1432 60),Z5010,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2294 u124 124),Z6082,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7138,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4546,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1580 93),Z5278,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6362,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,Z7328,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3996,Z7600,(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1144 u88 88),Z4803,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,Z5577,Z1960,Z1960⟩,⟨Z2771,Z6582,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z361 16),Z4199,Z7714,(R u16 Z361 16)⟩,⟨Z1342,(R Z4929 u103 103),Z1342,Z1342⟩,⟨Z2165,Z5734,Z2165,Z2165⟩,⟨Z2979,(R Z7000 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z566 16),Z4402,Z7823,(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),Z5037,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R Z7187 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z905 u20 20),(R Z4590 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5422,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6408,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,Z7377,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7510 u88 88),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),(R Z4644 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1760,(R Z5473 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2576 49),(R Z6458 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4034,(R Z7645 u88 88),Z247⟩,⟨Z1194,Z4833,Z1194,Z1194⟩,⟨(R u40 Z2034 40),Z5621,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z2807 63),Z6668,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z472 14),Z4228,Z7737,(R u14 Z472 14)⟩,⟨Z1380,(R Z4971 u103 103),Z1380,Z1380⟩,⟨(R u107 Z2225 107),Z5807,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3062 60),(R Z7067 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4470,(R Z7852 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5231,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6200,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7245,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R Z7538 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1044 29),Z4736,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1824 40),Z5522,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2614 113),Z6494,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4078,(R Z7673 u88 88),(R Z297 u78 78)⟩,⟨Z1221,Z4857,Z1221,Z1221⟩,⟨(R u40 Z2050 40),(R Z5664 u103 103),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2850 40),Z6901,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z510 u78 78),Z4332,Z7761,(R Z510 u78 78)⟩,⟨Z1411,Z4993,Z1411,Z1411⟩,⟨(R u60 Z2262 60),(R Z6054 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7119,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4520,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R Z1552 u78 78),(R Z5260 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2473,Z6272,Z2473,Z2473⟩,⟨Z3545,Z7276,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,Z7581,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1111,Z4773,Z1111,Z1111⟩,⟨(R u45 Z1873 45),Z5549,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6550,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4102,Z7690,Z340⟩,⟨Z1315,Z4885,Z1315,Z1315⟩,⟨Z2146,Z5713,Z2146,Z2146⟩,⟨(R u113 Z2928 113),(R Z6977 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z546,Z4375,Z7787,Z546⟩,⟨Z1442,Z5016,Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6090,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3306,Z7152,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z797 16),Z4555,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1591 93),(R Z5285 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6376,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3593,(R Z7334 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4004,Z7614,(R u68 Z180 68)⟩,⟨Z1148,Z4809,Z1148,Z1148⟩,⟨Z1970,Z5588,Z1970,Z1970⟩,⟨Z2775,Z6592,Z2775,Z2775⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4204,Z7719,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1349,Z4935,Z1349,Z1349⟩,⟨Z2176,Z5748,Z2176,Z2176⟩,⟨(R Z2993 u124 124),Z7007,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4414,Z7834,(R u16 Z572 16)⟩,⟨(R u93 Z1485 93),Z5049,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6146,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3341,Z7210,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z921 84),Z4596,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6416,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3647,Z7388,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,Z7517,(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),Z4666,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R Z5483 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6470 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4044,(R Z7649 u88 88),(R u14 Z267 14)⟩,⟨(R Z1198 u88 88),Z4839,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2038 40),Z5634,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6678,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4238,Z7748,Z483⟩,⟨Z1385,Z4977,Z1385,Z1385⟩,⟨(R u107 Z2237 107),(R Z5828 u103 103),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3072 60),Z7086,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4486,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u29 Z1505 29),(R Z5239 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6222,Z2382,Z2382⟩,⟨Z3498,Z7251,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7554,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z4740,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z5530,Z1832,Z1832⟩,⟨Z2628,Z6512,Z2628,Z2628⟩⟩,⟨⟨Z308,Z4083,(R (R Z7677 u64 64) u88 88),Z308⟩,⟨(R Z1227 u20 20),Z4863,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2055 40),Z5670,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2859 40),Z6912,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z518,(R Z4340 u103 103),(R Z7767 u64 64),Z518⟩,⟨Z1416,Z4998,Z1416,Z1416⟩,⟨(R u107 Z2272 107),Z6062,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3205,Z7125,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z782 16),Z4526,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1556 29),Z5266,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6284,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,Z7588,(R u65 Z126 65)⟩,⟨Z1118,Z4777,Z1118,Z1118⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨Z2749,Z6560,Z2749,Z2749⟩⟩,⟨⟨(R Z349 u103 103),Z4107,Z7694,(R Z349 u103 103)⟩,⟨Z1323,Z4899,Z1323,Z1323⟩,⟨Z2156,Z5720,Z2156,Z2156⟩,⟨Z2942,Z6987,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4382,Z7791,(R u107 Z551 107)⟩,⟨(R u84 Z1450 84),Z5022,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),(R Z6100 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7165,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4563,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u64 64),Z5293,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),Z6384,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R Z7352 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4012,Z7630,(R u68 Z185 68)⟩,⟨Z1158,Z4816,Z1158,Z1158⟩,⟨(R Z1974 u104 104),(R Z5600 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,Z6632,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4210,Z7723,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1356,Z4956,Z1356,Z1356⟩,⟨Z2183,(R Z5764 u103 103),Z2183,Z2183⟩,⟨Z2997,Z7029,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z584 16),Z4428,(R Z7839 u64 64),(R u16 Z584 16)⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩,⟨⟨Z927,Z4607,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5444,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,(R Z7397 u64 64),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7502 u88 88),(R u65 Z19 65)⟩,⟨(R Z957 u20 20),(R Z4623 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,(R Z5456 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6440,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4019 u103 103),(R Z7637 u88 88),(R u1 Z195 1)⟩,⟨Z1171,Z4824,Z1171,Z1171⟩,⟨(R u40 Z1984 40),Z5608,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2784,(R Z6650 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z4215,(R Z7729 u64 64),(R u65 Z441 65)⟩,⟨Z1362,Z4962,Z1362,Z1362⟩,⟨Z2188,Z5781,Z2188,Z2188⟩,⟨(R u107 Z3045 107),Z7037,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u68 Z600 68),Z4442,(R Z7845 u64 64),(R u68 Z600 68)⟩,⟨(R u93 Z1494 93),Z5222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6184,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3456,(R Z7234 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,Z7526,(R u1 Z41 1)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4702,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u107 Z1799 107),Z5501,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u49 Z2591 49),(R Z6480 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z4064,(R Z7656 u88 88),Z285⟩,⟨Z1205,Z4847,Z1205,Z1205⟩,⟨(R u40 Z2043 40),Z5654,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6700 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z500,Z4248,(R Z7753 u64 64),Z500⟩,⟨Z1396,(R Z4983 u103 103),Z1396,Z1396⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7108 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),Z4498,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5247,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6244,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3506,Z7260,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R Z7567 u88 88),(R u1 Z99 1)⟩,⟨Z1095,Z4746,Z1095,Z1095⟩,⟨(R u68 Z1854 68),Z5538,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u84 Z2667 84),(R Z6532 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z323,(R Z4090 u103 103),(R Z7682 u88 88),Z323⟩,⟨(R u93 Z1286 93),Z4871,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5688,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2888 u88 88),Z6949,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z537 u43 43),Z4352,Z7779,(R Z537 u43 43)⟩,⟨Z1425,Z5005,Z1425,Z1425⟩,⟨Z2281,Z6076,Z2281,Z2281⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7133,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4536,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1567 29),Z5273,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z6354 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R Z7308 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3990,(R Z7596 u64 64),(R u68 Z172 68)⟩,⟨Z1140,Z4800,Z1140,Z1140⟩,⟨Z1949,(R Z5564 u103 103),Z1949,Z1949⟩,⟨Z2763,Z6576,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z355 16),Z4194,Z7701,(R u16 Z355 16)⟩,⟨Z1332,Z4926,Z1332,Z1332⟩,⟨Z2161,(R Z5728 u103 103),Z2161,Z2161⟩,⟨(R u60 Z2961 60),Z6996,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4392 u103 103),Z7819,(R u107 Z558 107)⟩,⟨(R u29 Z1469 29),(R Z5031 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩,⟨⟨Z900,Z4576,Z900,Z900⟩,⟨(R Z1655 u80 80),Z5308,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R Z6400 u64 64),Z2522,Z2522⟩,⟨Z3633,Z7363,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7507 u88 88),(R u65 Z23 65)⟩,⟨Z962,(R Z4636 u103 103),Z962,Z962⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z6452 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R Z7641 u88 88),(R u65 Z232 65)⟩,⟨Z1186,Z4829,Z1186,Z1186⟩,⟨(R u40 Z2031 40),Z5615,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u63 Z2795 63),Z6660,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z459,(R Z4223 u103 103),Z7734,Z459⟩,⟨Z1370,Z4968,Z1370,Z1370⟩,⟨(R u107 Z2222 107),(R Z5794 u103 103),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u60 Z3056 60),(R Z7056 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,Z4452,Z7849,Z607⟩,⟨(R u93 Z1498 93),(R Z5227 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6194,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3470,Z7239,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7534,(R u1 Z45 1)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4715,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6488 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4072,(R Z7668 u88 88),(R Z294 u78 78)⟩,⟨Z1215,Z4852,Z1215,Z1215⟩,⟨(R u40 Z2047 40),Z5659,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2844,(R Z6710 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z507 u78 78),Z4322,Z7757,(R Z507 u78 78)⟩,⟨Z1408,Z4989,Z1408,Z1408⟩,⟨(R u60 Z2258 60),Z6048,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7115 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5253,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6256,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3536,Z7273,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R Z7575 u88 88),(R u1 Z103 1)⟩,⟨Z1107,Z4770,Z1107,Z1107⟩,⟨(R u68 Z1864 68),Z5544,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u49 Z2682 49),Z6544,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z4095,(R (R Z7686 u64 64) u88 88),Z331⟩,⟨Z1304,(R Z4879 u103 103),Z1304,Z1304⟩,⟨Z2140,(R Z5709 u103 103),Z2140,Z2140⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6972 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z543,Z4364,Z7784,Z543⟩,⟨(R Z1434 u20 20),Z5012,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2297 45),Z6084,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7139,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4547,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1581 93),Z5280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6364,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3585,(R Z7331 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3998,Z7601,(R u84 (R u68 Z177 68) 84)⟩,⟨(R Z1145 u88 88),Z4804,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z5579,Z1967,Z1967⟩,⟨Z2772,Z6584,Z2772,Z2772⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4200,Z7715,(R u40 (R u16 Z362 16) 40)⟩,⟨Z1345,Z4930,Z1345,Z1345⟩,⟨Z2166,Z5736,Z2166,Z2166⟩,⟨Z2989,Z7003,Z2989,Z2989⟩⟩,⟨⟨Z568,Z4403,Z7825,Z568⟩,⟨(R u29 Z1477 29),Z5038,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z7203 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z906 u20 20),(R Z4591 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5423 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6410,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,(R Z7382 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7511 u64 64) u88 88),(R u65 Z27 65)⟩,⟨Z979,Z4655,Z979,Z979⟩,⟨Z1761,Z5474,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z6460 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z255 14),Z4036,(R Z7646 u88 88),(R u14 Z255 14)⟩,⟨(R Z1195 u88 88),Z4834,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2035 40),(R Z5627 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2810,(R Z6672 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z474,Z4234,Z7738,Z474⟩,⟨Z1382,Z4972,Z1382,Z1382⟩,⟨(R u107 Z2231 107),Z5809,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3066 60),Z7082,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4475,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5233,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6210,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3493,Z7246,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,Z7547,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u29 Z1050 29),Z4737,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1826,Z5523,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6496,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4079,(R Z7674 u88 88),(R Z298 u78 78)⟩,⟨(R Z1223 u20 20),Z4859,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z2051 40),Z5665,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2852 40),Z6904,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z511 u78 78),Z4334,(R Z7762 u64 64),(R Z511 u78 78)⟩,⟨Z1412,(R Z4994 u103 103),Z1412,Z1412⟩,⟨(R Z2264 u43 43),(R Z6056 u88 88),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3183 u61 61),Z7121,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4522 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R Z2482 u104 104),Z6274,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3546,Z7280,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,Z7585,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,Z4774,Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R Z5551 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z4103,Z7691,Z343⟩,⟨Z1316,Z4887,Z1316,Z1316⟩,⟨Z2149,Z5715,Z2149,Z2149⟩,⟨(R u113 Z2933 113),(R Z6979 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4378,Z7788,(R u107 Z547 107)⟩,⟨(R u84 Z1444 84),Z5017,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),Z6092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3310,Z7154,Z3310,Z3310⟩⟩,⟨⟨(R u16 Z802 16),Z4556,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1593 93),(R Z5287 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,(R Z7339 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4006,Z7616,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1149,Z4813,Z1149,Z1149⟩,⟨(R Z1971 u104 104),Z5593,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2776,Z6596,Z2776,Z2776⟩⟩,⟨⟨(R u40 Z369 40),Z4206,Z7720,(R u40 Z369 40)⟩,⟨Z1353,Z4952,Z1353,Z1353⟩,⟨Z2177,(R Z5753 u103 103),Z2177,Z2177⟩,⟨(R Z2994 u124 124),Z7016,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z575,Z4415,Z7835,Z575⟩,⟨(R u93 Z1486 93),Z5052,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6148,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,Z7212,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z922 84),Z4603,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6424,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,Z7390,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,Z7519,(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4667,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1786 u43 43),(R Z5484 u103 103),(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u49 Z2587 49),(R Z6472 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z4054,(R (R Z7651 u64 64) u88 88),Z270⟩,⟨(R Z1199 u88 88),Z4840,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2039 40),Z5643,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2835 u127 127),Z6680,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z488,Z4239,Z7749,Z488⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R Z5830 u103 103),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7091,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4487,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5240,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6224,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,Z7252,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7558,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4741,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1835 40),Z5532,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u60 Z2639 60),Z6520,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z309,Z4084,(R Z7678 u88 88),Z309⟩,⟨Z1254,Z4864,Z1254,Z1254⟩,⟨(R u40 Z2056 40),Z5675,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2867,Z6914,Z2867,Z2867⟩⟩,⟨⟨Z524,Z4342,(R Z7768 u64 64),Z524⟩,⟨(R u60 Z1417 60),Z5000,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2273 107),Z6064,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3206,Z7128,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z783 16),Z4527,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5268,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6288,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3566,(R Z7286 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,Z7590,(R u65 Z127 65)⟩,⟨Z1119,Z4779,Z1119,Z1119⟩,⟨(R u40 Z1936 40),Z5557,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2750,Z6564,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u103 103),Z4108,(R Z7696 u64 64),(R Z350 u103 103)⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨Z2157,Z5721,Z2157,Z2157⟩,⟨Z2946,Z6989,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),Z4384,(R Z7793 u64 64),(R u107 Z554 107)⟩,⟨Z1451,Z5024,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6108,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3314 u127 127),Z7168,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4564,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5294,Z1639,Z1639⟩,⟨(R u113 Z2517 113),Z6388,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,Z7353,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4013,(R Z7631 u64 64),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1160,Z4817,Z1160,Z1160⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨Z2780,Z6634,Z2780,Z2780⟩⟩,⟨⟨Z406,Z4211,Z7724,Z406⟩,⟨Z1357,Z4957,Z1357,Z1357⟩,⟨Z2184,Z5769,Z2184,Z2184⟩,⟨(R Z2998 u124 124),(R Z7030 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z589 u4 4),Z4430,Z7840,(R Z589 u4 4)⟩,⟨(R u93 Z1490 93),Z5215,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,(R Z7227 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z928,Z4608,Z928,Z928⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,(R Z7489 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35086 ok35086)
